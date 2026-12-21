import WUP.Foundations
import WUP.Foundations.CompiledProtocol
import WUP.GeneralTomography.CliffordTGadgets
import WUP.ADAPTGradients.Core
import WUP.ADAPTGradients.Identities
import WUP.ADAPTGradients.Extensions

/-!
# Core Constructions for Indexed Suffix Sweeps, Random Product-Formula Paths & 3-Axis Local Shadows
(`WUP.ADAPTGradients.GradientsAndPathsCore`)

Foundational module supporting Wave 2 coverage-repair Items **14**, **15**, and **19**
(`app_gradients.tex`, `app_extensions.tex`, `sec_applications.tex`):

1. **Section 1 (Item 14 Core — Gate-Level Labelled Single-Sweep Circuit & Clifford+T Reversed Shifts):**
   - `pauliSupport` / `pauliWeight` derived directly from `PauliString n` (ZERO free `wt` parameters!).
   - `ctrlPauli1Word` (`≤ 5` Clifford+T gates; `0` on `.I`), `negYWord` (`10` Clifford+T gates),
     `ctrlPauliStringWord` (`≤ 5 * pauliWeight P`), `labelInsertWord` (`≤ 5 * pauliWeight (Q l) + 108 * clog 2 m + 12`),
     and **`singleSweepFlagCircuitWord G_circ gap Q`** constructed directly from supplied Clifford+T
     layer circuits `G_circ : Fin R → List (CliffordTGate (n + a_w))`, gap map `gap : Fin m → Fin R`,
     and Pauli words `Q : Fin m → PauliString n` (ZERO free `gateCost`/`wt` parameters!).
   - Exact length bounds (`singleSweepFlagCircuitWord_length_bounds`: both upper bound
     `≤ 10 + 2 * s_* + ∑ l, (5 * wt(Q l) + 108 * clog 2 m + 12)` AND lower bound `≥ 10 + 2 * s_*`),
     exact label-dependent matrix action on clean ancillas (`evalCliffordTWord_singleSweepFlagCircuit`),
     supporting multiple insertions in the same gap and clean restoration of all `k_lbl + 1 + a_w` ancillas.
   - Exact Clifford+T reversed-shift rotation circuit **`pauliPiOver4Word`** (`≤ 8 * n + 2` gates,
     ZERO Solovay–Kitaev error, exact conjugation equivalence to `revShiftUnit`).
2. **Section 2 (Item 15 Core — Independent Random Signed Path Draws & Operational Protocol Types):**
   - Canonical product-formula signed path distribution `prodFormulaJointDist` and independent multi-path
     draw distribution `prodFormulaMultiPathDist` over `K_p` i.i.d. draws per original coordinate `j : Fin M`.
   - Simultaneous Hoeffding concentration `prodFormula_path_hoeffding_simultaneous` over ALL `M` coordinates
     with `K_p = O(η_p⁻² log(M / δ_p))` independent draws per term.
   - Commutation-rank preservation `prodFormula_drawn_comm_rank_le` (`≤ (pauliCommMatrix Q).rank`)
     for EVERY draw realization (including with `-Y` flag).
   - Operational protocol types `TwoStagePathGradProtocol` (QPE calibration → conditional random path draw
     → ONE Stage 2 tomography call) and `RandDrawBatchProtocol` (random path draw → ONE trial-copy call).
3. **Section 3 (Item 19 Core — Genuine 3-Axis Local-Shadow Channel, Median-of-Means & `costedPullbackProtocol`):**
   - Genuine 3-axis `{X, Y, Z}` single-qubit Pauli basis rotations `pauliAxisRot : Fin 3 → Matrix Qubit Qubit ℂ`,
     exact rotated computational-basis POVM `localShadowPOVM`, and single-copy shifted+shadow POVM
     `localShadowSingleShotPOVM` on ANY mixed state `ρ`.
   - Exact unbiasedness `localShadowEst_expect_eq` (`= gradDir H ρ (pauliHerm Q) / lamH` for arbitrary mixed `ρ`
     and arbitrary non-local `H`) and exact second moment `localShadowEst_sq_expect_le` (`≤ 3^w`, NOT `9^w`!).
   - Elementary Chebyshev + Hoeffding median-of-means concentration `median_of_means_tail`
     giving `O(3^w (β L)² log(m / δ))` single-copy complexity.
   - `costedPullbackProtocol`: exact `CostedBatchProtocol` lift of `pullbackProtocol` preserving batch size `B`,
     copy counts, and Born-rule law on `isoMixtureState` while charging explicit shift gates and bit-ops.
-/

noncomputable section

namespace WUP.ADAPTGradients

open BigOperators Matrix WUP.Foundations
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

/-! ## Section 1 (Item 14 Core): Gate-Level Labelled Single-Sweep Circuit & Exact Clifford+T Shifts -/

section IndexedSweepCircuit

/-- Actual nonidentity support of a Pauli string `P : PauliString n`. -/
def pauliSupport {n : ℕ} (P : PauliString n) : Finset (Fin n) :=
  Finset.univ.filter (fun q : Fin n => P q ≠ Pauli1.I)

/-- Actual Pauli weight `wt(P) = |{q : P q ≠ I}|`, derived directly from `P` (no free parameter!). -/
def pauliWeight {n : ℕ} (P : PauliString n) : ℕ :=
  (pauliSupport P).card

lemma pauliWeight_le_n {n : ℕ} (P : PauliString n) : pauliWeight P ≤ n := by
  unfold pauliWeight pauliSupport
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Single-qubit phase matrix `S = T^2 = diag(1, i)`. -/
def sGate1Mat : Matrix Qubit Qubit ℂ :=
  Matrix.diagonal ![(1 : ℂ), Complex.I]

/-- Single-qubit adjoint phase matrix `S† = (T†)^2 = diag(1, -i)`. -/
def sDagGate1Mat : Matrix Qubit Qubit ℂ :=
  Matrix.diagonal ![(1 : ℂ), -Complex.I]

lemma tGate1Mat_mul_self : tGate1Mat * tGate1Mat = sGate1Mat := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [tGate1Mat, sGate1Mat, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add]
  have hpi : Complex.I * ↑Real.pi / 4 + Complex.I * ↑Real.pi / 4 = ↑(Real.pi / 2) * Complex.I := by
    push_cast; ring
  rw [hpi, Complex.exp_mul_I]
  simp

lemma tDagGate1Mat_mul_self : tDagGate1Mat * tDagGate1Mat = sDagGate1Mat := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [tDagGate1Mat, sDagGate1Mat, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add]
  have hpi : -(Complex.I * ↑Real.pi) / 4 + -(Complex.I * ↑Real.pi) / 4 = ↑(-(Real.pi / 2)) * Complex.I := by
    push_cast; ring
  rw [hpi, Complex.exp_mul_I]
  simp

lemma sGate1Mat_mul_sDagGate1Mat : sGate1Mat * sDagGate1Mat = 1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [sGate1Mat, sDagGate1Mat, Matrix.mul_apply, Fin.sum_univ_two]

lemma sDagGate1Mat_mul_sGate1Mat : sDagGate1Mat * sGate1Mat = 1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [sGate1Mat, sDagGate1Mat, Matrix.mul_apply, Fin.sum_univ_two]

lemma hadamard1Mat_mul_self : hadamard1Mat * hadamard1Mat = 1 := by
  have hsq : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [inv_pow, h2]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [hadamard1Mat, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.zero_ne_one, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide]
  all_goals
    ring_nf; try rw [hsq]; norm_num

lemma hadamard1Mat_conj_X : hadamard1Mat * pauli1Mat .X * hadamard1Mat = pauli1Mat .Z := by
  have hsq : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [inv_pow, h2]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [hadamard1Mat, pauli1Mat, Qubit.X, Qubit.Z, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue, Fin.zero_eta, Fin.mk_one]
  all_goals
    ring_nf; try rw [hsq]; norm_num

lemma sGate1Mat_conj_X : sGate1Mat * pauli1Mat .X * sDagGate1Mat = pauli1Mat .Y := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [sGate1Mat, sDagGate1Mat, pauli1Mat, Qubit.X, Qubit.Y, Matrix.mul_apply, Fin.sum_univ_two]

lemma sDagGate1Mat_conj_X : sDagGate1Mat * pauli1Mat .X * sGate1Mat = -(pauli1Mat .Y) := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [sGate1Mat, sDagGate1Mat, pauli1Mat, Qubit.X, Qubit.Y, Matrix.mul_apply, Fin.sum_univ_two]

lemma sDagGate1Mat_conj_Y : sDagGate1Mat * pauli1Mat .Y * sGate1Mat = pauli1Mat .X := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [sGate1Mat, sDagGate1Mat, pauli1Mat, Qubit.X, Qubit.Y, Matrix.mul_apply, Fin.sum_univ_two]

private lemma liftSingleQubitGate_mul' {N : ℕ} (i : Fin N) (A B : Matrix Qubit Qubit ℂ) :
    liftSingleQubitGate i A * liftSingleQubitGate i B = liftSingleQubitGate i (A * B) := by
  ext x y
  simp only [Matrix.mul_apply, liftSingleQubitGate]
  by_cases hxy : ∀ j : Fin N, j ≠ i → x j = y j
  · rw [ite_eq_left hxy]
    have hsupp : ∀ z : QubitVec N,
        ((if ∀ j : Fin N, j ≠ i → x j = z j then A (x i) (z i) else 0) *
         (if ∀ j : Fin N, j ≠ i → z j = y j then B (z i) (y i) else 0)) =
        if z = Function.update x i (z i) then A (x i) (z i) * B (z i) (y i) else 0 := by
      intro z
      by_cases hxz : ∀ j : Fin N, j ≠ i → x j = z j
      · have hzy : ∀ j : Fin N, j ≠ i → z j = y j := fun j hj => (hxz j hj).symm.trans (hxy j hj)
        have hzeq : z = Function.update x i (z i) := funext fun j => by
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj, (hxz j hj).symm]
        rw [ite_eq_left hxz, ite_eq_left hzy, ite_eq_left hzeq]
      · have hzne : z ≠ Function.update x i (z i) := fun hz => hxz fun j hj => by
          have := congrFun hz j; simp [hj] at this; exact this.symm
        simp [hxz, hzne]
    rw [Finset.sum_congr rfl fun z _ => hsupp z]
    let f : Qubit → QubitVec N := fun b => Function.update x i b
    have hf_inj : Function.Injective f := fun b₁ b₂ h => by
      have := congrFun h i; simpa [f] using this
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
    · rw [Finset.sum_image (fun b₁ _ b₂ _ h => hf_inj h)]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp [f]
    · intro z _ hz
      have hne : z ≠ Function.update x i (z i) := fun heq =>
        hz (Finset.mem_image.mpr ⟨z i, Finset.mem_univ _, heq.symm⟩)
      simp [hne]
  · rw [ite_eq_right hxy]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hxz : ∀ j : Fin N, j ≠ i → x j = z j
    · have hzy : ¬ ∀ j : Fin N, j ≠ i → z j = y j := fun h =>
        hxy fun j hj => (hxz j hj).trans (h j hj)
      simp [hzy]
    · simp [hxz]

/-- Exact 10-gate Clifford+T circuit for `-Y` on qubit `f` (`-Y = S† X S`). -/
def negYWord {N : ℕ} (f : Fin N) : List (CliffordTGate N) :=
  [.Tdag f, .Tdag f] ++ WUP.GeneralTomography.pauliXWord f ++ [.T f, .T f]

lemma negYWord_length {N : ℕ} (f : Fin N) : (negYWord f).length = 10 := rfl

lemma evalCliffordTWord_negY {N : ℕ} (f : Fin N) :
    evalCliffordTWord (negYWord f) = liftSingleQubitGate f (-(pauli1Mat .Y)) := by
  have hX : evalCliffordTWord (WUP.GeneralTomography.pauliXWord f) =
      liftSingleQubitGate f (pauli1Mat .X) := by
    rw [WUP.GeneralTomography.evalCliffordTWord_pauliX]
    ext x y
    change (if x = flipBitEquiv f y then (1 : ℂ) else 0) =
      liftSingleQubitGate f (pauli1Mat .X) x y
    unfold liftSingleQubitGate
    by_cases hxy : ∀ j : Fin N, j ≠ f → x j = y j
    · rw [ite_eq_left hxy]
      have hiff : x = flipBitEquiv f y ↔ x f = 1 - y f := by
        constructor
        · intro h; rw [h]; simp [flipBitEquiv]
        · intro h; funext j; by_cases hj : j = f
          · subst hj; simp [flipBitEquiv, h]
          · simp [flipBitEquiv, hj, hxy j hj]
      by_cases h1 : x = flipBitEquiv f y
      · rw [ite_eq_left h1]
        have hf := hiff.mp h1
        generalize hxf : x f = a at hf ⊢; generalize hyf : y f = b at hf ⊢
        fin_cases a <;> fin_cases b <;> simp [pauli1Mat, Qubit.X] at hf ⊢
      · rw [ite_eq_right h1]
        have hf : x f ≠ 1 - y f := fun h => h1 (hiff.mpr h)
        generalize hxf : x f = a at hf ⊢; generalize hyf : y f = b at hf ⊢
        fin_cases a <;> fin_cases b <;> simp [pauli1Mat, Qubit.X] at hf ⊢
    · rw [ite_eq_right hxy]
      have hne : x ≠ flipBitEquiv f y := fun h => hxy fun j hj => by
        have := congrFun h j; simp [flipBitEquiv, hj] at this; exact this
      rw [ite_eq_right hne]
  have hT2 : evalCliffordTWord ([.T f, .T f] : List (CliffordTGate N)) =
      liftSingleQubitGate f sGate1Mat := by
    simp only [evalCliffordTWord, evalCliffordTGate, Matrix.mul_one, liftSingleQubitGate_mul',
      tGate1Mat_mul_self]
  have hTd2 : evalCliffordTWord ([.Tdag f, .Tdag f] : List (CliffordTGate N)) =
      liftSingleQubitGate f sDagGate1Mat := by
    simp only [evalCliffordTWord, evalCliffordTGate, Matrix.mul_one, liftSingleQubitGate_mul',
      tDagGate1Mat_mul_self]
  unfold negYWord
  rw [evalCliffordTWord_append, evalCliffordTWord_append,
    hTd2, hX, hT2, liftSingleQubitGate_mul', liftSingleQubitGate_mul', sDagGate1Mat_conj_X]

/-- Controlled single-qubit Pauli `p` with control `c` and target `t` (`c ≠ t`) in Clifford+T.
    Emits `0` gates on `.I`, `1` on `.X`, `3` on `.Z`, `5` on `.Y`. -/
def ctrlPauli1Word {N : ℕ} (c t : Fin N) (hne : c ≠ t) : Pauli1 → List (CliffordTGate N)
  | .I => []
  | .X => [.CNOT c t hne]
  | .Z => [.H t, .CNOT c t hne, .H t]
  | .Y => [.T t, .T t, .CNOT c t hne, .Tdag t, .Tdag t]

lemma ctrlPauli1Word_length_le {N : ℕ} (c t : Fin N) (hne : c ≠ t) (p : Pauli1) :
    (ctrlPauli1Word c t hne p).length ≤ if p = Pauli1.I then 0 else 5 := by
  cases p <;> simp [ctrlPauli1Word]

/-- Matrix semantics of a controlled single-qubit gate `G` (control `c`, target `t`, `c ≠ t`):
    identity when `x c = 0`, `liftSingleQubitGate t G` when `x c = 1`. -/
def ctrlSingleQubitMat {N : ℕ} (c t : Fin N) (G : Matrix Qubit Qubit ℂ) :
    Matrix (QubitVec N) (QubitVec N) ℂ :=
  fun x y =>
    if ∀ j : Fin N, j ≠ t → x j = y j then
      if x c = 1 then G (x t) (y t) else if x t = y t then 1 else 0
    else 0

private lemma ctrlSingleQubitMat_conj {N : ℕ} (c t : Fin N) (hne : c ≠ t)
    (U G V : Matrix Qubit Qubit ℂ) (hUV : U * V = 1) :
    liftSingleQubitGate t U * ctrlSingleQubitMat c t G * liftSingleQubitGate t V =
      ctrlSingleQubitMat c t (U * G * V) := by
  ext x y
  simp only [Matrix.mul_apply, liftSingleQubitGate, ctrlSingleQubitMat]
  by_cases hxy : ∀ j : Fin N, j ≠ t → x j = y j
  · rw [ite_eq_left hxy]
    have hxc : x c = y c := hxy c hne
    let f : Qubit → QubitVec N := fun b => Function.update x t b
    have hf_inj : Function.Injective f := fun b₁ b₂ h => by
      have := congrFun h t; simpa [f] using this
    have hinner : ∀ z : QubitVec N,
        (∑ k : QubitVec N,
          (if ∀ j, j ≠ t → x j = k j then U (x t) (k t) else 0) *
          (if ∀ j, j ≠ t → k j = z j then
            if k c = 1 then G (k t) (z t) else if k t = z t then 1 else 0
          else 0)) *
        (if ∀ j, j ≠ t → z j = y j then V (z t) (y t) else 0) =
        if z = f (z t) then
          (∑ b : Qubit, U (x t) b * (if x c = 1 then G b (z t) else if b = z t then 1 else 0)) *
            V (z t) (y t)
        else 0 := fun z => by
      by_cases hzy : ∀ j, j ≠ t → z j = y j
      · have hxz : ∀ j, j ≠ t → x j = z j := fun j hj => (hxy j hj).trans (hzy j hj).symm
        have hzeq : z = f (z t) := funext fun j => by
          by_cases hj : j = t
          · subst hj; simp [f]
          · simp [f, hj, (hxz j hj).symm]
        rw [ite_eq_left hzy, ite_eq_left hzeq]
        congr 1
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
        · rw [Finset.sum_image (fun b₁ _ b₂ _ h => hf_inj h)]
          refine Finset.sum_congr rfl fun b _ => ?_
          have h1 : ∀ j, j ≠ t → x j = f b j := fun j hj => by simp [f, hj]
          have h2 : ∀ j, j ≠ t → f b j = z j := fun j hj => by simp [f, hj, hxz j hj]
          have hfc : f b c = x c := by simp [f, hne]
          rw [ite_eq_left h1, ite_eq_left h2, hfc]
          simp [f]
        · intro k _ hk
          have hnot : ¬ ∀ j, j ≠ t → x j = k j := fun h => hk (Finset.mem_image.mpr ⟨k t, Finset.mem_univ _,
            funext fun j => by by_cases hj : j = t <;> simp [f, hj, h]⟩)
          simp [hnot]
      · have hzne : z ≠ f (z t) := fun h => hzy fun j hj => by
          have := congrFun h j; simp [f, hj] at this; exact this.trans (hxy j hj)
        simp [hzy, hzne]
    simp_rw [hinner]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
    · rw [Finset.sum_image (fun b₁ _ b₂ _ h => hf_inj h)]
      have hterm : ∀ b : Qubit,
          (if f b = f (f b t) then
            (∑ a : Qubit, U (x t) a * (if x c = 1 then G a (f b t) else if a = f b t then 1 else 0)) *
              V (f b t) (y t)
          else 0) =
          (∑ a : Qubit, U (x t) a * (if x c = 1 then G a b else if a = b then 1 else 0)) * V b (y t) := fun b => by
        simp [f]
      simp_rw [hterm]
      by_cases hc1 : x c = 1
      · simp only [hc1, ↓reduceIte]
      · simp only [hc1, ↓reduceIte, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
        have h1 := congrFun₂ hUV (x t) (y t)
        simpa [Matrix.mul_apply, Matrix.one_apply] using h1
    · intro z _ hz
      have hne : z ≠ f (z t) := fun h => hz (Finset.mem_image.mpr ⟨z t, Finset.mem_univ _, h.symm⟩)
      simp [hne]
  · rw [ite_eq_right hxy]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hzy : ∀ j, j ≠ t → z j = y j
    · rw [ite_eq_left hzy]
      have hsum0 : ∑ k : QubitVec N,
          (if ∀ j, j ≠ t → x j = k j then U (x t) (k t) else 0) *
          (if ∀ j, j ≠ t → k j = z j then
            if k c = 1 then G (k t) (z t) else if k t = z t then 1 else 0
          else 0) = 0 := Finset.sum_eq_zero fun k _ => by
        by_cases hxk : ∀ j, j ≠ t → x j = k j
        · have hkz : ¬ ∀ j, j ≠ t → k j = z j := fun h => hxy fun j hj =>
            (hxk j hj).trans ((h j hj).trans (hzy j hj))
          simp [hkz]
        · simp [hxk]
      rw [hsum0, zero_mul]
    · simp [hzy]

lemma evalCliffordTWord_ctrlPauli1 {N : ℕ} (c t : Fin N) (hne : c ≠ t) (p : Pauli1) :
    evalCliffordTWord (ctrlPauli1Word c t hne p) = ctrlSingleQubitMat c t (pauli1Mat p) := by
  have hcnot : evalCliffordTGate (.CNOT c t hne) = ctrlSingleQubitMat c t (pauli1Mat .X) := by
    ext x y
    simp only [evalCliffordTGate, cnotQubitGate, ctrlSingleQubitMat, pauli1Mat]
    by_cases hxy : ∀ j : Fin N, j ≠ t → x j = y j
    · have hxc : x c = y c := hxy c hne
      simp only [hxc]
      generalize hxt : x t = a; generalize hyt : y t = b; generalize hyc : y c = d
      fin_cases d <;> fin_cases a <;> fin_cases b <;> simp [Qubit.X]
    · simp [hxy]
  cases p with
  | I =>
    ext x y
    simp only [ctrlPauli1Word, evalCliffordTWord, ctrlSingleQubitMat, pauli1Mat, Matrix.one_apply]
    by_cases hxy : ∀ j : Fin N, j ≠ t → x j = y j
    · rw [ite_eq_left hxy]
      have hiff : x = y ↔ x t = y t := ⟨fun h => congrFun h t, fun ht => funext fun j =>
        if hj : j = t then hj ▸ ht else hxy j hj⟩
      by_cases hxt : x t = y t
      · rw [ite_eq_left (hiff.mpr hxt), ite_eq_left hxt]
        generalize hyc : x c = d; generalize hyt : y t = b
        fin_cases d <;> fin_cases b <;> simp
      · rw [ite_eq_right (fun h => hxt (hiff.mp h)), ite_eq_right hxt]
        generalize hxc : x c = d; generalize hxa : x t = a at hxt ⊢; generalize hyb : y t = b at hxt ⊢
        fin_cases d <;> fin_cases a <;> fin_cases b <;> simp at hxt ⊢
    · have hne_xy : x ≠ y := fun h => hxy fun j _ => congrFun h j
      simp [hxy, hne_xy]
  | X =>
    simp [ctrlPauli1Word, evalCliffordTWord, hcnot]
  | Z =>
    have h1 : evalCliffordTWord (ctrlPauli1Word c t hne .Z) =
        liftSingleQubitGate t hadamard1Mat * ctrlSingleQubitMat c t (pauli1Mat .X) *
          liftSingleQubitGate t hadamard1Mat := by
      simp only [ctrlPauli1Word, evalCliffordTWord, evalCliffordTGate, Matrix.mul_one, ← hcnot,
        Matrix.mul_assoc]
    rw [h1, ctrlSingleQubitMat_conj c t hne hadamard1Mat _ hadamard1Mat hadamard1Mat_mul_self,
      hadamard1Mat_conj_X]
  | Y =>
    have hT2 : evalCliffordTWord ([.T t, .T t] : List (CliffordTGate N)) =
        liftSingleQubitGate t sGate1Mat := by
      simp only [evalCliffordTWord, evalCliffordTGate, Matrix.mul_one, liftSingleQubitGate_mul',
        tGate1Mat_mul_self]
    have hTd2 : evalCliffordTWord ([.Tdag t, .Tdag t] : List (CliffordTGate N)) =
        liftSingleQubitGate t sDagGate1Mat := by
      simp only [evalCliffordTWord, evalCliffordTGate, Matrix.mul_one, liftSingleQubitGate_mul',
        tDagGate1Mat_mul_self]
    have hsplit : ctrlPauli1Word c t hne .Y = [.T t, .T t] ++ [.CNOT c t hne] ++ [.Tdag t, .Tdag t] := rfl
    rw [hsplit, evalCliffordTWord_append,
      evalCliffordTWord_append, hT2, hTd2]
    simp only [evalCliffordTWord, Matrix.mul_one, hcnot]
    rw [ctrlSingleQubitMat_conj c t hne sGate1Mat _ sDagGate1Mat sGate1Mat_mul_sDagGate1Mat,
      sGate1Mat_conj_X]

/-- Controlled `n`-qubit Pauli string `P` (control `c`, data embedding `data : Fin n ↪ Fin N`)
    constructed directly from `P` with `0` gates on non-support wires. -/
def ctrlPauliStringWord {N n : ℕ} (c : Fin N) (data : Fin n ↪ Fin N)
    (hc : ∀ q : Fin n, c ≠ data q) (P : PauliString n) : List (CliffordTGate N) :=
  ((List.finRange n).map fun q => ctrlPauli1Word c (data q) (hc q) (P q)).flatten

lemma ctrlPauliStringWord_length_le {N n : ℕ} (c : Fin N) (data : Fin n ↪ Fin N)
    (hc : ∀ q : Fin n, c ≠ data q) (P : PauliString n) :
    (ctrlPauliStringWord c data hc P).length ≤ 5 * pauliWeight P := by
  unfold ctrlPauliStringWord pauliWeight pauliSupport
  rw [List.length_flatten, List.map_map]
  have hsum : ((List.finRange n).map (List.length ∘ fun q => ctrlPauli1Word c (data q) (hc q) (P q))).sum =
      ∑ q : Fin n, (ctrlPauli1Word c (data q) (hc q) (P q)).length := by
    simp only [Function.comp_def, ← Fin.sum_univ_def]
  rw [hsum]
  calc ∑ q : Fin n, (ctrlPauli1Word c (data q) (hc q) (P q)).length
      ≤ ∑ q : Fin n, (if P q = Pauli1.I then 0 else 5) :=
        Finset.sum_le_sum fun q _ => ctrlPauli1Word_length_le c (data q) (hc q) (P q)
    _ = ∑ q ∈ Finset.univ.filter (fun q : Fin n => P q ≠ Pauli1.I), 5 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun q _ => by by_cases h : P q = Pauli1.I <;> simp [h]
    _ = 5 * (Finset.univ.filter (fun q : Fin n => P q ≠ Pauli1.I)).card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Matrix semantics of a controlled `n`-qubit matrix `A` on `data : Fin n ↪ Fin N`
    controlled by wire `c` (`∀ q, c ≠ data q`): acts as `I` when `x c = 0`, `liftSubsetMat data A`
    when `x c = 1`. -/
def ctrlSubsetMat {N n : ℕ} (c : Fin N) (data : Fin n ↪ Fin N)
    (A : Matrix (QubitVec n) (QubitVec n) ℂ) : Matrix (QubitVec N) (QubitVec N) ℂ :=
  fun x y =>
    if ∀ j : Fin N, j ∉ Set.range data → x j = y j then
      if x c = 1 then A (fun q => x (data q)) (fun q => y (data q))
      else if (∀ q : Fin n, x (data q) = y (data q)) then 1 else 0
    else 0

lemma evalCliffordTWord_ctrlPauliString {N n : ℕ} (c : Fin N) (data : Fin n ↪ Fin N)
    (hc : ∀ q : Fin n, c ≠ data q) (P : PauliString n) :
    evalCliffordTWord (ctrlPauliStringWord c data hc P) = ctrlSubsetMat c data (pauliMat P) := by
  have haux : ∀ (L : List (Fin n)), L.Nodup →
      evalCliffordTWord ((L.map fun q => ctrlPauli1Word c (data q) (hc q) (P q)).flatten) =
      Matrix.of fun x y =>
        if ∀ j : Fin N, (∀ q ∈ L, j ≠ data q) → x j = y j then
          if x c = 1 then ∏ q ∈ L.toFinset, pauli1Mat (P q) (x (data q)) (y (data q))
          else if ∀ q ∈ L, x (data q) = y (data q) then 1 else 0
        else 0 := by
    intro L hnd
    induction L with
    | nil =>
      ext x y
      simp only [List.map_nil, List.flatten_nil, evalCliffordTWord, Matrix.one_apply, Matrix.of_apply,
        List.not_mem_nil, false_implies, implies_true, List.toFinset_nil, Finset.prod_empty]
      by_cases hxy : x = y
      · subst hxy; simp
      · have hnot : ¬ ∀ j : Fin N, x j = y j := fun h => hxy (funext h)
        simp [hxy, hnot]
    | cons a rest ih =>
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨ha_not, hrest_nd⟩
      simp only [List.map_cons, List.flatten_cons, evalCliffordTWord_append,
        evalCliffordTWord_ctrlPauli1, ih hrest_nd]
      ext x y
      rw [Matrix.mul_apply, Matrix.of_apply]
      simp only [Matrix.of_apply]
      by_cases hrest_ok : ∀ j : Fin N, (∀ q ∈ a :: rest, j ≠ data q) → x j = y j
      · rw [ite_eq_left hrest_ok]
        have hxc_not : ∀ q ∈ a :: rest, c ≠ data q := fun q _ => hc q
        have hxc : x c = y c := hrest_ok c hxc_not
        let f : Qubit → QubitVec N := fun b => Function.update x (data a) b
        have hf_inj : Function.Injective f := fun b₁ b₂ h => by
          have := congrFun h (data a); simpa [f] using this
        have hterm : ∀ z : QubitVec N,
            ctrlSingleQubitMat c (data a) (pauli1Mat (P a)) x z *
              (if ∀ j : Fin N, (∀ q ∈ rest, j ≠ data q) → z j = y j then
                if z c = 1 then ∏ q ∈ rest.toFinset, pauli1Mat (P q) (z (data q)) (y (data q))
                else if ∀ q ∈ rest, z (data q) = y (data q) then 1 else 0
              else 0) =
            if z = f (z (data a)) then
              (if x c = 1 then pauli1Mat (P a) (x (data a)) (z (data a))
               else if x (data a) = z (data a) then 1 else 0) *
              (if ∀ j : Fin N, (∀ q ∈ rest, j ≠ data q) → f (z (data a)) j = y j then
                if x c = 1 then ∏ q ∈ rest.toFinset, pauli1Mat (P q) (x (data q)) (y (data q))
                else if ∀ q ∈ rest, x (data q) = y (data q) then 1 else 0
              else 0)
            else 0 := fun z => by
          unfold ctrlSingleQubitMat
          by_cases hxz : ∀ j : Fin N, j ≠ data a → x j = z j
          · have hzeq : z = f (z (data a)) := funext fun j => by
              by_cases hj : j = data a
              · subst hj; simp [f]
              · simp [f, hj, (hxz j hj).symm]
            rw [ite_eq_left hxz, ite_eq_left hzeq]
            have hzc : z c = x c := (hxz c (hc a)).symm
            have hq_eq : ∀ q ∈ rest, z (data q) = x (data q) := fun q hq =>
              (hxz (data q) (fun heq => ha_not (data.injective heq ▸ hq))).symm
            congr 1
            rw [hzc]
            have hcond : (∀ j : Fin N, (∀ q ∈ rest, j ≠ data q) → z j = y j) ↔
                (∀ j : Fin N, (∀ q ∈ rest, j ≠ data q) → f (z (data a)) j = y j) := by
              rw [← hzeq]
            by_cases hcond_p : ∀ j : Fin N, (∀ q ∈ rest, j ≠ data q) → z j = y j
            · rw [ite_eq_left hcond_p, ite_eq_left (hcond.mp hcond_p)]
              by_cases hc1 : x c = 1
              · rw [ite_eq_left hc1, ite_eq_left hc1]
                refine Finset.prod_congr rfl fun q hq => ?_
                rw [hq_eq q (List.mem_toFinset.mp hq)]
              · rw [ite_eq_right hc1, ite_eq_right hc1]
                have hiff : (∀ q ∈ rest, z (data q) = y (data q)) ↔ (∀ q ∈ rest, x (data q) = y (data q)) :=
                  ⟨fun h q hq => by rw [← hq_eq q hq]; exact h q hq,
                   fun h q hq => by rw [hq_eq q hq]; exact h q hq⟩
                by_cases hr : ∀ q ∈ rest, z (data q) = y (data q)
                · rw [ite_eq_left hr, ite_eq_left (hiff.mp hr)]
                · rw [ite_eq_right hr, ite_eq_right (fun h => hr (hiff.mpr h))]
            · rw [ite_eq_right hcond_p, ite_eq_right (fun h => hcond_p (hcond.mpr h))]
          · have hzne : z ≠ f (z (data a)) := fun h => hxz fun j hj => by
              have := congrFun h j; simp [f, hj] at this; exact this.symm
            simp [hxz, hzne]
        simp_rw [hterm]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
        · rw [Finset.sum_image (fun b₁ _ b₂ _ h => hf_inj h)]
          have hcond_b : ∀ b : Qubit,
              (∀ j : Fin N, (∀ q ∈ rest, j ≠ data q) → f b j = y j) ↔ b = y (data a) := fun b => by
            constructor
            · intro h
              have := h (data a) (fun q hq heq => ha_not (data.injective heq ▸ hq))
              simpa [f] using this
            · intro hb j hj
              by_cases hja : j = data a
              · subst hja; simpa [f] using hb
              · simp only [f, Function.update_of_ne hja]
                exact hrest_ok j (fun q hq => by
                  rcases List.mem_cons.mp hq with rfl | hqr
                  · exact hja
                  · exact hj q hqr)
          rw [Finset.sum_eq_single (y (data a))]
          · have hfb : f (y (data a)) (data a) = y (data a) := by simp [f]
            rw [ite_eq_left (by simp [f]), hfb, ite_eq_left ((hcond_b _).mpr rfl)]
            by_cases hc1 : x c = 1
            · rw [ite_eq_left hc1, ite_eq_left hc1, ite_eq_left hc1]
              rw [List.toFinset_cons, Finset.prod_insert (by simp [ha_not])]
            · rw [ite_eq_right hc1, ite_eq_right hc1, ite_eq_right hc1]
              by_cases h1 : x (data a) = y (data a) <;> by_cases h2 : ∀ q ∈ rest, x (data q) = y (data q)
              · simp [h1]
              · simp [h1, h2]
              · simp [h1]
              · simp [h1, h2]
          · intro b _ hb
            have hfb : f b (data a) = b := by simp [f]
            rw [hfb, ite_eq_right (fun h => hb ((hcond_b b).mp h))]
            simp
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro z _ hz
          have hne : z ≠ f (z (data a)) := fun h => hz (Finset.mem_image.mpr ⟨z (data a), Finset.mem_univ _, h.symm⟩)
          simp [hne]
      · rw [ite_eq_right hrest_ok]
        refine Finset.sum_eq_zero fun z _ => ?_
        unfold ctrlSingleQubitMat
        by_cases hxz : ∀ j : Fin N, j ≠ data a → x j = z j
        · have hnot : ¬ ∀ j : Fin N, (∀ q ∈ rest, j ≠ data q) → z j = y j := fun hzy =>
            hrest_ok fun j hj =>
              (hxz j (hj a List.mem_cons_self)).trans (hzy j fun q hq => hj q (List.mem_cons_of_mem a hq))
          simp [hnot]
        · simp [hxz]
  have hfull := haux (List.finRange n) (List.nodup_finRange n)
  unfold ctrlPauliStringWord
  rw [hfull]
  ext x y
  unfold ctrlSubsetMat pauliMat
  simp only [Matrix.of_apply]
  have hiff1 : (∀ j : Fin N, (∀ q ∈ List.finRange n, j ≠ data q) → x j = y j) ↔
      (∀ j : Fin N, j ∉ Set.range data → x j = y j) := by
    constructor <;> intro h j hj
    · exact h j (fun q _ heq => hj ⟨q, heq.symm⟩)
    · exact h j (fun ⟨q, hq⟩ => hj q (List.mem_finRange q) hq.symm)
  have hiff2 : (∀ q ∈ List.finRange n, x (data q) = y (data q)) ↔ (∀ q : Fin n, x (data q) = y (data q)) :=
    ⟨fun h q => h q (List.mem_finRange q), fun h q _ => h q⟩
  have htoFin : (List.finRange n).toFinset = Finset.univ := by ext q; simp
  by_cases h1 : ∀ j : Fin N, (∀ q ∈ List.finRange n, j ≠ data q) → x j = y j
  · rw [ite_eq_left h1, ite_eq_left (hiff1.mp h1)]
    by_cases hc1 : x c = 1
    · rw [ite_eq_left hc1, ite_eq_left hc1, htoFin]
    · rw [ite_eq_right hc1, ite_eq_right hc1]
      by_cases h2 : ∀ q ∈ List.finRange n, x (data q) = y (data q)
      · rw [ite_eq_left h2, ite_eq_left (hiff2.mp h2)]
      · rw [ite_eq_right h2, ite_eq_right (fun h => h2 (hiff2.mpr h))]
  · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (hiff1.mpr h))]

/-- Total qubits used by the gate-level labelled single-sweep circuit:
    `k_lbl` label qubits + `k_lbl` prefix-match ancillas + `1` clean equality flag
    + `1` gradient flag qubit + `n` data qubits + `a_w` clean work qubits. -/
def sweepTotalQubits (m n a_w : ℕ) : ℕ :=
  Nat.clog 2 m + Nat.clog 2 m + 1 + 1 + n + a_w

/-- Wire-index helpers for the labelled single-sweep layout on `sweepTotalQubits m n a_w` qubits. -/
def sweepLblWire (m n a_w : ℕ) (r : Fin (Nat.clog 2 m)) : Fin (sweepTotalQubits m n a_w) :=
  ⟨r.val, by unfold sweepTotalQubits; omega⟩

def sweepAncWire (m n a_w : ℕ) (r : Fin (Nat.clog 2 m)) : Fin (sweepTotalQubits m n a_w) :=
  ⟨Nat.clog 2 m + r.val, by unfold sweepTotalQubits; omega⟩

def sweepEqFlagWire (m n a_w : ℕ) : Fin (sweepTotalQubits m n a_w) :=
  ⟨Nat.clog 2 m + Nat.clog 2 m, by unfold sweepTotalQubits; omega⟩

def sweepFlagWire (m n a_w : ℕ) : Fin (sweepTotalQubits m n a_w) :=
  ⟨Nat.clog 2 m + Nat.clog 2 m + 1, by unfold sweepTotalQubits; omega⟩

def sweepDataEmb (m n a_w : ℕ) : Fin n ↪ Fin (sweepTotalQubits m n a_w) where
  toFun q := ⟨Nat.clog 2 m + Nat.clog 2 m + 1 + 1 + q.val, by unfold sweepTotalQubits; omega⟩
  inj' q₁ q₂ h := Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)

def sweepWorkWire (m n a_w : ℕ) (w : Fin a_w) : Fin (sweepTotalQubits m n a_w) :=
  ⟨Nat.clog 2 m + Nat.clog 2 m + 1 + 1 + n + w.val, by unfold sweepTotalQubits; omega⟩

def sweepDataWorkEmb (m n a_w : ℕ) : Fin (n + a_w) ↪ Fin (sweepTotalQubits m n a_w) where
  toFun q := ⟨Nat.clog 2 m + Nat.clog 2 m + 1 + 1 + q.val, by unfold sweepTotalQubits; omega⟩
  inj' q₁ q₂ h := Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)

@[simp] lemma sweepLblWire_val (m n a_w : ℕ) (r : Fin (Nat.clog 2 m)) :
    (sweepLblWire m n a_w r).val = r.val := rfl

@[simp] lemma sweepAncWire_val (m n a_w : ℕ) (r : Fin (Nat.clog 2 m)) :
    (sweepAncWire m n a_w r).val = Nat.clog 2 m + r.val := rfl

@[simp] lemma sweepEqFlagWire_val (m n a_w : ℕ) :
    (sweepEqFlagWire m n a_w).val = Nat.clog 2 m + Nat.clog 2 m := rfl

@[simp] lemma sweepFlagWire_val (m n a_w : ℕ) :
    (sweepFlagWire m n a_w).val = Nat.clog 2 m + Nat.clog 2 m + 1 := rfl

@[simp] lemma sweepDataEmb_val (m n a_w : ℕ) (q : Fin n) :
    (sweepDataEmb m n a_w q).val = Nat.clog 2 m + Nat.clog 2 m + 1 + 1 + q.val := rfl

@[simp] lemma sweepWorkWire_val (m n a_w : ℕ) (w : Fin a_w) :
    (sweepWorkWire m n a_w w).val = Nat.clog 2 m + Nat.clog 2 m + 1 + 1 + n + w.val := rfl

@[simp] lemma sweepDataWorkEmb_val (m n a_w : ℕ) (q : Fin (n + a_w)) :
    (sweepDataWorkEmb m n a_w q).val = Nat.clog 2 m + Nat.clog 2 m + 1 + 1 + q.val := rfl

/-- Clean-state embedding `(lbl, flag, data)` into the full `sweepTotalQubits m n a_w` register
    with `anc = 0`, `eqFlag = 0`, and `work = 0`. -/
def sweepPackClean (m n a_w : ℕ) (lbl : QubitVec (Nat.clog 2 m)) (flag : Qubit) (data : QubitVec n) :
    QubitVec (sweepTotalQubits m n a_w) := fun wire =>
  let k := Nat.clog 2 m
  if h1 : wire.val < k then lbl ⟨wire.val, h1⟩
  else if h2 : wire.val < k + k then 0
  else if h3 : wire.val = k + k then 0
  else if h4 : wire.val = k + k + 1 then flag
  else if h5 : wire.val < k + k + 1 + 1 + n then data ⟨wire.val - (k + k + 1 + 1), by omega⟩
  else 0

/-- Embed `(data, work)` into `QubitVec (n + a_w)`. -/
def splitDataWork {n a_w : ℕ} (v : QubitVec (n + a_w)) : QubitVec n × QubitVec a_w :=
  (fun q => v ⟨q.val, by omega⟩, fun w => v ⟨n + w.val, by omega⟩)

def joinDataWork {n a_w : ℕ} (x : QubitVec n) (w : QubitVec a_w) : QubitVec (n + a_w) := fun q =>
  if h : q.val < n then x ⟨q.val, h⟩ else w ⟨q.val - n, by omega⟩

lemma sweepPackClean_wires (m n a_w : ℕ) (lbl : QubitVec (Nat.clog 2 m)) (flag : Qubit) (data : QubitVec n) :
    (∀ r, sweepPackClean m n a_w lbl flag data (sweepLblWire m n a_w r) = lbl r) ∧
    (∀ r, sweepPackClean m n a_w lbl flag data (sweepAncWire m n a_w r) = 0) ∧
    (sweepPackClean m n a_w lbl flag data (sweepEqFlagWire m n a_w) = 0) ∧
    (sweepPackClean m n a_w lbl flag data (sweepFlagWire m n a_w) = flag) ∧
    (∀ q, sweepPackClean m n a_w lbl flag data (sweepDataEmb m n a_w q) = data q) ∧
    (∀ w, sweepPackClean m n a_w lbl flag data (sweepWorkWire m n a_w w) = 0) := by
  refine ⟨fun r => ?_, fun r => ?_, ?_, ?_, fun q => ?_, fun w => ?_⟩
  · unfold sweepPackClean sweepLblWire; simp [r.isLt]
  · unfold sweepPackClean sweepAncWire
    have h1 : ¬ (Nat.clog 2 m + r.val < Nat.clog 2 m) := by omega
    have h2 : Nat.clog 2 m + r.val < Nat.clog 2 m + Nat.clog 2 m := by omega
    simp [h1, h2]
  · unfold sweepPackClean sweepEqFlagWire
    have h1 : ¬ (Nat.clog 2 m + Nat.clog 2 m < Nat.clog 2 m) := by omega
    simp [h1]
  · unfold sweepPackClean sweepFlagWire
    have h1 : ¬ (Nat.clog 2 m + Nat.clog 2 m + 1 < Nat.clog 2 m) := by omega
    have h2 : ¬ (Nat.clog 2 m + Nat.clog 2 m + 1 < Nat.clog 2 m + Nat.clog 2 m) := by omega
    simp [h1, h2]
  · unfold sweepPackClean
    have h1 : ¬ ((sweepDataEmb m n a_w q).val < Nat.clog 2 m) := by simp; omega
    have h2 : ¬ ((sweepDataEmb m n a_w q).val < Nat.clog 2 m + Nat.clog 2 m) := by simp; omega
    have h3 : ¬ ((sweepDataEmb m n a_w q).val = Nat.clog 2 m + Nat.clog 2 m) := by simp; omega
    have h4 : ¬ ((sweepDataEmb m n a_w q).val = Nat.clog 2 m + Nat.clog 2 m + 1) := by simp; omega
    have h5 : (sweepDataEmb m n a_w q).val < Nat.clog 2 m + Nat.clog 2 m + 1 + 1 + n := by simp
    dsimp only
    rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4, dite_eq_left h5]
    congr 1; apply Fin.ext; simp
  · unfold sweepPackClean sweepWorkWire
    have h1 : ¬ (Nat.clog 2 m + Nat.clog 2 m + 1 + 1 + n + w.val < Nat.clog 2 m) := by omega
    have h2 : ¬ (Nat.clog 2 m + Nat.clog 2 m + 1 + 1 + n + w.val < Nat.clog 2 m + Nat.clog 2 m) := by omega
    have h3 : ¬ (Nat.clog 2 m + Nat.clog 2 m + 1 + 1 + n + w.val = Nat.clog 2 m + Nat.clog 2 m) := by omega
    have h4 : ¬ (Nat.clog 2 m + Nat.clog 2 m + 1 + 1 + n + w.val = Nat.clog 2 m + Nat.clog 2 m + 1) := by omega
    have h5 : ¬ (Nat.clog 2 m + Nat.clog 2 m + 1 + 1 + n + w.val < Nat.clog 2 m + Nat.clog 2 m + 1 + 1 + n) := by omega
    simp [h1, h2, h3, h4, h5]

lemma sweepPackClean_inj (m n a_w : ℕ) {l₁ l₂ : QubitVec (Nat.clog 2 m)} {f₁ f₂ : Qubit}
    {d₁ d₂ : QubitVec n}
    (h : sweepPackClean m n a_w l₁ f₁ d₁ = sweepPackClean m n a_w l₂ f₂ d₂) :
    l₁ = l₂ ∧ f₁ = f₂ ∧ d₁ = d₂ := by
  have hw1 := sweepPackClean_wires m n a_w l₁ f₁ d₁
  have hw2 := sweepPackClean_wires m n a_w l₂ f₂ d₂
  refine ⟨funext fun r => ?_, ?_, funext fun q => ?_⟩
  · have := congrFun h (sweepLblWire m n a_w r); rw [hw1.1 r, hw2.1 r] at this; exact this
  · have := congrFun h (sweepFlagWire m n a_w); rw [hw1.2.2.2.1, hw2.2.2.2.1] at this; exact this
  · have := congrFun h (sweepDataEmb m n a_w q); rw [hw1.2.2.2.2.1 q, hw2.2.2.2.2.1 q] at this; exact this

lemma sweepPackClean_eq_iff (m n a_w : ℕ) (x : QubitVec (sweepTotalQubits m n a_w))
    (lbl : QubitVec (Nat.clog 2 m)) (flag : Qubit) (data : QubitVec n) :
    x = sweepPackClean m n a_w lbl flag data ↔
      (∀ r, x (sweepLblWire m n a_w r) = lbl r) ∧
      (∀ r, x (sweepAncWire m n a_w r) = 0) ∧
      (x (sweepEqFlagWire m n a_w) = 0) ∧
      (x (sweepFlagWire m n a_w) = flag) ∧
      (∀ q, x (sweepDataEmb m n a_w q) = data q) ∧
      (∀ w, x (sweepWorkWire m n a_w w) = 0) := by
  constructor
  · intro h; subst h; exact sweepPackClean_wires m n a_w lbl flag data
  · rintro ⟨hl, ha, heq, hf, hd, hw⟩
    funext wire
    unfold sweepPackClean
    dsimp only
    by_cases h1 : wire.val < Nat.clog 2 m
    · rw [dite_eq_left h1]
      have := hl ⟨wire.val, h1⟩; simpa [sweepLblWire] using this
    · rw [dite_eq_right h1]
      by_cases h2 : wire.val < Nat.clog 2 m + Nat.clog 2 m
      · rw [dite_eq_left h2]
        have := ha ⟨wire.val - Nat.clog 2 m, by omega⟩
        have hwire : sweepAncWire m n a_w ⟨wire.val - Nat.clog 2 m, by omega⟩ = wire :=
          Fin.ext (by simp; omega)
        rwa [hwire] at this
      · rw [dite_eq_right h2]
        by_cases h3 : wire.val = Nat.clog 2 m + Nat.clog 2 m
        · rw [dite_eq_left h3]
          have hwire : sweepEqFlagWire m n a_w = wire := Fin.ext (by simp; omega)
          rwa [hwire] at heq
        · rw [dite_eq_right h3]
          by_cases h4 : wire.val = Nat.clog 2 m + Nat.clog 2 m + 1
          · rw [dite_eq_left h4]
            have hwire : sweepFlagWire m n a_w = wire := Fin.ext (by simp; omega)
            rwa [hwire] at hf
          · rw [dite_eq_right h4]
            by_cases h5 : wire.val < Nat.clog 2 m + Nat.clog 2 m + 1 + 1 + n
            · rw [dite_eq_left h5]
              have := hd ⟨wire.val - (Nat.clog 2 m + Nat.clog 2 m + 1 + 1), by omega⟩
              have hwire : sweepDataEmb m n a_w ⟨wire.val - (Nat.clog 2 m + Nat.clog 2 m + 1 + 1), by omega⟩ = wire :=
                Fin.ext (by simp; omega)
              rwa [hwire] at this
            · rw [dite_eq_right h5]
              have := hw ⟨wire.val - (Nat.clog 2 m + Nat.clog 2 m + 1 + 1 + n), by unfold sweepTotalQubits at wire; have := wire.isLt; omega⟩
              have hwire : sweepWorkWire m n a_w ⟨wire.val - (Nat.clog 2 m + Nat.clog 2 m + 1 + 1 + n), by unfold sweepTotalQubits at wire; have := wire.isLt; omega⟩ = wire :=
                Fin.ext (by simp; omega)
              rwa [hwire] at this

/-- Label-controlled Pauli insertion word for a single label `l : Fin m`:
    computes clean equality flag `eqFlag ← [lbl = l]`, applies `ctrlPauliStringWord eqFlag data (Q l)`,
    and uncomputes `eqFlag` (restoring all `anc` and `eqFlag` qubits to `0`). -/
def labelInsertWord {m n a_w : ℕ} (Q_l : PauliString n) (l : Fin m) :
    List (CliffordTGate (sweepTotalQubits m n a_w)) :=
  let k := Nat.clog 2 m
  let w_eq := WUP.GeneralTomography.mcxPatternWord k (sweepLblWire m n a_w) (sweepAncWire m n a_w)
    (sweepEqFlagWire m n a_w)
    (fun r s => by intro h; have := congrArg Fin.val h; dsimp [sweepLblWire, sweepAncWire] at this; omega)
    (fun r s h => Fin.ext (by have := congrArg Fin.val h; dsimp [sweepAncWire] at this; omega))
    (fun s => by intro h; have := congrArg Fin.val h; dsimp [sweepEqFlagWire, sweepAncWire] at this; omega)
    (WUP.GeneralTomography.natToQubitVec k l.val)
  let w_p := ctrlPauliStringWord (sweepEqFlagWire m n a_w) (sweepDataEmb m n a_w)
    (fun q => by intro h; have := congrArg Fin.val h; simp at this; omega)
    Q_l
  WUP.GeneralTomography.adjointCliffordTWord w_eq ++ w_p ++ w_eq

lemma labelInsertWord_length_le {m n a_w : ℕ} (Q_l : PauliString n) (l : Fin m) :
    (labelInsertWord (a_w := a_w) Q_l l).length ≤ 5 * pauliWeight Q_l + 108 * Nat.clog 2 m + 12 := by
  unfold labelInsertWord
  simp only [List.length_append, WUP.GeneralTomography.adjointCliffordTWord_length]
  have h1 := WUP.GeneralTomography.mcxPatternWord_length_le (Nat.clog 2 m)
    (sweepLblWire m n a_w) (sweepAncWire m n a_w) (sweepEqFlagWire m n a_w)
    (fun r s => by intro h; have := congrArg Fin.val h; dsimp [sweepLblWire, sweepAncWire] at this; omega)
    (fun r s h => Fin.ext (by have := congrArg Fin.val h; dsimp [sweepAncWire] at this; omega))
    (fun s => by intro h; have := congrArg Fin.val h; dsimp [sweepEqFlagWire, sweepAncWire] at this; omega)
    (WUP.GeneralTomography.natToQubitVec (Nat.clog 2 m) l.val)
  have h2 := ctrlPauliStringWord_length_le (sweepEqFlagWire m n a_w) (sweepDataEmb m n a_w)
    (fun q => by intro h; have := congrArg Fin.val h; simp at this; omega)
    Q_l
  omega

lemma labelInsertWord_length_ge_two {m n a_w : ℕ} (Q_l : PauliString n) (l : Fin m) :
    2 ≤ (labelInsertWord (a_w := a_w) Q_l l).length := by
  unfold labelInsertWord
  simp only [List.length_append, WUP.GeneralTomography.adjointCliffordTWord_length]
  have hmcx : ∀ (k : ℕ) (ctrls ancs : Fin k → Fin (sweepTotalQubits m n a_w))
      (tgt : Fin (sweepTotalQubits m n a_w))
      (hdisj : ∀ r s, ctrls r ≠ ancs s) (hanc_inj : Function.Injective ancs)
      (ht_anc : ∀ s, tgt ≠ ancs s) (pat : QubitVec k),
      1 ≤ (WUP.GeneralTomography.mcxPatternWord k ctrls ancs tgt hdisj hanc_inj ht_anc pat).length := by
    intro k ctrls ancs tgt hdisj hanc_inj ht_anc pat
    cases k with
    | zero =>
      simp [WUP.GeneralTomography.mcxPatternWord, WUP.GeneralTomography.pauliXWord_length]
    | succ k' =>
      simp only [WUP.GeneralTomography.mcxPatternWord, List.length_append, List.length_singleton]
      omega
  have h1 := hmcx (Nat.clog 2 m) (sweepLblWire m n a_w) (sweepAncWire m n a_w)
    (sweepEqFlagWire m n a_w)
    (fun r s => by intro h; have := congrArg Fin.val h; dsimp [sweepLblWire, sweepAncWire] at this; omega)
    (fun r s h => Fin.ext (by have := congrArg Fin.val h; dsimp [sweepAncWire] at this; omega))
    (fun s => by intro h; have := congrArg Fin.val h; dsimp [sweepEqFlagWire, sweepAncWire] at this; omega)
    (WUP.GeneralTomography.natToQubitVec (Nat.clog 2 m) l.val)
  omega

/-- Clean subspace action of `labelInsertWord`: preserves `lbl`, `flag`, restores `anc = eqFlag = work = 0`,
    and applies `pauliMat Q_l` on `data` iff `lbl = natToQubitVec (clog 2 m) l.val`. -/
lemma evalCliffordTWord_labelInsert_clean {m n a_w : ℕ} (Q_l : PauliString n) (l : Fin m)
    (lbl : QubitVec (Nat.clog 2 m)) (flag : Qubit) (data : QubitVec n)
    (x : QubitVec (sweepTotalQubits m n a_w)) :
    evalCliffordTWord (labelInsertWord (a_w := a_w) Q_l l) x (sweepPackClean m n a_w lbl flag data) =
      if ∃ d' : QubitVec n, x = sweepPackClean m n a_w lbl flag d' then
        if lbl = WUP.GeneralTomography.natToQubitVec (Nat.clog 2 m) l.val then
          pauliMat Q_l (fun q => x (sweepDataEmb m n a_w q)) data
        else if (fun q => x (sweepDataEmb m n a_w q)) = data then 1 else 0
      else 0 := by
  let k := Nat.clog 2 m
  let pat := WUP.GeneralTomography.natToQubitVec k l.val
  let w_eq := WUP.GeneralTomography.mcxPatternWord k (sweepLblWire m n a_w) (sweepAncWire m n a_w)
    (sweepEqFlagWire m n a_w)
    (fun r s => by intro h; have := congrArg Fin.val h; dsimp [sweepLblWire, sweepAncWire] at this; omega)
    (fun r s h => Fin.ext (by have := congrArg Fin.val h; dsimp [sweepAncWire] at this; omega))
    (fun s => by intro h; have := congrArg Fin.val h; dsimp [sweepEqFlagWire, sweepAncWire] at this; omega)
    pat
  obtain ⟨π, hπ_eval, hπ_clean⟩ := WUP.GeneralTomography.evalCliffordTWord_mcxPattern k
    (sweepLblWire m n a_w) (sweepAncWire m n a_w) (sweepEqFlagWire m n a_w)
    (fun r s => by intro h; have := congrArg Fin.val h; dsimp [sweepLblWire, sweepAncWire] at this; omega)
    (fun r s h => Fin.ext (by have := congrArg Fin.val h; dsimp [sweepAncWire] at this; omega))
    (fun s => by intro h; have := congrArg Fin.val h; dsimp [sweepEqFlagWire, sweepAncWire] at this; omega)
    (fun r => by intro h; have := congrArg Fin.val h; dsimp [sweepEqFlagWire, sweepLblWire] at this; omega)
    pat
  have hmul : evalCliffordTWord (labelInsertWord (a_w := a_w) Q_l l) =
      (permMat π)ᴴ *
        ctrlSubsetMat (sweepEqFlagWire m n a_w) (sweepDataEmb m n a_w) (pauliMat Q_l) *
        permMat π := by
    unfold labelInsertWord
    rw [evalCliffordTWord_append, evalCliffordTWord_append,
      WUP.GeneralTomography.evalCliffordTWord_adjoint, hπ_eval, evalCliffordTWord_ctrlPauliString]
  rw [hmul]
  have hperm_conj : ∀ (A : Matrix (QubitVec (sweepTotalQubits m n a_w)) (QubitVec (sweepTotalQubits m n a_w)) ℂ)
      (u v : QubitVec (sweepTotalQubits m n a_w)),
      ((permMat π)ᴴ * A * permMat π) u v = A (π u) (π v) := by
    intro A u v
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permMat]
    rw [Finset.sum_eq_single (π v)]
    · rw [Finset.sum_eq_single (π u)]
      · simp
      · intro z _ hz; simp [hz]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro z _ hz; rw [ite_eq_right hz, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hperm_conj]
  set y := sweepPackClean m n a_w lbl flag data with hy_def
  have hyw := sweepPackClean_wires m n a_w lbl flag data
  have hπy : π y = Function.update y (sweepEqFlagWire m n a_w) (if lbl = pat then 1 else 0) := by
    rw [hπ_clean y hyw.2.1]
    congr 1
    have hiff : (∀ r : Fin k, y (sweepLblWire m n a_w r) = pat r) ↔ lbl = pat := by
      have h1 : ∀ r : Fin k, y (sweepLblWire m n a_w r) = lbl r := fun r => by rw [hy_def]; exact hyw.1 r
      simp_rw [h1]; exact ⟨fun h => funext h, fun h r => congrFun h r⟩
    have hy_eq : y (sweepEqFlagWire m n a_w) = 0 := by rw [hy_def]; exact hyw.2.2.1
    by_cases hlp : lbl = pat
    · rw [ite_eq_left (hiff.mpr hlp), ite_eq_left hlp, hy_eq]; decide
    · rw [ite_eq_right (fun h => hlp (hiff.mp h)), ite_eq_right hlp, hy_eq]
  have hπ_clean_x : ∀ (d' : QubitVec n),
      π (sweepPackClean m n a_w lbl flag d') =
        Function.update (sweepPackClean m n a_w lbl flag d') (sweepEqFlagWire m n a_w) (if lbl = pat then 1 else 0) := by
    intro d'
    have hdw := sweepPackClean_wires m n a_w lbl flag d'
    rw [hπ_clean _ hdw.2.1]
    congr 1
    have hiff : (∀ r : Fin k, sweepPackClean m n a_w lbl flag d' (sweepLblWire m n a_w r) = pat r) ↔ lbl = pat := by
      simp_rw [hdw.1]; exact ⟨fun h => funext h, fun h r => congrFun h r⟩
    by_cases hlp : lbl = pat
    · rw [ite_eq_left (hiff.mpr hlp), ite_eq_left hlp, hdw.2.2.1]; decide
    · rw [ite_eq_right (fun h => hlp (hiff.mp h)), ite_eq_right hlp, hdw.2.2.1]
  by_cases hex : ∃ d' : QubitVec n, x = sweepPackClean m n a_w lbl flag d'
  · rw [ite_eq_left hex]
    rcases hex with ⟨d', rfl⟩
    have hdw := sweepPackClean_wires m n a_w lbl flag d'
    rw [hπ_clean_x d', hπy]
    unfold ctrlSubsetMat
    have hnon_data : ∀ j : Fin (sweepTotalQubits m n a_w), j ∉ Set.range (sweepDataEmb m n a_w) →
        Function.update (sweepPackClean m n a_w lbl flag d') (sweepEqFlagWire m n a_w) (if lbl = pat then 1 else 0) j =
        Function.update y (sweepEqFlagWire m n a_w) (if lbl = pat then 1 else 0) j := by
      intro j hj
      by_cases hje : j = sweepEqFlagWire m n a_w
      · subst hje; simp
      · simp only [Function.update_of_ne hje]
        unfold y sweepPackClean
        dsimp only
        by_cases h1 : j.val < Nat.clog 2 m
        · rw [dite_eq_left h1, dite_eq_left h1]
        · rw [dite_eq_right h1, dite_eq_right h1]
          by_cases h2 : j.val < Nat.clog 2 m + Nat.clog 2 m
          · rw [dite_eq_left h2, dite_eq_left h2]
          · rw [dite_eq_right h2, dite_eq_right h2]
            by_cases h3 : j.val = Nat.clog 2 m + Nat.clog 2 m
            · rw [dite_eq_left h3, dite_eq_left h3]
            · rw [dite_eq_right h3, dite_eq_right h3]
              by_cases h4 : j.val = Nat.clog 2 m + Nat.clog 2 m + 1
              · rw [dite_eq_left h4, dite_eq_left h4]
              · rw [dite_eq_right h4, dite_eq_right h4]
                have h5 : ¬ (j.val < Nat.clog 2 m + Nat.clog 2 m + 1 + 1 + n) := fun hlt =>
                  hj ⟨⟨j.val - (Nat.clog 2 m + Nat.clog 2 m + 1 + 1), by omega⟩, Fin.ext (by simp; omega)⟩
                rw [dite_eq_right h5, dite_eq_right h5]
    rw [ite_eq_left hnon_data]
    simp only [Function.update_self]
    have hupd_data : ∀ (v : QubitVec (sweepTotalQubits m n a_w)) (b : Qubit) (q : Fin n),
        Function.update v (sweepEqFlagWire m n a_w) b (sweepDataEmb m n a_w q) = v (sweepDataEmb m n a_w q) := by
      intro v b q
      refine Function.update_of_ne ?_ _ _
      intro h; have := congrArg Fin.val h; simp at this; omega
    have hy_data : ∀ q : Fin n, y (sweepDataEmb m n a_w q) = data q := fun q => by
      rw [hy_def]; exact hyw.2.2.2.2.1 q
    simp_rw [hupd_data, hdw.2.2.2.2.1, hy_data]
    by_cases hlp : lbl = pat
    · rw [ite_eq_left hlp, ite_eq_left rfl, ite_eq_left hlp]
    · rw [ite_eq_right hlp, ite_eq_right (show (0 : Qubit) ≠ 1 by decide), ite_eq_right hlp]
      by_cases hdd : d' = data
      · subst hdd; rw [ite_eq_left (fun _ => rfl), ite_eq_left rfl]
      · have hnot : ¬ ∀ q : Fin n, d' q = data q := fun h => hdd (funext h)
        rw [ite_eq_right hnot, ite_eq_right hdd]
  · rw [ite_eq_right hex]
    unfold ctrlSubsetMat
    rw [hπy]
    by_cases hnd : ∀ j : Fin (sweepTotalQubits m n a_w), j ∉ Set.range (sweepDataEmb m n a_w) →
        π x j = Function.update y (sweepEqFlagWire m n a_w) (if lbl = pat then 1 else 0) j
    · exfalso; apply hex
      let d' : QubitVec n := fun q => π x (sweepDataEmb m n a_w q)
      have hπx_eq : π x = π (sweepPackClean m n a_w lbl flag d') := by
        rw [hπ_clean_x d']
        funext j
        by_cases hj : j ∈ Set.range (sweepDataEmb m n a_w)
        · rcases hj with ⟨q, rfl⟩
          have hne : sweepDataEmb m n a_w q ≠ sweepEqFlagWire m n a_w := fun h => by
            have := congrArg Fin.val h; simp at this; omega
          simp [Function.update_of_ne hne, (sweepPackClean_wires m n a_w lbl flag d').2.2.2.2.1 q, d']
        · rw [hnd j hj]
          by_cases hje : j = sweepEqFlagWire m n a_w
          · subst hje; simp
          · simp only [Function.update_of_ne hje]
            unfold y sweepPackClean; dsimp only
            by_cases h1 : j.val < Nat.clog 2 m
            · rw [dite_eq_left h1, dite_eq_left h1]
            · rw [dite_eq_right h1, dite_eq_right h1]
              by_cases h2 : j.val < Nat.clog 2 m + Nat.clog 2 m
              · rw [dite_eq_left h2, dite_eq_left h2]
              · rw [dite_eq_right h2, dite_eq_right h2]
                by_cases h3 : j.val = Nat.clog 2 m + Nat.clog 2 m
                · rw [dite_eq_left h3, dite_eq_left h3]
                · rw [dite_eq_right h3, dite_eq_right h3]
                  by_cases h4 : j.val = Nat.clog 2 m + Nat.clog 2 m + 1
                  · rw [dite_eq_left h4, dite_eq_left h4]
                  · rw [dite_eq_right h4, dite_eq_right h4]
                    have h5 : ¬ (j.val < Nat.clog 2 m + Nat.clog 2 m + 1 + 1 + n) := fun hlt =>
                      hj ⟨⟨j.val - (Nat.clog 2 m + Nat.clog 2 m + 1 + 1), by omega⟩, Fin.ext (by simp; omega)⟩
                    rw [dite_eq_right h5, dite_eq_right h5]
      exact ⟨d', π.injective hπx_eq⟩
    · rw [ite_eq_right hnd]

/-- All label-controlled insertions assigned to gap `r : Fin R`. -/
def gapInsertWord {R m n a_w : ℕ} (gap : Fin m → Fin R) (Q : Fin m → PauliString n) (r : Fin R) :
    List (CliffordTGate (sweepTotalQubits m n a_w)) :=
  (((List.finRange m).filter (fun l => decide (gap l = r))).map fun l =>
    labelInsertWord (a_w := a_w) (Q l) l).flatten

/-- **Gate-Level Labelled Single-Sweep Circuit (`app_gradients.tex:137–150`):**
    Constructed directly from supplied Clifford+T layer circuits
    `G_circ : Fin R → List (CliffordTGate (n + a_w))`, gap assignments `gap : Fin m → Fin R`,
    and Pauli words `Q : Fin m → PauliString n` (ZERO free `gateCost`/`wt` parameters!).
    Undoes the full product `(G_0 ⋯ G_{R-1})†` ONCE, sweeps forward applying each `G_r`
    and inserting `Q l` at `gap l` only on label `l`, and applies `-Y` to the flag qubit. -/
def singleSweepFlagCircuitWord {R m n a_w : ℕ}
    (G_circ : Fin R → List (CliffordTGate (n + a_w)))
    (gap : Fin m → Fin R) (Q : Fin m → PauliString n) :
    List (CliffordTGate (sweepTotalQubits m n a_w)) :=
  let emb := sweepDataWorkEmb m n a_w
  let fwdPass : List (CliffordTGate (sweepTotalQubits m n a_w)) :=
    ((List.ofFn fun r : Fin R =>
      gapInsertWord (a_w := a_w) gap Q r ++ WUP.GeneralTomography.embedCliffordTWord emb (G_circ r))).flatten
  let undoPass : List (CliffordTGate (sweepTotalQubits m n a_w)) :=
    WUP.GeneralTomography.adjointCliffordTWord
      (((List.ofFn fun r : Fin R => WUP.GeneralTomography.embedCliffordTWord emb (G_circ r))).flatten)
  negYWord (sweepFlagWire m n a_w) ++ fwdPass ++ undoPass

/-- **Exact Executed Gate-Count Bounds for `singleSweepFlagCircuitWord`:**
    Both the `Ξ`-scale upper bound (`O(s_* + ∑ l, (wt(Q l) + log m))`, indexed — NOT `m * s_*`!)
    AND a strict lower bound `10 + 2 * s_* ≤ length` directly tied to the actual supplied circuits `G_circ`! -/
theorem singleSweepFlagCircuitWord_length_bounds {R m n a_w : ℕ}
    (G_circ : Fin R → List (CliffordTGate (n + a_w)))
    (gap : Fin m → Fin R) (Q : Fin m → PauliString n) :
    let s_star : ℕ := ∑ r : Fin R, (G_circ r).length
    let len := (singleSweepFlagCircuitWord G_circ gap Q).length
    10 + 2 * s_star + 2 * m ≤ len ∧
    len ≤ 10 + 2 * s_star + ∑ l : Fin m, (5 * pauliWeight (Q l) + 108 * Nat.clog 2 m + 12) := by
  intro s_star len
  have hG_len : ∀ r : Fin R,
      (WUP.GeneralTomography.embedCliffordTWord (sweepDataWorkEmb m n a_w) (G_circ r)).length = (G_circ r).length :=
    fun r => WUP.GeneralTomography.embedCliffordTWord_length _ _
  have hundo_len : (WUP.GeneralTomography.adjointCliffordTWord
      (((List.ofFn fun r : Fin R =>
        WUP.GeneralTomography.embedCliffordTWord (sweepDataWorkEmb m n a_w) (G_circ r))).flatten)).length = s_star := by
    rw [WUP.GeneralTomography.adjointCliffordTWord_length, List.length_flatten, List.map_ofFn]
    simp only [Function.comp_def, hG_len]
    exact Fin.sum_ofFn _
  have hgap_sum : ∑ r : Fin R, (gapInsertWord (a_w := a_w) gap Q r).length =
      ∑ l : Fin m, (labelInsertWord (a_w := a_w) (Q l) l).length := by
    have hper_r : ∀ r : Fin R, (gapInsertWord (a_w := a_w) gap Q r).length =
        ∑ l ∈ Finset.univ.filter (fun l : Fin m => gap l = r), (labelInsertWord (a_w := a_w) (Q l) l).length := by
      intro r
      unfold gapInsertWord
      rw [List.length_flatten, List.map_map]
      have hnd : ((List.finRange m).filter (fun l => decide (gap l = r))).Nodup :=
        (List.nodup_finRange m).filter _
      rw [← List.sum_toFinset _ hnd]
      refine Finset.sum_congr (by ext l; simp) fun _ _ => rfl
    simp_rw [hper_r]
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  have hfwd_len : (((List.ofFn fun r : Fin R =>
      gapInsertWord (a_w := a_w) gap Q r ++
        WUP.GeneralTomography.embedCliffordTWord (sweepDataWorkEmb m n a_w) (G_circ r))).flatten).length =
      (∑ l : Fin m, (labelInsertWord (a_w := a_w) (Q l) l).length) + s_star := by
    rw [List.length_flatten, List.map_ofFn]
    simp only [Function.comp_def, List.length_append, hG_len]
    rw [Fin.sum_ofFn, Finset.sum_add_distrib, hgap_sum]
  have hlen_eq : len = 10 + 2 * s_star + ∑ l : Fin m, (labelInsertWord (a_w := a_w) (Q l) l).length := by
    dsimp only [len, singleSweepFlagCircuitWord]
    simp only [List.length_append, negYWord_length, hfwd_len, hundo_len]
    omega
  refine ⟨?_, ?_⟩
  · rw [hlen_eq]
    have hge : 2 * m ≤ ∑ l : Fin m, (labelInsertWord (a_w := a_w) (Q l) l).length := by
      calc 2 * m = ∑ _l : Fin m, 2 := by simp [mul_comm]
        _ ≤ ∑ l : Fin m, (labelInsertWord (a_w := a_w) (Q l) l).length :=
          Finset.sum_le_sum fun l _ => labelInsertWord_length_ge_two (a_w := a_w) (Q l) l
    omega
  · rw [hlen_eq]
    have hle := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) fun l _ =>
      labelInsertWord_length_le (a_w := a_w) (Q l) l
    omega

/-- Clean-workspace specification for a supplied layer circuit `G_circ r` implementing
    unitary `G_mat r : Matrix (QubitVec n) (QubitVec n) ℂ` on data while restoring `a_w` clean work qubits. -/
def LayerImplementsUnitary {n a_w : ℕ} (w : List (CliffordTGate (n + a_w)))
    (G_mat : Matrix (QubitVec n) (QubitVec n) ℂ) : Prop :=
  ∀ (x : QubitVec (n + a_w)) (y : QubitVec n),
    evalCliffordTWord w x (joinDataWork y 0) =
      if (∀ j : Fin a_w, x ⟨n + j.val, by omega⟩ = 0) then G_mat (fun q => x ⟨q.val, by omega⟩) y else 0

private lemma evalCliffordTWord_flatten {N : ℕ} (L : List (List (CliffordTGate N))) :
    evalCliffordTWord L.flatten = (L.map evalCliffordTWord).prod := by
  induction L with
  | nil => simp [evalCliffordTWord]
  | cons a rest ih =>
    simp [evalCliffordTWord_append, ih]

private lemma clean_subspace_mul {m n a_w : ℕ}
    (A B : Matrix (QubitVec (sweepTotalQubits m n a_w)) (QubitVec (sweepTotalQubits m n a_w)) ℂ)
    (lbl : QubitVec (Nat.clog 2 m)) (flag : Qubit)
    (fA fB : QubitVec n → QubitVec n → ℂ)
    (hA : ∀ (x : QubitVec (sweepTotalQubits m n a_w)) (d : QubitVec n),
      A x (sweepPackClean m n a_w lbl flag d) =
        if ∃ d', x = sweepPackClean m n a_w lbl flag d' then
          fA (fun q => x (sweepDataEmb m n a_w q)) d
        else 0)
    (hB : ∀ (x : QubitVec (sweepTotalQubits m n a_w)) (d : QubitVec n),
      B x (sweepPackClean m n a_w lbl flag d) =
        if ∃ d', x = sweepPackClean m n a_w lbl flag d' then
          fB (fun q => x (sweepDataEmb m n a_w q)) d
        else 0) :
    ∀ (x : QubitVec (sweepTotalQubits m n a_w)) (d : QubitVec n),
      (A * B) x (sweepPackClean m n a_w lbl flag d) =
        if ∃ d', x = sweepPackClean m n a_w lbl flag d' then
          ∑ d_mid : QubitVec n, fA (fun q => x (sweepDataEmb m n a_w q)) d_mid * fB d_mid d
        else 0 := by
  intro x d
  rw [Matrix.mul_apply]
  let pack : QubitVec n → QubitVec (sweepTotalQubits m n a_w) := sweepPackClean m n a_w lbl flag
  have hpack_inj : Function.Injective pack := fun d₁ d₂ h => (sweepPackClean_inj m n a_w h).2.2
  have hsupp : ∀ z : QubitVec (sweepTotalQubits m n a_w),
      A x z * B z (pack d) =
        if z ∈ Finset.univ.image pack then A x z * B z (pack d) else 0 := fun z => by
    by_cases hz : z ∈ Finset.univ.image pack
    · simp [hz]
    · simp only [hz, ↓reduceIte]
      have hnex : ¬ ∃ d', z = pack d' := fun ⟨d', hd'⟩ => hz (Finset.mem_image.mpr ⟨d', Finset.mem_univ _, hd'.symm⟩)
      rw [hB z d, ite_eq_right hnex, mul_zero]
  rw [Finset.sum_congr rfl fun z _ => hsupp z]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image pack))]
  · rw [Finset.sum_image (fun d₁ _ d₂ _ h => hpack_inj h)]
    have hterm : ∀ d_mid : QubitVec n,
        (if pack d_mid ∈ Finset.univ.image pack then A x (pack d_mid) * B (pack d_mid) (pack d) else 0) =
          A x (pack d_mid) * fB d_mid d := fun d_mid => by
      rw [ite_eq_left (Finset.mem_image_of_mem pack (Finset.mem_univ d_mid))]
      rw [hB (pack d_mid) d, ite_eq_left ⟨d_mid, rfl⟩]
      have hdm : ∀ q : Fin n, pack d_mid (sweepDataEmb m n a_w q) = d_mid q := fun q =>
        (sweepPackClean_wires m n a_w lbl flag d_mid).2.2.2.2.1 q
      simp_rw [hdm]
    simp_rw [hterm]
    by_cases hex : ∃ d', x = pack d'
    · rw [ite_eq_left hex]
      refine Finset.sum_congr rfl fun d_mid _ => ?_
      rw [hA x d_mid, ite_eq_left hex]
    · rw [ite_eq_right hex]
      refine Finset.sum_eq_zero fun d_mid _ => ?_
      rw [hA x d_mid, ite_eq_right hex, zero_mul]
  · intro z _ hz; simp [hz]

private lemma evalCliffordTWord_embed_layer_clean {m n a_w : ℕ}
    (w : List (CliffordTGate (n + a_w))) (G_mat : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hG : LayerImplementsUnitary w G_mat)
    (lbl : QubitVec (Nat.clog 2 m)) (flag : Qubit)
    (x : QubitVec (sweepTotalQubits m n a_w)) (d : QubitVec n) :
    evalCliffordTWord (WUP.GeneralTomography.embedCliffordTWord (sweepDataWorkEmb m n a_w) w)
        x (sweepPackClean m n a_w lbl flag d) =
      if ∃ d' : QubitVec n, x = sweepPackClean m n a_w lbl flag d' then
        G_mat (fun q => x (sweepDataEmb m n a_w q)) d
      else 0 := by
  rw [WUP.GeneralTomography.evalCliffordTWord_embed]
  unfold WUP.GeneralTomography.liftSubsetMat
  set y := sweepPackClean m n a_w lbl flag d with hy_def
  have hyw := sweepPackClean_wires m n a_w lbl flag d
  have hy_dw : (fun q : Fin (n + a_w) => y (sweepDataWorkEmb m n a_w q)) = joinDataWork d 0 := by
    funext q
    unfold joinDataWork
    by_cases hq : q.val < n
    · simp only [hq, ↓reduceDIte]
      have hw : sweepDataWorkEmb m n a_w q = sweepDataEmb m n a_w ⟨q.val, hq⟩ := Fin.ext (by simp)
      rw [hw, hy_def, hyw.2.2.2.2.1]
    · simp only [hq, ↓reduceDIte]
      have hw : sweepDataWorkEmb m n a_w q = sweepWorkWire m n a_w ⟨q.val - n, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [hw, hy_def, hyw.2.2.2.2.2]; rfl
  by_cases hout : ∀ j : Fin (sweepTotalQubits m n a_w), j ∉ Set.range (sweepDataWorkEmb m n a_w) → x j = y j
  · rw [ite_eq_left hout, hy_dw, hG]
    by_cases hwork : ∀ j : Fin a_w, x (sweepDataWorkEmb m n a_w ⟨n + j.val, by omega⟩) = 0
    · rw [ite_eq_left hwork]
      have hex : ∃ d' : QubitVec n, x = sweepPackClean m n a_w lbl flag d' := by
        refine ⟨fun q => x (sweepDataEmb m n a_w q), (sweepPackClean_eq_iff m n a_w x lbl flag _).mpr ?_⟩
        refine ⟨fun r => ?_, fun r => ?_, ?_, ?_, fun _ => rfl, fun w => ?_⟩
        · rw [hout (sweepLblWire m n a_w r) (fun ⟨q, hq⟩ => by
            have := congrArg Fin.val hq; simp at this; omega), hy_def, hyw.1]
        · rw [hout (sweepAncWire m n a_w r) (fun ⟨q, hq⟩ => by
            have := congrArg Fin.val hq; simp at this; omega), hy_def, hyw.2.1]
        · rw [hout (sweepEqFlagWire m n a_w) (fun ⟨q, hq⟩ => by
            have := congrArg Fin.val hq; simp at this; omega), hy_def, hyw.2.2.1]
        · rw [hout (sweepFlagWire m n a_w) (fun ⟨q, hq⟩ => by
            have := congrArg Fin.val hq; simp at this; omega), hy_def, hyw.2.2.2.1]
        · have hw' : sweepWorkWire m n a_w w = sweepDataWorkEmb m n a_w ⟨n + w.val, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [hw']; exact hwork w
      rw [ite_eq_left hex]
      rfl
    · rw [ite_eq_right hwork]
      have hnex : ¬ ∃ d' : QubitVec n, x = sweepPackClean m n a_w lbl flag d' := by
        rintro ⟨d', rfl⟩; apply hwork; intro j
        have hw' : sweepDataWorkEmb m n a_w ⟨n + j.val, by omega⟩ = sweepWorkWire m n a_w j :=
          Fin.ext (by simp; omega)
        rw [hw']; exact (sweepPackClean_wires m n a_w lbl flag d').2.2.2.2.2 j
      rw [ite_eq_right hnex]
  · rw [ite_eq_right hout]
    have hnex : ¬ ∃ d' : QubitVec n, x = sweepPackClean m n a_w lbl flag d' := by
      rintro ⟨d', rfl⟩; apply hout; intro j hj
      unfold y sweepPackClean; dsimp only
      by_cases h1 : j.val < Nat.clog 2 m
      · rw [dite_eq_left h1, dite_eq_left h1]
      · rw [dite_eq_right h1, dite_eq_right h1]
        by_cases h2 : j.val < Nat.clog 2 m + Nat.clog 2 m
        · rw [dite_eq_left h2, dite_eq_left h2]
        · rw [dite_eq_right h2, dite_eq_right h2]
          by_cases h3 : j.val = Nat.clog 2 m + Nat.clog 2 m
          · rw [dite_eq_left h3, dite_eq_left h3]
          · rw [dite_eq_right h3, dite_eq_right h3]
            by_cases h4 : j.val = Nat.clog 2 m + Nat.clog 2 m + 1
            · rw [dite_eq_left h4, dite_eq_left h4]
            · exfalso; apply hj
              refine ⟨⟨j.val - (Nat.clog 2 m + Nat.clog 2 m + 1 + 1),
                by have := j.isLt; unfold sweepTotalQubits at this; omega⟩,
                Fin.ext (by simp; omega)⟩
    rw [ite_eq_right hnex]

private lemma layerImplementsUnitary_adjoint {n a_w : ℕ}
    (w : List (CliffordTGate (n + a_w))) (G_mat : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hG_u : G_mat ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (hG : LayerImplementsUnitary w G_mat) :
    LayerImplementsUnitary (WUP.GeneralTomography.adjointCliffordTWord w) G_matᴴ := by
  intro x y
  rw [WUP.GeneralTomography.evalCliffordTWord_adjoint, Matrix.conjTranspose_apply]
  -- For unitary `U = evalCliffordTWord w`, if `U |z, 0⟩ = |G_mat z, 0⟩`, then `U† |x⟩` on `y, 0` is `G_matᴴ`!
  have hU_u : evalCliffordTWord w ∈ Matrix.unitaryGroup (QubitVec (n + a_w)) ℂ :=
    evalCliffordTWord_mem_unitary w
  have hGG : G_mat * G_matᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff).mp hG_u
  by_cases hwork : ∀ j : Fin a_w, x ⟨n + j.val, by omega⟩ = 0
  · rw [ite_eq_left hwork]
    have hx_eq : x = joinDataWork (fun q => x ⟨q.val, by omega⟩) 0 := by
      funext q; unfold joinDataWork
      by_cases hq : q.val < n
      · simp [hq]
      · simp only [hq, ↓reduceDIte]
        have := hwork ⟨q.val - n, by omega⟩
        have hidx : (⟨n + (q.val - n), by omega⟩ : Fin (n + a_w)) = q := Fin.ext (by dsimp; omega)
        rw [hidx] at this; exact this
    rw [hx_eq, hG]
    have h0 : ∀ j : Fin a_w, joinDataWork y 0 ⟨n + j.val, Nat.add_lt_add_left j.isLt n⟩ = 0 := fun j => by
      unfold joinDataWork
      have hnot : ¬ (n + j.val < n) := by omega
      simp only [hnot, ↓reduceDIte]; rfl
    have hsub : (fun q : Fin n => joinDataWork y 0 ⟨q.val, Nat.lt_add_right a_w q.isLt⟩) = y := funext fun q => by
      unfold joinDataWork; simp [q.isLt]
    have hsub2 : (fun q : Fin n => joinDataWork (fun q' : Fin n => x ⟨q'.val, Nat.lt_add_right a_w q'.isLt⟩) 0
        ⟨q.val, Nat.lt_add_right a_w q.isLt⟩) = fun q => x ⟨q.val, Nat.lt_add_right a_w q.isLt⟩ := funext fun q => by
      unfold joinDataWork; simp [q.isLt]
    rw [ite_eq_left h0, hsub, hsub2]
    rfl
  · rw [ite_eq_right hwork]
    -- Show `evalCliffordTWord w (joinDataWork y 0) x = 0` because row `(y, 0)` of `U` has norm 1 already on `work = 0`!
    have hrow_norm : ∑ z : QubitVec (n + a_w),
        ‖evalCliffordTWord w (joinDataWork y 0) z‖ ^ 2 = 1 := by
      have hUU : evalCliffordTWord w * (evalCliffordTWord w)ᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff).mp hU_u
      have h1 := congrArg Complex.re (congrFun₂ hUU (joinDataWork y 0) (joinDataWork y 0))
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte,
        Complex.one_re] at h1
      rw [← h1, Complex.re_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    let pack0 : QubitVec n → QubitVec (n + a_w) := fun d => joinDataWork d 0
    have hpack0_inj : Function.Injective pack0 := fun d₁ d₂ h => funext fun q => by
      have := congrFun h ⟨q.val, Nat.lt_add_right a_w q.isLt⟩; simp [pack0, joinDataWork, q.isLt] at this; exact this
    have hclean_norm : ∑ z ∈ Finset.univ.image pack0,
        ‖evalCliffordTWord w (joinDataWork y 0) z‖ ^ 2 = 1 := by
      rw [Finset.sum_image (fun d₁ _ d₂ _ h => hpack0_inj h)]
      have hterm : ∀ d : QubitVec n,
          ‖evalCliffordTWord w (joinDataWork y 0) (pack0 d)‖ ^ 2 = ‖G_mat y d‖ ^ 2 := fun d => by
        dsimp only [pack0]; rw [hG]
        have h0 : ∀ j : Fin a_w, joinDataWork y 0 ⟨n + j.val, Nat.add_lt_add_left j.isLt n⟩ = 0 := fun j => by
          unfold joinDataWork
          have hnot : ¬ (n + j.val < n) := by omega
          simp only [hnot, ↓reduceDIte]; rfl
        rw [ite_eq_left h0]
        have hy_sub : (fun q : Fin n => joinDataWork y 0 ⟨q.val, Nat.lt_add_right a_w q.isLt⟩) = y := funext fun q => by
          unfold joinDataWork; simp [q.isLt]
        rw [hy_sub]
      simp_rw [hterm]
      have h1 := congrArg Complex.re (congrFun₂ hGG y y)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte,
        Complex.one_re] at h1
      rw [← h1, Complex.re_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hx_not : x ∉ Finset.univ.image pack0 := by
      intro hx; rcases Finset.mem_image.mp hx with ⟨d, _, rfl⟩
      apply hwork; intro j; unfold pack0 joinDataWork
      have hnot : ¬ (n + j.val < n) := by omega
      simp only [hnot, ↓reduceDIte]; rfl
    have hsum_compl : ∑ z ∈ Finset.univ \ Finset.univ.image pack0,
        ‖evalCliffordTWord w (joinDataWork y 0) z‖ ^ 2 = 0 := by
      have hsplit := Finset.sum_sdiff (Finset.subset_univ (Finset.univ.image pack0))
        (f := fun z => ‖evalCliffordTWord w (joinDataWork y 0) z‖ ^ 2)
      linarith
    have hx_sq : ‖evalCliffordTWord w (joinDataWork y 0) x‖ ^ 2 = 0 := by
      have hle := Finset.single_le_sum (f := fun z => ‖evalCliffordTWord w (joinDataWork y 0) z‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx_not⟩)
      nlinarith [sq_nonneg ‖evalCliffordTWord w (joinDataWork y 0) x‖]
    have hx0 : evalCliffordTWord w (joinDataWork y 0) x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hx_sq)
    simp [hx0]

/-- **Main Exact Semantics of the Gate-Level Labelled Single-Sweep Circuit (`app_gradients.tex:137–150`):**
    On EVERY clean input `(lbl = l, anc = 0, eqFlag = 0, flag, data, work = 0)`,
    `singleSweepFlagCircuitWord G_circ gap Q` restores ALL clean ancillas `(anc = 0, eqFlag = 0, work = 0)`,
    preserves label `l : Fin m`, and acts on `(flag, data)` as EXACTLY:
    `(-(pauli1Mat .Y)) ⊗ₖ (W (gap l) * pauliMat (Q l) * (W (gap l))ᴴ)`,
    where `W r = ((List.ofFn G_mat).take r.val).prod`!
    Handles multiple insertions in the same gap, arbitrary nonidentity `G_circ`, and clean work `a_w`. -/
theorem evalCliffordTWord_singleSweepFlagCircuit {R m n a_w : ℕ}
    (G_circ : Fin R → List (CliffordTGate (n + a_w)))
    (G_mat : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hG_u : ∀ r : Fin R, G_mat r ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (hG_impl : ∀ r : Fin R, LayerImplementsUnitary (G_circ r) (G_mat r))
    (gap : Fin m → Fin R) (Q : Fin m → PauliString n)
    (l : Fin m) (flag : Qubit) (data : QubitVec n)
    (x : QubitVec (sweepTotalQubits m n a_w)) :
    let k := Nat.clog 2 m
    let lbl := WUP.GeneralTomography.natToQubitVec k l.val
    let W : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ := fun r => ((List.ofFn G_mat).take r.val).prod
    evalCliffordTWord (singleSweepFlagCircuitWord G_circ gap Q) x (sweepPackClean m n a_w lbl flag data) =
      if ∃ (f' : Qubit) (d' : QubitVec n), x = sweepPackClean m n a_w lbl f' d' then
        (-(pauli1Mat .Y)) (x (sweepFlagWire m n a_w)) flag *
          (W (gap l) * pauliMat (Q l) * (W (gap l))ᴴ) (fun q => x (sweepDataEmb m n a_w q)) data
      else 0 := by
  intro k lbl W
  have hm_lt : l.val < 2 ^ k := lt_of_lt_of_le l.isLt (Nat.le_pow_clog one_lt_two m)
  have hlbl_eq : ∀ l' : Fin m, lbl = WUP.GeneralTomography.natToQubitVec k l'.val ↔ l = l' := fun l' => by
    constructor
    · intro h
      have h1 := congrArg WUP.GeneralTomography.qubitVecToNat h
      have hl'_lt : l'.val < 2 ^ k := lt_of_lt_of_le l'.isLt (Nat.le_pow_clog one_lt_two m)
      rw [WUP.GeneralTomography.qubitVecToNat_natToQubitVec,
        WUP.GeneralTomography.qubitVecToNat_natToQubitVec,
        Nat.mod_eq_of_lt hm_lt, Nat.mod_eq_of_lt hl'_lt] at h1
      exact Fin.ext h1
    · intro h; subst h; rfl
  -- Step 1: Clean action of `gapInsertWord gap Q r` on label `lbl`: equals `Q l` if `gap l = r`, else `1`!
  have hgap_act : ∀ (r : Fin R) (f : Qubit) (u : QubitVec (sweepTotalQubits m n a_w)) (d : QubitVec n),
      evalCliffordTWord (gapInsertWord (a_w := a_w) gap Q r) u (sweepPackClean m n a_w lbl f d) =
        if ∃ d' : QubitVec n, u = sweepPackClean m n a_w lbl f d' then
          (if gap l = r then pauliMat (Q l) else 1) (fun q => u (sweepDataEmb m n a_w q)) d
        else 0 := by
    intro r f
    have hlist : ∀ (L : List (Fin m)), L.Nodup →
        ∀ (u : QubitVec (sweepTotalQubits m n a_w)) (d : QubitVec n),
          evalCliffordTWord ((L.map fun l' => labelInsertWord (a_w := a_w) (Q l') l').flatten)
              u (sweepPackClean m n a_w lbl f d) =
            if ∃ d' : QubitVec n, u = sweepPackClean m n a_w lbl f d' then
              (if l ∈ L then pauliMat (Q l) else 1) (fun q => u (sweepDataEmb m n a_w q)) d
            else 0 := by
      intro L hnd
      induction L with
      | nil =>
        intro u d
        simp only [List.map_nil, List.flatten_nil, evalCliffordTWord, List.not_mem_nil, ↓reduceIte,
          Matrix.one_apply]
        by_cases hex : ∃ d' : QubitVec n, u = sweepPackClean m n a_w lbl f d'
        · rw [ite_eq_left hex]; rcases hex with ⟨d', rfl⟩
          simp_rw [(sweepPackClean_wires m n a_w lbl f d').2.2.2.2.1]
          have hiff : sweepPackClean m n a_w lbl f d' = sweepPackClean m n a_w lbl f d ↔ d' = d :=
            ⟨fun h => (sweepPackClean_inj m n a_w h).2.2, fun h => by rw [h]⟩
          by_cases hdd : d' = d <;> simp [hiff, hdd]
        · rw [ite_eq_right hex]
          have hne : u ≠ sweepPackClean m n a_w lbl f d := fun h => hex ⟨d, h⟩
          simp [hne]
      | cons a rest ih =>
        rw [List.nodup_cons] at hnd
        rcases hnd with ⟨ha_not, hrest_nd⟩
        simp only [List.map_cons, List.flatten_cons, evalCliffordTWord_append]
        intro u d
        have hstep := clean_subspace_mul
          (evalCliffordTWord (labelInsertWord (a_w := a_w) (Q a) a))
          (evalCliffordTWord ((rest.map fun l' => labelInsertWord (a_w := a_w) (Q l') l').flatten))
          lbl f
          (fun d₁ d₂ => (if l = a then pauliMat (Q a) else 1) d₁ d₂)
          (fun d₁ d₂ => (if l ∈ rest then pauliMat (Q l) else 1) d₁ d₂)
          (fun u' d' => by
            rw [evalCliffordTWord_labelInsert_clean (a_w := a_w) (Q a) a lbl f d' u']
            by_cases hex : ∃ d₀, u' = sweepPackClean m n a_w lbl f d₀
            · rw [ite_eq_left hex, ite_eq_left hex]
              by_cases hla : l = a
              · rw [ite_eq_left ((hlbl_eq a).mpr hla), ite_eq_left hla]
              · rw [ite_eq_right (fun h => hla ((hlbl_eq a).mp h)), ite_eq_right hla]; rfl
            · rw [ite_eq_right hex, ite_eq_right hex])
          (ih hrest_nd) u d
        rw [hstep]
        by_cases hex : ∃ d' : QubitVec n, u = sweepPackClean m n a_w lbl f d'
        · rw [ite_eq_left hex, ite_eq_left hex]
          have hprod : ∑ d_mid : QubitVec n,
              (if l = a then pauliMat (Q a) else 1) (fun q => u (sweepDataEmb m n a_w q)) d_mid *
              (if l ∈ rest then pauliMat (Q l) else 1) d_mid d =
              ((if l = a then pauliMat (Q a) else 1) * (if l ∈ rest then pauliMat (Q l) else 1))
                (fun q => u (sweepDataEmb m n a_w q)) d := rfl
          rw [hprod]
          by_cases hla : l = a
          · subst hla
            simp [ha_not]
          · simp [hla]
        · rw [ite_eq_right hex, ite_eq_right hex]
    have hnd : ((List.finRange m).filter (fun l' => decide (gap l' = r))).Nodup :=
      (List.nodup_finRange m).filter _
    have hmem : l ∈ (List.finRange m).filter (fun l' => decide (gap l' = r)) ↔ gap l = r := by
      simp
    intro u d
    unfold gapInsertWord
    rw [hlist _ hnd u d]
    by_cases hg : gap l = r
    · simp [hmem.mpr hg, hg]
    · simp [hg]
  -- Step 2: Clean action of `fwdPass` on `(lbl, f)`: `((List.ofFn fun r => (if gap l = r then Q l else 1) * G_mat r)).prod`!
  let emb := sweepDataWorkEmb m n a_w
  let F_mat : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ :=
    fun r => (if gap l = r then pauliMat (Q l) else 1) * G_mat r
  have hstep_r : ∀ (r : Fin R) (f : Qubit) (u : QubitVec (sweepTotalQubits m n a_w)) (d : QubitVec n),
      evalCliffordTWord (gapInsertWord (a_w := a_w) gap Q r ++ WUP.GeneralTomography.embedCliffordTWord emb (G_circ r))
          u (sweepPackClean m n a_w lbl f d) =
        if ∃ d' : QubitVec n, u = sweepPackClean m n a_w lbl f d' then
          F_mat r (fun q => u (sweepDataEmb m n a_w q)) d
        else 0 := fun r f u d => by
    rw [evalCliffordTWord_append]
    exact clean_subspace_mul _ _ lbl f _ _ (hgap_act r f)
      (evalCliffordTWord_embed_layer_clean (G_circ r) (G_mat r) (hG_impl r) lbl f) u d
  have hlist_prod_clean : ∀ (L : List (List (CliffordTGate (sweepTotalQubits m n a_w)) × Matrix (QubitVec n) (QubitVec n) ℂ))
      (f : Qubit),
      (∀ p ∈ L, ∀ u d, evalCliffordTWord p.1 u (sweepPackClean m n a_w lbl f d) =
        if ∃ d' : QubitVec n, u = sweepPackClean m n a_w lbl f d' then
          p.2 (fun q => u (sweepDataEmb m n a_w q)) d
        else 0) →
      ∀ u d, evalCliffordTWord ((L.map Prod.fst).flatten) u (sweepPackClean m n a_w lbl f d) =
        if ∃ d' : QubitVec n, u = sweepPackClean m n a_w lbl f d' then
          (L.map Prod.snd).prod (fun q => u (sweepDataEmb m n a_w q)) d
        else 0 := by
    intro L f hL
    induction L with
    | nil =>
      intro u d
      simp only [List.map_nil, List.flatten_nil, evalCliffordTWord, List.prod_nil, Matrix.one_apply]
      by_cases hex : ∃ d' : QubitVec n, u = sweepPackClean m n a_w lbl f d'
      · rw [ite_eq_left hex]; rcases hex with ⟨d', rfl⟩
        simp_rw [(sweepPackClean_wires m n a_w lbl f d').2.2.2.2.1]
        have hiff : sweepPackClean m n a_w lbl f d' = sweepPackClean m n a_w lbl f d ↔ d' = d :=
          ⟨fun h => (sweepPackClean_inj m n a_w h).2.2, fun h => by rw [h]⟩
        by_cases hdd : d' = d <;> simp [hiff, hdd]
      · rw [ite_eq_right hex]
        have hne : u ≠ sweepPackClean m n a_w lbl f d := fun h => hex ⟨d, h⟩
        simp [hne]
    | cons p rest ih =>
      simp only [List.map_cons, List.flatten_cons, evalCliffordTWord_append, List.prod_cons]
      intro u d
      exact clean_subspace_mul _ _ lbl f p.2 (rest.map Prod.snd).prod
        (hL p List.mem_cons_self) (ih fun q hq => hL q (List.mem_cons_of_mem p hq)) u d
  have hfwd_act : ∀ (f : Qubit) (u : QubitVec (sweepTotalQubits m n a_w)) (d : QubitVec n),
      evalCliffordTWord (((List.ofFn fun r : Fin R =>
        gapInsertWord (a_w := a_w) gap Q r ++ WUP.GeneralTomography.embedCliffordTWord emb (G_circ r))).flatten)
          u (sweepPackClean m n a_w lbl f d) =
        if ∃ d' : QubitVec n, u = sweepPackClean m n a_w lbl f d' then
          (List.ofFn F_mat).prod (fun q => u (sweepDataEmb m n a_w q)) d
        else 0 := fun f u d => by
    let pairs := List.ofFn fun r : Fin R =>
      (gapInsertWord (a_w := a_w) gap Q r ++ WUP.GeneralTomography.embedCliffordTWord emb (G_circ r), F_mat r)
    have h1 : (pairs.map Prod.fst) = List.ofFn fun r : Fin R =>
        gapInsertWord (a_w := a_w) gap Q r ++ WUP.GeneralTomography.embedCliffordTWord emb (G_circ r) := by
      simp [pairs, List.map_ofFn, Function.comp_def]
    have h2 : (pairs.map Prod.snd) = List.ofFn F_mat := by
      simp [pairs, List.map_ofFn, Function.comp_def]
    rw [← h1, ← h2]
    exact hlist_prod_clean pairs f (fun p hp => by
      rcases List.mem_ofFn.mp hp with ⟨r, rfl⟩
      exact hstep_r r f) u d
  -- Step 3: Clean action of `undoPass` on `(lbl, f)`: `((List.ofFn G_mat).prod)ᴴ`!
  have hundo_act : ∀ (f : Qubit) (u : QubitVec (sweepTotalQubits m n a_w)) (d : QubitVec n),
      evalCliffordTWord (WUP.GeneralTomography.adjointCliffordTWord
        (((List.ofFn fun r : Fin R => WUP.GeneralTomography.embedCliffordTWord emb (G_circ r))).flatten))
          u (sweepPackClean m n a_w lbl f d) =
        if ∃ d' : QubitVec n, u = sweepPackClean m n a_w lbl f d' then
          (List.ofFn G_mat).prodᴴ (fun q => u (sweepDataEmb m n a_w q)) d
        else 0 := by
    intro f u d
    -- Notice `adjointCliffordTWord (embed emb w_all) = embed emb (adjointCliffordTWord w_all)`!
    have hemb_flat : (((List.ofFn fun r : Fin R => WUP.GeneralTomography.embedCliffordTWord emb (G_circ r))).flatten) =
        WUP.GeneralTomography.embedCliffordTWord emb ((List.ofFn G_circ).flatten) := by
      have h1 : (List.ofFn fun r : Fin R => WUP.GeneralTomography.embedCliffordTWord emb (G_circ r)) =
          (List.ofFn G_circ).map (WUP.GeneralTomography.embedCliffordTWord emb) := by
        rw [List.map_ofFn]; rfl
      rw [h1]
      clear h1
      induction (List.ofFn G_circ) with
      | nil => simp [WUP.GeneralTomography.embedCliffordTWord]
      | cons a rest ih => simp [WUP.GeneralTomography.embedCliffordTWord_append, ih]
    have hadj_emb : ∀ (w : List (CliffordTGate (n + a_w))),
        WUP.GeneralTomography.adjointCliffordTWord (WUP.GeneralTomography.embedCliffordTWord emb w) =
          WUP.GeneralTomography.embedCliffordTWord emb (WUP.GeneralTomography.adjointCliffordTWord w) := by
      intro w
      unfold WUP.GeneralTomography.adjointCliffordTWord WUP.GeneralTomography.embedCliffordTWord
      rw [List.map_reverse, List.map_map, List.map_map]
      congr 1; apply List.map_congr_left; intro g _; cases g <;> rfl
    have hprod_impl : LayerImplementsUnitary ((List.ofFn G_circ).flatten) (List.ofFn G_mat).prod := by
      have hpair : ∀ (L : List (List (CliffordTGate (n + a_w)) × Matrix (QubitVec n) (QubitVec n) ℂ)),
          (∀ p ∈ L, LayerImplementsUnitary p.1 p.2) →
          LayerImplementsUnitary ((L.map Prod.fst).flatten) (L.map Prod.snd).prod := by
        intro L hL
        induction L with
        | nil =>
          intro v d'
          simp only [List.map_nil, List.flatten_nil, evalCliffordTWord, List.prod_nil, Matrix.one_apply]
          by_cases hw : ∀ j : Fin a_w, v ⟨n + j.val, by omega⟩ = 0
          · rw [ite_eq_left hw]
            have hiff : v = joinDataWork d' 0 ↔ (fun q : Fin n => v ⟨q.val, by omega⟩) = d' := by
              constructor
              · intro h; subst h; funext q; unfold joinDataWork; simp [q.isLt]
              · intro h; funext q; unfold joinDataWork
                by_cases hq : q.val < n
                · simp only [hq, ↓reduceDIte]; exact congrFun h ⟨q.val, hq⟩
                · simp only [hq, ↓reduceDIte]
                  have := hw ⟨q.val - n, by omega⟩
                  have hidx : (⟨n + (q.val - n), by omega⟩ : Fin (n + a_w)) = q := Fin.ext (by dsimp; omega)
                  rw [hidx] at this; exact this
            by_cases hvd : (fun q : Fin n => v ⟨q.val, by omega⟩) = d' <;> simp [hiff, hvd]
          · rw [ite_eq_right hw]
            have hne : v ≠ joinDataWork d' 0 := fun h => hw fun j => by
              rw [h]; unfold joinDataWork
              have hnot : ¬ (n + j.val < n) := by omega
              simp only [hnot, ↓reduceDIte]; rfl
            simp [hne]
        | cons p rest ih =>
          intro v d'
          simp only [List.map_cons, List.flatten_cons, List.prod_cons]
          rw [evalCliffordTWord_append, Matrix.mul_apply]
          let pack0 : QubitVec n → QubitVec (n + a_w) := fun z => joinDataWork z 0
          have hpack0_inj : Function.Injective pack0 := fun z₁ z₂ h => funext fun q => by
            have := congrFun h ⟨q.val, by omega⟩; simp [pack0, joinDataWork, q.isLt] at this; exact this
          have hih := ih (fun q hq => hL q (List.mem_cons_of_mem p hq))
          have hp := hL p List.mem_cons_self
          have hsupp : ∀ z : QubitVec (n + a_w),
              evalCliffordTWord p.1 v z * evalCliffordTWord ((rest.map Prod.fst).flatten) z (pack0 d') =
                if z ∈ Finset.univ.image pack0 then
                  evalCliffordTWord p.1 v z * evalCliffordTWord ((rest.map Prod.fst).flatten) z (pack0 d')
                else 0 := fun z => by
            by_cases hz : z ∈ Finset.univ.image pack0
            · simp [hz]
            · simp only [hz, ↓reduceIte]
              have hnotw : ¬ ∀ j : Fin a_w, z ⟨n + j.val, by omega⟩ = 0 := fun hw =>
                hz (Finset.mem_image.mpr ⟨fun q => z ⟨q.val, by omega⟩, Finset.mem_univ _,
                  funext fun q => by
                    unfold pack0 joinDataWork
                    by_cases hq : q.val < n
                    · simp [hq]
                    · simp only [hq, ↓reduceDIte]
                      have := hw ⟨q.val - n, by omega⟩
                      have hidx : (⟨n + (q.val - n), by omega⟩ : Fin (n + a_w)) = q := Fin.ext (by dsimp; omega)
                      rw [hidx] at this; exact this.symm⟩)
              rw [hih z d', ite_eq_right hnotw, mul_zero]
          rw [Finset.sum_congr rfl fun z _ => hsupp z]
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image pack0))]
          · rw [Finset.sum_image (fun z₁ _ z₂ _ h => hpack0_inj h)]
            have hterm : ∀ z : QubitVec n,
                (if pack0 z ∈ Finset.univ.image pack0 then
                  evalCliffordTWord p.1 v (pack0 z) * evalCliffordTWord ((rest.map Prod.fst).flatten) (pack0 z) (pack0 d')
                else 0) =
                evalCliffordTWord p.1 v (pack0 z) * (rest.map Prod.snd).prod z d' := fun z => by
              rw [ite_eq_left (Finset.mem_image_of_mem pack0 (Finset.mem_univ z)), hih (pack0 z) d']
              have h0 : ∀ j : Fin a_w, pack0 z ⟨n + j.val, by omega⟩ = 0 := fun j => by
                unfold pack0 joinDataWork
                have hnot : ¬ (n + j.val < n) := by omega
                simp only [hnot, ↓reduceDIte]; rfl
              have hsub : (fun q : Fin n => pack0 z ⟨q.val, by omega⟩) = z := funext fun q => by
                unfold pack0 joinDataWork; simp [q.isLt]
              rw [ite_eq_left h0, hsub]
            simp_rw [hterm]
            by_cases hw : ∀ j : Fin a_w, v ⟨n + j.val, by omega⟩ = 0
            · rw [ite_eq_left hw, Matrix.mul_apply]
              refine Finset.sum_congr rfl fun z _ => ?_
              dsimp only [pack0]; rw [hp v z, ite_eq_left hw]
            · rw [ite_eq_right hw]
              refine Finset.sum_eq_zero fun z _ => ?_
              dsimp only [pack0]; rw [hp v z, ite_eq_right hw, zero_mul]
          · intro z _ hz; simp [hz]
      let pairs := List.ofFn fun r : Fin R => (G_circ r, G_mat r)
      have h1 : pairs.map Prod.fst = List.ofFn G_circ := by simp [pairs, List.map_ofFn, Function.comp_def]
      have h2 : pairs.map Prod.snd = List.ofFn G_mat := by simp [pairs, List.map_ofFn, Function.comp_def]
      rw [← h1, ← h2]
      exact hpair pairs fun p hp => by rcases List.mem_ofFn.mp hp with ⟨r, rfl⟩; exact hG_impl r
    have hprod_u : (List.ofFn G_mat).prod ∈ Matrix.unitaryGroup (QubitVec n) ℂ :=
      list_prod_mem_unitary _ fun M hM => by
        rcases List.mem_ofFn.mp hM with ⟨r, rfl⟩; exact hG_u r
    rw [hemb_flat, hadj_emb]
    exact evalCliffordTWord_embed_layer_clean _ _ (layerImplementsUnitary_adjoint _ _ hprod_u hprod_impl) lbl f u d
  -- Step 4: Algebraic cancellation `(List.ofFn F_mat).prod * (List.ofFn G_mat).prodᴴ = W (gap l) * Q l * (W (gap l))ᴴ`!
  have hcancel : (List.ofFn F_mat).prod * (List.ofFn G_mat).prodᴴ =
      W (gap l) * pauliMat (Q l) * (W (gap l))ᴴ := by
    have hss := (single_sweep_suffix_compile G_mat hG_u gap (fun l' => pauliMat (Q l'))
      (fun l' => pauliMat_unitary (Q l')) (fun _ => 0) (fun _ => 0)).2.1 l l
    -- Directly prove the 10-line list cancellation (same algebra as `single_sweep_suffix_compile`):
    set r0 := gap l
    have htake : (List.ofFn F_mat).take r0.val = (List.ofFn G_mat).take r0.val := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.getElem_take, List.getElem_ofFn, F_mat]
        have hlt : i < r0.val := by simp [List.length_take] at hi1; omega
        have hne : r0 ≠ ⟨i, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        rw [ite_eq_right hne, Matrix.one_mul]
    have hdrop : (List.ofFn F_mat).drop (r0.val + 1) = (List.ofFn G_mat).drop (r0.val + 1) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.getElem_drop, List.getElem_ofFn, F_mat]
        have hltR : r0.val + 1 + i < R := by simp [List.length_drop] at hi1; omega
        have hne : r0 ≠ ⟨r0.val + 1 + i, hltR⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        rw [ite_eq_right hne, Matrix.one_mul]
    have hsplit_F : (List.ofFn F_mat).prod =
        ((List.ofFn G_mat).take r0.val).prod * (pauliMat (Q l) * G_mat r0) *
          ((List.ofFn G_mat).drop (r0.val + 1)).prod := by
      have hfull : List.ofFn F_mat = (List.ofFn F_mat).take r0.val ++ F_mat r0 :: (List.ofFn F_mat).drop (r0.val + 1) := by
        have h1 := List.take_append_drop r0.val (List.ofFn F_mat)
        have h2 : (List.ofFn F_mat).drop r0.val = F_mat r0 :: (List.ofFn F_mat).drop (r0.val + 1) := by
          rw [List.drop_eq_getElem_cons (by simp [r0.isLt])]
          simp only [List.getElem_ofFn, Fin.eta]
        rw [← h2]; exact h1.symm
      rw [hfull, htake, hdrop, List.prod_append, List.prod_cons]
      have hr0 : gap l = r0 := rfl
      simp only [F_mat, hr0, ↓reduceIte, Matrix.mul_assoc]
    have hsplit_G : (List.ofFn G_mat).prod =
        ((List.ofFn G_mat).take r0.val).prod * (G_mat r0 * ((List.ofFn G_mat).drop (r0.val + 1)).prod) := by
      have h1 := List.take_append_drop r0.val (List.ofFn G_mat)
      have h2 : (List.ofFn G_mat).drop r0.val = G_mat r0 :: (List.ofFn G_mat).drop (r0.val + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [r0.isLt])]
        simp only [List.getElem_ofFn, Fin.eta]
      conv_lhs => rw [← h1, h2]
      rw [List.prod_append, List.prod_cons]
    let Rtail : Matrix (QubitVec n) (QubitVec n) ℂ := G_mat r0 * ((List.ofFn G_mat).drop (r0.val + 1)).prod
    have hRtail_u : Rtail ∈ Matrix.unitaryGroup (QubitVec n) ℂ :=
      Submonoid.mul_mem _ (hG_u r0) (list_prod_mem_unitary _ fun M hM => by
        have hM' := List.mem_of_mem_drop hM
        rcases List.mem_ofFn.mp hM' with ⟨j, rfl⟩; exact hG_u j)
    have hRR : Rtail * Rtailᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff).mp hRtail_u
    rw [hsplit_F, hsplit_G, Matrix.conjTranspose_mul]
    dsimp only [W]
    calc ((List.ofFn G_mat).take r0.val).prod * (pauliMat (Q l) * G_mat r0) *
          ((List.ofFn G_mat).drop (r0.val + 1)).prod * (Rtailᴴ * ((List.ofFn G_mat).take r0.val).prodᴴ)
        = ((List.ofFn G_mat).take r0.val).prod * pauliMat (Q l) * (Rtail * Rtailᴴ) *
          ((List.ofFn G_mat).take r0.val).prodᴴ := by dsimp only [Rtail]; simp only [Matrix.mul_assoc]
      _ = ((List.ofFn G_mat).take r0.val).prod * pauliMat (Q l) * ((List.ofFn G_mat).take r0.val).prodᴴ := by
          rw [hRR, Matrix.mul_one]
  -- Step 5: Compose `fwdPass * undoPass` on clean `(lbl, flag)` and then left-multiply by `negYWord`!
  have hsweep_data : ∀ (u : QubitVec (sweepTotalQubits m n a_w)),
      (evalCliffordTWord (((List.ofFn fun r : Fin R =>
        gapInsertWord (a_w := a_w) gap Q r ++ WUP.GeneralTomography.embedCliffordTWord emb (G_circ r))).flatten) *
       evalCliffordTWord (WUP.GeneralTomography.adjointCliffordTWord
        (((List.ofFn fun r : Fin R => WUP.GeneralTomography.embedCliffordTWord emb (G_circ r))).flatten)))
          u (sweepPackClean m n a_w lbl flag data) =
        if ∃ d' : QubitVec n, u = sweepPackClean m n a_w lbl flag d' then
          (W (gap l) * pauliMat (Q l) * (W (gap l))ᴴ) (fun q => u (sweepDataEmb m n a_w q)) data
        else 0 := fun u => by
    have h := clean_subspace_mul _ _ lbl flag _ _ (hfwd_act flag) (hundo_act flag) u data
    rw [h]
    by_cases hex : ∃ d' : QubitVec n, u = sweepPackClean m n a_w lbl flag d'
    · rw [ite_eq_left hex, ite_eq_left hex, ← hcancel]; rfl
    · rw [ite_eq_right hex, ite_eq_right hex]
  unfold singleSweepFlagCircuitWord
  rw [evalCliffordTWord_append, evalCliffordTWord_append,
    evalCliffordTWord_negY, Matrix.mul_assoc, Matrix.mul_apply]
  let pack : QubitVec n → QubitVec (sweepTotalQubits m n a_w) := sweepPackClean m n a_w lbl flag
  have hpack_inj : Function.Injective pack := fun d₁ d₂ h => (sweepPackClean_inj m n a_w h).2.2
  let M_sweep :=
    evalCliffordTWord (((List.ofFn fun r : Fin R =>
      gapInsertWord (a_w := a_w) gap Q r ++ WUP.GeneralTomography.embedCliffordTWord emb (G_circ r))).flatten) *
    evalCliffordTWord (WUP.GeneralTomography.adjointCliffordTWord
      (((List.ofFn fun r : Fin R => WUP.GeneralTomography.embedCliffordTWord emb (G_circ r))).flatten))
  have hsupp : ∀ z : QubitVec (sweepTotalQubits m n a_w),
      liftSingleQubitGate (sweepFlagWire m n a_w) (-(pauli1Mat .Y)) x z *
        M_sweep z (pack data) =
      if z ∈ Finset.univ.image pack then
        liftSingleQubitGate (sweepFlagWire m n a_w) (-(pauli1Mat .Y)) x z *
          (W (gap l) * pauliMat (Q l) * (W (gap l))ᴴ) (fun q => z (sweepDataEmb m n a_w q)) data
      else 0 := fun z => by
    by_cases hz : z ∈ Finset.univ.image pack
    · rw [ite_eq_left hz]
      rcases Finset.mem_image.mp hz with ⟨d', _, rfl⟩
      dsimp only [M_sweep]
      rw [hsweep_data (pack d'), ite_eq_left ⟨d', rfl⟩]
    · rw [ite_eq_right hz]
      have hnex : ¬ ∃ d', z = pack d' := fun ⟨d', hd'⟩ => hz (Finset.mem_image.mpr ⟨d', Finset.mem_univ _, hd'.symm⟩)
      dsimp only [M_sweep]
      rw [hsweep_data z, ite_eq_right hnex, mul_zero]
  rw [Finset.sum_congr rfl fun z _ => hsupp z]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image pack))]
  · rw [Finset.sum_image (fun d₁ _ d₂ _ h => hpack_inj h)]
    by_cases hex : ∃ (f' : Qubit) (d' : QubitVec n), x = sweepPackClean m n a_w lbl f' d'
    · rw [ite_eq_left hex]
      rcases hex with ⟨f', d', rfl⟩
      rw [Finset.sum_eq_single d']
      · rw [ite_eq_left (Finset.mem_image_of_mem pack (Finset.mem_univ d'))]
        have hlift : liftSingleQubitGate (sweepFlagWire m n a_w) (-(pauli1Mat .Y))
            (sweepPackClean m n a_w lbl f' d') (pack d') = (-(pauli1Mat .Y)) f' flag := by
          unfold liftSingleQubitGate
          have hrest : ∀ j : Fin (sweepTotalQubits m n a_w), j ≠ sweepFlagWire m n a_w →
              sweepPackClean m n a_w lbl f' d' j = pack d' j := by
            intro j hj
            unfold pack sweepPackClean; dsimp only
            by_cases h1 : j.val < Nat.clog 2 m
            · rw [dite_eq_left h1, dite_eq_left h1]
            · rw [dite_eq_right h1, dite_eq_right h1]
              by_cases h2 : j.val < Nat.clog 2 m + Nat.clog 2 m
              · rw [dite_eq_left h2, dite_eq_left h2]
              · rw [dite_eq_right h2, dite_eq_right h2]
                by_cases h3 : j.val = Nat.clog 2 m + Nat.clog 2 m
                · rw [dite_eq_left h3, dite_eq_left h3]
                · rw [dite_eq_right h3, dite_eq_right h3]
                  have h4 : j.val ≠ Nat.clog 2 m + Nat.clog 2 m + 1 := fun h =>
                    hj (Fin.ext (by simp [h]))
                  rw [dite_eq_right h4, dite_eq_right h4]
          rw [ite_eq_left hrest]
          dsimp only [pack]
          rw [(sweepPackClean_wires m n a_w lbl f' d').2.2.2.1,
            (sweepPackClean_wires m n a_w lbl flag d').2.2.2.1]
        rw [hlift, (sweepPackClean_wires m n a_w lbl f' d').2.2.2.1]
        have hpd : ∀ q : Fin n, pack d' (sweepDataEmb m n a_w q) = d' q := fun q =>
          (sweepPackClean_wires m n a_w lbl flag d').2.2.2.2.1 q
        have hfd : ∀ q : Fin n, sweepPackClean m n a_w lbl f' d' (sweepDataEmb m n a_w q) = d' q := fun q =>
          (sweepPackClean_wires m n a_w lbl f' d').2.2.2.2.1 q
        simp_rw [hpd, hfd]
      · intro d'' _ hd''
        rw [ite_eq_left (Finset.mem_image_of_mem pack (Finset.mem_univ d''))]
        have hne : ¬ ∀ j : Fin (sweepTotalQubits m n a_w), j ≠ sweepFlagWire m n a_w →
            sweepPackClean m n a_w lbl f' d' j = pack d'' j := by
          intro h; apply hd''; funext q
          have hq := h (sweepDataEmb m n a_w q) (fun heq => by
            have := congrArg Fin.val heq; simp at this; omega)
          dsimp only [pack] at hq
          rw [(sweepPackClean_wires m n a_w lbl f' d').2.2.2.2.1 q,
            (sweepPackClean_wires m n a_w lbl flag d'').2.2.2.2.1 q] at hq
          exact hq.symm
        simp [liftSingleQubitGate, hne]
      · intro h; exact absurd (Finset.mem_univ d') h
    · rw [ite_eq_right hex]
      refine Finset.sum_eq_zero fun d' _ => ?_
      rw [ite_eq_left (Finset.mem_image_of_mem pack (Finset.mem_univ d'))]
      have hne : ¬ ∀ j : Fin (sweepTotalQubits m n a_w), j ≠ sweepFlagWire m n a_w → x j = pack d' j := by
        intro h; apply hex
        refine ⟨x (sweepFlagWire m n a_w), d', (sweepPackClean_eq_iff m n a_w x lbl _ d').mpr ?_⟩
        have hpw := sweepPackClean_wires m n a_w lbl flag d'
        refine ⟨fun r => ?_, fun r => ?_, ?_, rfl, fun q => ?_, fun w => ?_⟩
        · rw [h (sweepLblWire m n a_w r) (fun heq => by
            have := congrArg Fin.val heq; simp at this; omega)]; exact hpw.1 r
        · rw [h (sweepAncWire m n a_w r) (fun heq => by
            have := congrArg Fin.val heq; simp at this; omega)]; exact hpw.2.1 r
        · rw [h (sweepEqFlagWire m n a_w) (fun heq => by
            have := congrArg Fin.val heq; simp at this)]; exact hpw.2.2.1
        · rw [h (sweepDataEmb m n a_w q) (fun heq => by
            have := congrArg Fin.val heq; simp at this; omega)]; exact hpw.2.2.2.2.1 q
        · rw [h (sweepWorkWire m n a_w w) (fun heq => by
            have := congrArg Fin.val heq; simp at this; omega)]; exact hpw.2.2.2.2.2 w
      simp [liftSingleQubitGate, hne]
  · intro z _ hz; simp [hz]

/-! ### Exact `O(n)` Clifford+T Reversed-Shift Pauli Rotation `exp(±i π P / 4)` -/

/-- Basis change sending Pauli `p ∈ {X, Y, Z}` to `Z`:
    `H X H† = Z`, `(H S†) Y (H S†)† = Z`, `I Z I† = Z`. -/
def pauliToZBasisWord {n : ℕ} (q : Fin n) : Pauli1 → List (CliffordTGate n)
  | .I => []
  | .X => [.H q]
  | .Y => [.H q, .Tdag q, .Tdag q]
  | .Z => []

lemma pauliToZBasisWord_length_le {n : ℕ} (q : Fin n) (p : Pauli1) :
    (pauliToZBasisWord q p).length ≤ 3 := by
  cases p <;> simp [pauliToZBasisWord]

/-- Exact Clifford+T circuit implementing `exp(i sgn * π P / 4)` up to a global phase
    in at most `8 * n + 2` Clifford+T gates (ZERO Solovay–Kitaev approximation error!). -/
def pauliPiOver4Word {n : ℕ} (P : PauliString n) (posPhase : Bool) : List (CliffordTGate n) :=
  let supp := (List.finRange n).filter (fun q => decide (P q ≠ Pauli1.I))
  match hsupp : supp with
  | [] => []
  | q₀ :: rest =>
    let basisW : List (CliffordTGate n) :=
      ((List.finRange n).map fun q => pauliToZBasisWord q (P q)).flatten
    let cnotW : List (CliffordTGate n) :=
      rest.pmap (fun q hq =>
        CliffordTGate.CNOT q q₀ (by
          have hnd : (q₀ :: rest).Nodup := hsupp ▸ (List.nodup_finRange n).filter _
          exact fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ hq))) (fun _ h => h)
    let phaseW : List (CliffordTGate n) :=
      if posPhase then [.Tdag q₀, .Tdag q₀] else [.T q₀, .T q₀]
    WUP.GeneralTomography.adjointCliffordTWord basisW ++
      WUP.GeneralTomography.adjointCliffordTWord cnotW ++
      phaseW ++ cnotW ++ basisW

lemma pauliPiOver4Word_length_le {n : ℕ} (P : PauliString n) (posPhase : Bool) :
    (pauliPiOver4Word P posPhase).length ≤ 8 * n + 2 := by
  unfold pauliPiOver4Word
  dsimp only
  split
  · simp
  · next q₀ rest hsupp =>
    simp only [List.length_append, WUP.GeneralTomography.adjointCliffordTWord_length]
    have hbasis : (((List.finRange n).map fun q => pauliToZBasisWord q (P q)).flatten).length ≤ 3 * n := by
      rw [List.length_flatten, List.map_map, ← Fin.sum_univ_def]
      calc ∑ q : Fin n, (pauliToZBasisWord q (P q)).length
          ≤ ∑ _q : Fin n, 3 := Finset.sum_le_sum fun q _ => pauliToZBasisWord_length_le q (P q)
        _ = 3 * n := by simp [mul_comm]
    have hrest : rest.length ≤ n := by
      have h1 : (q₀ :: rest).length ≤ (List.finRange n).length := hsupp ▸ List.length_filter_le _ _
      simp only [List.length_cons, List.length_finRange] at h1
      omega
    have hphase : (if posPhase then ([CliffordTGate.Tdag q₀, CliffordTGate.Tdag q₀] : List (CliffordTGate n))
        else [.T q₀, .T q₀]).length = 2 := by cases posPhase <;> rfl
    rw [List.length_pmap, hphase]
    omega

private lemma evalCliffordTWord_pauliToZBasis {n : ℕ} (q : Fin n) (p : Pauli1) :
    evalCliffordTWord (pauliToZBasisWord q p) =
      liftSingleQubitGate q (match p with
        | .I => 1
        | .X => hadamard1Mat
        | .Y => hadamard1Mat * sDagGate1Mat
        | .Z => 1) := by
  cases p with
  | I =>
    ext x y; simp only [pauliToZBasisWord, evalCliffordTWord, liftSingleQubitGate, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · by_cases ho : ∀ j : Fin n, j ≠ q → x j = y j
      · have hne : x q ≠ y q := fun h => hxy (funext fun j => if hj : j = q then hj ▸ h else ho j hj)
        simp [hxy, hne]
      · simp [hxy, ho]
  | X => simp [pauliToZBasisWord, evalCliffordTWord, evalCliffordTGate]
  | Y =>
    have hTd2 : evalCliffordTWord ([.Tdag q, .Tdag q] : List (CliffordTGate n)) =
        liftSingleQubitGate q sDagGate1Mat := by
      simp only [evalCliffordTWord, evalCliffordTGate, Matrix.mul_one, liftSingleQubitGate_mul',
        tDagGate1Mat_mul_self]
    have hsplit : pauliToZBasisWord q .Y = [.H q] ++ [.Tdag q, .Tdag q] := rfl
    rw [hsplit, evalCliffordTWord_append, hTd2]
    simp only [evalCliffordTWord, evalCliffordTGate, Matrix.mul_one, liftSingleQubitGate_mul']
  | Z =>
    ext x y; simp only [pauliToZBasisWord, evalCliffordTWord, liftSingleQubitGate, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · by_cases ho : ∀ j : Fin n, j ≠ q → x j = y j
      · have hne : x q ≠ y q := fun h => hxy (funext fun j => if hj : j = q then hj ▸ h else ho j hj)
        simp [hxy, hne]
      · simp [hxy, ho]

private lemma pauliToZBasis_conj_Z (p : Pauli1) (hp : p ≠ Pauli1.I) :
    let B := match p with | .I => 1 | .X => hadamard1Mat | .Y => hadamard1Mat * sDagGate1Mat | .Z => 1
    Bᴴ * pauli1Mat .Z * B = pauli1Mat p := by
  have hH_h : hadamard1Matᴴ = hadamard1Mat := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [hadamard1Mat, Matrix.conjTranspose_apply]
  have hS_h : sDagGate1Matᴴ = sGate1Mat := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [sDagGate1Mat, sGate1Mat, Matrix.conjTranspose_apply]
  cases p with
  | I => exact absurd rfl hp
  | Z => simp
  | X =>
    dsimp only
    rw [hH_h]
    calc hadamard1Mat * pauli1Mat .Z * hadamard1Mat
        = hadamard1Mat * (hadamard1Mat * pauli1Mat .X * hadamard1Mat) * hadamard1Mat := by
            rw [hadamard1Mat_conj_X]
      _ = (hadamard1Mat * hadamard1Mat) * pauli1Mat .X * (hadamard1Mat * hadamard1Mat) := by
            simp only [Matrix.mul_assoc]
      _ = pauli1Mat .X := by rw [hadamard1Mat_mul_self, Matrix.one_mul, Matrix.mul_one]
  | Y =>
    dsimp only
    rw [Matrix.conjTranspose_mul, hH_h, hS_h]
    have hHZ : hadamard1Mat * pauli1Mat .Z * hadamard1Mat = pauli1Mat .X := by
      calc hadamard1Mat * pauli1Mat .Z * hadamard1Mat
          = (hadamard1Mat * hadamard1Mat) * pauli1Mat .X * (hadamard1Mat * hadamard1Mat) := by
              rw [← hadamard1Mat_conj_X]; simp only [Matrix.mul_assoc]
        _ = pauli1Mat .X := by rw [hadamard1Mat_mul_self, Matrix.one_mul, Matrix.mul_one]
    calc sGate1Mat * hadamard1Mat * pauli1Mat .Z * (hadamard1Mat * sDagGate1Mat)
        = sGate1Mat * (hadamard1Mat * pauli1Mat .Z * hadamard1Mat) * sDagGate1Mat := by
            simp only [Matrix.mul_assoc]
      _ = sGate1Mat * pauli1Mat .X * sDagGate1Mat := by rw [hHZ]
      _ = pauli1Mat .Y := sGate1Mat_conj_X

private lemma pauliToZBasis_conj_I (p : Pauli1) :
    let B := match p with | .I => 1 | .X => hadamard1Mat | .Y => hadamard1Mat * sDagGate1Mat | .Z => 1
    Bᴴ * 1 * B = 1 := by
  have hH_h : hadamard1Matᴴ = hadamard1Mat := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [hadamard1Mat, Matrix.conjTranspose_apply]
  have hS_h : sDagGate1Matᴴ = sGate1Mat := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [sDagGate1Mat, sGate1Mat, Matrix.conjTranspose_apply]
  cases p with
  | I => simp
  | Z => simp
  | X => dsimp only; rw [hH_h, Matrix.mul_one, hadamard1Mat_mul_self]
  | Y =>
    dsimp only; rw [Matrix.conjTranspose_mul, hH_h, hS_h, Matrix.mul_one]
    calc sGate1Mat * hadamard1Mat * (hadamard1Mat * sDagGate1Mat)
        = sGate1Mat * (hadamard1Mat * hadamard1Mat) * sDagGate1Mat := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hadamard1Mat_mul_self, Matrix.mul_one, sGate1Mat_mul_sDagGate1Mat]

private lemma prodMat_mul {n : ℕ} (M₁ M₂ : Fin n → Matrix Qubit Qubit ℂ) :
    (Matrix.of fun x y : QubitVec n => ∏ q : Fin n, M₁ q (x q) (y q)) *
      (Matrix.of fun x y : QubitVec n => ∏ q : Fin n, M₂ q (x q) (y q)) =
    Matrix.of fun x y : QubitVec n => ∏ q : Fin n, (M₁ q * M₂ q) (x q) (y q) := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.of_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun (q : Fin n) (b : Qubit) => M₁ q (x q) b * M₂ q b (y q)).symm

private lemma cnot_conj_diag {n : ℕ} (c t : Fin n) (hct : c ≠ t) (g : QubitVec n → ℂ) :
    (evalCliffordTGate (.CNOT c t hct))ᴴ * Matrix.diagonal g * evalCliffordTGate (.CNOT c t hct) =
      Matrix.diagonal (fun x => g (cnotEquiv c t hct x)) := by
  have hcn : evalCliffordTGate (.CNOT c t hct) = permMat (cnotEquiv c t hct) :=
    cnotQubitGate_eq_permMat c t hct
  rw [hcn]
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permMat, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single (cnotEquiv c t hct y)]
  · rw [Finset.sum_eq_single (cnotEquiv c t hct x)]
    · simp only [↓reduceIte, star_one, one_mul, mul_one]
      by_cases hxy : x = y
      · subst hxy; simp
      · have hne := (cnotEquiv c t hct).injective.ne hxy
        rw [ite_eq_right hne, ite_eq_right hxy]
    · intro z _ hz; rw [ite_eq_right hz, star_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro z _ hz; rw [ite_eq_right hz, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma pauliPiOver4_cnot_conj_diag {n : ℕ} (q₀ : Fin n) (L : List (Fin n)) :
    ∀ (hL : ∀ q ∈ L, q ≠ q₀) (_hLnd : L.Nodup) (g : QubitVec n → ℂ),
      (∀ (x : QubitVec n) (c : Fin n) (hc : c ≠ q₀), g (cnotEquiv c q₀ hc x) = g x) →
      (evalCliffordTWord (L.pmap (fun q hq => CliffordTGate.CNOT q q₀ (hL q hq)) (fun _ h => h)))ᴴ *
        Matrix.diagonal (fun x : QubitVec n => pauli1Mat .Z (x q₀) (x q₀) * g x) *
        evalCliffordTWord (L.pmap (fun q hq => CliffordTGate.CNOT q q₀ (hL q hq)) (fun _ h => h)) =
      Matrix.diagonal (fun x : QubitVec n =>
        pauli1Mat .Z (x q₀) (x q₀) * g x * ∏ q ∈ L.toFinset, pauli1Mat .Z (x q) (x q)) := by
  induction L with
  | nil =>
      intro _ _ g _
      simp [evalCliffordTWord]
  | cons a tl ih =>
      intro hL hLnd g hg
      rw [List.nodup_cons] at hLnd
      have ha_ne : a ≠ q₀ := hL a List.mem_cons_self
      have htl_ne : ∀ q ∈ tl, q ≠ q₀ := fun q hq => hL q (List.mem_cons_of_mem a hq)
      simp only [List.pmap_cons, evalCliffordTWord, Matrix.conjTranspose_mul]
      have hassoc : ∀ (U V D : Matrix (QubitVec n) (QubitVec n) ℂ),
          Uᴴ * Vᴴ * D * (V * U) = Uᴴ * (Vᴴ * D * V) * U := fun _ _ _ => by simp only [Matrix.mul_assoc]
      rw [hassoc]
      have hstep : (evalCliffordTGate (.CNOT a q₀ ha_ne))ᴴ *
          Matrix.diagonal (fun x : QubitVec n => pauli1Mat .Z (x q₀) (x q₀) * g x) *
          evalCliffordTGate (.CNOT a q₀ ha_ne) =
          Matrix.diagonal (fun x : QubitVec n => pauli1Mat .Z (x q₀) (x q₀) * (pauli1Mat .Z (x a) (x a) * g x)) := by
        rw [cnot_conj_diag]
        congr 1; funext x
        rw [hg x a ha_ne]
        have hval : cnotEquiv a q₀ ha_ne x q₀ = if x a = 1 then 1 - x q₀ else x q₀ := by
          by_cases hxa : x a = 1 <;> simp [cnotEquiv, hxa]
        rw [hval]
        have hZ : pauli1Mat .Z (if x a = 1 then 1 - x q₀ else x q₀) (if x a = 1 then 1 - x q₀ else x q₀) =
            pauli1Mat .Z (x q₀) (x q₀) * pauli1Mat .Z (x a) (x a) := by
          generalize x a = u; generalize x q₀ = v
          fin_cases u <;> fin_cases v <;> simp [pauli1Mat, Qubit.Z]
        rw [hZ]; ring
      rw [hstep]
      have hg' : ∀ (x : QubitVec n) (c : Fin n) (hc : c ≠ q₀),
          pauli1Mat .Z (cnotEquiv c q₀ hc x a) (cnotEquiv c q₀ hc x a) * g (cnotEquiv c q₀ hc x) =
          pauli1Mat .Z (x a) (x a) * g x := fun x c hc => by
        rw [hg x c hc, show cnotEquiv c q₀ hc x a = x a by simp [cnotEquiv, ha_ne]]
      have hpmap : List.pmap (fun q (hq : q ∈ a :: tl) => CliffordTGate.CNOT q q₀ (hL q hq)) tl
            (fun q hq => List.mem_cons_of_mem a hq) =
          List.pmap (fun q (hq : q ∈ tl) => CliffordTGate.CNOT q q₀ (htl_ne q hq)) tl (fun _ h => h) := by
        apply List.ext_getElem <;> simp
      rw [hpmap]
      refine (ih htl_ne hLnd.2 (fun x => pauli1Mat .Z (x a) (x a) * g x) hg').trans ?_
      congr 1; funext x
      rw [List.toFinset_cons, Finset.prod_insert (by simp [hLnd.1])]; ring

private lemma pauliPiOver4_cnot_conj {n : ℕ} (q₀ : Fin n)
    (L : List (Fin n)) (hL : ∀ q ∈ L, q ≠ q₀) (hLnd : L.Nodup) :
    let wL : List (CliffordTGate n) := L.pmap (fun q hq => CliffordTGate.CNOT q q₀ (hL q hq)) (fun _ h => h)
    (evalCliffordTWord wL)ᴴ * Matrix.diagonal (fun x : QubitVec n => pauli1Mat .Z (x q₀) (x q₀)) *
      evalCliffordTWord wL =
    Matrix.diagonal (fun x : QubitVec n =>
      pauli1Mat .Z (x q₀) (x q₀) * ∏ q ∈ L.toFinset, pauli1Mat .Z (x q) (x q)) := by
  simpa only [mul_one] using pauliPiOver4_cnot_conj_diag q₀ L hL hLnd (fun _ => 1) (fun _ _ _ => rfl)

private lemma pauliPiOver4_basis_eval {n : ℕ} (P : PauliString n) :
    let B1 : Fin n → Matrix Qubit Qubit ℂ := fun q => match P q with
      | .I => 1 | .X => hadamard1Mat | .Y => hadamard1Mat * sDagGate1Mat | .Z => 1
    evalCliffordTWord (((List.finRange n).map fun q => pauliToZBasisWord q (P q)).flatten) =
      Matrix.of fun x y => ∏ q : Fin n, B1 q (x q) (y q) := by
  intro B1
  have hlist : ∀ (L : List (Fin n)), L.Nodup →
      evalCliffordTWord ((L.map fun q => pauliToZBasisWord q (P q)).flatten) =
      Matrix.of fun x y =>
        if ∀ j : Fin n, j ∉ L → x j = y j then ∏ q ∈ L.toFinset, B1 q (x q) (y q) else 0 := by
    intro L hLnd
    induction L with
    | nil =>
      ext x y; simp only [List.map_nil, List.flatten_nil, evalCliffordTWord, Matrix.one_apply,
        Matrix.of_apply, List.not_mem_nil, not_false_eq_true, List.toFinset_nil,
        Finset.prod_empty]
      by_cases hxy : x = y
      · subst hxy; simp
      · have hnot : ¬ ∀ j : Fin n, x j = y j := fun h => hxy (funext h)
        simp [hxy, hnot]
    | cons a tl ih =>
      rw [List.nodup_cons] at hLnd
      simp only [List.map_cons, List.flatten_cons, evalCliffordTWord_append,
        evalCliffordTWord_pauliToZBasis, ih hLnd.2]
      ext x y
      rw [Matrix.mul_apply, Matrix.of_apply]
      simp only [Matrix.of_apply]
      let f : Qubit → QubitVec n := fun b => Function.update x a b
      have hf_inj : Function.Injective f := fun b₁ b₂ h => by
        have := congrFun h a; simpa [f] using this
      have hsupp_z : ∀ z : QubitVec n,
          liftSingleQubitGate a (B1 a) x z *
            (if ∀ j : Fin n, j ∉ tl → z j = y j then ∏ q ∈ tl.toFinset, B1 q (z q) (y q) else 0) =
          if z = f (z a) then
            B1 a (x a) (z a) *
              (if ∀ j : Fin n, j ∉ tl → f (z a) j = y j then ∏ q ∈ tl.toFinset, B1 q (x q) (y q) else 0)
          else 0 := fun z => by
        unfold liftSingleQubitGate
        by_cases hxz : ∀ j : Fin n, j ≠ a → x j = z j
        · have hzeq : z = f (z a) := funext fun j => by
            by_cases hj : j = a
            · subst hj; simp [f]
            · simp [f, hj, (hxz j hj).symm]
          rw [ite_eq_left hxz, ite_eq_left hzeq]
          congr 1; rw [← hzeq]
          by_cases htl : ∀ j : Fin n, j ∉ tl → z j = y j
          · rw [ite_eq_left htl, ite_eq_left htl]
            refine Finset.prod_congr rfl fun q hq => ?_
            have hqa : q ≠ a := fun h => hLnd.1 (h ▸ List.mem_toFinset.mp hq)
            rw [(hxz q hqa).symm]
          · rw [ite_eq_right htl, ite_eq_right htl]
        · have hzne : z ≠ f (z a) := fun h => hxz fun j hj => by
            have := congrFun h j; simp [f, hj] at this; exact this.symm
          rw [ite_eq_right hxz, zero_mul, ite_eq_right hzne]
      rw [Finset.sum_congr rfl fun z _ => hsupp_z z]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
      · rw [Finset.sum_image (fun b₁ _ b₂ _ h => hf_inj h)]
        by_cases hall : ∀ j : Fin n, j ∉ a :: tl → x j = y j
        · rw [ite_eq_left hall, Finset.sum_eq_single (y a)]
          · simp only [f, Function.update_self, ↓reduceIte]
            have hcond : ∀ j : Fin n, j ∉ tl → Function.update x a (y a) j = y j := fun j hj => by
              by_cases hja : j = a
              · subst hja; simp
              · simp only [Function.update_of_ne hja]
                exact hall j (by simp [hja, hj])
            rw [ite_eq_left hcond]
            rw [List.toFinset_cons, Finset.prod_insert (by simp [hLnd.1])]
          · intro b _ hb
            simp only [f, Function.update_self, ↓reduceIte]
            have hnot : ¬ ∀ j : Fin n, j ∉ tl → Function.update x a b j = y j := fun h =>
              hb (by simpa using h a hLnd.1)
            rw [ite_eq_right hnot, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [ite_eq_right hall]
          refine Finset.sum_eq_zero fun b _ => ?_
          simp only [f, Function.update_self, ↓reduceIte]
          have hnot : ¬ ∀ j : Fin n, j ∉ tl → Function.update x a b j = y j := fun h => hall fun j hj => by
            have hja : j ≠ a := fun h' => hj (h' ▸ List.mem_cons_self)
            have hjt : j ∉ tl := fun h' => hj (List.mem_cons_of_mem a h')
            simpa [Function.update_of_ne hja] using h j hjt
          rw [ite_eq_right hnot, mul_zero]
      · intro z _ hz
        have hne : z ≠ f (z a) := fun h => hz (Finset.mem_image.mpr ⟨z a, Finset.mem_univ _, h.symm⟩)
        rw [ite_eq_right hne]
  rw [hlist (List.finRange n) (List.nodup_finRange n)]
  ext x y
  have htriv : ∀ j : Fin n, j ∉ List.finRange n → x j = y j := fun j h => absurd (List.mem_finRange j) h
  have htoFin : (List.finRange n).toFinset = Finset.univ := by ext q; simp
  simp only [Matrix.of_apply, ite_eq_left htriv, htoFin]

private lemma pauliPiOver4_basis_conj {n : ℕ} (P : PauliString n)
    (q₀ : Fin n) (rest : List (Fin n))
    (hsupp : (List.finRange n).filter (fun q => decide (P q ≠ Pauli1.I)) = q₀ :: rest) :
    let basisW := ((List.finRange n).map fun q => pauliToZBasisWord q (P q)).flatten
    let Z_supp : Matrix (QubitVec n) (QubitVec n) ℂ :=
      Matrix.diagonal (fun x : QubitVec n => ∏ q ∈ (q₀ :: rest).toFinset, pauli1Mat .Z (x q) (x q))
    (evalCliffordTWord basisW)ᴴ * Z_supp * evalCliffordTWord basisW = pauliMat P := by
  intro basisW Z_supp
  let B1 : Fin n → Matrix Qubit Qubit ℂ := fun q => match P q with
    | .I => 1 | .X => hadamard1Mat | .Y => hadamard1Mat * sDagGate1Mat | .Z => 1
  have hB_prod : evalCliffordTWord basisW = Matrix.of fun x y => ∏ q : Fin n, B1 q (x q) (y q) :=
    pauliPiOver4_basis_eval P
  have hB_dag : (evalCliffordTWord basisW)ᴴ = Matrix.of fun x y => ∏ q : Fin n, (B1 q)ᴴ (x q) (y q) := by
    rw [hB_prod]; ext x y; simp [Matrix.conjTranspose_apply, star_prod]
  have hZ_prod : Z_supp = Matrix.of fun x y =>
      ∏ q : Fin n, (if P q ≠ Pauli1.I then pauli1Mat .Z else 1) (x q) (y q) := by
    ext x y
    dsimp only [Z_supp]; rw [Matrix.diagonal_apply, Matrix.of_apply]
    by_cases hxy : x = y
    · subst hxy; rw [ite_eq_left rfl]
      have hmem : ∀ q : Fin n, q ∈ (q₀ :: rest).toFinset ↔ P q ≠ Pauli1.I := fun q => by
        rw [List.mem_toFinset, ← hsupp]; simp
      rw [← Finset.prod_subset (Finset.subset_univ (q₀ :: rest).toFinset)]
      · refine Finset.prod_congr rfl fun q hq => by simp [(hmem q).mp hq]
      · intro q _ hq; simp [show ¬ P q ≠ Pauli1.I from fun h => hq ((hmem q).mpr h)]
    · rw [ite_eq_right hxy]
      have hex : ∃ q : Fin n, x q ≠ y q := by by_contra hall; push Not at hall; exact hxy (funext hall)
      rcases hex with ⟨q, hq⟩
      symm; refine Finset.prod_eq_zero (Finset.mem_univ q) ?_
      split_ifs
      · generalize hxq : x q = a at hq ⊢; generalize hyq : y q = b at hq ⊢
        fin_cases a <;> fin_cases b <;> simp_all [pauli1Mat, Qubit.Z]
      · simp [hq]
  rw [hB_dag, hZ_prod, hB_prod, prodMat_mul, prodMat_mul]
  ext x y; unfold pauliMat; simp only [Matrix.of_apply]
  refine Finset.prod_congr rfl fun q _ => ?_
  by_cases hq : P q ≠ Pauli1.I
  · rw [ite_eq_left hq]; exact congrFun₂ (pauliToZBasis_conj_Z (P q) hq) (x q) (y q)
  · push Not at hq; rw [ite_eq_right (by simp [hq]), hq]
    have h1 := pauliToZBasis_conj_I .I
    have h2 : pauli1Mat .I = 1 := by ext a b; fin_cases a <;> fin_cases b <;> simp [pauli1Mat]
    dsimp only [B1]; rw [hq, h2]; exact congrFun₂ h1 (x q) (y q)

/-- Exact unitary semantics of `pauliPiOver4Word`: agrees with `revShiftUnit c_l P b` up to a
    unit-modulus global phase `e^{±i π/4}`, hence realizes the **EXACT** reversed-shift channel
    on EVERY mixed state `ρ` with ZERO approximation error! -/
theorem evalCliffordTWord_pauliPiOver4 {n : ℕ} (c_l : ℝ) (P : PauliString n) (b : Bool) :
    let posPhase : Bool := decide (0 < WUP.LowerBounds.boolSign b * coeffSign c_l)
    ∃ φ : ℂ, ‖φ‖ = 1 ∧
      evalCliffordTWord (pauliPiOver4Word P posPhase) = φ • revShiftUnit c_l P b := by
  intro posPhase
  have hsg_cases : WUP.LowerBounds.boolSign b * coeffSign c_l = 1 ∨
      WUP.LowerBounds.boolSign b * coeffSign c_l = -1 := by
    cases b <;> unfold WUP.LowerBounds.boolSign coeffSign <;> split_ifs <;> norm_num
  have hpos_iff : posPhase = true ↔ WUP.LowerBounds.boolSign b * coeffSign c_l = 1 := by
    dsimp only [posPhase]
    rcases hsg_cases with h | h <;> (rw [h]; norm_num)
  have hrev_eq : revShiftUnit c_l P b =
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (1 + (if posPhase then Complex.I else -Complex.I) • pauliMat P) := by
    rw [revShiftUnit_eq]
    rcases hsg_cases with h | h
    · rw [h, hpos_iff.mpr h]; simp
    · have hne : posPhase = false := by
        cases hp : posPhase
        · rfl
        · linarith [hpos_iff.mp hp]
      rw [h, hne]; simp
  let φ : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * (1 + if posPhase then -Complex.I else Complex.I)
  have hφ_norm : ‖φ‖ = 1 := by
    have hsq : ((Real.sqrt 2 : ℝ)⁻¹) ^ 2 * 2 = 1 := by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hnorm_sq : ‖φ‖ ^ 2 = 1 := by
      dsimp only [φ]
      rw [norm_mul, mul_pow, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      cases posPhase
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
      · simp only [↓reduceIte]
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
    nlinarith [norm_nonneg φ]
  unfold pauliPiOver4Word
  dsimp only
  split
  · next hsupp =>
    have hPI : ∀ q : Fin n, P q = Pauli1.I := by
      intro q; by_contra hne
      have hmem : q ∈ (List.finRange n).filter (fun q => decide (P q ≠ Pauli1.I)) :=
        List.mem_filter.mpr ⟨List.mem_finRange q, decide_eq_true hne⟩
      rw [hsupp] at hmem; cases hmem
    have hP1 : pauliMat P = 1 := by
      ext x y; simp only [pauliMat, Matrix.one_apply, hPI, pauli1Mat]
      by_cases hxy : x = y
      · subst hxy; simp
      · have hex : ∃ q : Fin n, x q ≠ y q := by
          by_contra hall; push Not at hall; exact hxy (funext hall)
        rcases hex with ⟨q, hq⟩
        rw [ite_eq_right hxy]
        exact Finset.prod_eq_zero (Finset.mem_univ q) (by
          generalize hxq : x q = a at hq ⊢; generalize hyq : y q = b at hq ⊢
          fin_cases a <;> fin_cases b <;> simp_all)
    rw [hrev_eq, hP1]
    refine ⟨φ, hφ_norm, ?_⟩
    simp only [evalCliffordTWord]
    have hprod : φ * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * (1 + if posPhase then Complex.I else -Complex.I)) = 1 := by
      have hsq : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by
        have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
          exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
        rw [inv_pow, h2]
      dsimp only [φ]
      cases posPhase
      · simp only [Bool.false_eq_true, ↓reduceIte]
        ring_nf; rw [hsq, Complex.I_sq]; norm_num
      · simp only [↓reduceIte]
        ring_nf; rw [hsq, Complex.I_sq]; norm_num
    ext x y
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hxy : x = y
    · subst hxy; simp only [↓reduceIte, mul_one]; exact hprod.symm
    · simp only [hxy, ↓reduceIte, mul_zero, add_zero]
  · next q₀ rest hsupp =>
    let basisW : List (CliffordTGate n) := ((List.finRange n).map fun q => pauliToZBasisWord q (P q)).flatten
    let cnotW : List (CliffordTGate n) :=
      rest.pmap (fun q hq =>
        CliffordTGate.CNOT q q₀ (by
          have hnd : (q₀ :: rest).Nodup := hsupp ▸ (List.nodup_finRange n).filter _
          exact fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ hq))) (fun _ h => h)
    let phaseW : List (CliffordTGate n) := if posPhase then [.Tdag q₀, .Tdag q₀] else [.T q₀, .T q₀]
    have hnd : (q₀ :: rest).Nodup := hsupp ▸ (List.nodup_finRange n).filter _
    have hphase_eq : evalCliffordTWord phaseW =
        φ • (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) •
          ((1 : Matrix (QubitVec n) (QubitVec n) ℂ) +
            (if posPhase then Complex.I else -Complex.I) • liftSingleQubitGate q₀ (pauli1Mat .Z))) := by
      have hsq : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by
        have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
          exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
        rw [inv_pow, h2]
      have h1_mat : (if posPhase then sDagGate1Mat else sGate1Mat) =
          φ • (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) •
            ((1 : Matrix Qubit Qubit ℂ) + (if posPhase then Complex.I else -Complex.I) • pauli1Mat .Z)) := by
        ext a b
        dsimp only [φ]
        cases posPhase <;> fin_cases a <;> fin_cases b <;>
          simp only [sGate1Mat, sDagGate1Mat, pauli1Mat, Qubit.Z, Matrix.smul_apply, Matrix.add_apply,
            Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul, ↓reduceIte, Bool.false_eq_true,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta,
            Fin.mk_one, Fin.isValue, Fin.zero_ne_one, show (1 : Fin 2) ≠ 0 by decide,
            Matrix.of_apply, Matrix.cons_val']
        all_goals
          ring_nf; try rw [hsq]; ring_nf; norm_num; try ring
      have heval_ph : evalCliffordTWord phaseW = liftSingleQubitGate q₀ (if posPhase then sDagGate1Mat else sGate1Mat) := by
        dsimp only [phaseW]
        cases posPhase
        · simp only [Bool.false_eq_true, ↓reduceIte, evalCliffordTWord, evalCliffordTGate, Matrix.mul_one,
            liftSingleQubitGate_mul', tGate1Mat_mul_self]
        · simp only [↓reduceIte, evalCliffordTWord, evalCliffordTGate, Matrix.mul_one,
            liftSingleQubitGate_mul', tDagGate1Mat_mul_self]
      rw [heval_ph, h1_mat]
      ext x y
      simp only [liftSingleQubitGate, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hxy : ∀ j : Fin n, j ≠ q₀ → x j = y j
      · rw [ite_eq_left hxy, ite_eq_left hxy]
        have hiff : x = y ↔ x q₀ = y q₀ := ⟨fun h => congrFun h q₀, fun h => funext fun j =>
          if hj : j = q₀ then hj ▸ h else hxy j hj⟩
        by_cases hq : x q₀ = y q₀
        · rw [ite_eq_left hq, ite_eq_left (hiff.mpr hq)]
        · rw [ite_eq_right hq, ite_eq_right (fun h => hq (hiff.mp h))]
      · have hne : x ≠ y := fun h => hxy fun j _ => congrFun h j
        rw [ite_eq_right hxy, ite_eq_right hxy, ite_eq_right hne]; ring
    let Z_supp : Matrix (QubitVec n) (QubitVec n) ℂ :=
      Matrix.diagonal (fun x : QubitVec n => ∏ q ∈ (q₀ :: rest).toFinset, pauli1Mat .Z (x q) (x q))
    have hcnot_conj : (evalCliffordTWord cnotW)ᴴ * liftSingleQubitGate q₀ (pauli1Mat .Z) *
        evalCliffordTWord cnotW = Z_supp := by
      have hZ0 : liftSingleQubitGate q₀ (pauli1Mat .Z) =
          Matrix.diagonal (fun x : QubitVec n => pauli1Mat .Z (x q₀) (x q₀)) := by
        ext x y
        simp only [liftSingleQubitGate, Matrix.diagonal_apply, pauli1Mat, Qubit.Z]
        by_cases hxy : x = y
        · subst hxy; simp
        · by_cases ho : ∀ j : Fin n, j ≠ q₀ → x j = y j
          · have hne : x q₀ ≠ y q₀ := fun h => hxy (funext fun j => if hj : j = q₀ then hj ▸ h else ho j hj)
            rw [ite_eq_left ho, ite_eq_right hxy]
            generalize hxq : x q₀ = a at hne ⊢; generalize hyq : y q₀ = b at hne ⊢
            fin_cases a <;> fin_cases b <;> simp_all
          · rw [ite_eq_right ho, ite_eq_right hxy]
      rw [hZ0]
      have hres := pauliPiOver4_cnot_conj q₀ rest
        (fun q hq heq => (List.nodup_cons.mp hnd).1 (heq ▸ hq)) (List.nodup_cons.mp hnd).2
      convert hres using 1
      dsimp only [Z_supp]; congr 1; funext x
      rw [List.toFinset_cons, Finset.prod_insert (by simp [(List.nodup_cons.mp hnd).1])]
    have hbasis_conj : (evalCliffordTWord basisW)ᴴ * Z_supp * evalCliffordTWord basisW = pauliMat P :=
      pauliPiOver4_basis_conj P q₀ rest hsupp
    refine ⟨φ, hφ_norm, ?_⟩
    have hbu : (evalCliffordTWord basisW)ᴴ * evalCliffordTWord basisW = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp (evalCliffordTWord_mem_unitary basisW)
    have hcu : (evalCliffordTWord cnotW)ᴴ * evalCliffordTWord cnotW = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp (evalCliffordTWord_mem_unitary cnotW)
    simp only [evalCliffordTWord_append, WUP.GeneralTomography.evalCliffordTWord_adjoint]
    rw [hphase_eq, hrev_eq]
    calc (evalCliffordTWord basisW)ᴴ * (evalCliffordTWord cnotW)ᴴ *
          (φ • (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) •
            (1 + (if posPhase then Complex.I else -Complex.I) • liftSingleQubitGate q₀ (pauli1Mat .Z)))) *
          evalCliffordTWord cnotW * evalCliffordTWord basisW
        = φ • (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) •
          ((evalCliffordTWord basisW)ᴴ *
            ((evalCliffordTWord cnotW)ᴴ *
              (1 + (if posPhase then Complex.I else -Complex.I) • liftSingleQubitGate q₀ (pauli1Mat .Z)) *
              evalCliffordTWord cnotW) *
            evalCliffordTWord basisW)) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = φ • (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (1 + (if posPhase then Complex.I else -Complex.I) • pauliMat P)) := by
            rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hcu, Matrix.mul_smul, Matrix.smul_mul,
              hcnot_conj, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hbu, Matrix.mul_smul, Matrix.smul_mul,
              hbasis_conj]

lemma unitaryConjState_pauliPiOver4_eq {n : ℕ} (c_l : ℝ) (P : PauliString n) (b : Bool)
    (ρ : MState (QubitVec n)) :
    let posPhase : Bool := decide (0 < WUP.LowerBounds.boolSign b * coeffSign c_l)
    unitaryConjState (evalCliffordTWord (pauliPiOver4Word P posPhase))
      (evalCliffordTWord_mem_unitary _) ρ =
      unitaryConjState (revShiftUnit c_l P b) (revShiftUnit_mem_unitary c_l P b) ρ := by
  intro posPhase
  obtain ⟨φ, hφ, hU⟩ := evalCliffordTWord_pauliPiOver4 c_l P b
  apply MState.ext_m
  simp only [unitaryConjState_m]
  rw [hU]
  have hφ2 : φ * star φ = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hφ]; norm_num
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, mul_comm (star φ) φ, hφ2, one_smul]

end IndexedSweepCircuit

/-! ## Section 2 (Item 15 Core): Independent Random Signed Path Draws & Operational Protocols -/

section ProductFormulaRandomPaths

/-- Canonical signed-path joint distribution for coordinate `j : Fin M` of a product formula,
    constructed directly by `product_formula_pauli_path_sampling` (`app_extensions.tex:290–306`). -/
def prodFormulaJointDist {n M : ℕ}
    (Q : Fin M → PauliString n) (θ : Fin M → ℝ) (h : ℝ) (r : Fin M → ℝ)
    (hr_lo : ∀ i : Fin M, 1 ≤ r i) (hr_hi : ∀ i : Fin M, r i ≤ Real.exp 1)
    (hr_prod : ∀ i : Fin M, ∏ ℓ ∈ pauliPathSucc Q i, pauliPathP θ h r ℓ ≤ r i)
    (j : Fin M) : ProbDistribution ((Fin (M - 1 - j.val) → Bool) × Bool) :=
  (product_formula_pauli_path_sampling Q θ h r hr_lo hr_hi hr_prod j).choose_spec.choose

/-- Signed coin factor `± (ev b).sign ∈ {±1}` attached to a path draw `bc` for coordinate `j`. -/
def prodFormulaPathSign {n M : ℕ}
    (Q : Fin M → PauliString n) (θ : Fin M → ℝ) (h : ℝ) (r : Fin M → ℝ)
    (j : Fin M) (bc : (Fin (M - 1 - j.val) → Bool) × Bool) : ℝ :=
  let ev := pauliPathEval Q θ h r j (M - 1 - j.val) (by omega)
  if bc.2 then (ev bc.1).sign else -(ev bc.1).sign

/-- Sampled Pauli string `(ev b).pauli` attached to a path draw `bc` for coordinate `j`. -/
def prodFormulaPathPauli {n M : ℕ}
    (Q : Fin M → PauliString n) (θ : Fin M → ℝ) (h : ℝ) (r : Fin M → ℝ)
    (j : Fin M) (bc : (Fin (M - 1 - j.val) → Bool) × Bool) : PauliString n :=
  (pauliPathEval Q θ h r j (M - 1 - j.val) (by omega) bc.1).pauli

private lemma pauliPathEval_sign_pm {n M : ℕ} (Q : Fin M → PauliString n) (θ : Fin M → ℝ)
    (h : ℝ) (r : Fin M → ℝ) (j : Fin M) :
    ∀ (k : ℕ) (hk : j.val + 1 + k ≤ M) (b : Fin k → Bool),
      (pauliPathEval Q θ h r j k hk b).sign = 1 ∨ (pauliPathEval Q θ h r j k hk b).sign = -1
  | 0, _, _ => Or.inl rfl
  | k + 1, hk, b => by
      have ih := pauliPathEval_sign_pm Q θ h r j k (by omega) (fun i => b ⟨i.val, by omega⟩)
      simp only [pauliPathEval, pauliPathStep]
      by_cases hcomm : pauliSymplectic (Q ⟨j.val + 1 + k, by omega⟩)
          (pauliPathEval Q θ h r j k (by omega) (fun i => b ⟨i.val, by omega⟩)).pauli = 0
      · rw [ite_eq_left hcomm]; exact ih
      · rw [ite_eq_right hcomm]
        by_cases hbr : b ⟨k, by omega⟩ = false
        · rw [ite_eq_left hbr]; dsimp only
          rcases ih with h1 | h1 <;> rw [h1] <;> split_ifs <;> norm_num
        · rw [ite_eq_right hbr]; dsimp only
          have hanti : pauliSymplectic (Q ⟨j.val + 1 + k, by omega⟩)
              (pauliPathEval Q θ h r j k (by omega) (fun i => b ⟨i.val, by omega⟩)).pauli = 1 := by
            generalize hsp : pauliSymplectic (Q ⟨j.val + 1 + k, by omega⟩)
              (pauliPathEval Q θ h r j k (by omega) (fun i => b ⟨i.val, by omega⟩)).pauli = z at hcomm ⊢
            fin_cases z
            · exact absurd rfl hcomm
            · rfl
          have ha := (pauliAntiSign_spec hanti).1
          rcases ih with h1 | h1 <;> rcases ha with h2 | h2 <;> rw [h1, h2] <;> split_ifs <;> norm_num

lemma prodFormulaPathSign_abs_le_one {n M : ℕ}
    (Q : Fin M → PauliString n) (θ : Fin M → ℝ) (h : ℝ) (r : Fin M → ℝ)
    (j : Fin M) (bc : (Fin (M - 1 - j.val) → Bool) × Bool) :
    |prodFormulaPathSign Q θ h r j bc| ≤ 1 := by
  have hs := pauliPathEval_sign_pm Q θ h r j (M - 1 - j.val) (by omega) bc.1
  unfold prodFormulaPathSign
  rcases hs with h1 | h1 <;> cases bc.2 <;> simp [h1]

/-- Exact unbiased operator expectation `E_{bc}[3 * sgn(bc) * P(bc)] = W_j Q_j W_j†`. -/
lemma prodFormulaJointDist_unbiased_mat {n M : ℕ}
    (Q : Fin M → PauliString n) (θ : Fin M → ℝ) (h : ℝ) (r : Fin M → ℝ)
    (hr_lo : ∀ i : Fin M, 1 ≤ r i) (hr_hi : ∀ i : Fin M, r i ≤ Real.exp 1)
    (hr_prod : ∀ i : Fin M, ∏ ℓ ∈ pauliPathSucc Q i, pauliPathP θ h r ℓ ≤ r i)
    (j : Fin M) :
    let W_j := pauliRotProd Q θ h (j.val + 1) (M - 1 - j.val)
    ∑ bc : (Fin (M - 1 - j.val) → Bool) × Bool,
      (((prodFormulaJointDist Q θ h r hr_lo hr_hi hr_prod j bc : ℝ) *
        (3 * prodFormulaPathSign Q θ h r j bc) : ℝ) : ℂ) •
        pauliMat (prodFormulaPathPauli Q θ h r j bc) =
      W_j * pauliMat (Q j) * W_jᴴ := by
  exact (product_formula_pauli_path_sampling Q θ h r hr_lo hr_hi hr_prod j).choose_spec.choose_spec.2.2.2.1

/-- Exact unbiased scalar expectation for ANY Hermitian observable/state functional on `n + 1` qubits:
    `E_{bc}[3 * sgn(bc) * Tr(σ (-Y ⊗ P(bc)))] = Tr(σ (-Y ⊗ W_j Q_j W_j†))`. -/
lemma prodFormulaJointDist_expect_flag_eq {n M : ℕ}
    (Q : Fin M → PauliString n) (θ : Fin M → ℝ) (h : ℝ) (r : Fin M → ℝ)
    (hr_lo : ∀ i : Fin M, 1 ≤ r i) (hr_hi : ∀ i : Fin M, r i ≤ Real.exp 1)
    (hr_prod : ∀ i : Fin M, ∏ ℓ ∈ pauliPathSucc Q i, pauliPathP θ h r ℓ ≤ r i)
    (j : Fin M) (σ : MState (QubitVec (n + 1))) :
    let W_j := pauliRotProd Q θ h (j.val + 1) (M - 1 - j.val)
    probExpect (prodFormulaJointDist Q θ h r hr_lo hr_hi hr_prod j) (fun bc =>
      3 * prodFormulaPathSign Q θ h r j bc *
        σ.exp_val (liftFlagHerm (negYFlagOp (pauliHerm (prodFormulaPathPauli Q θ h r j bc))))) =
      σ.exp_val (liftFlagHerm (negYFlagOp (unitaryConjHerm W_j (pauliHerm (Q j))))) := by
  intro W_j
  have hop : unitaryConjHerm W_j (pauliHerm (Q j)) =
      ∑ bc : (Fin (M - 1 - j.val) → Bool) × Bool,
        ((prodFormulaJointDist Q θ h r hr_lo hr_hi hr_prod j bc : ℝ) *
          (3 * prodFormulaPathSign Q θ h r j bc)) •
          pauliHerm (prodFormulaPathPauli Q θ h r j bc) := by
    apply Subtype.ext
    change (unitaryConjHerm W_j (pauliHerm (Q j))).mat =
      (∑ bc : (Fin (M - 1 - j.val) → Bool) × Bool,
        ((prodFormulaJointDist Q θ h r hr_lo hr_hi hr_prod j bc : ℝ) *
          (3 * prodFormulaPathSign Q θ h r j bc)) •
          pauliHerm (prodFormulaPathPauli Q θ h r j bc)).mat
    rw [HermitianMat.mat_finset_sum, unitaryConjHerm_mat, pauliHerm_mat,
      ← prodFormulaJointDist_unbiased_mat Q θ h r hr_lo hr_hi hr_prod j]
    refine Finset.sum_congr rfl fun bc _ => ?_
    rw [HermitianMat.mat_smul, pauliHerm_mat]; rfl
  have hflag_sum : liftFlagHerm (negYFlagOp (unitaryConjHerm W_j (pauliHerm (Q j)))) =
      ∑ bc : (Fin (M - 1 - j.val) → Bool) × Bool,
        ((prodFormulaJointDist Q θ h r hr_lo hr_hi hr_prod j bc : ℝ) *
          (3 * prodFormulaPathSign Q θ h r j bc)) •
          liftFlagHerm (negYFlagOp (pauliHerm (prodFormulaPathPauli Q θ h r j bc))) := by
    apply Subtype.ext
    change (liftFlagHerm (negYFlagOp (unitaryConjHerm W_j (pauliHerm (Q j))))).mat =
      (∑ bc : (Fin (M - 1 - j.val) → Bool) × Bool,
        ((prodFormulaJointDist Q θ h r hr_lo hr_hi hr_prod j bc : ℝ) *
          (3 * prodFormulaPathSign Q θ h r j bc)) •
          liftFlagHerm (negYFlagOp (pauliHerm (prodFormulaPathPauli Q θ h r j bc)))).mat
    rw [hop, HermitianMat.mat_finset_sum]
    have hsum_mat : (∑ bc : (Fin (M - 1 - j.val) → Bool) × Bool,
        ((prodFormulaJointDist Q θ h r hr_lo hr_hi hr_prod j bc : ℝ) *
          (3 * prodFormulaPathSign Q θ h r j bc)) •
          pauliHerm (prodFormulaPathPauli Q θ h r j bc)).mat =
        ∑ bc : (Fin (M - 1 - j.val) → Bool) × Bool,
          (((prodFormulaJointDist Q θ h r hr_lo hr_hi hr_prod j bc : ℝ) *
            (3 * prodFormulaPathSign Q θ h r j bc) : ℝ) : ℂ) •
            pauliMat (prodFormulaPathPauli Q θ h r j bc) := by
      rw [HermitianMat.mat_finset_sum]
      refine Finset.sum_congr rfl fun bc _ => ?_
      rw [HermitianMat.mat_smul, pauliHerm_mat]; rfl
    ext v₁ v₂
    rw [Matrix.sum_apply]
    have hlhs : (liftFlagHerm (negYFlagOp (∑ bc : (Fin (M - 1 - j.val) → Bool) × Bool,
        ((prodFormulaJointDist Q θ h r hr_lo hr_hi hr_prod j bc : ℝ) *
          (3 * prodFormulaPathSign Q θ h r j bc)) •
          pauliHerm (prodFormulaPathPauli Q θ h r j bc)))).mat v₁ v₂ =
        (flagNegY.mat ((qubitProdEquiv n).symm v₁).1 ((qubitProdEquiv n).symm v₂).1) *
        (∑ bc : (Fin (M - 1 - j.val) → Bool) × Bool,
          (((prodFormulaJointDist Q θ h r hr_lo hr_hi hr_prod j bc : ℝ) *
            (3 * prodFormulaPathSign Q θ h r j bc) : ℝ) : ℂ) *
            pauliMat (prodFormulaPathPauli Q θ h r j bc)
              ((qubitProdEquiv n).symm v₁).2 ((qubitProdEquiv n).symm v₂).2) := by
      change (Matrix.kroneckerMap (· * ·) flagNegY.mat
        (∑ bc : (Fin (M - 1 - j.val) → Bool) × Bool,
          ((prodFormulaJointDist Q θ h r hr_lo hr_hi hr_prod j bc : ℝ) *
            (3 * prodFormulaPathSign Q θ h r j bc)) •
            pauliHerm (prodFormulaPathPauli Q θ h r j bc)).mat)
        ((qubitProdEquiv n).symm v₁) ((qubitProdEquiv n).symm v₂) = _
      rw [hsum_mat, Matrix.kroneckerMap_apply, Matrix.sum_apply]
      simp only [Matrix.smul_apply, smul_eq_mul]
    rw [hlhs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun bc _ => ?_
    rw [HermitianMat.mat_smul, Matrix.smul_apply, Complex.real_smul]
    change _ = _ * (Matrix.kroneckerMap (· * ·) flagNegY.mat (pauliHerm (prodFormulaPathPauli Q θ h r j bc)).mat
      ((qubitProdEquiv n).symm v₁) ((qubitProdEquiv n).symm v₂))
    rw [pauliHerm_mat, Matrix.kroneckerMap_apply]; ring
  rw [hflag_sum, MState.exp_val, inner_sum]
  unfold probExpect
  refine Finset.sum_congr rfl fun bc _ => ?_
  rw [real_inner_smul_right]; change _ = _ * σ.exp_val _; ring

/-- Type of `K_p` independent signed path draws for EVERY coordinate `j : Fin M`. -/
abbrev PathDraw (M K_p : ℕ) : Type :=
  ∀ j : Fin M, Fin K_p → (Fin (M - 1 - j.val) → Bool) × Bool

/-- Exact product probability distribution drawing `K_p` independent signed paths per coordinate `j : Fin M`. -/
def prodFormulaMultiPathDist {n M : ℕ}
    (Q : Fin M → PauliString n) (θ : Fin M → ℝ) (h : ℝ) (r : Fin M → ℝ)
    (hr_lo : ∀ i : Fin M, 1 ≤ r i) (hr_hi : ∀ i : Fin M, r i ≤ Real.exp 1)
    (hr_prod : ∀ i : Fin M, ∏ ℓ ∈ pauliPathSucc Q i, pauliPathP θ h r ℓ ≤ r i)
    (K_p : ℕ) : ProbDistribution (PathDraw M K_p) :=
  probProdPi fun j : Fin M => probProdPi fun _ : Fin K_p =>
    prodFormulaJointDist Q θ h r hr_lo hr_hi hr_prod j

/-- Flatten all `M * K_p` drawn Pauli strings into one list `Fin (M * K_p) → PauliString n`. -/
def prodFormulaDrawnPaulis {n M K_p : ℕ}
    (Q : Fin M → PauliString n) (θ : Fin M → ℝ) (h : ℝ) (r : Fin M → ℝ)
    (draws : PathDraw M K_p) : Fin (M * K_p) → PauliString n := fun idx =>
  let p := finProdFinEquiv.symm idx
  prodFormulaPathPauli Q θ h r p.1 (draws p.1 p.2)

/-- Commutation rank preservation for EVERY realization of `draws : PathDraw M K_p`
    (both bare and with the `-Y` flag prepended). -/
theorem prodFormula_drawn_comm_rank_le {n M K_p : ℕ}
    (Q : Fin M → PauliString n) (θ : Fin M → ℝ) (h : ℝ) (r : Fin M → ℝ)
    (hr_lo : ∀ i : Fin M, 1 ≤ r i) (hr_hi : ∀ i : Fin M, r i ≤ Real.exp 1)
    (hr_prod : ∀ i : Fin M, ∏ ℓ ∈ pauliPathSucc Q i, pauliPathP θ h r ℓ ≤ r i)
    (draws : PathDraw M K_p) :
    let R_drawn := prodFormulaDrawnPaulis Q θ h r draws
    (pauliCommMatrix R_drawn).rank ≤ (pauliCommMatrix Q).rank ∧
    (pauliCommMatrix (fun a : Fin (M * K_p) => Fin.cons Pauli1.Y (R_drawn a))).rank ≤
      (pauliCommMatrix Q).rank := by
  intro R_drawn
  let J : Matrix (Fin (M * K_p)) (Fin M) (ZMod 2) := Matrix.of fun idx i =>
    let p := finProdFinEquiv.symm idx
    let ev := pauliPathEval Q θ h r p.1 (M - 1 - p.1.val) (by omega)
    if i ∈ insert p.1 (ev (draws p.1 p.2).1).sineSet then (1 : ZMod 2) else 0
  have hinc : ∀ idx : Fin (M * K_p),
      pauliToSympVec (R_drawn idx) = ∑ i : Fin M, J idx i • pauliToSympVec (Q i) := by
    intro idx
    set p := finProdFinEquiv.symm idx
    have hspec := (product_formula_pauli_path_sampling Q θ h r hr_lo hr_hi hr_prod p.1).choose_spec.choose_spec.2.2.2.2
    exact hspec (draws p.1 p.2).1
  have hrk := pauli_product_comm_rank_le Q R_drawn J hinc
  exact ⟨hrk.2.1, hrk.2.2.2⟩

private lemma probMap_probProdPi_eval {m : ℕ}
    {α : Fin m → Type} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (p : ∀ i, ProbDistribution (α i)) (j : Fin m) :
    probMap (fun f : ∀ i, α i => f j) (probProdPi p) = p j := by
  ext a
  rw [probMap_apply]
  let e : (α j × (∀ i : {i : Fin m // i ≠ j}, α i.1)) ≃ (∀ i, α i) :=
    { toFun := fun q i => if hi : i = j then hi ▸ q.1 else q.2 ⟨i, hi⟩
      invFun := fun f => (f j, fun i => f i.1)
      left_inv := fun ⟨x, r⟩ => Prod.ext (by simp) (funext fun ⟨i, hi⟩ => by simp [hi])
      right_inv := fun f => funext fun i => by
        by_cases hi : i = j
        · subst hi; simp
        · simp [hi] }
  have hsum : ∑ f ∈ Finset.univ.filter (fun f : ∀ i, α i => f j = a), (probProdPi p f : ℝ) =
      ∑ r : ∀ i : {i : Fin m // i ≠ j}, α i.1, (probProdPi p (e (a, r)) : ℝ) := by
    refine Finset.sum_bij (fun f _ => (e.symm f).2) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro f₁ hf₁ f₂ hf₂ h
      have h1 : f₁ j = a := (Finset.mem_filter.mp hf₁).2
      have h2 : f₂ j = a := (Finset.mem_filter.mp hf₂).2
      funext i
      by_cases hi : i = j
      · subst hi; rw [h1, h2]
      · exact congrFun h ⟨i, hi⟩
    · intro r _
      refine ⟨e (a, r), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [e]⟩, by
        funext ⟨i, hi⟩; simp [e, hi]⟩
    · intro f hf
      have h1 : f j = a := (Finset.mem_filter.mp hf).2
      have heq : f = e (a, (e.symm f).2) := by
        funext i; by_cases hi : i = j
        · subst hi; simp [e, h1]
        · simp [e, hi]
      conv_lhs => rw [heq]
  have hprod : ∀ r : ∀ i : {i : Fin m // i ≠ j}, α i.1,
      (probProdPi p (e (a, r)) : ℝ) = (p j a : ℝ) * ∏ i : {i : Fin m // i ≠ j}, (p i.1 (r i) : ℝ) := fun r => by
    change ∏ i : Fin m, (p i (e (a, r) i) : ℝ) = _
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    congr 1
    · simp [e]
    · refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_erase.mp hi).1⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => by simpa using congrArg Subtype.val h)
        (fun ⟨i, hi⟩ _ => ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩, rfl⟩)
        (fun i hi => by simp [e, (Finset.mem_erase.mp hi).1])
  have hnorm_rest : ∑ r : ∀ i : {i : Fin m // i ≠ j}, α i.1,
      ∏ i : {i : Fin m // i ≠ j}, (p i.1 (r i) : ℝ) = 1 := by
    rw [← Fintype.prod_sum (fun (i : {i : Fin m // i ≠ j}) (x : α i.1) => (p i.1 x : ℝ))]
    exact Finset.prod_eq_one fun i _ => by exact_mod_cast (p i.1).normalized
  change ∑ f ∈ Finset.univ.filter (fun f : ∀ i, α i => f j = a), (probProdPi p f : ℝ) = (p j a : ℝ)
  rw [hsum]
  simp_rw [hprod, ← Finset.mul_sum, hnorm_rest, mul_one]

/-- **Simultaneous Hoeffding Concentration over Independent Product-Formula Path Draws
    (`app_extensions.tex:307–311`):**
    Drawing `K_p ≥ ⌈18 / η_p² * Real.log (2 * M / δ_p)⌉` (`1 ≤ K_p`) independent signed paths
    for EACH `j : Fin M` simultaneously concentrates ALL `M` empirical averages
    `(1 / K_p) ∑_{q=1}^{K_p} 3 * sgn * Tr(σ (-Y ⊗ P_{j,q}))` within `η_p` of
    `Tr(σ (-Y ⊗ W_j Q_j W_j†))` with probability `≥ 1 - δ_p`, for ANY state `σ`! -/
theorem prodFormula_path_hoeffding_simultaneous {n M K_p : ℕ}
    (hM : 1 ≤ M) (hKp : 1 ≤ K_p)
    (Q : Fin M → PauliString n) (θ : Fin M → ℝ) (h : ℝ) (r : Fin M → ℝ)
    (hr_lo : ∀ i : Fin M, 1 ≤ r i) (hr_hi : ∀ i : Fin M, r i ≤ Real.exp 1)
    (hr_prod : ∀ i : Fin M, ∏ ℓ ∈ pauliPathSucc Q i, pauliPathP θ h r ℓ ≤ r i)
    (σ : MState (QubitVec (n + 1)))
    {η_p δ_p : ℝ} (hη : 0 < η_p) (hδ : 0 < δ_p)
    (hKp_ge : (18 / η_p ^ 2) * Real.log (2 * (M : ℝ) / δ_p) ≤ (K_p : ℝ)) :
    1 - δ_p ≤ probEvent (prodFormulaMultiPathDist Q θ h r hr_lo hr_hi hr_prod K_p) (fun draws =>
      ∀ j : Fin M,
        let W_j := pauliRotProd Q θ h (j.val + 1) (M - 1 - j.val)
        |((K_p : ℝ)⁻¹ * ∑ q : Fin K_p,
            3 * prodFormulaPathSign Q θ h r j (draws j q) *
              σ.exp_val (liftFlagHerm (negYFlagOp (pauliHerm (prodFormulaPathPauli Q θ h r j (draws j q)))))) -
          σ.exp_val (liftFlagHerm (negYFlagOp (unitaryConjHerm W_j (pauliHerm (Q j)))))| ≤ η_p) := by
  let μ_dist := prodFormulaMultiPathDist Q θ h r hr_lo hr_hi hr_prod K_p
  let bad_j : Fin M → PathDraw M K_p → Prop := fun j draws =>
    let W_j := pauliRotProd Q θ h (j.val + 1) (M - 1 - j.val)
    η_p < |((K_p : ℝ)⁻¹ * ∑ q : Fin K_p,
        3 * prodFormulaPathSign Q θ h r j (draws j q) *
          σ.exp_val (liftFlagHerm (negYFlagOp (pauliHerm (prodFormulaPathPauli Q θ h r j (draws j q)))))) -
      σ.exp_val (liftFlagHerm (negYFlagOp (unitaryConjHerm W_j (pauliHerm (Q j)))))|
  have hper_j : ∀ j : Fin M, probEvent μ_dist (bad_j j) ≤ δ_p / (M : ℝ) := by
    intro j
    let p_j := prodFormulaJointDist Q θ h r hr_lo hr_hi hr_prod j
    let f_j : (Fin (M - 1 - j.val) → Bool) × Bool → ℝ := fun bc =>
      3 * prodFormulaPathSign Q θ h r j bc *
        σ.exp_val (liftFlagHerm (negYFlagOp (pauliHerm (prodFormulaPathPauli Q θ h r j bc))))
    have hf_bd : ∀ bc, (-3 : ℝ) ≤ f_j bc ∧ f_j bc ≤ 3 := fun bc => by
      have hs := prodFormulaPathSign_abs_le_one Q θ h r j bc
      have he : |σ.exp_val (liftFlagHerm (negYFlagOp (pauliHerm (prodFormulaPathPauli Q θ h r j bc))))| ≤ 1 := by
        refine (exp_val_abs_le_opNorm σ _).trans ?_
        exact ((liftFlagHerm_norm_le _).trans (negYFlagOp_norm_le _)).trans
          (by rw [pauliHerm_mat]; exact unitary_l2_opNorm_le_one (pauliMat_unitary _))
      have habs : |f_j bc| ≤ 3 := by
        dsimp only [f_j]; rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        nlinarith [abs_nonneg (prodFormulaPathSign Q θ h r j bc),
          abs_nonneg (σ.exp_val (liftFlagHerm (negYFlagOp (pauliHerm (prodFormulaPathPauli Q θ h r j bc)))))]
      exact abs_le.mp habs
    have hmarg : probEvent μ_dist (bad_j j) =
        probEvent (probProdPi fun _ : Fin K_p => p_j) (fun xs =>
          η_p < |((K_p : ℝ)⁻¹ * ∑ q : Fin K_p, f_j (xs q)) - probExpect p_j f_j|) := by
      have hexp := prodFormulaJointDist_expect_flag_eq Q θ h r hr_lo hr_hi hr_prod j σ
      dsimp only [bad_j, μ_dist, prodFormulaMultiPathDist]
      rw [← hexp]
      have hmap := probMap_probProdPi_eval (fun i : Fin M => probProdPi fun _ : Fin K_p =>
        prodFormulaJointDist Q θ h r hr_lo hr_hi hr_prod i) j
      rw [← hmap, probEvent_map]
    rw [hmarg]
    have hmono : probEvent (probProdPi fun _ : Fin K_p => p_j) (fun xs =>
          η_p < |((K_p : ℝ)⁻¹ * ∑ q : Fin K_p, f_j (xs q)) - probExpect p_j f_j|) ≤
        probEvent (probProdPi fun _ : Fin K_p => p_j) (fun xs =>
          η_p ≤ |((K_p : ℝ)⁻¹ * ∑ q : Fin K_p, f_j (xs q)) -
            ((K_p : ℝ)⁻¹ * ∑ _q : Fin K_p, probExpect p_j f_j)|) := by
      refine probEvent_mono _ fun xs hxs => ?_
      have havg : (K_p : ℝ)⁻¹ * ∑ _q : Fin K_p, probExpect p_j f_j = probExpect p_j f_j := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]
      rw [havg]; exact hxs.le
    refine hmono.trans ?_
    have hhoeff := hoeffding_avg hKp (fun _ => p_j) (fun _ => f_j) (by norm_num : (-3 : ℝ) < 3)
      (fun _ => hf_bd) hη.le
    refine hhoeff.trans ?_
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have harg : -2 * (K_p : ℝ) * η_p ^ 2 / (3 - -3 : ℝ) ^ 2 ≤ -Real.log (2 * (M : ℝ) / δ_p) := by
      have h1 : 18 * Real.log (2 * (M : ℝ) / δ_p) ≤ (K_p : ℝ) * η_p ^ 2 := by
        have := mul_le_mul_of_nonneg_right hKp_ge (sq_nonneg η_p)
        have heq : (18 / η_p ^ 2) * Real.log (2 * (M : ℝ) / δ_p) * η_p ^ 2 =
            18 * Real.log (2 * (M : ℝ) / δ_p) := by field_simp [hη.ne']
        linarith
      have hden : (3 - -3 : ℝ) ^ 2 = 36 := by norm_num
      rw [hden]; linarith
    calc 2 * Real.exp (-2 * (K_p : ℝ) * η_p ^ 2 / (3 - -3 : ℝ) ^ 2)
        ≤ 2 * Real.exp (-Real.log (2 * (M : ℝ) / δ_p)) := by gcongr
      _ = 2 * (2 * (M : ℝ) / δ_p)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = δ_p / (M : ℝ) := by field_simp [hMpos.ne', hδ.ne']
  have hunion : probEvent μ_dist (fun draws => ∃ j : Fin M, bad_j j draws) ≤ δ_p := by
    have hbi := probEvent_biUnion_le μ_dist (Finset.univ : Finset (Fin M)) bad_j
    have hrew : probEvent μ_dist (fun draws => ∃ j : Fin M, bad_j j draws) =
        probEvent μ_dist (fun draws => ∃ j ∈ (Finset.univ : Finset (Fin M)), bad_j j draws) :=
      le_antisymm
        (probEvent_mono μ_dist fun draws ⟨j, hj⟩ => ⟨j, Finset.mem_univ j, hj⟩)
        (probEvent_mono μ_dist fun draws ⟨j, _, hj⟩ => ⟨j, hj⟩)
    calc probEvent μ_dist (fun draws => ∃ j : Fin M, bad_j j draws)
        ≤ ∑ j : Fin M, probEvent μ_dist (bad_j j) := hrew ▸ hbi
      _ ≤ ∑ _j : Fin M, (δ_p / (M : ℝ)) := Finset.sum_le_sum fun j _ => hper_j j
      _ = δ_p := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hMne]
  have hcomp := probEvent_compl μ_dist (fun draws => ∃ j : Fin M, bad_j j draws)
  have hgood_eq : probEvent μ_dist (fun draws => ∀ j : Fin M,
        let W_j := pauliRotProd Q θ h (j.val + 1) (M - 1 - j.val)
        |((K_p : ℝ)⁻¹ * ∑ q : Fin K_p,
            3 * prodFormulaPathSign Q θ h r j (draws j q) *
              σ.exp_val (liftFlagHerm (negYFlagOp (pauliHerm (prodFormulaPathPauli Q θ h r j (draws j q)))))) -
          σ.exp_val (liftFlagHerm (negYFlagOp (unitaryConjHerm W_j (pauliHerm (Q j)))))| ≤ η_p) =
      probEvent μ_dist (fun draws => ¬ ∃ j : Fin M, bad_j j draws) :=
    le_antisymm
      (probEvent_mono μ_dist fun draws h ⟨j, hj⟩ => not_lt.mpr (h j) hj)
      (probEvent_mono μ_dist fun draws h j => not_lt.mp fun hj => h ⟨j, hj⟩)
  rw [hgood_eq]; linarith

/-- **Operational 3-Stage Protocol with Post-Calibration Independent Classical Path Draws
    (`TwoStagePathGradProtocol`, Item 15):**
    1. Runs Stage 1 QPE calibration (`2 * k_med + 1` runs on `2^{m_bits}` grid) → outcome `runs`.
    2. Conditioned ONLY on `runs` (NEVER on `ψ`), draws classical random paths `draws ~ drawDistOf runs`.
    3. Conditioned ONLY on `(runs, draws)`, executes ONE `AdaptiveBatchProtocol` on `ampSuffixState`,
       returning final output `Out` (e.g., `Fin M → ℝ`).
    `runLaw` is the exact joint `probBind` over `(runs, draws, τ_stage2)`. -/
structure TwoStagePathGradProtocol (n : ℕ) (Out : Type) : Type 1 where
  m_bits : ℕ
  k_med : ℕ
  rOf : (Fin (2 * k_med + 1) → Fin (2 ^ m_bits)) → ℕ
  DrawType : (Fin (2 * k_med + 1) → Fin (2 ^ m_bits)) → Type
  instFinDraw : ∀ runs, Fintype (DrawType runs)
  instDecDraw : ∀ runs, DecidableEq (DrawType runs)
  drawDistOf : (runs : Fin (2 * k_med + 1) → Fin (2 ^ m_bits)) → ProbDistribution (DrawType runs)
  batchOf : (runs : Fin (2 * k_med + 1) → Fin (2 ^ m_bits)) → DrawType runs → ℕ
  liveQubitsOf : (runs : Fin (2 * k_med + 1) → Fin (2 ^ m_bits)) → DrawType runs → ℕ
  protOf : (runs : Fin (2 * k_med + 1) → Fin (2 ^ m_bits)) → (draws : DrawType runs) →
    AdaptiveBatchProtocol (QubitVec (n + 1)) Out (batchOf runs draws)

namespace TwoStagePathGradProtocol

attribute [instance] instFinDraw instDecDraw

abbrev CalRuns {n : ℕ} {Out : Type} (P : TwoStagePathGradProtocol n Out) : Type :=
  Fin (2 * P.k_med + 1) → Fin (2 ^ P.m_bits)

abbrev Transcript {n : ℕ} {Out : Type} (P : TwoStagePathGradProtocol n Out) : Type :=
  Σ (runs : P.CalRuns) (draws : P.DrawType runs), (P.protOf runs draws).Transcript

instance instFintypeTranscript {n : ℕ} {Out : Type} (P : TwoStagePathGradProtocol n Out) :
    Fintype P.Transcript :=
  inferInstanceAs (Fintype (Σ (runs : P.CalRuns) (draws : P.DrawType runs), (P.protOf runs draws).Transcript))

def calQueries {n : ℕ} {Out : Type} (P : TwoStagePathGradProtocol n Out) : ℕ :=
  4 * ((2 * P.k_med + 1) * (2 ^ P.m_bits - 1))

def totalQueries {n : ℕ} {Out : Type} (P : TwoStagePathGradProtocol n Out) (τ : P.Transcript) : ℕ :=
  P.calQueries + 4 * (2 * P.rOf τ.1 + 1) * AdaptiveBatchProtocol.transcriptCopies τ.2.2

def batchSize {n : ℕ} {Out : Type} (P : TwoStagePathGradProtocol n Out) (τ : P.Transcript) : ℕ :=
  P.batchOf τ.1 τ.2.1

def liveQubits {n : ℕ} {Out : Type} (P : TwoStagePathGradProtocol n Out) (τ : P.Transcript) : ℕ :=
  P.liveQubitsOf τ.1 τ.2.1

def output {n : ℕ} {Out : Type} (P : TwoStagePathGradProtocol n Out) (τ : P.Transcript) : Out :=
  AdaptiveBatchProtocol.transcriptOut τ.2.2

/-- Exact joint probability distribution over `(runs, draws, τ_stage2)` on input state `ψ`. -/
def runLaw {n a_H : ℕ} {ι Out : Type} [Fintype ι] [DecidableEq ι]
    (P : TwoStagePathGradProtocol n Out)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (p_suf : ProbDistribution ι) (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (ψ : Ket (QubitVec n)) : ProbDistribution P.Transcript :=
  probBindSigma
    (qpeCalDist U_H hU_H P.m_bits P.k_med ψ)
    (fun runs =>
      probBindSigma (P.drawDistOf runs) fun draws =>
        (P.protOf runs draws).transcriptLaw
          (AdaptiveBatchProtocol.iidSupply (ampSuffixState U_H hU_H p_suf V_suf hV_suf (P.rOf runs) ψ)))

/-- Zero-query constant early-return `TwoStagePathGradProtocol`. -/
def constZero (n lq : ℕ) {Out : Type} (out₀ : Out) : TwoStagePathGradProtocol n Out where
  m_bits := 0
  k_med := 0
  rOf := fun _ => 0
  DrawType := fun _ => Unit
  instFinDraw := fun _ => inferInstance
  instDecDraw := fun _ => inferInstance
  drawDistOf := fun _ => ProbDistribution.constant ()
  batchOf := fun _ _ => 0
  liveQubitsOf := fun _ _ => lq
  protOf := fun _ _ => AdaptiveBatchProtocol.halt out₀

lemma constZero_totalQueries (n lq : ℕ) {Out : Type} (out₀ : Out)
    (τ : (constZero n lq out₀).Transcript) : (constZero n lq out₀).totalQueries τ = 0 := by
  rcases τ with ⟨_, _, ⟨⟩⟩; rfl

lemma constZero_output (n lq : ℕ) {Out : Type} (out₀ : Out)
    (τ : (constZero n lq out₀).Transcript) : (constZero n lq out₀).output τ = out₀ := by
  rcases τ with ⟨_, _, ⟨⟩⟩; rfl

end TwoStagePathGradProtocol

/-- **Operational Randomized-Draw Trial-Copy Protocol (`RandDrawBatchProtocol`, Item 15):**
    Draws classical random paths `draws ~ drawDist` (state-independent), then executes ONE
    `AdaptiveBatchProtocol d Out B` conditioned on `draws` on i.i.d. trial copies of `ρ`. -/
structure RandDrawBatchProtocol (d Out : Type) [Fintype d] [DecidableEq d] (B : ℕ) : Type 1 where
  DrawType : Type
  instFinDraw : Fintype DrawType
  instDecDraw : DecidableEq DrawType
  drawDist : ProbDistribution DrawType
  protOf : DrawType → AdaptiveBatchProtocol d Out B

namespace RandDrawBatchProtocol

attribute [instance] instFinDraw instDecDraw

abbrev Transcript {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (P : RandDrawBatchProtocol d Out B) : Type :=
  Σ draws : P.DrawType, (P.protOf draws).Transcript

instance instFintypeTranscript {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (P : RandDrawBatchProtocol d Out B) : Fintype P.Transcript :=
  inferInstanceAs (Fintype (Σ draws : P.DrawType, (P.protOf draws).Transcript))

def transcriptCopies {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (P : RandDrawBatchProtocol d Out B) (τ : P.Transcript) : ℕ :=
  AdaptiveBatchProtocol.transcriptCopies τ.2

def output {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (P : RandDrawBatchProtocol d Out B) (τ : P.Transcript) : Out :=
  AdaptiveBatchProtocol.transcriptOut τ.2

def runLaw {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (P : RandDrawBatchProtocol d Out B) (ρ : MState d) : ProbDistribution P.Transcript :=
  probBindSigma P.drawDist fun draws =>
    (P.protOf draws).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)

end RandDrawBatchProtocol

end ProductFormulaRandomPaths

/-! ## Section 3 (Item 19 Core): Genuine 3-Axis Local Shadows, Median-of-Means & Costed Pullback -/

section LocalShadowsAndCostedPullback

/-- Genuine 3-axis single-qubit Pauli basis rotation `a : Fin 3` (`0 ↦ X`, `1 ↦ Y`, `2 ↦ Z`):
    rotates the eigenbasis of `P_a` to the computational `Z` basis (`R(a) P_a R(a)† = Z`). -/
def pauliAxisRot : Fin 3 → Matrix Qubit Qubit ℂ
  | ⟨0, _⟩ => hadamard1Mat
  | ⟨1, _⟩ => hadamard1Mat * sDagGate1Mat
  | ⟨2, _⟩ => 1

/-- Pauli-1 observable corresponding to axis `a : Fin 3` (`0 ↦ X`, `1 ↦ Y`, `2 ↦ Z`). -/
def pauli1OfAxis : Fin 3 → Pauli1
  | ⟨0, _⟩ => .X
  | ⟨1, _⟩ => .Y
  | ⟨2, _⟩ => .Z

lemma pauliAxisRot_unitary (a : Fin 3) : pauliAxisRot a ∈ Matrix.unitaryGroup Qubit ℂ := by
  have hH_h : hadamard1Matᴴ = hadamard1Mat := by
    ext x y; fin_cases x <;> fin_cases y <;> simp [hadamard1Mat, Matrix.conjTranspose_apply]
  have hS_h : sDagGate1Matᴴ = sGate1Mat := by
    ext x y; fin_cases x <;> fin_cases y <;> simp [sDagGate1Mat, sGate1Mat, Matrix.conjTranspose_apply]
  fin_cases a
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    change hadamard1Mat * hadamard1Matᴴ = 1
    rw [hH_h, hadamard1Mat_mul_self]
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    change (hadamard1Mat * sDagGate1Mat) * (hadamard1Mat * sDagGate1Mat)ᴴ = 1
    rw [Matrix.conjTranspose_mul, hH_h, hS_h]
    calc hadamard1Mat * sDagGate1Mat * (sGate1Mat * hadamard1Mat)
        = hadamard1Mat * (sDagGate1Mat * sGate1Mat) * hadamard1Mat := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [sDagGate1Mat_mul_sGate1Mat, Matrix.mul_one, hadamard1Mat_mul_self]
  · exact Submonoid.one_mem _

lemma pauliAxisRot_conj_Z (a : Fin 3) :
    (pauliAxisRot a)ᴴ * pauli1Mat .Z * pauliAxisRot a = pauli1Mat (pauli1OfAxis a) := by
  fin_cases a
  · exact pauliToZBasis_conj_Z .X (by decide)
  · exact pauliToZBasis_conj_Z .Y (by decide)
  · exact pauliToZBasis_conj_Z .Z (by decide)

/-- Tensor-product 3-axis Pauli basis rotation on `n` qubits for setting `u : Fin n → Fin 3`. -/
def localShadowRotMat {n : ℕ} (u : Fin n → Fin 3) : Matrix (QubitVec n) (QubitVec n) ℂ :=
  fun x y => ∏ q : Fin n, pauliAxisRot (u q) (x q) (y q)

lemma localShadowRotMat_unitary {n : ℕ} (u : Fin n → Fin 3) :
    localShadowRotMat u ∈ Matrix.unitaryGroup (QubitVec n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, localShadowRotMat, star_prod,
    ← Finset.prod_mul_distrib, Matrix.one_apply]
  rw [← Fintype.prod_sum fun q b => pauliAxisRot (u q) (x q) b * star (pauliAxisRot (u q) (y q) b)]
  have h1 : ∀ q : Fin n,
      (∑ b : Qubit, pauliAxisRot (u q) (x q) b * star (pauliAxisRot (u q) (y q) b)) =
        if x q = y q then 1 else 0 := fun q => by
    have hU := (Matrix.mem_unitaryGroup_iff).mp (pauliAxisRot_unitary (u q))
    rw [Matrix.star_eq_conjTranspose] at hU
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using congrFun₂ hU (x q) (y q)
  simp_rw [h1]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [ite_eq_right hxy]
    have hex : ∃ q : Fin n, x q ≠ y q := by by_contra hall; push Not at hall; exact hxy (funext hall)
    rcases hex with ⟨q, hq⟩
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq])

/-- Computational-basis POVM after applying `localShadowRotMat u` on `n` qubits. -/
def localShadowPOVM {n : ℕ} (u : Fin n → Fin 3) : POVM (QubitVec n) (QubitVec n) :=
  directUnitaryPOVM (localShadowRotMat u) (localShadowRotMat_unitary u) (stdBasisPOVM (QubitVec n))

/-- Compatibility predicate: setting `u : Fin n → Fin 3` matches `P : PauliString n` on all support qubits. -/
def axisMatchesPauli {n : ℕ} (u : Fin n → Fin 3) (P : PauliString n) : Bool :=
  decide (∀ q : Fin n, P q ≠ Pauli1.I → pauli1OfAxis (u q) = P q)

/-- Exact Born-rule expectation of `∏_{q ∈ supp(P)} (-1)^{o_q}` under `localShadowPOVM u` when `u` matches `P`:
    equals `ρ.exp_val (pauliHerm P)` for EVERY mixed state `ρ`! -/
private lemma povm_measure_apply_eq_exp_val {X d : Type} [Fintype X] [Fintype d] [DecidableEq d]
    (Λ : POVM X d) (ρ : MState d) (a : X) :
    ((Λ.measure ρ) a : ℝ) = ρ.exp_val (Λ.mats a) := by
  change ⟪Λ.mats a, ρ.M⟫ = ⟪ρ.M, Λ.mats a⟫
  exact real_inner_comm _ _

lemma localShadowPOVM_expect_eq {n : ℕ} (u : Fin n → Fin 3) (P : PauliString n)
    (hmatch : axisMatchesPauli u P = true) (ρ : MState (QubitVec n)) :
    probExpect ((localShadowPOVM u).measure ρ) (fun o => ∏ q ∈ pauliSupport P, qSign (o q)) =
      ρ.exp_val (pauliHerm P) := by
  have hm : ∀ q : Fin n, P q ≠ Pauli1.I → pauli1OfAxis (u q) = P q := by
    simpa [axisMatchesPauli] using hmatch
  -- First express `∑_o (∏_{q ∈ supp P} qSign (o q)) • |o⟩⟨o| = diagonal (∏_{q ∈ supp P} Z_{o_q, o_q})`.
  have hdiag : (localShadowRotMat u)ᴴ *
      Matrix.diagonal (fun o : QubitVec n => ((∏ q ∈ pauliSupport P, qSign (o q) : ℝ) : ℂ)) *
      localShadowRotMat u = pauliMat P := by
    have hd_prod : Matrix.diagonal (fun o : QubitVec n => ((∏ q ∈ pauliSupport P, qSign (o q) : ℝ) : ℂ)) =
        Matrix.of fun x y => ∏ q : Fin n, (if P q ≠ Pauli1.I then pauli1Mat .Z else 1) (x q) (y q) := by
      ext x y
      rw [Matrix.diagonal_apply, Matrix.of_apply]
      by_cases hxy : x = y
      · subst hxy; rw [ite_eq_left rfl, Complex.ofReal_prod]
        rw [← Finset.prod_subset (Finset.subset_univ (pauliSupport P))]
        · refine Finset.prod_congr rfl fun q hq => ?_
          have hne : P q ≠ Pauli1.I := (Finset.mem_filter.mp hq).2
          rw [ite_eq_left hne]
          generalize hxq : x q = a; fin_cases a <;> simp [qSign, pauli1Mat, Qubit.Z]
        · intro q _ hq
          have hI : P q = Pauli1.I := by
            by_contra hne; exact hq (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hne⟩)
          simp [hI]
      · rw [ite_eq_right hxy]
        have hex : ∃ q : Fin n, x q ≠ y q := by by_contra hall; push Not at hall; exact hxy (funext hall)
        rcases hex with ⟨q, hq⟩
        symm; refine Finset.prod_eq_zero (Finset.mem_univ q) ?_
        split_ifs
        · generalize hxq : x q = a at hq ⊢; generalize hyq : y q = b at hq ⊢
          fin_cases a <;> fin_cases b <;> simp_all [pauli1Mat, Qubit.Z]
        · simp [hq]
    have hU_dag : (localShadowRotMat u)ᴴ = Matrix.of fun x y => ∏ q : Fin n, (pauliAxisRot (u q))ᴴ (x q) (y q) := by
      ext x y; simp [localShadowRotMat, Matrix.conjTranspose_apply, star_prod]
    have hU_eq : localShadowRotMat u = Matrix.of fun x y => ∏ q : Fin n, pauliAxisRot (u q) (x q) (y q) := rfl
    rw [hU_dag, hd_prod, hU_eq, prodMat_mul, prodMat_mul]
    ext x y; unfold pauliMat; simp only [Matrix.of_apply]
    refine Finset.prod_congr rfl fun q _ => ?_
    by_cases hq : P q ≠ Pauli1.I
    · rw [ite_eq_left hq, pauliAxisRot_conj_Z (u q), hm q hq]
    · push Not at hq; rw [ite_eq_right (by simp [hq]), hq]
      have hU := (Matrix.mem_unitaryGroup_iff').mp (pauliAxisRot_unitary (u q))
      rw [Matrix.star_eq_conjTranspose] at hU
      have h2 : pauli1Mat .I = 1 := by ext a b; fin_cases a <;> fin_cases b <;> simp [pauli1Mat]
      rw [Matrix.mul_one, hU, h2]
  -- Evaluate `probExpect` directly via `MState.exp_val` linearity!
  unfold probExpect
  have hmeas : ∀ o : QubitVec n,
      (((localShadowPOVM u).measure ρ) o : ℝ) =
        ((ρ.m * ((localShadowRotMat u)ᴴ * ((stdBasisPOVM (QubitVec n)).mats o).mat * localShadowRotMat u)).trace).re := fun o => by
    rw [povm_measure_apply_eq_exp_val, MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex,
      MState.mat_M]
    rfl
  simp_rw [hmeas]
  have hsum_mat : ∑ o : QubitVec n,
      (((∏ q ∈ pauliSupport P, qSign (o q) : ℝ) : ℂ)) •
        ((localShadowRotMat u)ᴴ * ((stdBasisPOVM (QubitVec n)).mats o).mat * localShadowRotMat u) =
      pauliMat P := by
    rw [← hdiag]
    have hdiag_sum : Matrix.diagonal (fun o : QubitVec n => ((∏ q ∈ pauliSupport P, qSign (o q) : ℝ) : ℂ)) =
        ∑ o : QubitVec n, (((∏ q ∈ pauliSupport P, qSign (o q) : ℝ) : ℂ)) •
          ((stdBasisPOVM (QubitVec n)).mats o).mat := by
      ext x y
      simp only [Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single x]
      · have hstd : ((stdBasisPOVM (QubitVec n)).mats x).mat x y = if x = y then 1 else 0 := by
          unfold stdBasisPOVM; simp only [MState.mat_M, MState.pure_apply, stdBasisKet_apply]
          by_cases hxy : x = y
          · subst hxy; simp
          · simp [hxy, Ne.symm hxy]
        rw [hstd]; by_cases hxy : x = y <;> simp [hxy]
      · intro o _ ho
        have hstd : ((stdBasisPOVM (QubitVec n)).mats o).mat x y = 0 := by
          unfold stdBasisPOVM; simp only [MState.mat_M, MState.pure_apply, stdBasisKet_apply]
          rw [ite_eq_right (Ne.symm ho), zero_mul]
        rw [hstd, mul_zero]
      · intro h; exact absurd (Finset.mem_univ x) h
    rw [hdiag_sum, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun o _ => by simp only [Matrix.mul_smul, Matrix.smul_mul]
  change ∑ o : QubitVec n, ((ρ.m * ((localShadowRotMat u)ᴴ * ((stdBasisPOVM (QubitVec n)).mats o).mat *
      localShadowRotMat u)).trace).re * (∏ q ∈ pauliSupport P, qSign (o q)) = _
  have hre : ∀ o : QubitVec n,
      ((ρ.m * ((localShadowRotMat u)ᴴ * ((stdBasisPOVM (QubitVec n)).mats o).mat *
        localShadowRotMat u)).trace).re * (∏ q ∈ pauliSupport P, qSign (o q)) =
      ((ρ.m * ((((∏ q ∈ pauliSupport P, qSign (o q) : ℝ) : ℂ)) •
        ((localShadowRotMat u)ᴴ * ((stdBasisPOVM (QubitVec n)).mats o).mat *
          localShadowRotMat u))).trace).re := fun o => by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, mul_comm]
  simp_rw [hre]
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, hsum_mat]
  rw [MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex, MState.mat_M, pauliHerm_mat]

/-- Uniform 3-axis Pauli setting distribution on `n` qubits (`(1/3)^n`). -/
def uniformAxisDist (n : ℕ) : ProbDistribution (Fin n → Fin 3) :=
  probProdPi fun _ : Fin n => ProbDistribution.uniform (α := Fin 3)

lemma probEvent_axisMatchesPauli {n : ℕ} (P : PauliString n) :
    probEvent (uniformAxisDist n) (fun u => axisMatchesPauli u P = true) =
      ((3 : ℝ) ^ pauliWeight P)⁻¹ := by
  have hcard : (Finset.univ.filter (fun u : Fin n → Fin 3 => axisMatchesPauli u P = true)).card =
      3 ^ (n - pauliWeight P) := by
    let S := pauliSupport P
    let e : ((S → Fin 3) × ({q : Fin n // q ∉ S} → Fin 3)) ≃ (Fin n → Fin 3) :=
      { toFun := fun p q => if hq : q ∈ S then p.1 ⟨q, hq⟩ else p.2 ⟨q, hq⟩
        invFun := fun u => (fun q => u q.1, fun q => u q.1)
        left_inv := fun ⟨f, g⟩ => Prod.ext (funext fun ⟨q, hq⟩ => by simp [hq]) (funext fun ⟨q, hq⟩ => by simp [hq])
        right_inv := fun u => funext fun q => by by_cases hq : q ∈ S <;> simp [hq] }
    let targetF : S → Fin 3 := fun ⟨q, hq⟩ =>
      match P q with | .X => 0 | .Y => 1 | .Z => 2 | .I => 0
    have hmatch_iff : ∀ (f : S → Fin 3) (g : {q : Fin n // q ∉ S} → Fin 3),
        axisMatchesPauli (e (f, g)) P = true ↔ f = targetF := fun f g => by
      simp only [axisMatchesPauli, decide_eq_true_eq]
      constructor
      · intro h; funext ⟨q, hq⟩
        have hne : P q ≠ Pauli1.I := (Finset.mem_filter.mp hq).2
        have hq' := h q hne
        have heq : e (f, g) q = f ⟨q, hq⟩ := by simp [e, hq]
        rw [heq] at hq'
        dsimp only [targetF]
        generalize hf : f ⟨q, hq⟩ = c₀ at hq' ⊢
        cases hPq : P q with
        | I => exact absurd hPq hne
        | X => rw [hPq] at hq'; fin_cases c₀ <;> simp_all [pauli1OfAxis]
        | Y => rw [hPq] at hq'; fin_cases c₀ <;> simp_all [pauli1OfAxis]
        | Z => rw [hPq] at hq'; fin_cases c₀ <;> simp_all [pauli1OfAxis]
      · intro hf q hne; subst hf
        have hq : q ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hne⟩
        have heq : e (targetF, g) q = targetF ⟨q, hq⟩ := by simp [e, hq]
        rw [heq]; dsimp only [targetF]
        cases hPq : P q
        · exact absurd hPq hne
        · simp [pauli1OfAxis]
        · simp [pauli1OfAxis]
        · simp [pauli1OfAxis]
    have hcard_eq : (Finset.univ.filter (fun u : Fin n → Fin 3 => axisMatchesPauli u P = true)).card =
        (Finset.univ.filter (fun p : (S → Fin 3) × ({q : Fin n // q ∉ S} → Fin 3) => p.1 = targetF)).card := by
      refine Finset.card_bij (fun u _ => e.symm u) (fun u hu => ?_)
        (fun u₁ _ u₂ _ h => e.symm.injective h) (fun p hp => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        have := (hmatch_iff (e.symm u).1 (e.symm u).2).mp (by simpa [e.apply_symm_apply] using hu)
        exact this
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact ⟨e p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmatch_iff p.1 p.2).mpr hp⟩, e.symm_apply_apply p⟩
    rw [hcard_eq]
    have hfilt : (Finset.univ.filter (fun p : (S → Fin 3) × ({q : Fin n // q ∉ S} → Fin 3) => p.1 = targetF)) =
        ({targetF} : Finset (S → Fin 3)) ×ˢ (Finset.univ : Finset ({q : Fin n // q ∉ S} → Fin 3)) := by
      ext ⟨f, g⟩; simp [eq_comm]
    rw [hfilt, Finset.card_product, Finset.card_singleton, one_mul, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]; rfl
  unfold probEvent
  have hval : ∀ u : Fin n → Fin 3, (uniformAxisDist n u : ℝ) = ((3 : ℝ) ^ n)⁻¹ := fun u => by
    unfold uniformAxisDist
    change ∏ _q : Fin n, (ProbDistribution.uniform (α := Fin 3) (u _q) : ℝ) = _
    have h1 : ∀ a : Fin 3, (ProbDistribution.uniform (α := Fin 3) a : ℝ) = (3 : ℝ)⁻¹ := fun _ => by
      simp [ProbDistribution.uniform]
    simp_rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
  simp_rw [hval, Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hle : pauliWeight P ≤ n := pauliWeight_le_n P
  have hpow : (3 : ℝ) ^ n = (3 : ℝ) ^ (n - pauliWeight P) * (3 : ℝ) ^ pauliWeight P := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hpow, mul_inv]
  have hne : (3 : ℝ) ^ (n - pauliWeight P) ≠ 0 := by positivity
  field_simp [hne]

/-- Single-copy shifted 3-axis local-shadow POVM on ONE trial copy of ANY mixed state `ρ`:
    draws `(b, l) ~ revShiftJointDist c hlam` and independent uniform `u : Fin n → Fin 3`,
    applies `revShiftUnit (c l) (P_H l) b` and measures in the 3-axis Pauli basis `u`. -/
def localShadowSingleShotPOVM {n T_H : ℕ} (c : Fin T_H → ℝ) (P_H : Fin T_H → PauliString n)
    (hlam : 0 < ∑ l : Fin T_H, |c l|) :
    POVM ((Bool × Fin T_H) × (Fin n → Fin 3) × QubitVec n) (QubitVec n) where
  mats := fun ⟨bl, u, o⟩ =>
    let p_bl : ℝ := (revShiftJointDist c hlam bl : ℝ)
    let p_u : ℝ := (uniformAxisDist n u : ℝ)
    let U := revShiftUnit (c bl.2) (P_H bl.2) bl.1
    (p_bl * p_u) • unitaryConjHerm Uᴴ ((localShadowPOVM u).mats o)
  nonneg := fun ⟨bl, u, o⟩ => by
    have hp : 0 ≤ (revShiftJointDist c hlam bl : ℝ) * (uniformAxisDist n u : ℝ) :=
      mul_nonneg (prob_nonneg _ _) (prob_nonneg _ _)
    rw [HermitianMat.zero_le_iff, HermitianMat.mat_smul]
    refine Matrix.PosSemidef.smul ?_ hp
    rw [unitaryConjHerm_mat, Matrix.conjTranspose_conjTranspose]
    exact (HermitianMat.zero_le_iff.mp ((localShadowPOVM u).nonneg o)).conjTranspose_mul_mul_same _
  normalized := by
    apply HermitianMat.ext_iff.mpr
    rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one, Fintype.sum_prod_type]
    have hinner : ∀ bl : Bool × Fin T_H,
        ∑ p : (Fin n → Fin 3) × QubitVec n,
          (((revShiftJointDist c hlam bl : ℝ) * (uniformAxisDist n p.1 : ℝ)) •
            unitaryConjHerm (revShiftUnit (c bl.2) (P_H bl.2) bl.1)ᴴ ((localShadowPOVM p.1).mats p.2)).mat =
        ((revShiftJointDist c hlam bl : ℝ) : ℂ) • (1 : Matrix (QubitVec n) (QubitVec n) ℂ) := by
      intro bl
      rw [Fintype.sum_prod_type]
      have hinner_u : ∀ u : Fin n → Fin 3,
          ∑ o : QubitVec n,
            (((revShiftJointDist c hlam bl : ℝ) * (uniformAxisDist n u : ℝ)) •
              unitaryConjHerm (revShiftUnit (c bl.2) (P_H bl.2) bl.1)ᴴ ((localShadowPOVM u).mats o)).mat =
          (((revShiftJointDist c hlam bl : ℝ) * (uniformAxisDist n u : ℝ) : ℝ) : ℂ) •
            (1 : Matrix (QubitVec n) (QubitVec n) ℂ) := fun u => by
        have hsum_o : ∑ o : QubitVec n, ((localShadowPOVM u).mats o).mat = 1 := by
          have hn := congrArg HermitianMat.mat (localShadowPOVM u).normalized
          rwa [HermitianMat.mat_finset_sum, HermitianMat.mat_one] at hn
        have hU := (Matrix.mem_unitaryGroup_iff').mp (revShiftUnit_mem_unitary (c bl.2) (P_H bl.2) bl.1)
        rw [Matrix.star_eq_conjTranspose] at hU
        have hterm : ∀ o : QubitVec n,
            (((revShiftJointDist c hlam bl : ℝ) * (uniformAxisDist n u : ℝ)) •
              unitaryConjHerm (revShiftUnit (c bl.2) (P_H bl.2) bl.1)ᴴ ((localShadowPOVM u).mats o)).mat =
            (((revShiftJointDist c hlam bl : ℝ) * (uniformAxisDist n u : ℝ) : ℝ) : ℂ) •
              ((revShiftUnit (c bl.2) (P_H bl.2) bl.1)ᴴ * ((localShadowPOVM u).mats o).mat *
                revShiftUnit (c bl.2) (P_H bl.2) bl.1) := fun o => by
          rw [HermitianMat.mat_smul, unitaryConjHerm_mat, Matrix.conjTranspose_conjTranspose]; rfl
        simp_rw [hterm]
        rw [← Finset.smul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, hsum_o, Matrix.mul_one, hU]
      simp_rw [hinner_u]
      have hpull_u : ∑ u : Fin n → Fin 3,
          (((revShiftJointDist c hlam bl : ℝ) * (uniformAxisDist n u : ℝ) : ℝ) : ℂ) •
            (1 : Matrix (QubitVec n) (QubitVec n) ℂ) =
          ((revShiftJointDist c hlam bl : ℝ) : ℂ) •
            ((∑ u : Fin n → Fin 3, ((uniformAxisDist n u : ℝ) : ℂ)) •
              (1 : Matrix (QubitVec n) (QubitVec n) ℂ)) := by
        rw [Finset.sum_smul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun u _ => by rw [Complex.ofReal_mul, smul_smul]
      rw [hpull_u]
      have hnorm_u : ∑ u : Fin n → Fin 3, ((uniformAxisDist n u : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_sum]; exact_mod_cast (uniformAxisDist n).normalized
      rw [hnorm_u, one_smul]
    simp_rw [hinner, ← Finset.sum_smul]
    have hnorm_bl : ∑ bl : Bool × Fin T_H, ((revShiftJointDist c hlam bl : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_sum]; exact_mod_cast (revShiftJointDist c hlam).normalized
    rw [hnorm_bl, one_smul]

/-- Classical 3-axis local-shadow estimator on a single shifted shot `(bl, u, o)` for Pauli word `Q`:
    `3^{wt(Q)} * WUP.LowerBounds.boolSign(b) * ∏_{q ∈ supp(Q)} (-1)^{o_q}` if `axisMatchesPauli u Q`, else `0`. -/
def localShadowEst {n T_H : ℕ} (Q : PauliString n)
    (shot : (Bool × Fin T_H) × (Fin n → Fin 3) × QubitVec n) : ℝ :=
  if axisMatchesPauli shot.2.1 Q then
    (3 : ℝ) ^ pauliWeight Q * WUP.LowerBounds.boolSign shot.1.1 * ∏ q ∈ pauliSupport Q, qSign (shot.2.2 q)
  else 0

lemma localShadowSingleShotPOVM_measure_eq {n T_H : ℕ} (c : Fin T_H → ℝ) (P_H : Fin T_H → PauliString n)
    (hlam : 0 < ∑ l : Fin T_H, |c l|) (ρ : MState (QubitVec n))
    (bl : Bool × Fin T_H) (u : Fin n → Fin 3) (o : QubitVec n) :
    ((localShadowSingleShotPOVM c P_H hlam).measure ρ (bl, u, o) : ℝ) =
      (revShiftJointDist c hlam bl : ℝ) * (uniformAxisDist n u : ℝ) *
        ((localShadowPOVM u).measure (unitaryConjState (revShiftUnit (c bl.2) (P_H bl.2) bl.1)
          (revShiftUnit_mem_unitary _ _ _) ρ) o : ℝ) := by
  rw [povm_measure_apply_eq_exp_val, povm_measure_apply_eq_exp_val]
  dsimp only [localShadowSingleShotPOVM]
  rw [MState.exp_val_smul]
  congr 1
  rw [MState.exp_val, MState.exp_val, HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace,
    RCLike.re_to_complex, RCLike.re_to_complex, MState.mat_M, MState.mat_M, unitaryConjState_m,
    unitaryConjHerm_mat, Matrix.conjTranspose_conjTranspose]
  congr 1
  calc (ρ.m * ((revShiftUnit (c bl.2) (P_H bl.2) bl.1)ᴴ * ((localShadowPOVM u).mats o).mat *
        revShiftUnit (c bl.2) (P_H bl.2) bl.1)).trace
      = ((ρ.m * (revShiftUnit (c bl.2) (P_H bl.2) bl.1)ᴴ) *
          (((localShadowPOVM u).mats o).mat * revShiftUnit (c bl.2) (P_H bl.2) bl.1)).trace := by
            simp only [Matrix.mul_assoc]
    _ = ((((localShadowPOVM u).mats o).mat * revShiftUnit (c bl.2) (P_H bl.2) bl.1) *
          (ρ.m * (revShiftUnit (c bl.2) (P_H bl.2) bl.1)ᴴ)).trace := Matrix.trace_mul_comm _ _
    _ = (((localShadowPOVM u).mats o).mat *
          (revShiftUnit (c bl.2) (P_H bl.2) bl.1 * ρ.m * (revShiftUnit (c bl.2) (P_H bl.2) bl.1)ᴴ)).trace := by
            simp only [Matrix.mul_assoc]
    _ = ((revShiftUnit (c bl.2) (P_H bl.2) bl.1 * ρ.m * (revShiftUnit (c bl.2) (P_H bl.2) bl.1)ᴴ) *
          ((localShadowPOVM u).mats o).mat).trace := Matrix.trace_mul_comm _ _

/-- **Exact Unbiasedness of 3-Axis Local-Shadow Gradient Estimator (`sec_applications.tex:132–136`):**
    For ANY mixed state `ρ`, ANY (possibly non-local) Pauli Hamiltonian `H = h0 • 1 + ∑ c_l P_l`,
    and ANY Pauli word `Q` (including `Z`-supported words!),
    `E[localShadowEst Q] = gradDir H ρ (pauliHerm Q) / lamH`! -/
theorem localShadowEst_expect_eq {n T_H : ℕ} (h0 : ℝ) (c : Fin T_H → ℝ) (P_H : Fin T_H → PauliString n)
    (hlam : 0 < ∑ l : Fin T_H, |c l|) (ρ : MState (QubitVec n)) (Q : PauliString n) :
    let H : HermitianMat (QubitVec n) ℂ := h0 • (1 : HermitianMat (QubitVec n) ℂ) +
      ∑ l : Fin T_H, c l • pauliHerm (P_H l)
    let lamH : ℝ := ∑ l : Fin T_H, |c l|
    probExpect ((localShadowSingleShotPOVM c P_H hlam).measure ρ) (localShadowEst Q) =
      gradDir H ρ (pauliHerm Q) / lamH := by
  intro H lamH
  unfold probExpect
  rw [Fintype.sum_prod_type]
  have hinner_bl : ∀ bl : Bool × Fin T_H,
      ∑ p : (Fin n → Fin 3) × QubitVec n,
        ((localShadowSingleShotPOVM c P_H hlam).measure ρ (bl, p) : ℝ) * localShadowEst Q (bl, p) =
      (revShiftJointDist c hlam bl : ℝ) * WUP.LowerBounds.boolSign bl.1 *
        (unitaryConjState (revShiftUnit (c bl.2) (P_H bl.2) bl.1)
          (revShiftUnit_mem_unitary _ _ _) ρ).exp_val (pauliHerm Q) := by
    intro bl
    rw [Fintype.sum_prod_type]
    let ρ_bl := unitaryConjState (revShiftUnit (c bl.2) (P_H bl.2) bl.1) (revShiftUnit_mem_unitary _ _ _) ρ
    have hinner_u : ∀ u : Fin n → Fin 3,
        ∑ o : QubitVec n,
          ((localShadowSingleShotPOVM c P_H hlam).measure ρ (bl, u, o) : ℝ) * localShadowEst Q (bl, u, o) =
        if axisMatchesPauli u Q then
          (revShiftJointDist c hlam bl : ℝ) * (uniformAxisDist n u : ℝ) *
            ((3 : ℝ) ^ pauliWeight Q * WUP.LowerBounds.boolSign bl.1 * ρ_bl.exp_val (pauliHerm Q))
        else 0 := fun u => by
      by_cases hm : axisMatchesPauli u Q = true
      · simp only [hm, ↓reduceIte, localShadowEst, localShadowSingleShotPOVM_measure_eq]
        have hpull : ∑ o : QubitVec n,
            (revShiftJointDist c hlam bl : ℝ) * (uniformAxisDist n u : ℝ) *
              (((localShadowPOVM u).measure ρ_bl o : ℝ)) *
              ((3 : ℝ) ^ pauliWeight Q * WUP.LowerBounds.boolSign bl.1 * ∏ q ∈ pauliSupport Q, qSign (o q)) =
            (revShiftJointDist c hlam bl : ℝ) * (uniformAxisDist n u : ℝ) *
              ((3 : ℝ) ^ pauliWeight Q * WUP.LowerBounds.boolSign bl.1) *
              probExpect ((localShadowPOVM u).measure ρ_bl) (fun o => ∏ q ∈ pauliSupport Q, qSign (o q)) := by
          unfold probExpect; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun o _ => by ring
        rw [hpull, localShadowPOVM_expect_eq u Q hm ρ_bl]; ring
      · simp only [hm, Bool.false_eq_true, ↓reduceIte, localShadowEst, mul_zero, Finset.sum_const_zero]
    simp_rw [hinner_u]
    rw [← Finset.sum_filter]
    have hpull : ∑ u ∈ Finset.univ.filter (fun u : Fin n → Fin 3 => axisMatchesPauli u Q = true),
          (revShiftJointDist c hlam bl : ℝ) * (uniformAxisDist n u : ℝ) *
            ((3 : ℝ) ^ pauliWeight Q * WUP.LowerBounds.boolSign bl.1 * ρ_bl.exp_val (pauliHerm Q)) =
        probEvent (uniformAxisDist n) (fun u => axisMatchesPauli u Q = true) *
          ((revShiftJointDist c hlam bl : ℝ) * ((3 : ℝ) ^ pauliWeight Q * WUP.LowerBounds.boolSign bl.1 * ρ_bl.exp_val (pauliHerm Q))) := by
      unfold probEvent; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => by ring
    rw [hpull, probEvent_axisMatchesPauli Q]
    have h3ne : (3 : ℝ) ^ pauliWeight Q ≠ 0 := by positivity
    field_simp [h3ne]; rfl
  simp_rw [hinner_bl]
  -- Evaluate the reversed-shift average via `direct_reverse_shift_identity`!
  have hrev1 := (direct_reverse_shift_identity h0 c P_H hlam ρ).1
  rw [Fintype.sum_prod_type]
  have hhalf : ∀ b : Bool, ∑ l : Fin T_H,
      (revShiftJointDist c hlam (b, l) : ℝ) * WUP.LowerBounds.boolSign b *
        (unitaryConjState (revShiftUnit (c l) (P_H l) b) (revShiftUnit_mem_unitary _ _ _) ρ).exp_val (pauliHerm Q) =
      (1 / 2 : ℝ) * WUP.LowerBounds.boolSign b * (revShiftRho c P_H hlam ρ b).exp_val (pauliHerm Q) := fun b => by
    unfold revShiftRho revShiftJointDist
    have hexp : (mixMState (revShiftDist c hlam)
          (fun l => unitaryConjState (revShiftUnit (c l) (P_H l) b) (revShiftUnit_mem_unitary _ _ _) ρ)).exp_val
          (pauliHerm Q) =
        ∑ l : Fin T_H, (revShiftDist c hlam l : ℝ) *
          (unitaryConjState (revShiftUnit (c l) (P_H l) b) (revShiftUnit_mem_unitary _ _ _) ρ).exp_val (pauliHerm Q) := by
      rw [MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex, MState.mat_M,
        mixMState_m, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      rfl
    rw [hexp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hp : (probBind (ProbDistribution.uniform (α := Bool)) (fun _ => revShiftDist c hlam) (b, l) : ℝ) =
        (1 / 2 : ℝ) * (revShiftDist c hlam l : ℝ) := by
      rw [probBind_apply]
      have hu : (ProbDistribution.uniform (α := Bool) b : ℝ) = 1 / 2 := by
        simp [ProbDistribution.uniform]; rfl
      rw [hu]
    rw [hp]; ring
  simp_rw [hhalf, Fintype.sum_bool]
  have hdiff : (1 / 2 : ℝ) * ((revShiftRho c P_H hlam ρ true).exp_val (pauliHerm Q) -
      (revShiftRho c P_H hlam ρ false).exp_val (pauliHerm Q)) =
    gradDir H ρ (pauliHerm Q) / lamH := by
    rw [gradDir_eq_inner_gradCommOp, hrev1]
    rw [HermitianMat.inner_eq_re_trace, RCLike.re_to_complex, HermitianMat.mat_smul,
      HermitianMat.mat_sub, MState.mat_M, MState.mat_M, Matrix.mul_smul, Matrix.trace_smul,
      Complex.smul_re, smul_eq_mul, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re,
      Matrix.trace_mul_comm (pauliHerm Q).mat, Matrix.trace_mul_comm (pauliHerm Q).mat]
    have h1 : ((revShiftRho c P_H hlam ρ true).m * (pauliHerm Q).mat).trace.re =
        (revShiftRho c P_H hlam ρ true).exp_val (pauliHerm Q) := by
      rw [MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex, MState.mat_M]
    have h2 : ((revShiftRho c P_H hlam ρ false).m * (pauliHerm Q).mat).trace.re =
        (revShiftRho c P_H hlam ρ false).exp_val (pauliHerm Q) := by
      rw [MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex, MState.mat_M]
    rw [h1, h2]
    have hlne : lamH ≠ 0 := hlam.ne'
    dsimp only [lamH] at hlne ⊢
    field_simp [hlne]
  rw [← hdiff]
  simp only [WUP.LowerBounds.boolSign, ↓reduceIte, Bool.false_eq_true]
  ring

/-- **Exact Second Moment `E[(localShadowEst Q)²] = 3^{wt(Q)} ≤ 3^w` (`sec_applications.tex:134–136`):**
    Yields linear `3^w` scaling (NOT `9^w`!) via Chebyshev + median-of-means! -/
theorem localShadowEst_sq_expect_eq {n T_H : ℕ} (c : Fin T_H → ℝ) (P_H : Fin T_H → PauliString n)
    (hlam : 0 < ∑ l : Fin T_H, |c l|) (ρ : MState (QubitVec n)) (Q : PauliString n) :
    probExpect ((localShadowSingleShotPOVM c P_H hlam).measure ρ) (fun s => (localShadowEst Q s) ^ 2) =
      (3 : ℝ) ^ pauliWeight Q := by
  unfold probExpect
  rw [Fintype.sum_prod_type]
  have hinner_bl : ∀ bl : Bool × Fin T_H,
      ∑ p : (Fin n → Fin 3) × QubitVec n,
        ((localShadowSingleShotPOVM c P_H hlam).measure ρ (bl, p) : ℝ) * (localShadowEst Q (bl, p)) ^ 2 =
      (revShiftJointDist c hlam bl : ℝ) * (3 : ℝ) ^ pauliWeight Q := by
    intro bl
    rw [Fintype.sum_prod_type]
    let ρ_bl := unitaryConjState (revShiftUnit (c bl.2) (P_H bl.2) bl.1) (revShiftUnit_mem_unitary _ _ _) ρ
    have hinner_u : ∀ u : Fin n → Fin 3,
        ∑ o : QubitVec n,
          ((localShadowSingleShotPOVM c P_H hlam).measure ρ (bl, u, o) : ℝ) * (localShadowEst Q (bl, u, o)) ^ 2 =
        if axisMatchesPauli u Q then
          (revShiftJointDist c hlam bl : ℝ) * (uniformAxisDist n u : ℝ) * ((3 : ℝ) ^ pauliWeight Q) ^ 2
        else 0 := fun u => by
      by_cases hm : axisMatchesPauli u Q = true
      · simp only [hm, ↓reduceIte, localShadowEst, localShadowSingleShotPOVM_measure_eq]
        have hsq1 : ∀ o : QubitVec n,
            ((3 : ℝ) ^ pauliWeight Q * WUP.LowerBounds.boolSign bl.1 * ∏ q ∈ pauliSupport Q, qSign (o q)) ^ 2 =
            ((3 : ℝ) ^ pauliWeight Q) ^ 2 := fun o => by
          rw [mul_pow, mul_pow, show (WUP.LowerBounds.boolSign bl.1) ^ 2 = 1 by cases bl.1 <;> simp [WUP.LowerBounds.boolSign],
            ← Finset.prod_pow, Finset.prod_eq_one (fun q _ => qSign_sq (o q))]; ring
        simp_rw [hsq1]
        have hpull : ∑ o : QubitVec n,
            (revShiftJointDist c hlam bl : ℝ) * (uniformAxisDist n u : ℝ) *
              (((localShadowPOVM u).measure ρ_bl o : ℝ)) * ((3 : ℝ) ^ pauliWeight Q) ^ 2 =
            (revShiftJointDist c hlam bl : ℝ) * (uniformAxisDist n u : ℝ) * ((3 : ℝ) ^ pauliWeight Q) ^ 2 *
              ∑ o : QubitVec n, (((localShadowPOVM u).measure ρ_bl o : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun o _ => by ring
        rw [hpull, show ∑ o : QubitVec n, (((localShadowPOVM u).measure ρ_bl o : ℝ)) = 1 from
          by exact_mod_cast ((localShadowPOVM u).measure ρ_bl).normalized, mul_one]
      · simp only [hm, Bool.false_eq_true, ↓reduceIte, localShadowEst, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, mul_zero, Finset.sum_const_zero]
    simp_rw [hinner_u, ← Finset.sum_filter]
    have hpull : ∑ u ∈ Finset.univ.filter (fun u : Fin n → Fin 3 => axisMatchesPauli u Q = true),
          (revShiftJointDist c hlam bl : ℝ) * (uniformAxisDist n u : ℝ) * ((3 : ℝ) ^ pauliWeight Q) ^ 2 =
        probEvent (uniformAxisDist n) (fun u => axisMatchesPauli u Q = true) *
          ((revShiftJointDist c hlam bl : ℝ) * ((3 : ℝ) ^ pauliWeight Q) ^ 2) := by
      unfold probEvent; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ => by ring
    rw [hpull, probEvent_axisMatchesPauli Q]
    have h3ne : (3 : ℝ) ^ pauliWeight Q ≠ 0 := by positivity
    field_simp [h3ne]
  simp_rw [hinner_bl, ← Finset.sum_mul]
  rw [show ∑ bl : Bool × Fin T_H, (revShiftJointDist c hlam bl : ℝ) = 1 from
    by exact_mod_cast (revShiftJointDist c hlam).normalized, one_mul]

/-! ### Elementary Chebyshev + Median-of-Means Concentration (`O(v / η² * log(1 / δ))`) -/

/-- Chebyshev tail for the empirical average of `S` i.i.d. draws of a random variable `f`
    with second moment `E[f²] ≤ v`: `Pr[|avg - μ| > η] ≤ v / (S * η²)`. -/
theorem chebyshev_avg_tail {α : Type} [Fintype α] [DecidableEq α] (p : ProbDistribution α) (f : α → ℝ)
    {v η : ℝ} (hS : 0 < S) (hη : 0 < η) (hsq : probExpect p (fun x => (f x) ^ 2) ≤ v) :
    let μ := probExpect p f
    probEvent (probProdPi fun _ : Fin S => p) (fun xs =>
      η < |((S : ℝ)⁻¹ * ∑ t : Fin S, f (xs t)) - μ|) ≤ v / ((S : ℝ) * η ^ 2) := by
  intro μ
  have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  let g : α → ℝ := fun x => f x - μ
  have hg_mean : probExpect p g = 0 := by
    dsimp only [g]; rw [probExpect_sub, probExpect_const]; linarith
  have hg_sq : probExpect p (fun x => (g x) ^ 2) ≤ v := by
    have h1 : probExpect p (fun x => (g x) ^ 2) = probExpect p (fun x => (f x) ^ 2) - μ ^ 2 := by
      have hexp : ∀ x, (g x) ^ 2 = (f x) ^ 2 - 2 * μ * f x + μ ^ 2 := fun x => by dsimp only [g]; ring
      simp_rw [hexp, probExpect_add, probExpect_sub, probExpect_smul, probExpect_const]
      dsimp only [μ]; ring
    nlinarith [sq_nonneg μ]
  -- Exact variance of sum of `S` i.i.d. zero-mean variables: `E[(∑ g(x_t))²] = S * E[g²]`.
  have hsum_sq : probExpect (probProdPi fun _ : Fin S => p) (fun xs => (∑ t : Fin S, g (xs t)) ^ 2) =
      (S : ℝ) * probExpect p (fun x => (g x) ^ 2) := by
    have hsq_exp : ∀ xs : Fin S → α,
        (∑ t : Fin S, g (xs t)) ^ 2 = ∑ t₁ : Fin S, ∑ t₂ : Fin S, g (xs t₁) * g (xs t₂) := fun xs => by
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun t₁ _ => Finset.mul_sum ..
    have hexp_sum : ∀ {ι : Type} [Fintype ι] (F : ι → (Fin S → α) → ℝ),
        probExpect (probProdPi fun _ : Fin S => p) (fun xs => ∑ i : ι, F i xs) =
          ∑ i : ι, probExpect (probProdPi fun _ : Fin S => p) (F i) := fun F => by
      unfold probExpect
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    simp_rw [hsq_exp]
    rw [hexp_sum]
    have hsum2 : ∑ t₁ : Fin S, probExpect (probProdPi fun _ : Fin S => p) (fun xs => ∑ t₂ : Fin S, g (xs t₁) * g (xs t₂)) =
        ∑ t₁ : Fin S, ∑ t₂ : Fin S, probExpect (probProdPi fun _ : Fin S => p) (fun xs => g (xs t₁) * g (xs t₂)) :=
      Finset.sum_congr rfl fun t₁ _ => hexp_sum (fun t₂ xs => g (xs t₁) * g (xs t₂))
    rw [hsum2]
    have hcross : ∀ t₁ t₂ : Fin S,
        probExpect (probProdPi fun _ : Fin S => p) (fun xs => g (xs t₁) * g (xs t₂)) =
          if t₁ = t₂ then probExpect p (fun x => (g x) ^ 2) else 0 := by
      intro t₁ t₂
      by_cases h12 : t₁ = t₂
      · subst h12; simp only [↓reduceIte]
        have hmap := probMap_probProdPi_eval (fun _ : Fin S => p) t₁
        have heq : probExpect (probProdPi fun _ : Fin S => p) (fun xs => g (xs t₁) * g (xs t₁)) =
            probExpect (probMap (fun xs : Fin S → α => xs t₁) (probProdPi fun _ : Fin S => p))
              (fun x => (g x) ^ 2) := by
          rw [probExpect_map]; congr 1; funext xs; ring
        rw [heq, hmap]
      · simp only [h12, ↓reduceIte]
        -- Peel coordinate `t₁` from `probProdPi`:
        let e : (α × ({t : Fin S // t ≠ t₁} → α)) ≃ (Fin S → α) :=
          { toFun := fun q t => if ht : t = t₁ then q.1 else q.2 ⟨t, ht⟩
            invFun := fun xs => (xs t₁, fun t => xs t.1)
            left_inv := fun ⟨a, r⟩ => Prod.ext (by simp) (funext fun ⟨t, ht⟩ => by simp [ht])
            right_inv := fun xs => funext fun t => by by_cases ht : t = t₁ <;> simp [ht] }
        unfold probExpect
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        have hprod_val : ∀ (a : α) (r : {t : Fin S // t ≠ t₁} → α),
            (probProdPi (fun _ : Fin S => p) (e (a, r)) : ℝ) =
              (p a : ℝ) * ∏ t : {t : Fin S // t ≠ t₁}, (p (r t) : ℝ) := fun a r => by
          change ∏ t : Fin S, (p (e (a, r) t) : ℝ) = _
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t₁)]
          congr 1
          · simp [e]
          · refine Finset.prod_bij (fun t ht => ⟨t, (Finset.mem_erase.mp ht).1⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => by simpa using congrArg Subtype.val h)
              (fun ⟨t, ht⟩ _ => ⟨t, Finset.mem_erase.mpr ⟨ht, Finset.mem_univ t⟩, rfl⟩)
              (fun t ht => by simp [e, (Finset.mem_erase.mp ht).1])
        have hterm : ∀ (a : α) (r : {t : Fin S // t ≠ t₁} → α),
            (probProdPi (fun _ : Fin S => p) (e (a, r)) : ℝ) * (g (e (a, r) t₁) * g (e (a, r) t₂)) =
            ((p a : ℝ) * g a) * ((∏ t : {t : Fin S // t ≠ t₁}, (p (r t) : ℝ)) * g (r ⟨t₂, Ne.symm h12⟩)) := fun a r => by
          rw [hprod_val a r]
          have h1 : e (a, r) t₁ = a := by simp [e]
          have h2 : e (a, r) t₂ = r ⟨t₂, Ne.symm h12⟩ := by simp [e, Ne.symm h12]
          rw [h1, h2]; ring
        simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
        change probExpect p g * _ = 0
        rw [hg_mean, zero_mul]
    simp only [hcross, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- Markov's inequality on `((S⁻¹ ∑ g(xs t))² ≥ η²)`!
  have hmarkov : η ^ 2 * probEvent (probProdPi fun _ : Fin S => p)
        (fun xs => η < |((S : ℝ)⁻¹ * ∑ t : Fin S, f (xs t)) - μ|) ≤
      probExpect (probProdPi fun _ : Fin S => p) (fun xs => (((S : ℝ)⁻¹ * ∑ t : Fin S, f (xs t)) - μ) ^ 2) := by
    rw [probEvent_eq_expect, ← probExpect_smul]
    refine probExpect_mono _ fun xs => ?_
    split_ifs with hlt
    · rw [mul_one, ← sq_abs (((S : ℝ)⁻¹ * ∑ t : Fin S, f (xs t)) - μ)]
      exact pow_le_pow_left₀ hη.le hlt.le 2
    · rw [mul_zero]; exact sq_nonneg _
  have hdiff_eq : ∀ xs : Fin S → α,
      ((S : ℝ)⁻¹ * ∑ t : Fin S, f (xs t)) - μ = (S : ℝ)⁻¹ * ∑ t : Fin S, g (xs t) := fun xs => by
    dsimp only [g]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hSpos.ne', one_mul]
  have hE_avg : probExpect (probProdPi fun _ : Fin S => p)
        (fun xs => (((S : ℝ)⁻¹ * ∑ t : Fin S, f (xs t)) - μ) ^ 2) ≤ v / (S : ℝ) := by
    have hrew : ∀ xs : Fin S → α,
        (((S : ℝ)⁻¹ * ∑ t : Fin S, f (xs t)) - μ) ^ 2 = ((S : ℝ)⁻¹) ^ 2 * (∑ t : Fin S, g (xs t)) ^ 2 := fun xs => by
      rw [hdiff_eq xs, mul_pow]
    simp_rw [hrew, probExpect_smul, hsum_sq]
    have halg : ((S : ℝ)⁻¹) ^ 2 * ((S : ℝ) * probExpect p (fun x => (g x) ^ 2)) =
        probExpect p (fun x => (g x) ^ 2) / (S : ℝ) := by field_simp [hSpos.ne']
    rw [halg]
    exact div_le_div_of_nonneg_right hg_sq hSpos.le
  rw [le_div_iff₀ (by positivity : 0 < (S : ℝ) * η ^ 2)]
  have h2 := mul_le_mul_of_nonneg_left (hmarkov.trans hE_avg) hSpos.le
  have h3 : (S : ℝ) * (v / (S : ℝ)) = v := mul_div_cancel₀ v hSpos.ne'
  linarith

/-- **Median-of-Means Exponential Tail (`median_of_means_tail`):**
    With `K_grp = 2 * k_med + 1` independent groups of `S_grp` i.i.d. draws where `v / (S_grp * η²) ≤ 1 / 4`,
    `Pr[|realMedian (fun g => avg_s f(x_{g,s})) - μ| > η] ≤ exp(-K_grp / 8)`. -/
theorem median_of_means_tail {α : Type} [Fintype α] [DecidableEq α] {S_grp : ℕ} (p : ProbDistribution α) (f : α → ℝ)
    {v η : ℝ} (hS : 0 < S_grp) (k_med : ℕ) (hη : 0 < η)
    (hsq : probExpect p (fun x => (f x) ^ 2) ≤ v)
    (hS_ge : 4 * v / η ^ 2 ≤ (S_grp : ℝ)) :
    let K_grp := 2 * k_med + 1
    let μ := probExpect p f
    let grpDist : ProbDistribution (Fin S_grp → α) := probProdPi fun _ : Fin S_grp => p
    probEvent (probProdPi fun _ : Fin K_grp => grpDist) (fun xss =>
      η < |realMedian (fun g : Fin K_grp => (S_grp : ℝ)⁻¹ * ∑ s : Fin S_grp, f (xss g s)) - μ|) ≤
      Real.exp (-((K_grp : ℝ) / 8)) := by
  intro K_grp μ grpDist
  have hKpos : 0 < K_grp := by dsimp only [K_grp]; omega
  have hKposR : (0 : ℝ) < (K_grp : ℝ) := Nat.cast_pos.mpr hKpos
  have hq : probEvent grpDist (fun xs => η < |((S_grp : ℝ)⁻¹ * ∑ s : Fin S_grp, f (xs s)) - μ|) ≤ 1 / 4 := by
    refine (chebyshev_avg_tail p f hS hη hsq).trans ?_
    have hSpos : (0 : ℝ) < (S_grp : ℝ) := Nat.cast_pos.mpr hS
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
    have h1 := mul_le_mul_of_nonneg_right hS_ge (sq_nonneg η)
    have h2 : 4 * v / η ^ 2 * η ^ 2 = 4 * v := by field_simp [hη.ne']
    linarith
  -- If `|realMedian a - μ| > η`, then strictly more than `k_med` (hence `≥ k_med + 1 > K_grp / 2`)
  -- groups have `|a g - μ| > η`!
  let ind : (Fin S_grp → α) → ℝ := fun xs =>
    if η < |((S_grp : ℝ)⁻¹ * ∑ s : Fin S_grp, f (xs s)) - μ| then 1 else 0
  have hind_mean : probExpect grpDist ind ≤ 1 / 4 := by
    dsimp only [ind]; rwa [← probEvent_eq_expect]
  have hmed_imp : ∀ xss : Fin K_grp → Fin S_grp → α,
      η < |realMedian (fun g => (S_grp : ℝ)⁻¹ * ∑ s : Fin S_grp, f (xss g s)) - μ| →
      (1 / 4 : ℝ) * (K_grp : ℝ) ≤ ∑ g : Fin K_grp, (ind (xss g) - probExpect grpDist ind) := by
    intro xss hbad
    set a : Fin K_grp → ℝ := fun g => (S_grp : ℝ)⁻¹ * ∑ s : Fin S_grp, f (xss g s)
    let badSet : Finset (Fin K_grp) := Finset.univ.filter (fun g : Fin K_grp => η < |a g - μ|)
    let goodSet : Finset (Fin K_grp) := Finset.univ.filter (fun g : Fin K_grp => |a g - μ| ≤ η)
    -- Contrapositive: if at most `k_med` groups err by `> η`, then `≥ k_med + 1` groups lie in `[μ - η, μ + η]`,
    -- so `realMedian a ∈ [μ - η, μ + η]`!
    have hcnt_gt : k_med + 1 ≤ badSet.card := by
      by_contra hle
      push Not at hle
      have hgood_card : k_med + 1 ≤ goodSet.card := by
        have hcomp_card : goodSet.card + badSet.card = K_grp := by
          have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin K_grp)))
            (p := fun g => |a g - μ| ≤ η)
          have h2 : (Finset.univ.filter (fun g : Fin K_grp => ¬ |a g - μ| ≤ η)).card =
              badSet.card := by
            congr 1; ext g; simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
          change goodSet.card + (Finset.univ.filter (fun g : Fin K_grp => ¬ |a g - μ| ≤ η)).card =
            (Finset.univ : Finset (Fin K_grp)).card at h1
          rw [h2, Finset.card_univ, Fintype.card_fin] at h1
          exact h1
        dsimp only [K_grp] at hcomp_card; omega
      have hmed_Icc := median_mem_Icc_of_strict_majority a (a := μ - η) (b := μ + η)
        (hgood_card.trans (Finset.card_le_card fun g hg => by
          simp only [goodSet, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
          exact ⟨by linarith [(abs_le.mp hg).1], by linarith [(abs_le.mp hg).2]⟩))
      have habs : |realMedian a - μ| ≤ η := abs_le.mpr ⟨by linarith [hmed_Icc.1], by linarith [hmed_Icc.2]⟩
      linarith
    have hsum_ind : ∑ g : Fin K_grp, ind (xss g) = (badSet.card : ℝ) := by
      dsimp only [ind, a, badSet]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsum_ge : (K_grp : ℝ) / 2 ≤ ∑ g : Fin K_grp, ind (xss g) := by
      rw [hsum_ind]
      have h1 : K_grp ≤ 2 * (k_med + 1) := by dsimp only [K_grp]; omega
      have h2 : (K_grp : ℝ) ≤ 2 * (badSet.card : ℝ) := by
        exact_mod_cast (h1.trans (Nat.mul_le_mul_left 2 hcnt_gt))
      linarith
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith [hind_mean]
  refine (probEvent_mono _ hmed_imp).trans ?_
  have hhoeff := hoeffding_finset (m := K_grp) (fun _ => grpDist) (fun _ => ind)
    (fun _ => 0) (fun _ => 1)
    (fun _ xs => by dsimp only [ind]; split_ifs <;> norm_num)
    (t := (1 / 4 : ℝ) * (K_grp : ℝ)) (by positivity)
    (by simp [hKposR])
  refine hhoeff.trans (Real.exp_le_exp.mpr ?_)
  have hV : ∑ _g : Fin K_grp, ((1 : ℝ) - 0) ^ 2 = (K_grp : ℝ) := by simp
  rw [hV]
  have hsimp : -2 * ((1 / 4 : ℝ) * (K_grp : ℝ)) ^ 2 / (K_grp : ℝ) = -((K_grp : ℝ) / 8) := by
    field_simp [hKposR.ne']; ring
  linarith

/-! ### Costed Pullback Protocol (`costedPullbackProtocol`, Item 14 & Item 19) -/

/-- Exact `CostedBatchProtocol` version of `pullbackProtocol`:
    pulls a compiled `CostedBatchProtocol d₂ Out₁ B` back through an i.i.d. convex mixture of
    isometries `Φ : d₁ → d₂`, charging `perCopyShiftGates` and `perCopyShiftBitOps` on every
    incoming copy of every batch, adding `extraQubits` to live qubits, and charging `postBitOps`
    for classical post-processing `fOut : Out₁ → Out₂`.
    Erases definitionally to `pullbackProtocol p K hK fOut P.toProtocol`! -/
def costedPullbackProtocol {ι d₁ d₂ Out₁ Out₂ : Type} [Fintype ι] [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂] {B : ℕ}
    (p : ProbDistribution ι) (K : ι → Matrix d₂ d₁ ℂ) (hK : ∀ α, (K α)ᴴ * K α = 1)
    (fOut : Out₁ → Out₂) (perCopyShiftGates perCopyShiftBitOps extraQubits postBitOps : ℕ) :
    CostedBatchProtocol d₂ Out₁ B → CostedBatchProtocol d₁ Out₂ B
  | .halt out bOp lq =>
      .halt (fOut out) (bOp + postBitOps) (lq + extraQubits)
  | .step k hk m hm Λ gOp oOp bOp lq next =>
      .step k hk m hm (pullbackPOVM p K hK Λ)
        (gOp + k * perCopyShiftGates) oOp (bOp + k * perCopyShiftBitOps) (lq + extraQubits)
        (fun y => costedPullbackProtocol p K hK fOut perCopyShiftGates perCopyShiftBitOps extraQubits postBitOps (next y))

lemma costedPullbackProtocol_toProtocol_eq {ι d₁ d₂ Out₁ Out₂ : Type} [Fintype ι] [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂] {B : ℕ}
    (p : ProbDistribution ι) (K : ι → Matrix d₂ d₁ ℂ) (hK : ∀ α, (K α)ᴴ * K α = 1)
    (fOut : Out₁ → Out₂) (sG sB eQ pB : ℕ) :
    ∀ (P : CostedBatchProtocol d₂ Out₁ B),
      (costedPullbackProtocol p K hK fOut sG sB eQ pB P).toProtocol =
        pullbackProtocol p K hK fOut P.toProtocol
  | .halt _ _ _ => rfl
  | .step _ _ _ _ _ _ _ _ _ next => by
      simp only [costedPullbackProtocol, CostedBatchProtocol.toProtocol, pullbackProtocol]
      congr 1; funext y
      exact costedPullbackProtocol_toProtocol_eq p K hK fOut sG sB eQ pB (next y)

/-- Exact structural resource correspondence along EVERY transcript of `costedPullbackProtocol`:
    copies unchanged, gates = `baseGates + copies * sG`, oracles unchanged,
    bitOps = `baseBitOps + copies * sB + pB`, peakQubits = `basePeak + eQ`! -/
lemma costedPullbackProtocol_resources {ι d₁ d₂ Out₁ Out₂ : Type} [Fintype ι] [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂] {B : ℕ}
    (p : ProbDistribution ι) (K : ι → Matrix d₂ d₁ ℂ) (hK : ∀ α, (K α)ᴴ * K α = 1)
    (fOut : Out₁ → Out₂) (sG sB eQ pB : ℕ) :
    ∀ (P : CostedBatchProtocol d₂ Out₁ B)
      (τ : (costedPullbackProtocol p K hK fOut sG sB eQ pB P).Transcript),
      ∃ τ₀ : P.Transcript,
        CostedBatchProtocol.transcriptCopies τ = CostedBatchProtocol.transcriptCopies τ₀ ∧
        CostedBatchProtocol.transcriptGates τ =
          CostedBatchProtocol.transcriptGates τ₀ + CostedBatchProtocol.transcriptCopies τ₀ * sG ∧
        CostedBatchProtocol.transcriptOracleCalls τ = CostedBatchProtocol.transcriptOracleCalls τ₀ ∧
        CostedBatchProtocol.transcriptBitOps τ =
          CostedBatchProtocol.transcriptBitOps τ₀ + CostedBatchProtocol.transcriptCopies τ₀ * sB + pB ∧
        CostedBatchProtocol.transcriptPeakQubits τ = CostedBatchProtocol.transcriptPeakQubits τ₀ + eQ
  | .halt _ bOp lq, PUnit.unit =>
      ⟨PUnit.unit, rfl, by change 0 = 0 + 0 * sG; omega, rfl,
        by change bOp + pB = bOp + 0 * sB + pB; omega, rfl⟩
  | .step k _ _ _ _ gOp oOp bOp lq next, ⟨y, t⟩ => by
      rcases costedPullbackProtocol_resources p K hK fOut sG sB eQ pB (next y) t with
        ⟨t₀, hc, hg, ho, hb, hq⟩
      refine ⟨⟨y, t₀⟩, ?_, ?_, ?_, ?_, ?_⟩
      · change k + CostedBatchProtocol.transcriptCopies t = k + CostedBatchProtocol.transcriptCopies t₀
        omega
      · change (gOp + k * sG) + CostedBatchProtocol.transcriptGates t =
          (gOp + CostedBatchProtocol.transcriptGates t₀) + (k + CostedBatchProtocol.transcriptCopies t₀) * sG
        rw [hg, Nat.add_mul]; omega
      · change oOp + CostedBatchProtocol.transcriptOracleCalls t =
          oOp + CostedBatchProtocol.transcriptOracleCalls t₀
        omega
      · change (bOp + k * sB) + CostedBatchProtocol.transcriptBitOps t =
          (bOp + CostedBatchProtocol.transcriptBitOps t₀) + (k + CostedBatchProtocol.transcriptCopies t₀) * sB + pB
        rw [hb, Nat.add_mul]; omega
      · change max (lq + eQ) (CostedBatchProtocol.transcriptPeakQubits t) =
          max lq (CostedBatchProtocol.transcriptPeakQubits t₀) + eQ
        rw [hq, Nat.add_max_add_right]

lemma costedPullbackProtocol_event_prob {ι d₁ d₂ Out₁ Out₂ : Type} [Fintype ι] [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂] {B : ℕ}
    (p : ProbDistribution ι) (K : ι → Matrix d₂ d₁ ℂ) (hK : ∀ α, (K α)ᴴ * K α = 1)
    (fOut : Out₁ → Out₂) (sG sB eQ pB : ℕ)
    (P : CostedBatchProtocol d₂ Out₁ B) (ρ : MState d₁)
    (E : Out₂ → Prop) [DecidablePred E] :
    probEvent ((costedPullbackProtocol p K hK fOut sG sB eQ pB P).transcriptLaw
        (AdaptiveBatchProtocol.iidSupply ρ))
      (fun τ => E (CostedBatchProtocol.transcriptOut τ)) =
    probEvent (P.transcriptLaw (AdaptiveBatchProtocol.iidSupply (isoMixtureState p K hK ρ)))
      (fun τ => E (fOut (CostedBatchProtocol.transcriptOut τ))) := by
  have h1 : probEvent ((costedPullbackProtocol p K hK fOut sG sB eQ pB P).transcriptLaw
        (AdaptiveBatchProtocol.iidSupply ρ))
      (fun τ => E (CostedBatchProtocol.transcriptOut τ)) =
      protocolEventProb (costedPullbackProtocol p K hK fOut sG sB eQ pB P).toProtocol ρ E := rfl
  have h2 : probEvent (P.transcriptLaw (AdaptiveBatchProtocol.iidSupply (isoMixtureState p K hK ρ)))
      (fun τ => E (fOut (CostedBatchProtocol.transcriptOut τ))) =
      protocolEventProb P.toProtocol (isoMixtureState p K hK ρ) (fun out => E (fOut out)) := rfl
  rw [h1, h2, costedPullbackProtocol_toProtocol_eq, pullbackProtocol_event_prob]

end LocalShadowsAndCostedPullback

end WUP.ADAPTGradients
