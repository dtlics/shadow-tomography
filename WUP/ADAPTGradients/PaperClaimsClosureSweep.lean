import WUP.ADAPTGradients.GradientsAndPaths
import WUP.GeneralTomography.IndexedCoherentEffect
import WUP.Foundations.StructuralCostModel

/-!
# Paper Claims Closure — Shared-Suffix Indexed Sweep Grouped Sampler (`SWEEP`)

Self-contained closure for the `SWEEP` correspondence finding from the paper correspondence review
(`app_gradients.tex:128–164`, zero edits to any of the 116 certified `WUP.*` modules):

Instead of compiling `m` independent block-encoding circuits via `ctrlSelectCircuitWord` at cost
`O(m S)` and performing a post-hoc resource substitution, we embed the **actual gate-level single-sweep
circuit** `singleSweepFlagCircuitWord G_circ gap Q` (length `len ≤ Ξ = O(s_* + ∑ (wt(Q_l) + log m))`)
directly inside the common-clock grouped projective-phase sampler and coherent indexed effect circuit
(`WUP.GeneralTomography.IndexedCoherentEffect`):

1. **Section 1 (`Ctrl1CliffordT`):**
   - `ctrl1CliffordTGateWord`, `ctrl1CliffordTWord`, `evalCliffordTWord_ctrl1CliffordTWord`:
     1-controlled compiler for arbitrary Clifford+T words (`fsk.synth 2 p_g` on `roundNearestMat`
     for `.H/.T/.Tdag`, exact 15-gate `toffoliWord` for `.CNOT`), requiring **ZERO extra ancillas**,
     length `≤ w.length * max 15 (fsk.gateCount 2 p_g)`, and accumulated synthesis error
     `≤ w.length * 2^{-p_g}`.

2. **Section 2 (`SweepAllAddresses`):**
   - `sweepExtObs` & `evalCliffordTWord_singleSweepFlagCircuit_all`: proves exact clean-ancilla
     action of `singleSweepFlagCircuitWord G_circ gap Q` across **ALL** `2^{q_M}` addresses
     (`(-Y) ⊗ (W (gap l) Q_l W (gap l)†)` on valid `l < m`, `(-Y) ⊗ I` on padded `l ≥ m`).

3. **Section 3 (`SweepCommonClock`):**
   - `sweepInIdxEmb`: exact wire-for-wire injective embedding of `singleSweepFlagCircuitWord`
     (`q_M` label + `q_M` anc + `1` eqFlag + `a_w` work + `n + 1` flagged data) into
     `idxLocalTotal q_M J q_b q_D a_w (n + 1)` with **ZERO extra ancillas**.
   - `idxSweepCommonClockGroupEncWord` & `evalCliffordTWord_idxSweepCommonClockGroupEnc`:
     actual Clifford+T common-clock group block-encoding replacing `O(m S)` with `O(Ξ * gateCount)`,
     with exact accumulated synthesis error `≤ len * 2^{-p_g}` and exact `zeroBlock` equal to
     `idxCommonClockGroupHerm g (sweepExtObs G_mat gap Q)`.

4. **Section 4 (`SweepCoherentEffects`):**
   - `compiledSweepPhaseSamplerWord`, `compiledSweepPhaseSamplerAtWord`: actual shared-suffix
     projective-phase sampler Clifford+T words.
   - `lem_sweep_coherent_indexed_effect` & `lem_sweep_coherent_indexed_effect_asymptotic`:
     exact TV `≤ 1 / (2 X)`, coupling `≤ 1 / X`, exact (`scale = 1, error = 0`) `IsBlockEncoding`
     of BOTH `E_l` and `I - E_l` via `coherentIndexedEffectWord`, actual executed gate length
     `Õ(K (n + 1) + √K Ξ)` (**literally `Ξ`, NOT `m S`!**), and clean ancilla width
     `O(a_w + log(m / ε))`.
   - `thm_sweep_shared_suffix_retained_gates`: composes the actual executed shared-suffix grouped
     effect word across all peeling levels with the retained peeling call count & `thm_indexed_sweep_retained_gradients`
     to obtain `Õ(m Ξ β L + m n (β L)²)` Clifford+T gates per run + exact `N(τ) * (8 n + 2)` shift overhead.

5. **Section 5 (`SweepRegression`):**
   - `regression_SWEEP_same_word_two_gaps`: **SAME** Pauli word `X₀ I₁` at **TWO DIFFERENT GAPS**
     (`0` and `1`) in nontrivial 2-qubit circuit `G_circ 0 = [.H 0, .CNOT 0 1]`, `G_circ 1 = [.T 0, .H 1]`,
     verifying distinct label actions (`X₀ I₁` vs `Z₀ X₁`), exact cancellation, clean output,
     exact gate count `22 ≤ len ≤ 286`, direct `RealizedQuantumStep` / `RealizedProtocol` instantiation
     in `WUP.Foundations.StructuralCostModel`, and `lem_sweep_coherent_indexed_effect` instantiation.
-/

open BigOperators Complex Matrix WUP.Foundations WUP.BlockEncoding WUP.WeakMeasurement WUP.GeneralTomography
open WUP.PauliTomography
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator

namespace WUP.ADAPTGradients

noncomputable section

/-! ## Section 1: Zero-Ancilla 1-Controlled Clifford+T Compiler (`ctrl1CliffordTWord`) -/

section Ctrl1CliffordT

/-- Upper bound on the Clifford+T gate length per 1-controlled gate (`H`, `T`, `T†`, or `CNOT`). -/
def ctrl1CliffordTGateCount (fsk : FiniteSynthSpec) (p_g : ℕ) : ℕ :=
  max 15 (fsk.gateCount 2 p_g)

/-- Compile a single 1-controlled `CliffordTGate` onto target embedding `emb` with control `ctrl`,
    using `fsk.synth 2 p_g` on `roundNearestMat` for 1-qubit gates and exact `toffoliWord` for `CNOT`. -/
def ctrl1CliffordTGateWord {d N : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ)
    (ctrl : Fin N) (emb : Fin d ↪ Fin N) (hctrl : ∀ r, ctrl ≠ emb r) :
    CliffordTGate d → List (CliffordTGate N)
  | .H i =>
      let b := fsk.entryBits 2 p_g
      WUP.GeneralTomography.embedCliffordTWord (pairEmb ctrl (emb i) (hctrl i))
        (fsk.synth 2 p_g (roundNearestMat b (ctrl1Mat (mat1OfQubit hadamard1Mat))))
  | .T i =>
      let b := fsk.entryBits 2 p_g
      WUP.GeneralTomography.embedCliffordTWord (pairEmb ctrl (emb i) (hctrl i))
        (fsk.synth 2 p_g (roundNearestMat b (ctrl1Mat (mat1OfQubit tGate1Mat))))
  | .Tdag i =>
      let b := fsk.entryBits 2 p_g
      WUP.GeneralTomography.embedCliffordTWord (pairEmb ctrl (emb i) (hctrl i))
        (fsk.synth 2 p_g (roundNearestMat b (ctrl1Mat (mat1OfQubit tDagGate1Mat))))
  | .CNOT i j hne =>
      toffoliWord ctrl (emb i) (emb j) (hctrl i) (hctrl j) (emb.injective.ne hne)

/-- 1-controlled Clifford+T compiler for an arbitrary Clifford+T word `w : List (CliffordTGate d)`. -/
def ctrl1CliffordTWord {d N : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ)
    (ctrl : Fin N) (emb : Fin d ↪ Fin N) (hctrl : ∀ r, ctrl ≠ emb r)
    (w : List (CliffordTGate d)) : List (CliffordTGate N) :=
  w.flatMap (ctrl1CliffordTGateWord fsk p_g ctrl emb hctrl)

private lemma mat1OfQubit_mem_unitary {G : Matrix Qubit Qubit ℂ}
    (hG : G ∈ Matrix.unitaryGroup Qubit ℂ) :
    mat1OfQubit G ∈ Matrix.unitaryGroup (QubitVec 1) ℂ := by
  have hGG : Gᴴ * G = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff').mp hG
    rwa [Matrix.star_eq_conjTranspose] at h
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mat1OfQubit, Matrix.one_apply]
  let e1 : Qubit ≃ QubitVec 1 :=
    { toFun := fun q _ => q
      invFun := fun v => v 0
      left_inv := fun _ => rfl
      right_inv := fun v => funext fun i => by rw [Fin.eq_zero i] }
  rw [← Equiv.sum_comp e1]
  have hsum : ∑ q : Qubit, star (G q (x 0)) * G q (y 0) = (Gᴴ * G) (x 0) (y 0) := by
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  change ∑ q : Qubit, star (G q (x 0)) * G q (y 0) = _
  rw [hsum, hGG, Matrix.one_apply]
  have hiff : x 0 = y 0 ↔ x = y := ⟨fun h => funext fun i => by rw [Fin.eq_zero i]; exact h, fun h => by rw [h]⟩
  simp only [hiff]

private lemma liftSubsetMat_pair_ctrl1_eq {d N : ℕ} (ctrl : Fin N) (emb : Fin d ↪ Fin N)
    (hctrl : ∀ r, ctrl ≠ emb r) (i : Fin d) (G : Matrix Qubit Qubit ℂ) :
    liftSubsetMat (pairEmb ctrl (emb i) (hctrl i)) (ctrl1Mat (mat1OfQubit G)) =
      ctrlEmbeddedMat ctrl emb (liftSingleQubitGate i G) := by
  ext x y
  unfold ctrlEmbeddedMat
  unfold liftSubsetMat ctrl1Mat mat1OfQubit liftSingleQubitGate
  dsimp only
  have hp0 : pairEmb ctrl (emb i) (hctrl i) 0 = ctrl := rfl
  have hp1 : pairEmb ctrl (emb i) (hctrl i) 1 = emb i := rfl
  have h1s : (0 : Fin 1).succ = (1 : Fin 2) := rfl
  by_cases h1 : x ctrl = 1 ∧ y ctrl = 1
  · have hc' : x (pairEmb ctrl (emb i) (hctrl i) 0) = 1 ∧ y (pairEmb ctrl (emb i) (hctrl i) 0) = 1 := by
      simpa [hp0] using h1
    have hout_iff : (∀ u : Fin N, u ∉ Set.range (pairEmb ctrl (emb i) (hctrl i)) → x u = y u) ↔
        ((∀ u : Fin N, u ∉ Set.range emb → x u = y u) ∧ ∀ r : Fin d, r ≠ i → x (emb r) = y (emb r)) := by
      constructor
      · intro h; refine ⟨fun u hu => ?_, fun r hr => ?_⟩
        · by_cases huc : u = ctrl
          · subst huc; exact h1.1.trans h1.2.symm
          · apply h u; rintro ⟨t, ht⟩; fin_cases t
            · exact huc (ht.symm.trans hp0)
            · exact hu ⟨i, hp1.symm.trans ht⟩
        · apply h (emb r); rintro ⟨t, ht⟩; fin_cases t
          · exact hctrl r (ht.symm.trans hp0).symm
          · exact hr (emb.injective (ht.symm.trans hp1))
      · rintro ⟨ho, hi⟩ u hu
        by_cases hue : u ∈ Set.range emb
        · obtain ⟨r, rfl⟩ := hue
          exact hi r fun hri => hu ⟨1, by rw [hp1, hri]⟩
        · exact ho u hue
    rw [ite_eq_left h1]
    by_cases ho : ∀ u : Fin N, u ∉ Set.range (pairEmb ctrl (emb i) (hctrl i)) → x u = y u
    · have hp := hout_iff.mp ho
      rw [ite_eq_left ho, ite_eq_left hc', ite_eq_left hp.1, ite_eq_left hp.2, h1s, hp1]
    · rw [ite_eq_right ho]
      by_cases hoe : ∀ u : Fin N, u ∉ Set.range emb → x u = y u
      · have hni : ¬ ∀ r : Fin d, r ≠ i → x (emb r) = y (emb r) := fun hi => ho (hout_iff.mpr ⟨hoe, hi⟩)
        rw [ite_eq_left hoe, ite_eq_right hni]
      · rw [ite_eq_right hoe]
  · have hc' : ¬ (x (pairEmb ctrl (emb i) (hctrl i) 0) = 1 ∧ y (pairEmb ctrl (emb i) (hctrl i) 0) = 1) := by
      simpa [hp0] using h1
    rw [ite_eq_right h1]
    by_cases hxy : x = y
    · subst hxy
      rw [ite_eq_left (fun _ _ => rfl), ite_eq_right hc', ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right hxy]
      by_cases ho : ∀ u : Fin N, u ∉ Set.range (pairEmb ctrl (emb i) (hctrl i)) → x u = y u
      · rw [ite_eq_left ho, ite_eq_right hc']
        have hne : (fun t : Fin 2 => x (pairEmb ctrl (emb i) (hctrl i) t)) ≠
            (fun t : Fin 2 => y (pairEmb ctrl (emb i) (hctrl i) t)) := fun h =>
          hxy (funext fun u => if hu : u ∈ Set.range (pairEmb ctrl (emb i) (hctrl i)) then
            let ⟨t, ht⟩ := hu; ht ▸ congrFun h t else ho u hu)
        rw [ite_eq_right hne]
      · rw [ite_eq_right ho]

private lemma toffoli_eq_ctrlEmbedded_cnot {d N : ℕ} (ctrl : Fin N) (emb : Fin d ↪ Fin N)
    (hctrl : ∀ r, ctrl ≠ emb r) (i j : Fin d) (hne : i ≠ j) :
    evalCliffordTWord (toffoliWord ctrl (emb i) (emb j) (hctrl i) (hctrl j) (emb.injective.ne hne)) =
      ctrlEmbeddedMat ctrl emb (cnotQubitGate i j) := by
  rw [evalCliffordTWord_toffoli]
  ext x y
  have htof : toffoliEquiv ctrl (emb i) (emb j) (hctrl j) (emb.injective.ne hne) y =
      Function.update y (emb j) (if y ctrl = 1 ∧ y (emb i) = 1 then 1 - y (emb j) else y (emb j)) := by
    funext u; unfold toffoliEquiv; by_cases hu : u = emb j <;> simp [hu]
  unfold permMat ctrlEmbeddedMat
  unfold liftSubsetMat cnotQubitGate
  rw [htof]
  dsimp only
  by_cases h1 : x ctrl = 1 ∧ y ctrl = 1
  · rw [ite_eq_left h1]
    have hiff : x = Function.update y (emb j) (if y ctrl = 1 ∧ y (emb i) = 1 then 1 - y (emb j) else y (emb j)) ↔
        ((∀ u : Fin N, u ∉ Set.range emb → x u = y u) ∧
          (∀ r : Fin d, r ≠ j → x (emb r) = y (emb r)) ∧
          x (emb j) = if y (emb i) = 1 then 1 - y (emb j) else y (emb j)) := by
      constructor
      · intro hx; subst hx
        refine ⟨fun u hu => Function.update_of_ne (fun h => hu ⟨j, h.symm⟩) _ _,
          fun r hr => Function.update_of_ne (emb.injective.ne hr) _ _, ?_⟩
        simp [h1.2]
      · rintro ⟨ho, hr, hj⟩
        funext u
        by_cases huj : u = emb j
        · subst huj; simp [h1.2, hj]
        · rw [Function.update_of_ne huj]
          by_cases hue : u ∈ Set.range emb
          · obtain ⟨r, rfl⟩ := hue; exact hr r (fun h => huj (congrArg emb h))
          · exact ho u hue
    by_cases hx : x = Function.update y (emb j) (if y ctrl = 1 ∧ y (emb i) = 1 then 1 - y (emb j) else y (emb j))
    · have hp := hiff.mp hx
      rw [ite_eq_left hx, ite_eq_left hp.1, ite_eq_left ⟨hp.2.1, hp.2.2⟩]
    · rw [ite_eq_right hx]
      by_cases hoe : ∀ u : Fin N, u ∉ Set.range emb → x u = y u
      · rw [ite_eq_left hoe]
        have hnot : ¬ ((∀ r : Fin d, r ≠ j → x (emb r) = y (emb r)) ∧
            x (emb j) = if y (emb i) = 1 then 1 - y (emb j) else y (emb j)) :=
          fun h => hx (hiff.mpr ⟨hoe, h⟩)
        rw [ite_eq_right hnot]
      · rw [ite_eq_right hoe]
  · rw [ite_eq_right h1]
    by_cases hy1 : y ctrl = 1
    · have hx0 : x ctrl ≠ 1 := fun hx1 => h1 ⟨hx1, hy1⟩
      have hne1 : x ≠ y := fun h => hx0 (h ▸ hy1)
      have hne2 : x ≠ Function.update y (emb j) (if y ctrl = 1 ∧ y (emb i) = 1 then 1 - y (emb j) else y (emb j)) := by
        intro h; apply hx0
        have := congrFun h ctrl; rw [Function.update_of_ne (hctrl j), hy1] at this; exact this
      rw [ite_eq_right hne2, ite_eq_right hne1]
    · have hupd : Function.update y (emb j) (if y ctrl = 1 ∧ y (emb i) = 1 then 1 - y (emb j) else y (emb j)) = y := by
        rw [ite_eq_right (fun h => hy1 h.1)]; exact Function.update_eq_self _ _
      rw [hupd]

private lemma hadamard1Mat_unitary' : hadamard1Mat ∈ Matrix.unitaryGroup Qubit ℂ := by
  have hsq2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    push_cast; ring
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hadamard1Mat]
  · linear_combination 2 * hsq2
  · linear_combination 2 * hsq2

private lemma tGate1Mat_unitary' : tGate1Mat ∈ Matrix.unitaryGroup Qubit ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, tGate1Mat, ← Complex.exp_conj, ← Complex.exp_add, map_ofNat]
  have h0 : -(Complex.I * ↑Real.pi) / 4 + Complex.I * ↑Real.pi / 4 = 0 := by ring
  rw [h0, Complex.exp_zero]

private lemma tDagGate1Mat_unitary' : tDagGate1Mat ∈ Matrix.unitaryGroup Qubit ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, tDagGate1Mat, ← Complex.exp_conj, ← Complex.exp_add, map_ofNat]
  have h0 : Complex.I * ↑Real.pi / 4 + -(Complex.I * ↑Real.pi) / 4 = 0 := by ring
  rw [h0, Complex.exp_zero]

lemma evalCliffordTWord_ctrl1CliffordTGate {d N : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ) (hp_g : 1 ≤ p_g)
    (ctrl : Fin N) (emb : Fin d ↪ Fin N) (hctrl : ∀ r, ctrl ≠ emb r) (g : CliffordTGate d) :
    let w := ctrl1CliffordTGateWord fsk p_g ctrl emb hctrl g
    w.length ≤ ctrl1CliffordTGateCount fsk p_g ∧
    ∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w -
        ctrlEmbeddedMat ctrl emb (evalCliffordTGate g)‖ ≤ (2 : ℝ) ^ (-(p_g : ℝ)) := by
  have h1q : ∀ (i : Fin d) (G : Matrix Qubit Qubit ℂ), G ∈ Matrix.unitaryGroup Qubit ℂ →
      let b := fsk.entryBits 2 p_g
      let w := WUP.GeneralTomography.embedCliffordTWord (pairEmb ctrl (emb i) (hctrl i))
        (fsk.synth 2 p_g (roundNearestMat b (ctrl1Mat (mat1OfQubit G))))
      w.length ≤ ctrl1CliffordTGateCount fsk p_g ∧
      ∃ φ : ℝ,
        ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w -
          ctrlEmbeddedMat ctrl emb (liftSingleQubitGate i G)‖ ≤ (2 : ℝ) ^ (-(p_g : ℝ)) := by
    intro i G hG b w
    refine ⟨?_, ?_⟩
    · rw [WUP.GeneralTomography.embedCliffordTWord_length]
      exact (fsk.synth_length_le 2 p_g _ hp_g).trans (le_max_right 15 _)
    · have hU : ctrl1Mat (mat1OfQubit G) ∈ Matrix.unitaryGroup (QubitVec 2) ℂ :=
        ctrl1Mat_mem_unitary (mat1OfQubit_mem_unitary hG)
      obtain ⟨φ, hφ⟩ := fsk.synth_uniform_approx 2 p_g
        (roundNearestMat b (ctrl1Mat (mat1OfQubit G))) hp_g (ctrl1Mat (mat1OfQubit G)) hU
        (decodeDyadicMat_roundNearest_err b _)
      refine ⟨φ, ?_⟩
      rw [← liftSubsetMat_pair_ctrl1_eq ctrl emb hctrl i G, WUP.GeneralTomography.evalCliffordTWord_embed,
        liftSubsetMat_smul, liftSubsetMat_sub]
      exact (liftSubsetMat_l2_opNorm_le _ _).trans hφ
  cases g with
  | H i => exact h1q i hadamard1Mat hadamard1Mat_unitary'
  | T i => exact h1q i tGate1Mat tGate1Mat_unitary'
  | Tdag i => exact h1q i tDagGate1Mat tDagGate1Mat_unitary'
  | CNOT i j hne =>
      refine ⟨?_, 0, ?_⟩
      · dsimp only [ctrl1CliffordTGateWord, ctrl1CliffordTGateCount]
        rw [toffoliWord_length]; exact le_max_left 15 _
      · simp only [ctrl1CliffordTGateWord, evalCliffordTGate, Complex.ofReal_zero, mul_zero,
          Complex.exp_zero, one_smul]
        rw [toffoli_eq_ctrlEmbedded_cnot ctrl emb hctrl i j hne, sub_self, norm_zero]
        positivity

/-- **Main Theorem for 1-Controlled Clifford+T Words (`evalCliffordTWord_ctrl1CliffordTWord`):**
    Compiles ANY Clifford+T word `w` into a 1-controlled Clifford+T word with ZERO extra ancillas,
    length `≤ w.length * max 15 (fsk.gateCount 2 p_g)`, and accumulated synthesis error
    `≤ w.length * 2^{-p_g}`! -/
theorem evalCliffordTWord_ctrl1CliffordTWord {d N : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ) (hp_g : 1 ≤ p_g)
    (ctrl : Fin N) (emb : Fin d ↪ Fin N) (hctrl : ∀ r, ctrl ≠ emb r) (w : List (CliffordTGate d)) :
    let w_c := ctrl1CliffordTWord fsk p_g ctrl emb hctrl w
    w_c.length ≤ w.length * ctrl1CliffordTGateCount fsk p_g ∧
    ∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_c -
        ctrlEmbeddedMat ctrl emb (evalCliffordTWord w)‖ ≤ (w.length : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
  induction w with
  | nil =>
      refine ⟨by simp [ctrl1CliffordTWord], 0, by simp [ctrl1CliffordTWord, evalCliffordTWord, ctrlEmbeddedMat_one]⟩
  | cons g rest ih =>
      obtain ⟨hl_r, φ_r, herr_r⟩ := ih
      obtain ⟨hl_g, φ_g, herr_g⟩ := evalCliffordTWord_ctrl1CliffordTGate fsk p_g hp_g ctrl emb hctrl g
      refine ⟨?_, φ_g + φ_r, ?_⟩
      · simp only [ctrl1CliffordTWord, List.flatMap_cons, List.length_append, List.length_cons]
        calc _ ≤ ctrl1CliffordTGateCount fsk p_g + rest.length * ctrl1CliffordTGateCount fsk p_g :=
              Nat.add_le_add hl_g hl_r
          _ = (rest.length + 1) * ctrl1CliffordTGateCount fsk p_g := by ring
      · simp only [ctrl1CliffordTWord, List.flatMap_cons, evalCliffordTWord, List.length_cons]
        rw [ctrlEmbeddedMat_mul ctrl emb hctrl]
        have hUr : ctrlEmbeddedMat ctrl emb (evalCliffordTWord rest) ∈ Matrix.unitaryGroup (QubitVec N) ℂ :=
          ctrlEmbeddedMat_mem_unitary ctrl emb hctrl (evalCliffordTWord_mem_unitary rest)
        calc _ ≤ (2 : ℝ) ^ (-(p_g : ℝ)) + (rest.length : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) :=
              (phase_word_mul_sub_le _ _ φ_g φ_r hUr).trans (add_le_add herr_g herr_r)
          _ = ((rest.length + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by push_cast; ring

end Ctrl1CliffordT

/-! ## Section 2: Exact Action of `singleSweepFlagCircuitWord` on ALL `2^{q_M}` Addresses -/

section SweepAllAddresses

/-- Extended observable family across all `2^{Nat.clog 2 m}` addresses: equals
    `liftFlagHerm (negYFlagOp (unitaryConjHerm (W (gap l)) (pauliHerm (Q l))))` on valid
    addresses `l < m`, and `liftFlagHerm (negYFlagOp 1)` on unused padded addresses `l ≥ m`. -/
def sweepExtObs {R m n : ℕ} (G_mat : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ)
    (gap : Fin m → Fin R) (Q : Fin m → PauliString n) :
    Fin (2 ^ Nat.clog 2 m) → HermitianMat (QubitVec (n + 1)) ℂ :=
  let W : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ := fun r => ((List.ofFn G_mat).take r.val).prod
  fun a =>
    if h : a.val < m then
      liftFlagHerm (negYFlagOp (unitaryConjHerm (W (gap ⟨a.val, h⟩)) (pauliHerm (Q ⟨a.val, h⟩))))
    else
      liftFlagHerm (negYFlagOp (1 : HermitianMat (QubitVec n) ℂ))

lemma sweepExtObs_norm_le {R m n : ℕ} (G_mat : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hG_u : ∀ r : Fin R, G_mat r ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (gap : Fin m → Fin R) (Q : Fin m → PauliString n) (a : Fin (2 ^ Nat.clog 2 m)) :
    ‖(sweepExtObs G_mat gap Q a).mat‖ ≤ 1 := by
  have hW_u : ∀ r : Fin R, ((List.ofFn G_mat).take r.val).prod ∈ Matrix.unitaryGroup (QubitVec n) ℂ := fun r => by
    have hmem : ∀ M ∈ (List.ofFn G_mat).take r.val, M ∈ Matrix.unitaryGroup (QubitVec n) ℂ := by
      intro M hM; rcases List.mem_ofFn.mp (List.mem_of_mem_take hM) with ⟨j, rfl⟩; exact hG_u j
    generalize (List.ofFn G_mat).take r.val = L_mats at hmem ⊢
    induction L_mats with
    | nil => exact Submonoid.one_mem _
    | cons A rest ih =>
        rw [List.prod_cons]
        exact Submonoid.mul_mem _ (hmem A List.mem_cons_self) (ih fun M hM => hmem M (List.mem_cons_of_mem A hM))
  unfold sweepExtObs
  split_ifs with h
  · exact ((liftFlagHerm_norm_le _).trans (negYFlagOp_norm_le _)).trans
      ((unitaryConjHerm_norm_le _ (hW_u _) _).trans
        (by rw [pauliHerm_mat]; exact unitary_l2_opNorm_le_one (pauliMat_unitary _)))
  · exact ((liftFlagHerm_norm_le _).trans (negYFlagOp_norm_le _)).trans
      (by rw [HermitianMat.mat_one]; exact unitary_l2_opNorm_le_one (one_mem _))

private lemma sweep_clean_subspace_mul {m n a_w : ℕ}
    (U V : Matrix (QubitVec (sweepTotalQubits m n a_w)) (QubitVec (sweepTotalQubits m n a_w)) ℂ)
    (lbl : QubitVec (Nat.clog 2 m)) (flag : Qubit)
    (A B : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : ∀ x d, U x (sweepPackClean m n a_w lbl flag d) =
      if ∃ d', x = sweepPackClean m n a_w lbl flag d' then A (fun q => x (sweepDataEmb m n a_w q)) d else 0)
    (hV : ∀ x d, V x (sweepPackClean m n a_w lbl flag d) =
      if ∃ d', x = sweepPackClean m n a_w lbl flag d' then B (fun q => x (sweepDataEmb m n a_w q)) d else 0)
    (x : QubitVec (sweepTotalQubits m n a_w)) (d : QubitVec n) :
    (U * V) x (sweepPackClean m n a_w lbl flag d) =
      if ∃ d', x = sweepPackClean m n a_w lbl flag d' then (A * B) (fun q => x (sweepDataEmb m n a_w q)) d else 0 := by
  rw [Matrix.mul_apply]
  have hsum : ∑ y : QubitVec (sweepTotalQubits m n a_w), U x y * V y (sweepPackClean m n a_w lbl flag d) =
      ∑ d_mid : QubitVec n, U x (sweepPackClean m n a_w lbl flag d_mid) * B d_mid d := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.image (fun d_mid => sweepPackClean m n a_w lbl flag d_mid) Finset.univ))]
    · rw [Finset.sum_image (fun d₁ _ d₂ _ h => (sweepPackClean_inj m n a_w h).2.2)]
      refine Finset.sum_congr rfl fun d_mid _ => ?_
      rw [hV]
      have hex : ∃ d', sweepPackClean m n a_w lbl flag d_mid = sweepPackClean m n a_w lbl flag d' := ⟨d_mid, rfl⟩
      simp only [hex, ↓reduceIte]
      congr 2; funext q; exact (sweepPackClean_wires m n a_w lbl flag d_mid).2.2.2.2.1 q
    · intro y _ hy
      rw [hV]
      have hnot : ¬ ∃ d', y = sweepPackClean m n a_w lbl flag d' := by
        rintro ⟨d', rfl⟩; exact hy (Finset.mem_image.mpr ⟨d', Finset.mem_univ _, rfl⟩)
      simp [hnot]
  rw [hsum]
  by_cases hex : ∃ d', x = sweepPackClean m n a_w lbl flag d'
  · simp only [hex, ↓reduceIte, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun d_mid _ => by rw [hU]; simp [hex]
  · simp only [hex, ↓reduceIte]
    refine Finset.sum_eq_zero fun d_mid _ => by rw [hU]; simp [hex]

private lemma sweep_embed_layer_clean {m n a_w : ℕ}
    (w : List (CliffordTGate (n + a_w))) (G : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hG : LayerImplementsUnitary w G)
    (lbl : QubitVec (Nat.clog 2 m)) (flag : Qubit)
    (x : QubitVec (sweepTotalQubits m n a_w)) (d : QubitVec n) :
    evalCliffordTWord (WUP.GeneralTomography.embedCliffordTWord (sweepDataWorkEmb m n a_w) w) x (sweepPackClean m n a_w lbl flag d) =
      if ∃ d', x = sweepPackClean m n a_w lbl flag d' then G (fun q => x (sweepDataEmb m n a_w q)) d else 0 := by
  rw [WUP.GeneralTomography.evalCliffordTWord_embed]
  unfold liftSubsetMat
  set y := sweepPackClean m n a_w lbl flag d
  have hyw := sweepPackClean_wires m n a_w lbl flag d
  have hy_dw : (fun r : Fin (n + a_w) => y (sweepDataWorkEmb m n a_w r)) = joinDataWork d (0 : QubitVec a_w) := by
    funext r
    unfold joinDataWork
    by_cases hr : r.val < n
    · rw [dite_eq_left hr]
      have h1 : sweepDataWorkEmb m n a_w r = sweepDataEmb m n a_w ⟨r.val, hr⟩ := by
        apply Fin.ext; rfl
      rw [h1]; exact hyw.2.2.2.2.1 ⟨r.val, hr⟩
    · rw [dite_eq_right hr]
      have h1 : sweepDataWorkEmb m n a_w r = sweepWorkWire m n a_w ⟨r.val - n, by have := r.isLt; omega⟩ := by
        apply Fin.ext; change Nat.clog 2 m + Nat.clog 2 m + 1 + 1 + r.val = Nat.clog 2 m + Nat.clog 2 m + 1 + 1 + n + (r.val - n)
        omega
      rw [h1]; exact hyw.2.2.2.2.2 ⟨r.val - n, by have := r.isLt; omega⟩
  rw [hy_dw, hG]
  have hclean_iff : ((∀ u : Fin (sweepTotalQubits m n a_w), u ∉ Set.range (sweepDataWorkEmb m n a_w) → x u = y u) ∧
      (∀ w_i : Fin a_w, x (sweepDataWorkEmb m n a_w ⟨n + w_i.val, by omega⟩) = 0)) ↔
      ∃ d' : QubitVec n, x = sweepPackClean m n a_w lbl flag d' := by
    constructor
    · rintro ⟨hout, hwk⟩
      refine ⟨fun q => x (sweepDataEmb m n a_w q), funext fun u => ?_⟩
      by_cases hu : u ∈ Set.range (sweepDataWorkEmb m n a_w)
      · rcases hu with ⟨r, rfl⟩
        by_cases hr : r.val < n
        · have h1 : sweepDataWorkEmb m n a_w r = sweepDataEmb m n a_w ⟨r.val, hr⟩ := Fin.ext rfl
          rw [h1, (sweepPackClean_wires m n a_w lbl flag _).2.2.2.2.1 ⟨r.val, hr⟩]
        · have h1 : sweepDataWorkEmb m n a_w r = sweepWorkWire m n a_w ⟨r.val - n, by have := r.isLt; omega⟩ := by
            apply Fin.ext; change Nat.clog 2 m + Nat.clog 2 m + 1 + 1 + r.val = Nat.clog 2 m + Nat.clog 2 m + 1 + 1 + n + (r.val - n)
            omega
          have h2 : r = ⟨n + (r.val - n), by have := r.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
          rw [h1, (sweepPackClean_wires m n a_w lbl flag _).2.2.2.2.2 ⟨r.val - n, by have := r.isLt; omega⟩]
          rw [← h1, h2]; exact hwk ⟨r.val - n, by have := r.isLt; omega⟩
      · rw [hout u hu]
        have hu_lt : u.val < Nat.clog 2 m + Nat.clog 2 m + 1 + 1 := by
          by_contra hge
          apply hu
          refine ⟨⟨u.val - (Nat.clog 2 m + Nat.clog 2 m + 1 + 1), by have := u.isLt; unfold sweepTotalQubits at this; omega⟩, ?_⟩
          apply Fin.ext; change Nat.clog 2 m + Nat.clog 2 m + 1 + 1 + (u.val - (Nat.clog 2 m + Nat.clog 2 m + 1 + 1)) = u.val; omega
        unfold y sweepPackClean; dsimp only
        by_cases h1 : u.val < Nat.clog 2 m
        · simp [h1]
        · by_cases h2 : u.val < Nat.clog 2 m + Nat.clog 2 m
          · simp [h1, h2]
          · by_cases h3 : u.val = Nat.clog 2 m + Nat.clog 2 m
            · simp [h3]
            · simp [show u.val = Nat.clog 2 m + Nat.clog 2 m + 1 by omega]
    · rintro ⟨d', rfl⟩
      refine ⟨fun u hu => ?_, fun w_i => ?_⟩
      · have hu_lt : u.val < Nat.clog 2 m + Nat.clog 2 m + 1 + 1 := by
          by_contra hge; apply hu
          refine ⟨⟨u.val - (Nat.clog 2 m + Nat.clog 2 m + 1 + 1), by have := u.isLt; unfold sweepTotalQubits at this; omega⟩, ?_⟩
          apply Fin.ext; change Nat.clog 2 m + Nat.clog 2 m + 1 + 1 + (u.val - (Nat.clog 2 m + Nat.clog 2 m + 1 + 1)) = u.val; omega
        unfold y sweepPackClean; dsimp only
        by_cases h1 : u.val < Nat.clog 2 m
        · simp [h1]
        · by_cases h2 : u.val < Nat.clog 2 m + Nat.clog 2 m
          · simp [h1, h2]
          · by_cases h3 : u.val = Nat.clog 2 m + Nat.clog 2 m
            · simp [h3]
            · simp [show u.val = Nat.clog 2 m + Nat.clog 2 m + 1 by omega]
      · have h1 : sweepDataWorkEmb m n a_w ⟨n + w_i.val, by omega⟩ = sweepWorkWire m n a_w w_i := by
          apply Fin.ext; change Nat.clog 2 m + Nat.clog 2 m + 1 + 1 + (n + w_i.val) = Nat.clog 2 m + Nat.clog 2 m + 1 + 1 + n + w_i.val; omega
        rw [h1]; exact (sweepPackClean_wires m n a_w lbl flag d').2.2.2.2.2 w_i
  by_cases hex : ∃ d' : QubitVec n, x = sweepPackClean m n a_w lbl flag d'
  · have ⟨hout, hwk⟩ := hclean_iff.mpr hex
    rw [ite_eq_left hout, ite_eq_left hwk, ite_eq_left hex]
    rfl
  · rw [ite_eq_right hex]
    by_cases hout : ∀ u : Fin (sweepTotalQubits m n a_w), u ∉ Set.range (sweepDataWorkEmb m n a_w) → x u = y u
    · have hnotw : ¬ ∀ w_i : Fin a_w, x (sweepDataWorkEmb m n a_w ⟨n + w_i.val, by omega⟩) = 0 :=
        fun hw => hex (hclean_iff.mp ⟨hout, hw⟩)
      rw [ite_eq_left hout, ite_eq_right hnotw]
    · rw [ite_eq_right hout]

/-- Exact clean-ancilla action of `singleSweepFlagCircuitWord G_circ gap Q` on EVERY address
    `lbl : QubitVec (Nat.clog 2 m)` (both valid `qubitVecToNat lbl < m` AND padded `≥ m`)! -/
theorem evalCliffordTWord_singleSweepFlagCircuit_all {R m n a_w : ℕ}
    (G_circ : Fin R → List (CliffordTGate (n + a_w)))
    (G_mat : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hG_u : ∀ r : Fin R, G_mat r ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (hG_impl : ∀ r : Fin R, LayerImplementsUnitary (G_circ r) (G_mat r))
    (gap : Fin m → Fin R) (Q : Fin m → PauliString n)
    (lbl : QubitVec (Nat.clog 2 m)) (flag : Qubit) (data : QubitVec n)
    (x : QubitVec (sweepTotalQubits m n a_w)) :
    evalCliffordTWord (singleSweepFlagCircuitWord G_circ gap Q) x (sweepPackClean m n a_w lbl flag data) =
      if ∃ (f' : Qubit) (d' : QubitVec n), x = sweepPackClean m n a_w lbl f' d' then
        (sweepExtObs G_mat gap Q (qubitVecEquivFin (Nat.clog 2 m) lbl)).mat
          (Fin.cons (x (sweepFlagWire m n a_w)) (fun q => x (sweepDataEmb m n a_w q)))
          (Fin.cons flag data)
      else 0 := by
  let k := Nat.clog 2 m
  have hnat_eq : (qubitVecEquivFin (Nat.clog 2 m) lbl).val = qubitVecToNat lbl := rfl
  have hlbl_round : natToQubitVec k (qubitVecToNat lbl) = lbl := by
    have h1 := (qubitVecEquivFin k).symm_apply_apply lbl
    simpa [qubitVecEquivFin] using h1
  by_cases hlt : qubitVecToNat lbl < m
  · let l : Fin m := ⟨qubitVecToNat lbl, hlt⟩
    have hlbl_l : lbl = natToQubitVec k l.val := hlbl_round.symm
    have hact := evalCliffordTWord_singleSweepFlagCircuit G_circ G_mat hG_u hG_impl gap Q l flag data x
    change evalCliffordTWord (singleSweepFlagCircuitWord G_circ gap Q) x (sweepPackClean m n a_w (natToQubitVec k l.val) flag data) = _ at hact
    rw [← hlbl_l] at hact
    rw [hact]
    by_cases hex : ∃ (f' : Qubit) (d' : QubitVec n), x = sweepPackClean m n a_w lbl f' d'
    · simp only [hex, ↓reduceIte]
      unfold sweepExtObs
      simp only [hnat_eq, hlt, ↓reduceDIte]
      change _ = (negYFlagOp _).mat ((qubitProdEquiv n).symm _) ((qubitProdEquiv n).symm _)
      rw [negYFlagOp_mat]
      simp only [Matrix.kroneckerMap_apply, qubitProdEquiv, Equiv.coe_fn_symm_mk, Fin.cons_zero, Fin.cons_succ]
      rfl
    · simp [hex]
  · -- Padded address `m ≤ qubitVecToNat lbl`: no `labelInsertWord` matches, so `fwdPass * undoPass = 1`!
    have hne_all : ∀ l' : Fin m, lbl ≠ natToQubitVec k l'.val := fun l' heq => by
      have h1 := congrArg qubitVecToNat heq
      have hl'_lt : l'.val < 2 ^ k := lt_of_lt_of_le l'.isLt (Nat.le_pow_clog one_lt_two m)
      rw [qubitVecToNat_natToQubitVec, Nat.mod_eq_of_lt hl'_lt] at h1
      omega
    have hgap_id : ∀ (r : Fin R) (f : Qubit) (u : QubitVec (sweepTotalQubits m n a_w)) (d : QubitVec n),
        evalCliffordTWord (gapInsertWord (a_w := a_w) gap Q r) u (sweepPackClean m n a_w lbl f d) =
          if ∃ d' : QubitVec n, u = sweepPackClean m n a_w lbl f d' then
            (1 : Matrix (QubitVec n) (QubitVec n) ℂ) (fun q => u (sweepDataEmb m n a_w q)) d
          else 0 := fun r f => by
      have hlist : ∀ (L : List (Fin m)) (u : QubitVec (sweepTotalQubits m n a_w)) (d : QubitVec n),
          evalCliffordTWord ((L.map fun l' => labelInsertWord (a_w := a_w) (Q l') l').flatten)
              u (sweepPackClean m n a_w lbl f d) =
            if ∃ d' : QubitVec n, u = sweepPackClean m n a_w lbl f d' then
              (1 : Matrix (QubitVec n) (QubitVec n) ℂ) (fun q => u (sweepDataEmb m n a_w q)) d
            else 0 := by
        intro L; induction L with
        | nil =>
            intro u d
            simp only [List.map_nil, List.flatten_nil, evalCliffordTWord, Matrix.one_apply]
            by_cases hex : ∃ d' : QubitVec n, u = sweepPackClean m n a_w lbl f d'
            · simp only [hex, ↓reduceIte]; rcases hex with ⟨d', rfl⟩
              simp_rw [(sweepPackClean_wires m n a_w lbl f d').2.2.2.2.1]
              have hiff : sweepPackClean m n a_w lbl f d' = sweepPackClean m n a_w lbl f d ↔ d' = d :=
                ⟨fun h => (sweepPackClean_inj m n a_w h).2.2, fun h => by rw [h]⟩
              by_cases hdd : d' = d <;> simp [hiff, hdd]
            · simp only [hex, ↓reduceIte]
              rw [ite_eq_right (fun h => hex ⟨d, h⟩)]
        | cons a rest ih =>
            intro u d
            simp only [List.map_cons, List.flatten_cons, evalCliffordTWord_append]
            have h1 : ∀ u' d', evalCliffordTWord (labelInsertWord (a_w := a_w) (Q a) a)
                u' (sweepPackClean m n a_w lbl f d') =
                if ∃ d₀, u' = sweepPackClean m n a_w lbl f d₀ then
                  (1 : Matrix (QubitVec n) (QubitVec n) ℂ) (fun q => u' (sweepDataEmb m n a_w q)) d'
                else 0 := fun u' d' => by
              rw [evalCliffordTWord_labelInsert_clean (a_w := a_w) (Q a) a lbl f d' u']
              by_cases hex : ∃ d₀, u' = sweepPackClean m n a_w lbl f d₀
              · rw [ite_eq_left hex, ite_eq_left hex, ite_eq_right (hne_all a)]; rfl
              · rw [ite_eq_right hex, ite_eq_right hex]
            have hmul := sweep_clean_subspace_mul _ _ lbl f 1 1 h1 ih u d
            rwa [Matrix.one_mul] at hmul
      exact hlist _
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
      intro L f hL; induction L with
      | nil =>
          intro u d
          simp only [List.map_nil, List.flatten_nil, evalCliffordTWord, List.prod_nil, Matrix.one_apply]
          by_cases hex : ∃ d' : QubitVec n, u = sweepPackClean m n a_w lbl f d'
          · simp only [hex, ↓reduceIte]; rcases hex with ⟨d', rfl⟩
            simp_rw [(sweepPackClean_wires m n a_w lbl f d').2.2.2.2.1]
            have hiff : sweepPackClean m n a_w lbl f d' = sweepPackClean m n a_w lbl f d ↔ d' = d :=
              ⟨fun h => (sweepPackClean_inj m n a_w h).2.2, fun h => by rw [h]⟩
            by_cases hdd : d' = d <;> simp [hiff, hdd]
          · simp only [hex, ↓reduceIte]
            rw [ite_eq_right (fun h => hex ⟨d, h⟩)]
      | cons p rest ih =>
          intro u d
          simp only [List.map_cons, List.flatten_cons, evalCliffordTWord_append, List.prod_cons]
          exact sweep_clean_subspace_mul _ _ lbl f p.2 (rest.map Prod.snd).prod
            (hL p List.mem_cons_self) (ih fun q hq => hL q (List.mem_cons_of_mem p hq)) u d
    let G_prod : Matrix (QubitVec n) (QubitVec n) ℂ := (List.ofFn G_mat).prod
    have hGprod_u : G_prod ∈ Matrix.unitaryGroup (QubitVec n) ℂ := by
      have hmem : ∀ M ∈ List.ofFn G_mat, M ∈ Matrix.unitaryGroup (QubitVec n) ℂ := by
        intro M hM; rcases List.mem_ofFn.mp hM with ⟨r, rfl⟩; exact hG_u r
      dsimp only [G_prod]; generalize List.ofFn G_mat = Ls at hmem ⊢
      induction Ls with
      | nil => exact Submonoid.one_mem _
      | cons A rest ih =>
          rw [List.prod_cons]
          exact Submonoid.mul_mem _ (hmem A List.mem_cons_self) (ih fun M hM => hmem M (List.mem_cons_of_mem A hM))
    let emb := sweepDataWorkEmb m n a_w
    let fwdPass := ((List.ofFn fun r : Fin R => gapInsertWord (a_w := a_w) gap Q r ++ WUP.GeneralTomography.embedCliffordTWord emb (G_circ r))).flatten
    let rawPass := ((List.ofFn fun r : Fin R => WUP.GeneralTomography.embedCliffordTWord emb (G_circ r))).flatten
    have hfwd : ∀ (f : Qubit) (u : QubitVec (sweepTotalQubits m n a_w)) (d : QubitVec n),
        evalCliffordTWord fwdPass u (sweepPackClean m n a_w lbl f d) =
          if ∃ d' : QubitVec n, u = sweepPackClean m n a_w lbl f d' then
            G_prod (fun q => u (sweepDataEmb m n a_w q)) d
          else 0 := fun f => by
      let L := List.ofFn fun r : Fin R => (gapInsertWord (a_w := a_w) gap Q r ++ WUP.GeneralTomography.embedCliffordTWord emb (G_circ r), G_mat r)
      have h1 : (L.map Prod.fst).flatten = fwdPass := by simp [L, fwdPass, List.map_ofFn, Function.comp_def]
      have h2 : (L.map Prod.snd).prod = G_prod := by simp [L, G_prod, List.map_ofFn, Function.comp_def]
      rw [← h1, ← h2]
      refine hlist_prod_clean L f fun p hp u d => ?_
      rcases List.mem_ofFn.mp hp with ⟨r, rfl⟩
      rw [evalCliffordTWord_append]
      have hm := sweep_clean_subspace_mul _ _ lbl f 1 (G_mat r) (hgap_id r f)
        (sweep_embed_layer_clean (G_circ r) (G_mat r) (hG_impl r) lbl f) u d
      rwa [Matrix.one_mul] at hm
    have hraw : ∀ (f : Qubit) (u : QubitVec (sweepTotalQubits m n a_w)) (d : QubitVec n),
        evalCliffordTWord rawPass u (sweepPackClean m n a_w lbl f d) =
          if ∃ d' : QubitVec n, u = sweepPackClean m n a_w lbl f d' then
            G_prod (fun q => u (sweepDataEmb m n a_w q)) d
          else 0 := fun f => by
      let L := List.ofFn fun r : Fin R => (WUP.GeneralTomography.embedCliffordTWord emb (G_circ r), G_mat r)
      have h1 : (L.map Prod.fst).flatten = rawPass := by simp [L, rawPass, List.map_ofFn, Function.comp_def]
      have h2 : (L.map Prod.snd).prod = G_prod := by simp [L, G_prod, List.map_ofFn, Function.comp_def]
      rw [← h1, ← h2]
      refine hlist_prod_clean L f fun p hp u d => ?_
      rcases List.mem_ofFn.mp hp with ⟨r, rfl⟩
      exact sweep_embed_layer_clean (G_circ r) (G_mat r) (hG_impl r) lbl f u d
    -- Adjoint `rawPass†` acts as `G_prodᴴ` on the clean subspace!
    have hundo : ∀ (f : Qubit) (u : QubitVec (sweepTotalQubits m n a_w)) (d : QubitVec n),
        evalCliffordTWord (WUP.GeneralTomography.adjointCliffordTWord rawPass) u (sweepPackClean m n a_w lbl f d) =
          if ∃ d' : QubitVec n, u = sweepPackClean m n a_w lbl f d' then
            G_prodᴴ (fun q => u (sweepDataEmb m n a_w q)) d
          else 0 := fun f u d => by
      rw [WUP.GeneralTomography.evalCliffordTWord_adjoint]
      have hunit_col : ∑ y : QubitVec (sweepTotalQubits m n a_w),
          ‖(evalCliffordTWord rawPass)ᴴ y (sweepPackClean m n a_w lbl f d)‖ ^ 2 = 1 := by
        have hu := evalCliffordTWord_mem_unitary rawPass
        have hHu : (evalCliffordTWord rawPass)ᴴ ∈ Matrix.unitaryGroup _ ℂ := by
          rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
          exact (Matrix.mem_unitaryGroup_iff').mp hu
        have h1 := congrFun₂ ((Matrix.mem_unitaryGroup_iff').mp hHu)
          (sweepPackClean m n a_w lbl f d) (sweepPackClean m n a_w lbl f d)
        rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply_eq] at h1
        have hre := congrArg Complex.re h1
        simp only [Complex.one_re, Matrix.conjTranspose_apply, Complex.re_sum] at hre
        rw [← hre]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        rfl
      have hsub_col : ∑ d' : QubitVec n,
          ‖(evalCliffordTWord rawPass)ᴴ (sweepPackClean m n a_w lbl f d') (sweepPackClean m n a_w lbl f d)‖ ^ 2 = 1 := by
        have h1 : ∀ d' : QubitVec n,
            (evalCliffordTWord rawPass)ᴴ (sweepPackClean m n a_w lbl f d') (sweepPackClean m n a_w lbl f d) =
              G_prodᴴ d' d := fun d' => by
          rw [Matrix.conjTranspose_apply, hraw f]
          have hex : ∃ d₀, sweepPackClean m n a_w lbl f d = sweepPackClean m n a_w lbl f d₀ := ⟨d, rfl⟩
          simp only [hex, ↓reduceIte]
          have hdata : (fun q => sweepPackClean m n a_w lbl f d (sweepDataEmb m n a_w q)) = d :=
            funext fun q => (sweepPackClean_wires m n a_w lbl f d).2.2.2.2.1 q
          rw [hdata]; rfl
        simp_rw [h1]
        have hGu : G_prod * G_prodᴴ = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff).mp hGprod_u
        have h2 := congrFun₂ hGu d d
        rw [Matrix.mul_apply, Matrix.one_apply_eq] at h2
        have hre := congrArg Complex.re h2
        simp only [Complex.one_re, Complex.re_sum] at hre
        rw [← hre]
        refine Finset.sum_congr rfl fun d' _ => ?_
        have hstar : G_prod d d' = star (G_prodᴴ d' d) := by simp [Matrix.conjTranspose_apply]
        rw [hstar, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      by_cases hex : ∃ d' : QubitVec n, u = sweepPackClean m n a_w lbl f d'
      · simp only [hex, ↓reduceIte]; rcases hex with ⟨d', rfl⟩
        rw [Matrix.conjTranspose_apply, hraw f]
        have hex2 : ∃ d₀, sweepPackClean m n a_w lbl f d = sweepPackClean m n a_w lbl f d₀ := ⟨d, rfl⟩
        simp only [hex2, ↓reduceIte]
        have hdata1 : (fun q => sweepPackClean m n a_w lbl f d (sweepDataEmb m n a_w q)) = d :=
          funext fun q => (sweepPackClean_wires m n a_w lbl f d).2.2.2.2.1 q
        have hdata2 : (fun q => sweepPackClean m n a_w lbl f d' (sweepDataEmb m n a_w q)) = d' :=
          funext fun q => (sweepPackClean_wires m n a_w lbl f d').2.2.2.2.1 q
        rw [hdata1, hdata2]; rfl
      · simp only [hex, ↓reduceIte]
        let S := Finset.image (fun d' : QubitVec n => sweepPackClean m n a_w lbl f d') Finset.univ
        have hu_not : u ∉ S := by
          intro hm; rcases Finset.mem_image.mp hm with ⟨d', _, hd'⟩; exact hex ⟨d', hd'.symm⟩
        have hS_sum : ∑ y ∈ S, ‖(evalCliffordTWord rawPass)ᴴ y (sweepPackClean m n a_w lbl f d)‖ ^ 2 = 1 := by
          rw [Finset.sum_image (fun d₁ _ d₂ _ h => (sweepPackClean_inj m n a_w h).2.2)]
          exact hsub_col
        have hcomp_zero : ∑ y ∈ Finset.univ \ S,
            ‖(evalCliffordTWord rawPass)ᴴ y (sweepPackClean m n a_w lbl f d)‖ ^ 2 = 0 := by
          have hadd := Finset.sum_sdiff (Finset.subset_univ S)
            (f := fun y => ‖(evalCliffordTWord rawPass)ᴴ y (sweepPackClean m n a_w lbl f d)‖ ^ 2)
          linarith [hunit_col, hS_sum]
        have hu_sq : ‖(evalCliffordTWord rawPass)ᴴ u (sweepPackClean m n a_w lbl f d)‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hcomp_zero u
            (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu_not⟩)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hu_sq)
    have hcancel : ∀ (f : Qubit) (u : QubitVec (sweepTotalQubits m n a_w)) (d : QubitVec n),
        evalCliffordTWord (fwdPass ++ WUP.GeneralTomography.adjointCliffordTWord rawPass) u (sweepPackClean m n a_w lbl f d) =
          if ∃ d' : QubitVec n, u = sweepPackClean m n a_w lbl f d' then
            (1 : Matrix (QubitVec n) (QubitVec n) ℂ) (fun q => u (sweepDataEmb m n a_w q)) d
          else 0 := fun f u d => by
      rw [evalCliffordTWord_append]
      have hGu : G_prod * G_prodᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff).mp hGprod_u
      have hm := sweep_clean_subspace_mul _ _ lbl f G_prod G_prodᴴ (hfwd f) (hundo f) u d
      rwa [hGu] at hm
    -- Combine `negYWord ++ (fwdPass ++ undoPass)`
    have hsw_eq : singleSweepFlagCircuitWord G_circ gap Q =
        negYWord (sweepFlagWire m n a_w) ++ (fwdPass ++ WUP.GeneralTomography.adjointCliffordTWord rawPass) := by
      simp [singleSweepFlagCircuitWord, fwdPass, rawPass, emb, List.append_assoc]
    rw [hsw_eq, evalCliffordTWord_append, evalCliffordTWord_negY, Matrix.mul_apply]
    have hsum : ∑ y : QubitVec (sweepTotalQubits m n a_w),
        liftSingleQubitGate (sweepFlagWire m n a_w) (-(pauli1Mat .Y)) x y *
        evalCliffordTWord (fwdPass ++ WUP.GeneralTomography.adjointCliffordTWord rawPass) y (sweepPackClean m n a_w lbl flag data) =
        liftSingleQubitGate (sweepFlagWire m n a_w) (-(pauli1Mat .Y)) x (sweepPackClean m n a_w lbl flag data) := by
      rw [Finset.sum_eq_single (sweepPackClean m n a_w lbl flag data)]
      · rw [hcancel]
        have hex : ∃ d', sweepPackClean m n a_w lbl flag data = sweepPackClean m n a_w lbl flag d' := ⟨data, rfl⟩
        simp only [hex, ↓reduceIte]
        have hdata : (fun q => sweepPackClean m n a_w lbl flag data (sweepDataEmb m n a_w q)) = data :=
          funext fun q => (sweepPackClean_wires m n a_w lbl flag data).2.2.2.2.1 q
        rw [hdata, Matrix.one_apply_eq, mul_one]
      · intro y _ hy
        rw [hcancel]
        by_cases hex : ∃ d', y = sweepPackClean m n a_w lbl flag d'
        · rcases hex with ⟨d', rfl⟩
          have hne : d' ≠ data := fun h => hy (by rw [h])
          have hdata : (fun q => sweepPackClean m n a_w lbl flag d' (sweepDataEmb m n a_w q)) = d' :=
            funext fun q => (sweepPackClean_wires m n a_w lbl flag d').2.2.2.2.1 q
          simp [hdata, hne]
        · simp [hex]
      · simp
    rw [hsum]
    unfold liftSingleQubitGate
    have hflag_iff : (∀ j : Fin (sweepTotalQubits m n a_w), j ≠ sweepFlagWire m n a_w →
        x j = sweepPackClean m n a_w lbl flag data j) ↔
        x = sweepPackClean m n a_w lbl (x (sweepFlagWire m n a_w)) data := by
      constructor
      · intro h; funext j
        by_cases hj : j = sweepFlagWire m n a_w
        · subst hj; exact ((sweepPackClean_wires m n a_w lbl _ data).2.2.2.1).symm
        · rw [h j hj]
          unfold sweepPackClean; dsimp only
          have hne : j.val ≠ Nat.clog 2 m + Nat.clog 2 m + 1 := fun hv => hj (Fin.ext hv)
          by_cases h1 : j.val < Nat.clog 2 m
          · simp [h1]
          · by_cases h2 : j.val < Nat.clog 2 m + Nat.clog 2 m
            · simp [h1, h2]
            · by_cases h3 : j.val = Nat.clog 2 m + Nat.clog 2 m
              · simp [h3]
              · simp [h1, h2, h3, hne]
      · intro hx j hj; rw [hx]
        unfold sweepPackClean; dsimp only
        have hne : j.val ≠ Nat.clog 2 m + Nat.clog 2 m + 1 := fun hv => hj (Fin.ext hv)
        by_cases h1 : j.val < Nat.clog 2 m
        · simp [h1]
        · by_cases h2 : j.val < Nat.clog 2 m + Nat.clog 2 m
          · simp [h1, h2]
          · by_cases h3 : j.val = Nat.clog 2 m + Nat.clog 2 m
            · simp [h3]
            · simp [h1, h2, h3, hne]
    by_cases hex : ∃ (f' : Qubit) (d' : QubitVec n), x = sweepPackClean m n a_w lbl f' d'
    · simp only [hex, ↓reduceIte]
      rcases hex with ⟨f', d', rfl⟩
      have hxw := sweepPackClean_wires m n a_w lbl f' d'
      have hdata : (fun q => sweepPackClean m n a_w lbl f' d' (sweepDataEmb m n a_w q)) = d' :=
        funext fun q => hxw.2.2.2.2.1 q
      unfold sweepExtObs
      simp only [hnat_eq, hlt, ↓reduceDIte]
      change (if _ then _ else 0) = (negYFlagOp (1 : HermitianMat (QubitVec n) ℂ)).mat
        ((qubitProdEquiv n).symm _) ((qubitProdEquiv n).symm _)
      rw [negYFlagOp_mat]
      simp only [Matrix.kroneckerMap_apply, qubitProdEquiv, Equiv.coe_fn_symm_mk, Fin.cons_zero, Fin.cons_succ,
        HermitianMat.mat_one, Matrix.one_apply, hxw.2.2.2.1, hdata, (sweepPackClean_wires m n a_w lbl flag data).2.2.2.1]
      by_cases hdd : d' = data
      · subst hdd
        have hcond : ∀ j : Fin (sweepTotalQubits m n a_w), j ≠ sweepFlagWire m n a_w →
            sweepPackClean m n a_w lbl f' d' j = sweepPackClean m n a_w lbl flag d' j :=
          hflag_iff.mpr (by rw [hxw.2.2.2.1])
        rw [ite_eq_left hcond, ite_eq_left rfl, mul_one]
      · have hnot : ¬ ∀ j : Fin (sweepTotalQubits m n a_w), j ≠ sweepFlagWire m n a_w →
            sweepPackClean m n a_w lbl f' d' j = sweepPackClean m n a_w lbl flag data j := fun h =>
          hdd (sweepPackClean_inj m n a_w (hflag_iff.mp h)).2.2
        simp [hnot, hdd]
    · simp only [hex, ↓reduceIte]
      have hnot : ¬ ∀ j : Fin (sweepTotalQubits m n a_w), j ≠ sweepFlagWire m n a_w →
          x j = sweepPackClean m n a_w lbl flag data j := fun h => hex ⟨x (sweepFlagWire m n a_w), data, hflag_iff.mp h⟩
      simp [hnot]

end SweepAllAddresses

/-! ## Section 3: Shared-Suffix Common-Clock Group Block-Encoding (`idxSweepCommonClockGroupEncWord`) -/

section SweepCommonClock

/-- Exact wire-for-wire injective embedding of `singleSweepFlagCircuitWord`
    (`sweepTotalQubits m n a_w`) into `idxLocalTotal (Nat.clog 2 m) J q_b q_D a_w (n + 1)`
    using **ZERO extra ancillas** (maps `sweepLblWire` -> `idxAddrEmb`, `sweepAncWire` -> `idxSelAncEmb`,
    `sweepEqFlagWire` -> `idxSelFlag`, `sweepWorkWire` -> `idxObsEmb g [0..a_w-1]`,
    `sweepFlagWire` -> `idxObsEmb g a_w`, `sweepDataEmb` -> `idxObsEmb g [a_w+1..a_w+n]`)! -/
def sweepInIdxEmb {m J q_b q_D n a_w : ℕ} (g : Fin J) :
    Fin (sweepTotalQubits m n a_w) ↪ Fin (idxLocalTotal (Nat.clog 2 m) J q_b q_D a_w (n + 1)) where
  toFun u :=
    let q_M := Nat.clog 2 m
    if h1 : u.val < q_M then
      idxAddrEmb q_M J q_b q_D a_w (n + 1) ⟨u.val, h1⟩
    else if h2 : u.val < q_M + q_M then
      idxSelAncEmb q_M J q_b q_D a_w (n + 1) ⟨u.val - q_M, by omega⟩
    else if h3 : u.val = q_M + q_M then
      idxSelFlag q_M J q_b q_D a_w (n + 1)
    else if h4 : u.val = q_M + q_M + 1 then
      idxObsEmb (q_M := q_M) (q_b := q_b) (q_D := q_D) (a := a_w) (n := n + 1) g ⟨a_w, by omega⟩
    else if h5 : u.val < q_M + q_M + 1 + 1 + n then
      idxObsEmb (q_M := q_M) (q_b := q_b) (q_D := q_D) (a := a_w) (n := n + 1) g
        ⟨a_w + 1 + (u.val - (q_M + q_M + 1 + 1)), by omega⟩
    else
      idxObsEmb (q_M := q_M) (q_b := q_b) (q_D := q_D) (a := a_w) (n := n + 1) g
        ⟨u.val - (q_M + q_M + 1 + 1 + n), by have := u.isLt; unfold sweepTotalQubits at this; omega⟩
  inj' := by
    intro u₁ u₂ heq
    let q_M := Nat.clog 2 m
    have h_addr_selAnc : ∀ r s, idxAddrEmb q_M J q_b q_D a_w (n + 1) r ≠ idxSelAncEmb q_M J q_b q_D a_w (n + 1) s :=
      fun r s h => by
        have hv := congrArg Fin.val h; simp only [offsetEmb_apply, idxAncWidth, ccAncWidth] at hv
        have := s.isLt; omega
    have h_flag_selAnc : ∀ s, idxSelFlag q_M J q_b q_D a_w (n + 1) ≠ idxSelAncEmb q_M J q_b q_D a_w (n + 1) s :=
      fun s h => by
        have hv := congrArg Fin.val h; simp only [offsetEmb_apply] at hv; have := s.isLt; omega
    have h_flag_addr : ∀ r, idxSelFlag q_M J q_b q_D a_w (n + 1) ≠ idxAddrEmb q_M J q_b q_D a_w (n + 1) r :=
      fun r h => by
        have hv := congrArg Fin.val h; simp only [offsetEmb_apply, idxAncWidth, ccAncWidth] at hv; omega
    have h_flag_obs : ∀ r, idxSelFlag q_M J q_b q_D a_w (n + 1) ≠
        idxObsEmb (q_M := q_M) (q_b := q_b) (q_D := q_D) (a := a_w) (n := n + 1) g r := fun r h => by
      have hv := congrArg Fin.val h; rw [idxObsEmb_val] at hv; dsimp only at hv
      split_ifs at hv with hr
      · omega
      · rw [idxCCEmb_val] at hv
        have hge : ¬ (ccGroupSlots (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g 0
            ⟨r.val - a_w, by have := r.isLt; omega⟩).val < idxAncWidth q_M q_b q_D a_w := by
          simp only [ccGroupSlots, offsetEmb_apply, idxAncWidth]; omega
        rw [ite_eq_right hge] at hv
        simp only [ccGroupSlots, offsetEmb_apply, ccAncWidth] at hv; omega
    have h_addr_obs : ∀ r s, idxAddrEmb q_M J q_b q_D a_w (n + 1) r ≠
        idxObsEmb (q_M := q_M) (q_b := q_b) (q_D := q_D) (a := a_w) (n := n + 1) g s := fun r s h => by
      have hv := congrArg Fin.val h; rw [offsetEmb_apply, idxObsEmb_val] at hv
      split_ifs at hv with hs
      · unfold idxAncWidth ccAncWidth at hv; omega
      · rw [idxCCEmb_val] at hv
        have hge : ¬ (ccGroupSlots (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g 0
            ⟨s.val - a_w, by have := s.isLt; omega⟩).val < idxAncWidth q_M q_b q_D a_w := by
          simp only [ccGroupSlots, offsetEmb_apply, idxAncWidth]; omega
        rw [ite_eq_right hge] at hv
        simp only [ccGroupSlots, offsetEmb_apply, idxAncWidth] at hv
        have := r.isLt; omega
    have h_selAnc_obs : ∀ r s, idxSelAncEmb q_M J q_b q_D a_w (n + 1) r ≠
        idxObsEmb (q_M := q_M) (q_b := q_b) (q_D := q_D) (a := a_w) (n := n + 1) g s := fun r s h => by
      have hv := congrArg Fin.val h; rw [offsetEmb_apply, idxObsEmb_val] at hv
      split_ifs at hv with hs
      · omega
      · rw [idxCCEmb_val] at hv
        have hge : ¬ (ccGroupSlots (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g 0
            ⟨s.val - a_w, by have := s.isLt; omega⟩).val < idxAncWidth q_M q_b q_D a_w := by
          simp only [ccGroupSlots, offsetEmb_apply, idxAncWidth]; omega
        rw [ite_eq_right hge] at hv
        simp only [ccGroupSlots, offsetEmb_apply, ccAncWidth] at hv
        have := r.isLt; omega
    dsimp only at heq
    split_ifs at heq
    · exact Fin.ext (by have h := congrArg Fin.val ((idxAddrEmb q_M J q_b q_D a_w (n + 1)).injective heq); simpa using h)
    · exact (h_addr_selAnc _ _ heq).elim
    · exact (h_flag_addr _ heq.symm).elim
    · exact (h_addr_obs _ _ heq).elim
    · exact (h_addr_obs _ _ heq).elim
    · exact (h_addr_obs _ _ heq).elim
    · exact (h_addr_selAnc _ _ heq.symm).elim
    · exact Fin.ext (by have h := congrArg Fin.val ((idxSelAncEmb q_M J q_b q_D a_w (n + 1)).injective heq); dsimp only at h; omega)
    · exact (h_flag_selAnc _ heq.symm).elim
    · exact (h_selAnc_obs _ _ heq).elim
    · exact (h_selAnc_obs _ _ heq).elim
    · exact (h_selAnc_obs _ _ heq).elim
    · exact (h_flag_addr _ heq).elim
    · exact (h_flag_selAnc _ heq).elim
    · exact Fin.ext (by omega)
    · exact (h_flag_obs _ heq).elim
    · exact (h_flag_obs _ heq).elim
    · exact (h_flag_obs _ heq).elim
    · exact (h_addr_obs _ _ heq.symm).elim
    · exact (h_selAnc_obs _ _ heq.symm).elim
    · exact (h_flag_obs _ heq.symm).elim
    · exact Fin.ext (by omega)
    · exfalso; have h := congrArg Fin.val ((idxObsEmb g).injective heq); dsimp only at h; omega
    · exfalso; have h := congrArg Fin.val ((idxObsEmb g).injective heq); dsimp only at h
      have := u₂.isLt; unfold sweepTotalQubits at this; omega
    · exact (h_addr_obs _ _ heq.symm).elim
    · exact (h_selAnc_obs _ _ heq.symm).elim
    · exact (h_flag_obs _ heq.symm).elim
    · exfalso; have h := congrArg Fin.val ((idxObsEmb g).injective heq); dsimp only at h; omega
    · exact Fin.ext (by have h := congrArg Fin.val ((idxObsEmb g).injective heq); dsimp only at h; omega)
    · exfalso; have h := congrArg Fin.val ((idxObsEmb g).injective heq); dsimp only at h
      have := u₂.isLt; unfold sweepTotalQubits at this; omega
    · exact (h_addr_obs _ _ heq.symm).elim
    · exact (h_selAnc_obs _ _ heq.symm).elim
    · exact (h_flag_obs _ heq.symm).elim
    · exfalso; have h := congrArg Fin.val ((idxObsEmb g).injective heq); dsimp only at h
      have := u₁.isLt; unfold sweepTotalQubits at this; omega
    · exfalso; have h := congrArg Fin.val ((idxObsEmb g).injective heq); dsimp only at h
      have := u₁.isLt; unfold sweepTotalQubits at this; omega
    · exact Fin.ext (by have h := congrArg Fin.val ((idxObsEmb g).injective heq); dsimp only at h; omega)

/-- **Shared-Suffix Common-Clock Group Block-Encoding Word (`idxSweepCommonClockGroupEncWord`):**
    Replaces `ctrlSelectCircuitWord` (cost `O(m S)`) directly with ONE 1-controlled call to
    `singleSweepFlagCircuitWord G_circ gap Q` (cost `O(Ξ * gateCount)`, ZERO `m * S`!),
    using ZERO extra ancillas! -/
def idxSweepCommonClockGroupEncWord {R m n a_w N J q_b q_D : ℕ}
    (fsk : FiniteSynthSpec) (p_g : ℕ)
    (ctrl : Fin N) (emb : Fin (idxLocalTotal (Nat.clog 2 m) J q_b q_D a_w (n + 1)) ↪ Fin N)
    (hctrl : ∀ r, ctrl ≠ emb r) (g : Fin J)
    (G_circ : Fin R → List (CliffordTGate (n + a_w)))
    (gap : Fin m → Fin R) (Q : Fin m → PauliString n) : List (CliffordTGate N) :=
  let q_M := Nat.clog 2 m
  let embCC := (idxCCEmb q_M J q_b q_D a_w (n + 1)).trans emb
  let w_prep := WUP.GeneralTomography.embedCliffordTWord embCC (ccPrepWord (a := a_w + q_M + 1) g)
  let w_pad := ccCtrlPadWord (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1)
    ctrl embCC (fun r => hctrl (idxCCEmb q_M J q_b q_D a_w (n + 1) r))
  let w_sel := ctrl1CliffordTWord fsk p_g ctrl
    ((sweepInIdxEmb (m := m) (J := J) (q_b := q_b) (q_D := q_D) (n := n) (a_w := a_w) g).trans emb)
    (fun r => hctrl (sweepInIdxEmb g r))
    (singleSweepFlagCircuitWord G_circ gap Q)
  WUP.GeneralTomography.adjointCliffordTWord w_prep ++ (w_pad ++ w_sel) ++ w_prep

/-- Exact local unitary target of `idxSweepCommonClockGroupEncWord`. -/
def idxSweepCommonClockGroupEncTarget {R m n a_w J q_b q_D : ℕ} (g : Fin J)
    (G_circ : Fin R → List (CliffordTGate (n + a_w)))
    (gap : Fin m → Fin R) (Q : Fin m → PauliString n) :
    Matrix (QubitVec (idxLocalTotal (Nat.clog 2 m) J q_b q_D a_w (n + 1)))
      (QubitVec (idxLocalTotal (Nat.clog 2 m) J q_b q_D a_w (n + 1))) ℂ :=
  let q_M := Nat.clog 2 m
  let P := liftSubsetMat (idxCCEmb q_M J q_b q_D a_w (n + 1)) (evalCliffordTWord (ccPrepWord (a := a_w + q_M + 1) g))
  let Pad := liftSubsetMat (idxCCEmb q_M J q_b q_D a_w (n + 1)) (evalCliffordTWord (ccLocalPadWord J q_b q_D (a_w + q_M + 1) (n + 1)))
  let Sel := liftSubsetMat (sweepInIdxEmb (m := m) (J := J) (q_b := q_b) (q_D := q_D) (n := n) (a_w := a_w) g)
    (evalCliffordTWord (singleSweepFlagCircuitWord G_circ gap Q))
  Pᴴ * (Pad * Sel) * P

lemma sweep_ccPrep_preserves_shAnc {J q_b q_D a_ext n : ℕ} (g : Fin J)
    (dv : QubitVec (ccDataWidth J q_b q_D n))
    (z : QubitVec (ccLocalTotal J q_b q_D a_ext n))
    (hne : evalCliffordTWord (ccPrepWord (a := a_ext) g) z
      (splitAddEquiv (ccAncWidth q_b q_D a_ext) (ccDataWidth J q_b q_D n) (0, dv)) ≠ 0) :
    ∀ r : Fin a_ext, z (ccShAncEmb J q_b q_D a_ext n r) = 0 := by
  let x0 := splitAddEquiv (ccAncWidth q_b q_D a_ext) (ccDataWidth J q_b q_D n) (0, dv)
  obtain ⟨π_rt, hrt_eval, hrt_out, _⟩ := evalCliffordTWord_route q_b n
    (ccURegEmb J q_b q_D a_ext n) (ccGroupSlots (a := a_ext) g)
    (fun s q r h => by
      have hv := congrArg Fin.val h; simp only [ccGroupSlots, offsetEmb_apply, ccAncWidth] at hv
      have := r.isLt; omega)
    (ccGroupSlots_inj g)
  obtain ⟨π_lt, hlt_eval, hlt_clean⟩ := evalCliffordTWord_ltCmp q_D
    (ccVRegEmb J q_b q_D a_ext n) (ccJRegEmb J q_b q_D a_ext n)
    (ccEnCC J q_b q_D a_ext n) (ccBorEmb J q_b q_D a_ext n)
    (ccS1 J q_b q_D a_ext n) (ccS2 J q_b q_D a_ext n)
    (ccBorEmb J q_b q_D a_ext n).injective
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
  have hprep_eq : evalCliffordTWord (ccPrepWord (a := a_ext) g) =
      permMat π_rt * permMat π_lt *
        (evalCliffordTWord (hadamardLayerWord (ccVRegEmb J q_b q_D a_ext n)) *
         evalCliffordTWord (hadamardLayerWord (ccURegEmb J q_b q_D a_ext n))) := by
    simp only [ccPrepWord, evalCliffordTWord_append, hrt_eval, hlt_eval, Matrix.mul_assoc]
  rw [hprep_eq, permMat_mul, Matrix.mul_apply] at hne
  have hex : ∃ w : QubitVec (ccLocalTotal J q_b q_D a_ext n),
      permMat (π_lt.trans π_rt) z w ≠ 0 ∧
      (evalCliffordTWord (hadamardLayerWord (ccVRegEmb J q_b q_D a_ext n)) *
       evalCliffordTWord (hadamardLayerWord (ccURegEmb J q_b q_D a_ext n))) w x0 ≠ 0 := by
    by_contra hall; push Not at hall
    apply hne; refine Finset.sum_eq_zero fun w _ => ?_
    by_cases h1 : permMat (π_lt.trans π_rt) z w = 0
    · rw [h1, zero_mul]
    · rw [hall w h1, mul_zero]
  obtain ⟨w, hzw, hwx⟩ := hex
  have hz_eq : z = π_rt (π_lt w) := by
    simp only [permMat] at hzw; by_contra hne_z; exact hzw (ite_eq_right hne_z)
  rw [Matrix.mul_apply] at hwx
  have hex2 : ∃ w1 : QubitVec (ccLocalTotal J q_b q_D a_ext n),
      evalCliffordTWord (hadamardLayerWord (ccVRegEmb J q_b q_D a_ext n)) w w1 ≠ 0 ∧
      evalCliffordTWord (hadamardLayerWord (ccURegEmb J q_b q_D a_ext n)) w1 x0 ≠ 0 := by
    by_contra hall; push Not at hall
    apply hwx; refine Finset.sum_eq_zero fun w1 _ => ?_
    by_cases h1 : evalCliffordTWord (hadamardLayerWord (ccVRegEmb J q_b q_D a_ext n)) w w1 = 0
    · rw [h1, zero_mul]
    · rw [hall w1 h1, mul_zero]
  obtain ⟨w1, hw_v, hw1_u⟩ := hex2
  rw [evalCliffordTWord_hadamardLayer _ (ccVRegEmb J q_b q_D a_ext n).injective] at hw_v
  rw [evalCliffordTWord_hadamardLayer _ (ccURegEmb J q_b q_D a_ext n).injective] at hw1_u
  have hout_v : ∀ u, u ∉ Set.range (ccVRegEmb J q_b q_D a_ext n) → w u = w1 u := by
    by_contra hn; exact hw_v (ite_eq_right hn)
  have hout_u : ∀ u, u ∉ Set.range (ccURegEmb J q_b q_D a_ext n) → w1 u = x0 u := by
    by_contra hn; exact hw1_u (ite_eq_right hn)
  have hx0_anc : ∀ u : Fin (ccLocalTotal J q_b q_D a_ext n), u.val < ccAncWidth q_b q_D a_ext → x0 u = 0 := fun u hu => by
    simp [x0, splitAddEquiv, hu]
  have hw_anc_eq : ∀ u : Fin (ccLocalTotal J q_b q_D a_ext n),
      u ∉ Set.range (ccVRegEmb J q_b q_D a_ext n) →
      u ∉ Set.range (ccURegEmb J q_b q_D a_ext n) →
      u.val < ccAncWidth q_b q_D a_ext → w u = 0 := fun u hv hu ha => by
    rw [hout_v u hv, hout_u u hu, hx0_anc u ha]
  have hlt_w : π_lt w = Function.update w (ccEnCC J q_b q_D a_ext n)
      (if qubitVecToNat (fun r => w (ccVRegEmb J q_b q_D a_ext n r)) <
          qubitVecToNat (fun r => w (ccJRegEmb J q_b q_D a_ext n r))
        then 1 - w (ccEnCC J q_b q_D a_ext n) else w (ccEnCC J q_b q_D a_ext n)) := by
    apply hlt_clean w
    · intro k; exact hw_anc_eq _
        (fun ⟨r, hr⟩ => offsetEmb_disj _ _ (Or.inl (by omega)) r k hr)
        (fun ⟨r, hr⟩ => offsetEmb_disj _ _ (Or.inl (by omega)) r k hr)
        (by rw [offsetEmb_apply]; unfold ccAncWidth; have := k.isLt; omega)
    · exact hw_anc_eq _
        (fun ⟨r, hr⟩ => offsetEmb_ne_wire _ _ (Or.inr (by omega)) r hr.symm)
        (fun ⟨r, hr⟩ => offsetEmb_ne_wire _ _ (Or.inr (by omega)) r hr.symm)
        (by change a_ext + q_b + q_D + (q_D + 1) < ccAncWidth q_b q_D a_ext; unfold ccAncWidth; omega)
    · exact hw_anc_eq _
        (fun ⟨r, hr⟩ => offsetEmb_ne_wire _ _ (Or.inr (by omega)) r hr.symm)
        (fun ⟨r, hr⟩ => offsetEmb_ne_wire _ _ (Or.inr (by omega)) r hr.symm)
        (by change a_ext + q_b + q_D + (q_D + 1) + 1 < ccAncWidth q_b q_D a_ext; unfold ccAncWidth; omega)
  intro r
  rw [hz_eq, hrt_out _ _ (fun s q h => by
      have hv := congrArg Fin.val h; simp only [ccGroupSlots, offsetEmb_apply, ccAncWidth] at hv
      have := r.isLt; omega),
    hlt_w, Function.update_of_ne (offsetEmb_ne_wire _ _ (Or.inr (by omega)) r).symm]
  exact hw_anc_eq _
    (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inr (by omega)) s r hs)
    (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inr (by omega)) s r hs)
    (by rw [offsetEmb_apply]; unfold ccAncWidth; have := r.isLt; omega)

/-- Helper: conjugating `ctrlEmbeddedMat ctrl emb M` by a unitary `liftSubsetMat emb P` acting only inside `emb`. -/
lemma sweep_conj_ctrlEmbeddedMat {d N : ℕ}
    (ctrl : Fin N) (emb : Fin d ↪ Fin N) (hctrl : ∀ r, ctrl ≠ emb r)
    (P M : Matrix (QubitVec d) (QubitVec d) ℂ) (hP : P ∈ Matrix.unitaryGroup (QubitVec d) ℂ) :
    liftSubsetMat emb Pᴴ * ctrlEmbeddedMat ctrl emb M * liftSubsetMat emb P =
      ctrlEmbeddedMat ctrl emb (Pᴴ * M * P) := by
  have hP'P : Pᴴ * P = 1 := by simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hP
  have hstep : ∀ (U V : Matrix (QubitVec d) (QubitVec d) ℂ) (y x : QubitVec N),
      (liftSubsetMat emb U * ctrlEmbeddedMat ctrl emb V) y x =
        if y ctrl = 1 ∧ x ctrl = 1 then
          if ∀ j, j ∉ Set.range emb → y j = x j then
            (U * V) (fun r => y (emb r)) (fun r => x (emb r))
          else 0
        else if y ctrl = 0 ∧ x ctrl = 0 then
          if ∀ j, j ∉ Set.range emb → y j = x j then
            U (fun r => y (emb r)) (fun r => x (emb r))
          else 0
        else 0 := by
    intro U V y x
    rw [Matrix.mul_apply]
    have hsum : ∑ z : QubitVec N, liftSubsetMat emb U y z * ctrlEmbeddedMat ctrl emb V z x =
        if y ctrl = x ctrl ∧ ∀ j, j ∉ Set.range emb → y j = x j then
          if x ctrl = 1 then
            (U * V) (fun r => y (emb r)) (fun r => x (emb r))
          else
            U (fun r => y (emb r)) (fun r => x (emb r))
        else 0 := by
      by_cases hctrl_eq : y ctrl = x ctrl ∧ ∀ j, j ∉ Set.range emb → y j = x j
      · rw [ite_eq_left hctrl_eq]
        by_cases hx1 : x ctrl = 1
        · rw [ite_eq_left hx1, Matrix.mul_apply]
          let mkZ : QubitVec d → QubitVec N := fun v u =>
            if hu : u ∈ Set.range emb then v (Classical.choose hu) else x u
          have hmkZ_in : ∀ v r, mkZ v (emb r) = v r := fun v r => by
            dsimp only [mkZ]; rw [dite_eq_left ⟨r, rfl⟩]
            congr 1; exact emb.injective (Classical.choose_spec (⟨r, rfl⟩ : emb r ∈ Set.range emb))
          have hmkZ_out : ∀ v u, u ∉ Set.range emb → mkZ v u = x u := fun v u hu => by
            dsimp only [mkZ]; rw [dite_eq_right hu]
          have hmkZ_inj : Function.Injective mkZ := fun v₁ v₂ h => funext fun r => by
            have := congrFun h (emb r); rwa [hmkZ_in, hmkZ_in] at this
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.image mkZ Finset.univ))]
          · rw [Finset.sum_image (fun v₁ _ v₂ _ h => hmkZ_inj h)]
            refine Finset.sum_congr rfl fun v _ => ?_
            have hz_out : ∀ j, j ∉ Set.range emb → mkZ v j = x j := hmkZ_out v
            have hyz_out : ∀ j, j ∉ Set.range emb → y j = mkZ v j := fun j hj => (hctrl_eq.2 j hj).trans (hz_out j hj).symm
            have hz1 : mkZ v ctrl = 1 := by rw [hz_out ctrl (fun ⟨r, hr⟩ => hctrl r hr.symm), hx1]
            unfold ctrlEmbeddedMat; unfold liftSubsetMat
            rw [ite_eq_left hyz_out, ite_eq_left ⟨hz1, hx1⟩, ite_eq_left hz_out]
            simp only [hmkZ_in]
          · intro z _ hz
            by_cases hzo : ∀ j, j ∉ Set.range emb → z j = x j
            · exfalso; apply hz
              refine Finset.mem_image.mpr ⟨fun r => z (emb r), Finset.mem_univ _, funext fun u => ?_⟩
              by_cases hu : u ∈ Set.range emb
              · rcases hu with ⟨r, rfl⟩; exact hmkZ_in (fun r => z (emb r)) r
              · exact (hmkZ_out (fun r => z (emb r)) u hu).trans (hzo u hu).symm
            · unfold ctrlEmbeddedMat; unfold liftSubsetMat
              by_cases hzc : z ctrl = 1 ∧ x ctrl = 1
              · rw [ite_eq_left hzc, ite_eq_right hzo, mul_zero]
              · have hne : z ≠ x := fun h => hzo (fun j _ => congrFun h j)
                rw [ite_eq_right hzc, ite_eq_right hne, mul_zero]
        · rw [ite_eq_right hx1]
          rw [Finset.sum_eq_single x]
          · unfold ctrlEmbeddedMat; unfold liftSubsetMat
            rw [ite_eq_left hctrl_eq.2, ite_eq_right (fun h => hx1 h.2), ite_eq_left rfl, mul_one]
          · intro z _ hzx
            unfold ctrlEmbeddedMat
            rw [ite_eq_right (fun h => hx1 h.2), ite_eq_right hzx, mul_zero]
          · simp
      · rw [ite_eq_right hctrl_eq]
        refine Finset.sum_eq_zero fun z _ => ?_
        by_cases h1 : ∀ j, j ∉ Set.range emb → y j = z j
        · have h2 : ¬ (∀ j, j ∉ Set.range emb → z j = x j) := fun hz => by
            apply hctrl_eq; refine ⟨?_, fun j hj => (h1 j hj).trans (hz j hj)⟩
            exact (h1 ctrl (fun ⟨r, hr⟩ => hctrl r hr.symm)).trans (hz ctrl (fun ⟨r, hr⟩ => hctrl r hr.symm))
          unfold ctrlEmbeddedMat; unfold liftSubsetMat
          by_cases hzc : z ctrl = 1 ∧ x ctrl = 1
          · rw [ite_eq_left hzc, ite_eq_right h2, mul_zero]
          · have hne : z ≠ x := fun h => h2 (fun j _ => congrFun h j)
            rw [ite_eq_right hzc, ite_eq_right hne, mul_zero]
        · unfold liftSubsetMat
          rw [ite_eq_right h1, zero_mul]
    rw [hsum]
    have hq_cases : ∀ q : Qubit, q = 0 ∨ q = 1 := fun q => by fin_cases q <;> simp
    rcases hq_cases (y ctrl) with hy | hy <;> rcases hq_cases (x ctrl) with hx | hx <;> simp [hy, hx]
  ext y x
  rw [Matrix.mul_apply]
  have hsum : ∑ z : QubitVec N, (liftSubsetMat emb Pᴴ * ctrlEmbeddedMat ctrl emb M) y z * liftSubsetMat emb P z x =
      if y ctrl = 1 ∧ x ctrl = 1 then
        if ∀ j, j ∉ Set.range emb → y j = x j then
          (Pᴴ * M * P) (fun r => y (emb r)) (fun r => x (emb r))
        else 0
      else if y = x then 1 else 0 := by
    let mkZ : QubitVec d → QubitVec N := fun v u =>
      if hu : u ∈ Set.range emb then v (Classical.choose hu) else x u
    have hmkZ_in : ∀ v r, mkZ v (emb r) = v r := fun v r => by
      dsimp only [mkZ]; rw [dite_eq_left ⟨r, rfl⟩]
      congr 1; exact emb.injective (Classical.choose_spec (⟨r, rfl⟩ : emb r ∈ Set.range emb))
    have hmkZ_out : ∀ v u, u ∉ Set.range emb → mkZ v u = x u := fun v u hu => by
      dsimp only [mkZ]; rw [dite_eq_right hu]
    have hmkZ_inj : Function.Injective mkZ := fun v₁ v₂ h => funext fun r => by
      have := congrFun h (emb r); rwa [hmkZ_in, hmkZ_in] at this
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.image mkZ Finset.univ))]
    · rw [Finset.sum_image (fun v₁ _ v₂ _ h => hmkZ_inj h)]
      have hterm : ∀ v : QubitVec d,
          (liftSubsetMat emb Pᴴ * ctrlEmbeddedMat ctrl emb M) y (mkZ v) * liftSubsetMat emb P (mkZ v) x =
            if ∀ j, j ∉ Set.range emb → y j = x j then
              if y ctrl = 1 ∧ x ctrl = 1 then
                (Pᴴ * M) (fun r => y (emb r)) v * P v (fun r => x (emb r))
              else if y ctrl = 0 ∧ x ctrl = 0 then
                Pᴴ (fun r => y (emb r)) v * P v (fun r => x (emb r))
              else 0
            else 0 := fun v => by
        rw [hstep Pᴴ M y (mkZ v)]
        have hz_ctrl : mkZ v ctrl = x ctrl := hmkZ_out v ctrl (fun ⟨r, hr⟩ => hctrl r hr.symm)
        have hz_out : ∀ j, j ∉ Set.range emb → mkZ v j = x j := hmkZ_out v
        have hyz_iff : (∀ j, j ∉ Set.range emb → y j = mkZ v j) ↔ (∀ j, j ∉ Set.range emb → y j = x j) :=
          ⟨fun h j hj => (h j hj).trans (hz_out j hj), fun h j hj => (h j hj).trans (hz_out j hj).symm⟩
        unfold liftSubsetMat
        rw [ite_eq_left hz_out]
        simp only [hz_ctrl, hmkZ_in]
        by_cases ho : ∀ j, j ∉ Set.range emb → y j = x j
        · rw [ite_eq_left ho]
          have hyz : ∀ j, j ∉ Set.range emb → y j = mkZ v j := hyz_iff.mpr ho
          by_cases h1 : y ctrl = 1 ∧ x ctrl = 1
          · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left hyz]
          · rw [ite_eq_right h1, ite_eq_right h1]
            by_cases h0 : y ctrl = 0 ∧ x ctrl = 0
            · rw [ite_eq_left h0, ite_eq_left h0, ite_eq_left hyz]
            · rw [ite_eq_right h0, ite_eq_right h0, zero_mul]
        · rw [ite_eq_right ho]
          have hnyz : ¬ ∀ j, j ∉ Set.range emb → y j = mkZ v j := hyz_iff.not.mpr ho
          simp only [ite_eq_right hnyz, zero_mul, ite_self]
      simp_rw [hterm]
      by_cases ho : ∀ j, j ∉ Set.range emb → y j = x j
      · simp_rw [ite_eq_left ho]
        by_cases h1 : y ctrl = 1 ∧ x ctrl = 1
        · simp_rw [ite_eq_left h1]; rfl
        · simp_rw [ite_eq_right h1]
          have hq_cases : ∀ q : Qubit, q = 0 ∨ q = 1 := fun q => by fin_cases q <;> simp
          rcases hq_cases (y ctrl) with hy0 | hy1 <;> rcases hq_cases (x ctrl) with hx0 | hx1
          · simp only [hy0, hx0, and_self, ↓reduceIte]
            change (Pᴴ * P) (fun r => y (emb r)) (fun r => x (emb r)) = _
            rw [hP'P, Matrix.one_apply]
            have hiff : (fun r => y (emb r)) = (fun r => x (emb r)) ↔ y = x :=
              ⟨fun h => funext fun u => if hu : u ∈ Set.range emb then let ⟨r, hr⟩ := hu; hr ▸ congrFun h r else ho u hu,
               fun h => by rw [h]⟩
            simp only [hiff]
          · have hne : y ≠ x := fun h => by rw [h, hx1] at hy0; exact (by decide : (1 : Qubit) ≠ 0) hy0
            simp [hy0, hx1, hne]
          · have hne : y ≠ x := fun h => by rw [h, hx0] at hy1; exact (by decide : (0 : Qubit) ≠ 1) hy1
            simp [hy1, hx0, hne]
          · exact (h1 ⟨hy1, hx1⟩).elim
      · simp_rw [ite_eq_right ho]
        rw [Finset.sum_const_zero]
        have hne : y ≠ x := fun h => ho (fun j _ => congrFun h j)
        by_cases h1 : y ctrl = 1 ∧ x ctrl = 1
        · rw [ite_eq_left h1]
        · rw [ite_eq_right h1, ite_eq_right hne]
    · intro z _ hz
      have hzo : ¬ ∀ j, j ∉ Set.range emb → z j = x j := fun h => by
        apply hz
        refine Finset.mem_image.mpr ⟨fun r => z (emb r), Finset.mem_univ _, funext fun u => ?_⟩
        by_cases hu : u ∈ Set.range emb
        · rcases hu with ⟨r, rfl⟩; exact hmkZ_in (fun r => z (emb r)) r
        · exact (hmkZ_out (fun r => z (emb r)) u hu).trans (h u hu).symm
      unfold liftSubsetMat; rw [ite_eq_right hzo, mul_zero]
  exact hsum

def sweepNoLblEmb (m n a_w : ℕ) :
    Fin ((a_w + Nat.clog 2 m + 1) + (n + 1)) ↪ Fin (sweepTotalQubits m n a_w) where
  toFun r :=
    let q_M := Nat.clog 2 m
    if h1 : r.val < a_w then sweepWorkWire m n a_w ⟨r.val, h1⟩
    else if h2 : r.val < a_w + q_M then sweepAncWire m n a_w ⟨r.val - a_w, by omega⟩
    else if h3 : r.val = a_w + q_M then sweepEqFlagWire m n a_w
    else if h4 : r.val = a_w + q_M + 1 then sweepFlagWire m n a_w
    else sweepDataEmb m n a_w ⟨r.val - (a_w + q_M + 2), by have := r.isLt; omega⟩
  inj' := by
    intro r₁ r₂ h
    have hv := congrArg Fin.val h; dsimp only at hv
    have hr1 := r₁.isLt; have hr2 := r₂.isLt
    have hdw : ∀ q : Fin n, (sweepDataEmb m n a_w q).val = Nat.clog 2 m + Nat.clog 2 m + 1 + 1 + q.val := fun _ => rfl
    split_ifs at hv <;>
      simp only [sweepWorkWire, sweepAncWire, sweepEqFlagWire, sweepFlagWire, hdw] at hv <;>
      exact Fin.ext (by omega)

lemma sweepNoLblEmb_work (m n a_w : ℕ) {r : Fin ((a_w + Nat.clog 2 m + 1) + (n + 1))}
    (h1 : r.val < a_w) :
    sweepNoLblEmb m n a_w r = sweepWorkWire m n a_w ⟨r.val, h1⟩ := by
  change (if h : r.val < a_w then sweepWorkWire m n a_w ⟨r.val, h⟩ else _) = _
  exact dite_eq_left h1

lemma sweepNoLblEmb_anc (m n a_w : ℕ) {r : Fin ((a_w + Nat.clog 2 m + 1) + (n + 1))}
    (h1 : ¬ r.val < a_w) (h2 : r.val < a_w + Nat.clog 2 m) :
    sweepNoLblEmb m n a_w r = sweepAncWire m n a_w ⟨r.val - a_w, by omega⟩ := by
  change (if _ : r.val < a_w then _ else if _ : r.val < a_w + Nat.clog 2 m then _ else _) = _
  rw [dite_eq_right h1, dite_eq_left h2]

lemma sweepNoLblEmb_eqFlag (m n a_w : ℕ) {r : Fin ((a_w + Nat.clog 2 m + 1) + (n + 1))}
    (h3 : r.val = a_w + Nat.clog 2 m) :
    sweepNoLblEmb m n a_w r = sweepEqFlagWire m n a_w := by
  change (if _ : r.val < a_w then _ else if _ : r.val < a_w + Nat.clog 2 m then _
    else if _ : r.val = a_w + Nat.clog 2 m then _ else _) = _
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left h3]

lemma sweepNoLblEmb_flag (m n a_w : ℕ) {r : Fin ((a_w + Nat.clog 2 m + 1) + (n + 1))}
    (h4 : r.val = a_w + Nat.clog 2 m + 1) :
    sweepNoLblEmb m n a_w r = sweepFlagWire m n a_w := by
  change (if _ : r.val < a_w then _ else if _ : r.val < a_w + Nat.clog 2 m then _
    else if _ : r.val = a_w + Nat.clog 2 m then _ else if _ : r.val = a_w + Nat.clog 2 m + 1 then _ else _) = _
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left h4]

lemma sweepNoLblEmb_data (m n a_w : ℕ) {r : Fin ((a_w + Nat.clog 2 m + 1) + (n + 1))}
    (h5 : a_w + Nat.clog 2 m + 2 ≤ r.val) :
    sweepNoLblEmb m n a_w r = sweepDataEmb m n a_w ⟨r.val - (a_w + Nat.clog 2 m + 2), by have := r.isLt; omega⟩ := by
  change (if _ : r.val < a_w then _ else if _ : r.val < a_w + Nat.clog 2 m then _
    else if _ : r.val = a_w + Nat.clog 2 m then _ else if _ : r.val = a_w + Nat.clog 2 m + 1 then _ else _) = _
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]

lemma sweepNoLblEmb_comp {m J q_b q_D n a_w : ℕ} (g : Fin J)
    (r : Fin ((a_w + Nat.clog 2 m + 1) + (n + 1))) :
    sweepInIdxEmb (m := m) (J := J) (q_b := q_b) (q_D := q_D) (n := n) (a_w := a_w) g (sweepNoLblEmb m n a_w r) =
      idxCCEmb (Nat.clog 2 m) J q_b q_D a_w (n + 1)
        (ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + Nat.clog 2 m + 1) (n := n + 1) g r) := by
  let q_M := Nat.clog 2 m
  apply Fin.ext
  by_cases h1 : r.val < a_w
  · rw [sweepNoLblEmb_work m n a_w h1]
    have hlt_sh : r.val < a_w + q_M + 1 := by omega
    have hlt_anc : r.val < idxAncWidth q_M q_b q_D a_w := by unfold idxAncWidth ccAncWidth; omega
    have hwv : (sweepWorkWire m n a_w ⟨r.val, h1⟩).val = q_M + q_M + 1 + 1 + n + r.val := rfl
    have hsw : sweepInIdxEmb (m := m) (J := J) (q_b := q_b) (q_D := q_D) (n := n) (a_w := a_w) g
        (sweepWorkWire m n a_w ⟨r.val, h1⟩) =
        idxObsEmb (q_M := q_M) (q_b := q_b) (q_D := q_D) (a := a_w) (n := n + 1) g
          ⟨(sweepWorkWire m n a_w ⟨r.val, h1⟩).val - (q_M + q_M + 1 + 1 + n), by rw [hwv]; omega⟩ := by
      change (if _ : _ < q_M then _ else if _ : _ < q_M + q_M then _ else if _ : _ = q_M + q_M then _
        else if _ : _ = q_M + q_M + 1 then _ else if _ : _ < q_M + q_M + 1 + 1 + n then _ else _) = _
      rw [dite_eq_right (by rw [hwv]; omega), dite_eq_right (by rw [hwv]; omega),
        dite_eq_right (by rw [hwv]; omega), dite_eq_right (by rw [hwv]; omega),
        dite_eq_right (by rw [hwv]; omega)]
    rw [hsw, idxObsEmb_val, idxCCEmb_val]
    have hsub : (sweepWorkWire m n a_w ⟨r.val, h1⟩).val - (q_M + q_M + 1 + 1 + n) = r.val := by rw [hwv]; omega
    simp only [hsub, h1, ↓reduceDIte]
    have hccv : (ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g r).val = r.val := by
      change Fin.val (if h : r.val < a_w + q_M + 1 then ccShAncEmb J q_b q_D (a_w + q_M + 1) (n + 1) ⟨r.val, h⟩ else _) = r.val
      simp only [hlt_sh, ↓reduceDIte, offsetEmb_apply, zero_add]
    rw [hccv, ite_eq_left hlt_anc]
  · by_cases h2 : r.val < a_w + q_M
    · rw [sweepNoLblEmb_anc m n a_w h1 h2]
      have hlt_sh : r.val < a_w + q_M + 1 := by omega
      have hlt_anc : r.val < idxAncWidth q_M q_b q_D a_w := by unfold idxAncWidth ccAncWidth; omega
      have hav : (sweepAncWire m n a_w ⟨r.val - a_w, by omega⟩).val = q_M + (r.val - a_w) := rfl
      have hsw : sweepInIdxEmb (m := m) (J := J) (q_b := q_b) (q_D := q_D) (n := n) (a_w := a_w) g
          (sweepAncWire m n a_w ⟨r.val - a_w, by omega⟩) =
          idxSelAncEmb q_M J q_b q_D a_w (n + 1)
            ⟨(sweepAncWire m n a_w ⟨r.val - a_w, by omega⟩).val - q_M, by rw [hav]; omega⟩ := by
        change (if _ : _ < q_M then _ else if _ : _ < q_M + q_M then _ else _) = _
        rw [dite_eq_right (by rw [hav]; omega), dite_eq_left (by rw [hav]; omega)]
      rw [hsw, offsetEmb_apply, idxCCEmb_val]
      have hccv : (ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g r).val = r.val := by
        change Fin.val (if h : r.val < a_w + q_M + 1 then ccShAncEmb J q_b q_D (a_w + q_M + 1) (n + 1) ⟨r.val, h⟩ else _) = r.val
        simp only [hlt_sh, ↓reduceDIte, offsetEmb_apply, zero_add]
      rw [hccv, ite_eq_left hlt_anc]; dsimp only; rw [hav]; omega
    · by_cases h3 : r.val = a_w + q_M
      · rw [sweepNoLblEmb_eqFlag m n a_w h3]
        have hlt_sh : r.val < a_w + q_M + 1 := by omega
        have hlt_anc : r.val < idxAncWidth q_M q_b q_D a_w := by unfold idxAncWidth ccAncWidth; omega
        have hev : (sweepEqFlagWire m n a_w).val = q_M + q_M := rfl
        have hsw : sweepInIdxEmb (m := m) (J := J) (q_b := q_b) (q_D := q_D) (n := n) (a_w := a_w) g
            (sweepEqFlagWire m n a_w) = idxSelFlag q_M J q_b q_D a_w (n + 1) := by
          change (if _ : _ < q_M then _ else if _ : _ < q_M + q_M then _ else if _ : _ = q_M + q_M then _ else _) = _
          rw [dite_eq_right (by rw [hev]; omega), dite_eq_right (by rw [hev]; omega), dite_eq_left hev]
        rw [hsw, idxCCEmb_val]
        have hccv : (ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g r).val = r.val := by
          change Fin.val (if h : r.val < a_w + q_M + 1 then ccShAncEmb J q_b q_D (a_w + q_M + 1) (n + 1) ⟨r.val, h⟩ else _) = r.val
          simp only [hlt_sh, ↓reduceDIte, offsetEmb_apply, zero_add]
        rw [hccv, ite_eq_left hlt_anc]; change a_w + q_M = r.val; omega
      · by_cases h4 : r.val = a_w + q_M + 1
        · rw [sweepNoLblEmb_flag m n a_w h4]
          have hns : ¬ r.val < a_w + q_M + 1 := by omega
          have hfv : (sweepFlagWire m n a_w).val = q_M + q_M + 1 := rfl
          have hsw : sweepInIdxEmb (m := m) (J := J) (q_b := q_b) (q_D := q_D) (n := n) (a_w := a_w) g
              (sweepFlagWire m n a_w) =
              idxObsEmb (q_M := q_M) (q_b := q_b) (q_D := q_D) (a := a_w) (n := n + 1) g ⟨a_w, by omega⟩ := by
            change (if _ : _ < q_M then _ else if _ : _ < q_M + q_M then _ else if _ : _ = q_M + q_M then _
              else if _ : _ = q_M + q_M + 1 then _ else _) = _
            rw [dite_eq_right (by rw [hfv]; omega), dite_eq_right (by rw [hfv]; omega),
              dite_eq_right (by rw [hfv]; omega), dite_eq_left hfv]
          rw [hsw, idxObsEmb_val]
          simp only [lt_irrefl, ↓reduceDIte]
          have hcc_eq : ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g r =
              ccGroupSlots (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g 0 ⟨0, by omega⟩ := by
            change (if h : r.val < a_w + q_M + 1 then _ else _) = _
            simp only [hns, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
          rw [hcc_eq]; congr 3; apply Fin.ext; dsimp only; omega
        · have h5 : a_w + q_M + 2 ≤ r.val := by omega
          rw [sweepNoLblEmb_data m n a_w h5]
          have hns : ¬ r.val < a_w + q_M + 1 := by omega
          have hdv : (sweepDataEmb m n a_w ⟨r.val - (a_w + q_M + 2), by have := r.isLt; omega⟩).val =
              q_M + q_M + 1 + 1 + (r.val - (a_w + q_M + 2)) := rfl
          have hsw : sweepInIdxEmb (m := m) (J := J) (q_b := q_b) (q_D := q_D) (n := n) (a_w := a_w) g
              (sweepDataEmb m n a_w ⟨r.val - (a_w + q_M + 2), by have := r.isLt; omega⟩) =
              idxObsEmb (q_M := q_M) (q_b := q_b) (q_D := q_D) (a := a_w) (n := n + 1) g
                ⟨a_w + 1 + ((sweepDataEmb m n a_w ⟨r.val - (a_w + q_M + 2), by have := r.isLt; omega⟩).val - (q_M + q_M + 1 + 1)),
                  by rw [hdv]; have := r.isLt; omega⟩ := by
            change (if _ : _ < q_M then _ else if _ : _ < q_M + q_M then _ else if _ : _ = q_M + q_M then _
              else if _ : _ = q_M + q_M + 1 then _ else if _ : _ < q_M + q_M + 1 + 1 + n then _ else _) = _
            rw [dite_eq_right (by rw [hdv]; omega), dite_eq_right (by rw [hdv]; omega),
              dite_eq_right (by rw [hdv]; omega), dite_eq_right (by rw [hdv]; omega),
              dite_eq_left (by rw [hdv]; have := r.isLt; omega)]
          rw [hsw, idxObsEmb_val]
          have hna : ¬ a_w + 1 + ((sweepDataEmb m n a_w ⟨r.val - (a_w + q_M + 2), by have := r.isLt; omega⟩).val - (q_M + q_M + 1 + 1)) < a_w := by omega
          simp only [hna, ↓reduceDIte]
          have hcc_eq : ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g r =
              ccGroupSlots (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g 0 ⟨r.val - (a_w + q_M + 1), by have := r.isLt; omega⟩ := by
            change (if h : r.val < a_w + q_M + 1 then _ else _) = _
            simp only [hns, ↓reduceDIte]
          rw [hcc_eq]; congr 3; apply Fin.ext; dsimp only; rw [hdv]; omega

def sweepUeff {R m n a_w : ℕ}
    (G_mat : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ)
    (gap : Fin m → Fin R) (Q : Fin m → PauliString n)
    (a_v : QubitVec (Nat.clog 2 m)) :
    Matrix (QubitVec ((a_w + Nat.clog 2 m + 1) + (n + 1)))
      (QubitVec ((a_w + Nat.clog 2 m + 1) + (n + 1))) ℂ :=
  fun w1 w2 =>
    if (∀ r : Fin (a_w + Nat.clog 2 m + 1), w1 ⟨r.val, by omega⟩ = 0) ∧
       (∀ r : Fin (a_w + Nat.clog 2 m + 1), w2 ⟨r.val, by omega⟩ = 0) then
      (sweepExtObs G_mat gap Q (qubitVecEquivFin (Nat.clog 2 m) a_v)).mat
        (fun i => w1 ⟨a_w + Nat.clog 2 m + 1 + i.val, by omega⟩)
        (fun i => w2 ⟨a_w + Nat.clog 2 m + 1 + i.val, by omega⟩)
    else if w1 = w2 then 1 else 0

lemma sweepUeff_unitary {R m n a_w : ℕ}
    (G_mat : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hG_u : ∀ r : Fin R, G_mat r ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (gap : Fin m → Fin R) (Q : Fin m → PauliString n)
    (a_v : QubitVec (Nat.clog 2 m)) :
    sweepUeff (a_w := a_w) G_mat gap Q a_v ∈
      Matrix.unitaryGroup (QubitVec ((a_w + Nat.clog 2 m + 1) + (n + 1))) ℂ := by
  let q_M := Nat.clog 2 m
  have hO_u : (sweepExtObs G_mat gap Q (qubitVecEquivFin q_M a_v)).mat ∈ Matrix.unitaryGroup (QubitVec (n + 1)) ℂ := by
    have hW_u : ∀ r : Fin R, ((List.ofFn G_mat).take r.val).prod ∈ Matrix.unitaryGroup (QubitVec n) ℂ := fun r => by
      have hmem : ∀ M ∈ (List.ofFn G_mat).take r.val, M ∈ Matrix.unitaryGroup (QubitVec n) ℂ := by
        intro M hM; rcases List.mem_ofFn.mp (List.mem_of_mem_take hM) with ⟨j, rfl⟩; exact hG_u j
      generalize (List.ofFn G_mat).take r.val = L_mats at hmem ⊢
      induction L_mats with
      | nil => exact Submonoid.one_mem _
      | cons A rest ih =>
          rw [List.prod_cons]
          exact Submonoid.mul_mem _ (hmem A List.mem_cons_self) (ih fun M hM => hmem M (List.mem_cons_of_mem A hM))
    have hflag_u : ∀ D : HermitianMat (QubitVec n) ℂ, D.mat ∈ Matrix.unitaryGroup (QubitVec n) ℂ →
        (liftFlagHerm (negYFlagOp D)).mat ∈ Matrix.unitaryGroup (QubitVec (n + 1)) ℂ := fun D hD => by
      have hY_u : (-(pauli1Mat .Y)) ∈ Matrix.unitaryGroup Qubit ℂ := by
        rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_neg,
          Matrix.neg_mul, Matrix.mul_neg, neg_neg]
        ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two, pauli1Mat, Qubit.Y]
      have hK_u : Matrix.kroneckerMap (· * ·) (-(pauli1Mat .Y)) D.mat ∈ Matrix.unitaryGroup (Qubit × QubitVec n) ℂ :=
        WUP.PauliTomography.kronecker_mem_unitary hY_u hD
      have hEq : (liftFlagHerm (negYFlagOp D)).mat = reindexMat (qubitProdEquiv n) (Matrix.kroneckerMap (· * ·) (-(pauli1Mat .Y)) D.mat) := by
        ext x y; change (negYFlagOp D).mat _ _ = _; rw [negYFlagOp_mat]; rfl
      rw [hEq]; exact reindexMat_mem_unitary _ hK_u
    unfold sweepExtObs
    split_ifs with h
    · refine hflag_u _ ?_
      have hW := hW_u (gap ⟨(qubitVecEquivFin q_M a_v).val, h⟩)
      have hWd : (((List.ofFn G_mat).take (gap ⟨(qubitVecEquivFin q_M a_v).val, h⟩).val).prod)ᴴ ∈
          Matrix.unitaryGroup (QubitVec n) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
        exact (Matrix.mem_unitaryGroup_iff').mp hW
      exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hW (pauliMat_unitary _)) hWd
    · exact hflag_u _ (by rw [HermitianMat.mat_one]; exact one_mem _)
  have hOu : (sweepExtObs G_mat gap Q (qubitVecEquivFin (Nat.clog 2 m) a_v)).matᴴ *
      (sweepExtObs G_mat gap Q (qubitVecEquivFin (Nat.clog 2 m) a_v)).mat = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hO_u
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext w1 w2
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases h1 : ∀ r : Fin (a_w + Nat.clog 2 m + 1), w1 ⟨r.val, by omega⟩ = 0
  · by_cases h2 : ∀ r : Fin (a_w + Nat.clog 2 m + 1), w2 ⟨r.val, by omega⟩ = 0
    · rw [← Equiv.sum_comp (splitAddEquiv (a_w + Nat.clog 2 m + 1) (n + 1)), Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (0 : QubitVec (a_w + Nat.clog 2 m + 1))]
      · have hsum : ∑ d : QubitVec (n + 1),
            (sweepUeff (a_w := a_w) G_mat gap Q a_v)ᴴ w1 (splitAddEquiv (a_w + Nat.clog 2 m + 1) (n + 1) (0, d)) *
            sweepUeff (a_w := a_w) G_mat gap Q a_v (splitAddEquiv (a_w + Nat.clog 2 m + 1) (n + 1) (0, d)) w2 =
            ((sweepExtObs G_mat gap Q (qubitVecEquivFin (Nat.clog 2 m) a_v)).matᴴ *
              (sweepExtObs G_mat gap Q (qubitVecEquivFin (Nat.clog 2 m) a_v)).mat)
              (fun i => w1 ⟨a_w + Nat.clog 2 m + 1 + i.val, by omega⟩) (fun i => w2 ⟨a_w + Nat.clog 2 m + 1 + i.val, by omega⟩) := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun d _ => ?_
          have h0 : ∀ r : Fin (a_w + Nat.clog 2 m + 1), splitAddEquiv (a_w + Nat.clog 2 m + 1) (n + 1) (0, d) ⟨r.val, by omega⟩ = 0 :=
            fun r => by
              have hlt : r.val < a_w + Nat.clog 2 m + 1 := r.isLt
              simp only [splitAddEquiv, Equiv.coe_fn_mk, hlt, ↓reduceDIte]; rfl
          have hd : (fun i : Fin (n + 1) => splitAddEquiv (a_w + Nat.clog 2 m + 1) (n + 1) (0, d) ⟨a_w + Nat.clog 2 m + 1 + i.val, by omega⟩) = d :=
            funext fun i => by
              have hnl : ¬ (a_w + Nat.clog 2 m + 1 + i.val < a_w + Nat.clog 2 m + 1) := by omega
              simp only [splitAddEquiv, Equiv.coe_fn_mk, hnl, ↓reduceDIte]
              congr 1; exact Fin.ext (by dsimp only; omega)
          rw [Matrix.conjTranspose_apply]
          simp only [sweepUeff, h0, h1, h2, implies_true, and_self, ↓reduceIte, hd]
          rfl
        rw [hsum, hOu, Matrix.one_apply]
        have hiff : (fun i : Fin (n + 1) => w1 ⟨a_w + Nat.clog 2 m + 1 + i.val, by omega⟩) =
            (fun i : Fin (n + 1) => w2 ⟨a_w + Nat.clog 2 m + 1 + i.val, by omega⟩) ↔ w1 = w2 := by
          constructor
          · intro he; funext u
            by_cases hu : u.val < a_w + Nat.clog 2 m + 1
            · exact (h1 ⟨u.val, hu⟩).trans (h2 ⟨u.val, hu⟩).symm
            · have := congrFun he ⟨u.val - (a_w + Nat.clog 2 m + 1), by have := u.isLt; omega⟩
              have hu_eq : (⟨a_w + Nat.clog 2 m + 1 + (u.val - (a_w + Nat.clog 2 m + 1)), by have := u.isLt; omega⟩ :
                  Fin (a_w + Nat.clog 2 m + 1 + (n + 1))) = u := Fin.ext (by dsimp only; omega)
              rwa [hu_eq] at this
          · intro he; rw [he]
        simp only [hiff]
      · intro a' _ ha'; refine Finset.sum_eq_zero fun d _ => ?_
        have hnot : ¬ ∀ r : Fin (a_w + Nat.clog 2 m + 1), splitAddEquiv (a_w + Nat.clog 2 m + 1) (n + 1) (a', d) ⟨r.val, by omega⟩ = 0 := by
          intro hall; apply ha'; funext r
          have hr := hall r
          have hlt : r.val < a_w + Nat.clog 2 m + 1 := r.isLt
          simp only [splitAddEquiv, Equiv.coe_fn_mk, hlt, ↓reduceDIte] at hr
          exact hr
        have hne : splitAddEquiv (a_w + Nat.clog 2 m + 1) (n + 1) (a', d) ≠ w2 := fun h => hnot (h ▸ h2)
        simp [sweepUeff, hnot, hne]
      · simp
    · have hne : w1 ≠ w2 := fun h => h2 (h ▸ h1)
      rw [ite_eq_right hne]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hz : ∀ r : Fin (a_w + Nat.clog 2 m + 1), z ⟨r.val, by omega⟩ = 0
      · have hzw : z ≠ w2 := fun h => h2 (h ▸ hz)
        simp [sweepUeff, hz, h2, hzw]
      · have hzw : z ≠ w1 := fun h => hz (h ▸ h1)
        rw [Matrix.conjTranspose_apply]
        simp [sweepUeff, hz, h1, hzw]
  · refine (Finset.sum_eq_single w1 ?_ ?_).trans ?_
    · intro z _ hzw
      rw [Matrix.conjTranspose_apply]
      simp only [sweepUeff, h1, and_false, ↓reduceIte, hzw, star_zero, zero_mul]
    · simp
    · rw [Matrix.conjTranspose_apply]
      simp only [sweepUeff, h1, and_false, ↓reduceIte, star_one, one_mul]
      by_cases h12 : w1 = w2
      · subst h12; simp [h1]
      · simp [h12]

lemma sweepUeff_zeroBlock {R m n a_w : ℕ}
    (G_mat : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ)
    (gap : Fin m → Fin R) (Q : Fin m → PauliString n)
    (a_v : QubitVec (Nat.clog 2 m)) :
    zeroBlock (fun p q : QubitVec (a_w + Nat.clog 2 m + 1) × QubitVec (n + 1) =>
      sweepUeff (a_w := a_w) G_mat gap Q a_v
        (splitAddEquiv (a_w + Nat.clog 2 m + 1) (n + 1) p)
        (splitAddEquiv (a_w + Nat.clog 2 m + 1) (n + 1) q)) =
      (sweepExtObs G_mat gap Q (qubitVecEquivFin (Nat.clog 2 m) a_v)).mat := by
  ext x1 x2
  have h0 : ∀ x : QubitVec (n + 1), ∀ r : Fin (a_w + Nat.clog 2 m + 1),
      splitAddEquiv (a_w + Nat.clog 2 m + 1) (n + 1) (0, x) ⟨r.val, by omega⟩ = 0 := fun _ r => by
    have hlt : r.val < a_w + Nat.clog 2 m + 1 := r.isLt
    simp only [splitAddEquiv, Equiv.coe_fn_mk, hlt, ↓reduceDIte]; rfl
  have hd : ∀ x : QubitVec (n + 1),
      (fun i : Fin (n + 1) => splitAddEquiv (a_w + Nat.clog 2 m + 1) (n + 1) (0, x) ⟨a_w + Nat.clog 2 m + 1 + i.val, by omega⟩) = x :=
    fun _ => funext fun i => by
      have hnl : ¬ (a_w + Nat.clog 2 m + 1 + i.val < a_w + Nat.clog 2 m + 1) := by omega
      simp only [splitAddEquiv, Equiv.coe_fn_mk, hnl, ↓reduceDIte]
      congr 1; exact Fin.ext (by dsimp only; omega)
  change sweepUeff (a_w := a_w) G_mat gap Q a_v (splitAddEquiv _ _ (0, x1)) (splitAddEquiv _ _ (0, x2)) = _
  simp only [sweepUeff, h0, implies_true, and_self, ↓reduceIte, hd]

private lemma sweep_sel_on_clean {R m n a_w J q_b q_D : ℕ} (g : Fin J)
    (G_circ : Fin R → List (CliffordTGate (n + a_w)))
    (G_mat : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hG_u : ∀ r : Fin R, G_mat r ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (hG_impl : ∀ r : Fin R, LayerImplementsUnitary (G_circ r) (G_mat r))
    (gap : Fin m → Fin R) (Q : Fin m → PauliString n)
    (a1 a2 : QubitVec (Nat.clog 2 m))
    (z1 z2 : QubitVec (ccLocalTotal J q_b q_D (a_w + Nat.clog 2 m + 1) (n + 1)))
    (hclean : ∀ r : Fin (a_w + Nat.clog 2 m + 1),
      z2 (ccShAncEmb J q_b q_D (a_w + Nat.clog 2 m + 1) (n + 1) r) = 0) :
    liftSubsetMat (sweepInIdxEmb (m := m) (J := J) (q_b := q_b) (q_D := q_D) (n := n) (a_w := a_w) g)
        (evalCliffordTWord (singleSweepFlagCircuitWord G_circ gap Q))
        (idxSplitAddrEquiv (Nat.clog 2 m) J q_b q_D a_w (n + 1) (a1, z1))
        (idxSplitAddrEquiv (Nat.clog 2 m) J q_b q_D a_w (n + 1) (a2, z2)) =
      if a1 = a2 then
        liftSubsetMat (ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + Nat.clog 2 m + 1) (n := n + 1) g)
          (sweepUeff (a_w := a_w) G_mat gap Q a2) z1 z2
      else 0 := by
  let q_M := Nat.clog 2 m
  let y := idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1) (a1, z1)
  let x := idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1) (a2, z2)
  have hy_addr : ∀ r : Fin q_M, y (idxAddrEmb q_M J q_b q_D a_w (n + 1) r) = a1 r := fun r =>
    congrFun (congrArg Prod.fst ((idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1)).left_inv (a1, z1))) r
  have hy_cc : ∀ s, y (idxCCEmb q_M J q_b q_D a_w (n + 1) s) = z1 s := fun s =>
    congrFun (congrArg Prod.snd ((idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1)).left_inv (a1, z1))) s
  have hx_addr : ∀ r : Fin q_M, x (idxAddrEmb q_M J q_b q_D a_w (n + 1) r) = a2 r := fun r =>
    congrFun (congrArg Prod.fst ((idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1)).left_inv (a2, z2))) r
  have hx_cc : ∀ s, x (idxCCEmb q_M J q_b q_D a_w (n + 1) s) = z2 s := fun s =>
    congrFun (congrArg Prod.snd ((idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1)).left_inv (a2, z2))) s
  have hsw_lbl : ∀ (u : Fin (sweepTotalQubits m n a_w)) (h1 : u.val < q_M),
      sweepInIdxEmb (m := m) (J := J) (q_b := q_b) (q_D := q_D) (n := n) (a_w := a_w) g u =
        idxAddrEmb q_M J q_b q_D a_w (n + 1) ⟨u.val, h1⟩ := fun u h1 => by
    unfold sweepInIdxEmb; dsimp only; exact dite_eq_left h1
  have hpack_of_clean : ∀ (a_v : QubitVec q_M)
      (z : QubitVec (ccLocalTotal J q_b q_D (a_w + q_M + 1) (n + 1))),
      (∀ r : Fin (a_w + q_M + 1), z (ccShAncEmb J q_b q_D (a_w + q_M + 1) (n + 1) r) = 0) →
      (fun u => idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1) (a_v, z)
          (sweepInIdxEmb (m := m) (J := J) (q_b := q_b) (q_D := q_D) (n := n) (a_w := a_w) g u)) =
        sweepPackClean m n a_w a_v
          (z (ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g ⟨a_w + q_M + 1, by omega⟩))
          (fun q => z (ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g ⟨a_w + q_M + 2 + q.val, by omega⟩)) := by
    intro a_v z hz_c
    have ha_v : ∀ r : Fin q_M, idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1) (a_v, z) (idxAddrEmb q_M J q_b q_D a_w (n + 1) r) = a_v r :=
      fun r => congrFun (congrArg Prod.fst ((idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1)).left_inv (a_v, z))) r
    have hcc_v : ∀ s, idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1) (a_v, z) (idxCCEmb q_M J q_b q_D a_w (n + 1) s) = z s :=
      fun s => congrFun (congrArg Prod.snd ((idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1)).left_inv (a_v, z))) s
    funext u
    let fl_z := z (ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g ⟨a_w + q_M + 1, by omega⟩)
    let dt_z : QubitVec n := fun q => z (ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g ⟨a_w + q_M + 2 + q.val, by omega⟩)
    have hw_all := sweepPackClean_wires m n a_w a_v fl_z dt_z
    by_cases h1 : u.val < q_M
    · have hu_lbl : u = sweepLblWire m n a_w ⟨u.val, h1⟩ := Fin.ext rfl
      rw [hsw_lbl u h1, ha_v]
      exact ((congrArg (sweepPackClean m n a_w a_v fl_z dt_z) hu_lbl).trans (hw_all.1 ⟨u.val, h1⟩)).symm
    · by_cases h2 : u.val < q_M + q_M
      · have hu_anc : u = sweepAncWire m n a_w ⟨u.val - q_M, by omega⟩ := Fin.ext (by dsimp [sweepAncWire]; omega)
        have hr_eq : sweepNoLblEmb m n a_w ⟨a_w + (u.val - q_M), by omega⟩ = u := by
          rw [sweepNoLblEmb_anc m n a_w (by dsimp only; omega) (by dsimp only; omega)]
          apply Fin.ext; dsimp only [sweepAncWire]; omega
        rw [← hr_eq, sweepNoLblEmb_comp, hcc_v]
        have hcc0 : ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g
            ⟨a_w + (u.val - q_M), by omega⟩ = ccShAncEmb J q_b q_D (a_w + q_M + 1) (n + 1) ⟨a_w + (u.val - q_M), by omega⟩ := by
          change (if h : a_w + (u.val - q_M) < a_w + q_M + 1 then _ else _) = _
          exact dite_eq_left (by omega)
        rw [hcc0, hz_c]
        exact ((congrArg (sweepPackClean m n a_w a_v fl_z dt_z) (hr_eq.trans hu_anc)).trans (hw_all.2.1 ⟨u.val - q_M, by omega⟩)).symm
      · by_cases h3 : u.val = q_M + q_M
        · have hu_eq : u = sweepEqFlagWire m n a_w := Fin.ext h3
          have hr_eq : sweepNoLblEmb m n a_w ⟨a_w + q_M, by omega⟩ = u := by
            rw [sweepNoLblEmb_eqFlag m n a_w rfl]
            apply Fin.ext; dsimp only [sweepEqFlagWire]; omega
          rw [← hr_eq, sweepNoLblEmb_comp, hcc_v]
          have hcc0 : ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g
              ⟨a_w + q_M, by omega⟩ = ccShAncEmb J q_b q_D (a_w + q_M + 1) (n + 1) ⟨a_w + q_M, by omega⟩ := by
            change (if h : a_w + q_M < a_w + q_M + 1 then _ else _) = _
            exact dite_eq_left (by omega)
          rw [hcc0, hz_c]
          exact ((congrArg (sweepPackClean m n a_w a_v fl_z dt_z) (hr_eq.trans hu_eq)).trans hw_all.2.2.1).symm
        · by_cases h4 : u.val = q_M + q_M + 1
          · have hu_fl : u = sweepFlagWire m n a_w := Fin.ext h4
            have hr_eq : sweepNoLblEmb m n a_w ⟨a_w + q_M + 1, by omega⟩ = u := by
              rw [sweepNoLblEmb_flag m n a_w rfl]
              apply Fin.ext; dsimp only [sweepFlagWire]; omega
            rw [← hr_eq, sweepNoLblEmb_comp, hcc_v]
            exact ((congrArg (sweepPackClean m n a_w a_v fl_z dt_z) (hr_eq.trans hu_fl)).trans hw_all.2.2.2.1).symm
          · by_cases h5 : u.val < q_M + q_M + 1 + 1 + n
            · have hu_d : u = sweepDataEmb m n a_w ⟨u.val - (q_M + q_M + 2), by omega⟩ :=
                Fin.ext (by change u.val = q_M + q_M + 1 + 1 + (u.val - (q_M + q_M + 2)); omega)
              have hr_eq : sweepNoLblEmb m n a_w ⟨a_w + q_M + 2 + (u.val - (q_M + q_M + 2)), by omega⟩ = u := by
                rw [sweepNoLblEmb_data m n a_w (by dsimp only; omega)]
                apply Fin.ext
                change q_M + q_M + 1 + 1 + (a_w + q_M + 2 + (u.val - (q_M + q_M + 2)) - (a_w + q_M + 2)) = u.val; omega
              rw [← hr_eq, sweepNoLblEmb_comp, hcc_v]
              exact ((congrArg (sweepPackClean m n a_w a_v fl_z dt_z) (hr_eq.trans hu_d)).trans (hw_all.2.2.2.2.1 ⟨u.val - (q_M + q_M + 2), by omega⟩)).symm
            · have hu_w : u = sweepWorkWire m n a_w ⟨u.val - (q_M + q_M + 2 + n), by have := u.isLt; unfold sweepTotalQubits at this; omega⟩ :=
                Fin.ext (by dsimp [sweepWorkWire]; omega)
              have hr_eq : sweepNoLblEmb m n a_w ⟨u.val - (q_M + q_M + 2 + n), by have := u.isLt; unfold sweepTotalQubits at this; omega⟩ = u := by
                rw [sweepNoLblEmb_work m n a_w (by have := u.isLt; unfold sweepTotalQubits at this; dsimp only; omega)]
                apply Fin.ext; dsimp only [sweepWorkWire]; omega
              rw [← hr_eq, sweepNoLblEmb_comp, hcc_v]
              have hcc0 : ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g
                  ⟨u.val - (q_M + q_M + 2 + n), by have := u.isLt; unfold sweepTotalQubits at this; omega⟩ =
                  ccShAncEmb J q_b q_D (a_w + q_M + 1) (n := n + 1) ⟨u.val - (q_M + q_M + 2 + n), by have := u.isLt; unfold sweepTotalQubits at this; omega⟩ := by
                change (if h : u.val - (q_M + q_M + 2 + n) < a_w + q_M + 1 then _ else _) = _
                exact dite_eq_left (by have := u.isLt; unfold sweepTotalQubits at this; omega)
              rw [hcc0, hz_c]
              exact ((congrArg (sweepPackClean m n a_w a_v fl_z dt_z) (hr_eq.trans hu_w)).trans (hw_all.2.2.2.2.2 ⟨u.val - (q_M + q_M + 2 + n), by have := u.isLt; unfold sweepTotalQubits at this; omega⟩)).symm
  have hout_iff : (∀ u, u ∉ Set.range (sweepInIdxEmb (m := m) (J := J) (q_b := q_b) (q_D := q_D) (n := n) (a_w := a_w) g) → y u = x u) ↔
      (∀ s, s ∉ Set.range (ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g) → z1 s = z2 s) := by
    constructor
    · intro h s hs
      rw [← hy_cc s, ← hx_cc s]
      apply h (idxCCEmb q_M J q_b q_D a_w (n + 1) s)
      rintro ⟨u, hu⟩
      by_cases hlt : u.val < q_M
      · rw [hsw_lbl u hlt] at hu
        have hv := congrArg Fin.val hu; rw [offsetEmb_apply, idxCCEmb_val] at hv
        split_ifs at hv <;> omega
      · let r : Fin ((a_w + q_M + 1) + (n + 1)) :=
          if h2 : u.val < q_M + q_M then ⟨a_w + (u.val - q_M), by omega⟩
          else if h3 : u.val = q_M + q_M then ⟨a_w + q_M, by omega⟩
          else if h4 : u.val = q_M + q_M + 1 then ⟨a_w + q_M + 1, by omega⟩
          else if h5 : u.val < q_M + q_M + 2 + n then ⟨a_w + q_M + 2 + (u.val - (q_M + q_M + 2)), by omega⟩
          else ⟨u.val - (q_M + q_M + 2 + n), by have := u.isLt; unfold sweepTotalQubits at this; omega⟩
        have hru : sweepNoLblEmb m n a_w r = u := by
          have hu_lt := u.isLt; unfold sweepTotalQubits at hu_lt
          dsimp only [r]
          by_cases h2 : u.val < q_M + q_M
          · rw [dite_eq_left h2, sweepNoLblEmb_anc m n a_w (by dsimp only; omega) (by dsimp only [q_M] at *; omega)]
            exact Fin.ext (by dsimp only [sweepAncWire, q_M]; omega)
          · by_cases h3 : u.val = q_M + q_M
            · rw [dite_eq_right h2, dite_eq_left h3, sweepNoLblEmb_eqFlag m n a_w rfl]
              exact Fin.ext (by dsimp only [sweepEqFlagWire, q_M] at *; omega)
            · by_cases h4 : u.val = q_M + q_M + 1
              · rw [dite_eq_right h2, dite_eq_right h3, dite_eq_left h4, sweepNoLblEmb_flag m n a_w rfl]
                exact Fin.ext (by dsimp only [sweepFlagWire, q_M] at *; omega)
              · by_cases h5 : u.val < q_M + q_M + 2 + n
                · rw [dite_eq_right h2, dite_eq_right h3, dite_eq_right h4, dite_eq_left h5,
                    sweepNoLblEmb_data m n a_w (by dsimp only [q_M]; omega)]
                  exact Fin.ext (by change Nat.clog 2 m + Nat.clog 2 m + 1 + 1 + _ = u.val; dsimp only [q_M] at *; omega)
                · rw [dite_eq_right h2, dite_eq_right h3, dite_eq_right h4, dite_eq_right h5,
                    sweepNoLblEmb_work m n a_w (by dsimp only [q_M] at *; omega)]
                  exact Fin.ext (by dsimp only [sweepWorkWire, q_M] at *; omega)
        rw [← hru, sweepNoLblEmb_comp] at hu
        exact hs ⟨r, (idxCCEmb q_M J q_b q_D a_w (n + 1)).injective hu⟩
    · intro h u hu
      by_cases hcc : u ∈ Set.range (idxCCEmb q_M J q_b q_D a_w (n + 1))
      · obtain ⟨s, rfl⟩ := hcc
        rw [hy_cc s, hx_cc s]
        apply h s; rintro ⟨r, rfl⟩
        exact hu ⟨sweepNoLblEmb m n a_w r, sweepNoLblEmb_comp g r⟩
      · exfalso
        have ha_range : u ∈ Set.range (idxAddrEmb q_M J q_b q_D a_w (n + 1)) := by
          by_cases h1 : u.val < idxAncWidth q_M q_b q_D a_w
          · exfalso; refine hcc ⟨⟨u.val, by unfold ccLocalTotal idxAncWidth at *; omega⟩, Fin.ext ?_⟩
            rw [idxCCEmb_val]; dsimp only; rw [ite_eq_left h1]
          · by_cases h2 : u.val < idxAncWidth q_M q_b q_D a_w + q_M
            · refine ⟨⟨u.val - idxAncWidth q_M q_b q_D a_w, by omega⟩, Fin.ext ?_⟩
              change idxAncWidth q_M q_b q_D a_w + (u.val - idxAncWidth q_M q_b q_D a_w) = u.val; omega
            · exfalso; have hn : ¬ u.val - q_M < idxAncWidth q_M q_b q_D a_w := by omega
              have hu_sub : u.val - q_M < ccLocalTotal J q_b q_D (a_w + q_M + 1) (n + 1) := by
                have hu_lt := u.isLt
                dsimp only [q_M] at hu_lt ⊢
                unfold idxLocalTotal idxDataWidth idxAncWidth at hu_lt
                unfold ccLocalTotal; omega
              refine hcc ⟨⟨u.val - q_M, hu_sub⟩, Fin.ext ?_⟩
              rw [idxCCEmb_val]; dsimp only; rw [ite_eq_right hn]; omega
        obtain ⟨r, rfl⟩ := ha_range
        exact hu ⟨sweepLblWire m n a_w r, hsw_lbl (sweepLblWire m n a_w r) r.isLt⟩
  have hy_clean_iff : (∃ (f' : Qubit) (d' : QubitVec n),
        (fun u => y (sweepInIdxEmb g u)) = sweepPackClean m n a_w a2 f' d') ↔
      (a1 = a2 ∧ ∀ r : Fin (a_w + q_M + 1), z1 (ccShAncEmb J q_b q_D (a_w + q_M + 1) (n + 1) r) = 0) := by
    constructor
    · rintro ⟨f', d', hy_eq⟩
      refine ⟨funext fun r => ?_, fun r => ?_⟩
      · have h1 := congrFun hy_eq (sweepLblWire m n a_w r)
        rw [(sweepPackClean_wires m n a_w a2 f' d').1, hsw_lbl (sweepLblWire m n a_w r) r.isLt, hy_addr] at h1
        exact h1
      · have h1 := congrFun hy_eq (sweepNoLblEmb m n a_w ⟨r.val, by omega⟩)
        have hcc : ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g ⟨r.val, by omega⟩ =
            ccShAncEmb J q_b q_D (a_w + q_M + 1) (n + 1) r := by
          change (if h : r.val < a_w + q_M + 1 then _ else _) = _; exact dite_eq_left r.isLt
        rw [sweepNoLblEmb_comp, hcc, hy_cc] at h1
        rw [h1]
        by_cases hr1 : r.val < a_w
        · rw [sweepNoLblEmb_work m n a_w hr1]; exact (sweepPackClean_wires m n a_w a2 f' d').2.2.2.2.2 _
        · by_cases hr2 : r.val < a_w + q_M
          · rw [sweepNoLblEmb_anc m n a_w hr1 hr2]; exact (sweepPackClean_wires m n a_w a2 f' d').2.1 _
          · have hr3 : r.val = a_w + q_M := by omega
            rw [sweepNoLblEmb_eqFlag m n a_w hr3]; exact (sweepPackClean_wires m n a_w a2 f' d').2.2.1
    · rintro ⟨rfl, hz1_clean⟩
      exact ⟨_, _, hpack_of_clean a1 z1 hz1_clean⟩
  unfold liftSubsetMat
  have hx_in := hpack_of_clean a2 z2 hclean
  change (if ∀ j, j ∉ Set.range (sweepInIdxEmb g) → y j = x j then
      evalCliffordTWord (singleSweepFlagCircuitWord G_circ gap Q) (fun i => y (sweepInIdxEmb g i)) (fun i => x (sweepInIdxEmb g i))
    else 0) = _
  rw [hx_in, evalCliffordTWord_singleSweepFlagCircuit_all G_circ G_mat hG_u hG_impl gap Q]
  by_cases hout : ∀ u, u ∉ Set.range (sweepInIdxEmb (m := m) (J := J) (q_b := q_b) (q_D := q_D) (n := n) (a_w := a_w) g) → y u = x u
  · rw [ite_eq_left hout]
    have hout_cc := hout_iff.mp hout
    by_cases ha : a1 = a2
    · subst ha
      rw [ite_eq_left rfl, ite_eq_left hout_cc]
      have hz2_c : ∀ r : Fin (a_w + Nat.clog 2 m + 1),
          z2 (ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g ⟨r.val, by omega⟩) = 0 :=
        fun r => by
          have hcc : ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g ⟨r.val, by omega⟩ =
              ccShAncEmb J q_b q_D (a_w + q_M + 1) (n + 1) r := by
            change (if h : r.val < a_w + q_M + 1 then _ else _) = _; exact dite_eq_left r.isLt
          rw [hcc]; exact hclean r
      by_cases hz1_c : ∀ r : Fin (a_w + q_M + 1), z1 (ccShAncEmb J q_b q_D (a_w + q_M + 1) (n + 1) r) = 0
      · rw [ite_eq_left (hy_clean_iff.mpr ⟨rfl, hz1_c⟩)]
        have hz1_c' : ∀ r : Fin (a_w + Nat.clog 2 m + 1),
            z1 (ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g ⟨r.val, by omega⟩) = 0 :=
          fun r => by
            have hcc : ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g ⟨r.val, by omega⟩ =
                ccShAncEmb J q_b q_D (a_w + q_M + 1) (n + 1) r := by
              change (if h : r.val < a_w + q_M + 1 then _ else _) = _; exact dite_eq_left r.isLt
            rw [hcc]; exact hz1_c r
        simp only [sweepUeff, hz1_c', hz2_c, implies_true, and_self, ↓reduceIte]
        have harg1 : Fin.cons (y (sweepInIdxEmb (m := m) (J := J) (q_b := q_b) (q_D := q_D) (n := n) (a_w := a_w) g (sweepFlagWire m n a_w)))
            (fun q => y (sweepInIdxEmb (m := m) (J := J) (q_b := q_b) (q_D := q_D) (n := n) (a_w := a_w) g (sweepDataEmb m n a_w q))) =
            fun i : Fin (n + 1) => z1 (ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g ⟨a_w + q_M + 1 + i.val, by omega⟩) := by
          funext i; refine Fin.cases ?_ (fun q => ?_) i
          · simp only [Fin.cons_zero]
            have hr_eq : sweepNoLblEmb m n a_w ⟨a_w + q_M + 1, by omega⟩ = sweepFlagWire m n a_w :=
              sweepNoLblEmb_flag m n a_w rfl
            rw [← hr_eq, sweepNoLblEmb_comp, hy_cc]
            rfl
          · simp only [Fin.cons_succ]
            have hr_eq : sweepNoLblEmb m n a_w ⟨a_w + q_M + 2 + q.val, by omega⟩ = sweepDataEmb m n a_w q := by
              rw [sweepNoLblEmb_data m n a_w (by dsimp only [q_M]; omega)]
              congr 1; exact Fin.ext (by dsimp only [q_M]; omega)
            rw [← hr_eq, sweepNoLblEmb_comp, hy_cc]
            congr 2; apply Fin.ext; dsimp only [q_M]; rw [Fin.val_succ]; omega
        have harg2 : Fin.cons (z2 (ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g ⟨a_w + q_M + 1, by omega⟩))
            (fun q => z2 (ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g ⟨a_w + q_M + 2 + q.val, by omega⟩)) =
            fun i : Fin (n + 1) => z2 (ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g ⟨a_w + q_M + 1 + i.val, by omega⟩) := by
          funext i; refine Fin.cases ?_ (fun q => ?_) i
          · rfl
          · simp only [Fin.cons_succ]; congr 2; apply Fin.ext; dsimp only [q_M]; rw [Fin.val_succ]; omega
        rw [harg1, harg2]
      · rw [ite_eq_right (fun h => hz1_c (hy_clean_iff.mp h).2)]
        have hz1_nc' : ¬ ∀ r : Fin (a_w + Nat.clog 2 m + 1),
            z1 (ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g ⟨r.val, by omega⟩) = 0 :=
          fun h => hz1_c fun r => by
            have hcc : ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g ⟨r.val, by omega⟩ =
                ccShAncEmb J q_b q_D (a_w + q_M + 1) (n + 1) r := by
              change (if h : r.val < a_w + q_M + 1 then _ else _) = _; exact dite_eq_left r.isLt
            rw [← hcc]; exact h r
        have hne_z : (fun r => z1 (ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g r)) ≠
            (fun r => z2 (ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g r)) :=
          fun h => hz1_nc' fun r => by rw [congrFun h ⟨r.val, by omega⟩]; exact hz2_c r
        unfold sweepUeff; rw [ite_eq_right (fun h => hz1_nc' h.1), ite_eq_right hne_z]
    · rw [ite_eq_right ha, ite_eq_right (fun h => ha (hy_clean_iff.mp h).1)]
  · rw [ite_eq_right hout]
    have hout_nc := mt hout_iff.mpr hout
    by_cases ha : a1 = a2
    · rw [ite_eq_left ha, ite_eq_right hout_nc]
    · rw [ite_eq_right ha]

private lemma sweep_idx_zeroBlock {R m n a_w J q_b q_D : ℕ} (g : Fin J)
    (G_circ : Fin R → List (CliffordTGate (n + a_w)))
    (G_mat : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hG_u : ∀ r : Fin R, G_mat r ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (hG_impl : ∀ r : Fin R, LayerImplementsUnitary (G_circ r) (G_mat r))
    (gap : Fin m → Fin R) (Q : Fin m → PauliString n) :
    let q_M := Nat.clog 2 m
    let U_idx := idxSweepCommonClockGroupEncTarget (J := J) (q_b := q_b) (q_D := q_D) g G_circ gap Q
    zeroBlock (fun p q : QubitVec (idxAncWidth q_M q_b q_D a_w) × QubitVec (idxDataWidth q_M J q_b q_D (n + 1)) =>
      U_idx (splitAddEquiv (idxAncWidth q_M q_b q_D a_w) (idxDataWidth q_M J q_b q_D (n + 1)) p)
        (splitAddEquiv (idxAncWidth q_M q_b q_D a_w) (idxDataWidth q_M J q_b q_D (n + 1)) q)) =
      (idxCommonClockGroupHerm (M := 2 ^ q_M) (q_M := q_M) g (sweepExtObs G_mat gap Q)).mat := by
  let q_M := Nat.clog 2 m
  set P_cc := evalCliffordTWord (ccPrepWord (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g)
  set Pad_cc := evalCliffordTWord (ccLocalPadWord J q_b q_D (a_w + q_M + 1) (n + 1))
  set P := liftSubsetMat (idxCCEmb q_M J q_b q_D a_w (n + 1)) P_cc
  set Pad := liftSubsetMat (idxCCEmb q_M J q_b q_D a_w (n + 1)) Pad_cc
  set Sel := liftSubsetMat (sweepInIdxEmb (m := m) (J := J) (q_b := q_b) (q_D := q_D) (n := n) (a_w := a_w) g)
    (evalCliffordTWord (singleSweepFlagCircuitWord G_circ gap Q))
  have hlift_cc : ∀ (A : Matrix (QubitVec (ccLocalTotal J q_b q_D (a_w + q_M + 1) (n + 1)))
        (QubitVec (ccLocalTotal J q_b q_D (a_w + q_M + 1) (n + 1))) ℂ)
      (a1 a2 : QubitVec q_M) (z1 z2 : QubitVec (ccLocalTotal J q_b q_D (a_w + q_M + 1) (n + 1))),
      liftSubsetMat (idxCCEmb q_M J q_b q_D a_w (n + 1)) A
        (idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1) (a1, z1))
        (idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1) (a2, z2)) =
      if a1 = a2 then A z1 z2 else 0 := by
    intro A a1 a2 z1 z2
    have hleft1 := (idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1)).left_inv (a1, z1)
    have hleft2 := (idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1)).left_inv (a2, z2)
    have hz1 : (fun r => idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1) (a1, z1) (idxCCEmb q_M J q_b q_D a_w (n + 1) r)) = z1 :=
      congrArg Prod.snd hleft1
    have hz2 : (fun r => idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1) (a2, z2) (idxCCEmb q_M J q_b q_D a_w (n + 1) r)) = z2 :=
      congrArg Prod.snd hleft2
    have ha1 : (fun r => idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1) (a1, z1) (idxAddrEmb q_M J q_b q_D a_w (n + 1) r)) = a1 :=
      congrArg Prod.fst hleft1
    have ha2 : (fun r => idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1) (a2, z2) (idxAddrEmb q_M J q_b q_D a_w (n + 1) r)) = a2 :=
      congrArg Prod.fst hleft2
    have hout_iff : (∀ u, u ∉ Set.range (idxCCEmb q_M J q_b q_D a_w (n + 1)) →
          idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1) (a1, z1) u =
          idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1) (a2, z2) u) ↔ a1 = a2 := by
      constructor
      · intro h; rw [← ha1, ← ha2]; funext r
        apply h (idxAddrEmb q_M J q_b q_D a_w (n + 1) r); rintro ⟨s, hs⟩
        have hv := congrArg Fin.val hs; rw [idxCCEmb_val, offsetEmb_apply] at hv
        split_ifs at hv <;> have := r.isLt <;> omega
      · rintro rfl u hu
        by_cases h1 : u.val < idxAncWidth q_M q_b q_D a_w
        · exfalso; refine hu ⟨⟨u.val, by unfold ccLocalTotal idxAncWidth at *; omega⟩, Fin.ext ?_⟩
          rw [idxCCEmb_val]; dsimp only; rw [ite_eq_left h1]
        · by_cases h2 : u.val < idxAncWidth q_M q_b q_D a_w + q_M
          · simp [idxSplitAddrEquiv, h1, h2]
          · exfalso; have hnot : ¬ (u.val - q_M < idxAncWidth q_M q_b q_D a_w) := by omega
            refine hu ⟨⟨u.val - q_M, by have := u.isLt; unfold idxLocalTotal idxDataWidth ccLocalTotal idxAncWidth at *; omega⟩, Fin.ext ?_⟩
            rw [idxCCEmb_val]; dsimp only; rw [ite_eq_right hnot]; omega
    unfold liftSubsetMat
    by_cases ha : a1 = a2
    · rw [ite_eq_left (hout_iff.mpr ha), ite_eq_left ha, hz1, hz2]
    · rw [ite_eq_right (mt hout_iff.mp ha), ite_eq_right ha]
  have hsplit_eq : ∀ (a_v : QubitVec q_M) (dv : QubitVec (ccDataWidth J q_b q_D (n + 1))),
      splitAddEquiv (idxAncWidth q_M q_b q_D a_w) (idxDataWidth q_M J q_b q_D (n + 1))
        (0, splitAddEquiv q_M (ccDataWidth J q_b q_D (n + 1)) (a_v, dv)) =
      idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1)
        (a_v, splitAddEquiv (ccAncWidth q_b q_D (a_w + q_M + 1)) (ccDataWidth J q_b q_D (n + 1)) (0, dv)) := by
    intro a_v dv; funext u
    simp only [splitAddEquiv, idxSplitAddrEquiv, Equiv.coe_fn_mk]
    by_cases h1 : u.val < idxAncWidth q_M q_b q_D a_w
    · simp [h1]
    · by_cases h2 : u.val < idxAncWidth q_M q_b q_D a_w + q_M
      · have hsub : u.val - idxAncWidth q_M q_b q_D a_w < q_M := by omega
        simp [h1, h2, hsub]
      · have hsub : ¬ u.val - idxAncWidth q_M q_b q_D a_w < q_M := by omega
        have hcc : ¬ u.val - q_M < ccAncWidth q_b q_D (a_w + q_M + 1) := by unfold idxAncWidth at *; omega
        simp only [h1, h2, hsub, hcc, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp only; unfold idxAncWidth; omega
  ext u v
  set p_u := (splitAddEquiv q_M (ccDataWidth J q_b q_D (n + 1))).symm u
  set p_v := (splitAddEquiv q_M (ccDataWidth J q_b q_D (n + 1))).symm v
  have hu_eq : u = splitAddEquiv q_M (ccDataWidth J q_b q_D (n + 1)) (p_u.1, p_u.2) :=
    ((splitAddEquiv q_M (ccDataWidth J q_b q_D (n + 1))).apply_symm_apply u).symm
  have hv_eq : v = splitAddEquiv q_M (ccDataWidth J q_b q_D (n + 1)) (p_v.1, p_v.2) :=
    ((splitAddEquiv q_M (ccDataWidth J q_b q_D (n + 1))).apply_symm_apply v).symm
  have hpad_ext : padObs (sweepExtObs G_mat gap Q) (qubitVecToNat p_v.1) =
      sweepExtObs G_mat gap Q (qubitVecEquivFin q_M p_v.1) := by
    have hlt : qubitVecToNat p_v.1 < 2 ^ Nat.clog 2 m := (qubitVecEquivFin (Nat.clog 2 m) p_v.1).isLt
    unfold padObs; rw [dite_eq_left hlt]; rfl
  change idxSweepCommonClockGroupEncTarget (J := J) (q_b := q_b) (q_D := q_D) g G_circ gap Q
      (splitAddEquiv _ _ (0, u)) (splitAddEquiv _ _ (0, v)) =
    if p_u.1 = p_v.1 then (commonClockGroupHerm g (padObs (sweepExtObs G_mat gap Q) (qubitVecToNat p_u.1))).mat p_u.2 p_v.2 else 0
  rw [hu_eq, hv_eq, hsplit_eq, hsplit_eq]
  set y0 := splitAddEquiv (ccAncWidth q_b q_D (a_w + q_M + 1)) (ccDataWidth J q_b q_D (n + 1)) (0, p_u.2)
  set x0 := splitAddEquiv (ccAncWidth q_b q_D (a_w + q_M + 1)) (ccDataWidth J q_b q_D (n + 1)) (0, p_v.2)
  change (Pᴴ * (Pad * Sel) * P) (idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1) (p_u.1, y0))
    (idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1) (p_v.1, x0)) = _
  rw [Matrix.mul_apply, ← Equiv.sum_comp (idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1)), Fintype.sum_prod_type]
  have hP_e : ∀ a2 z2, P (idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1) (a2, z2))
      (idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1) (p_v.1, x0)) =
      if a2 = p_v.1 then P_cc z2 x0 else 0 := fun a2 z2 => hlift_cc P_cc a2 p_v.1 z2 x0
  simp_rw [hP_e]
  rw [Finset.sum_eq_single p_v.1]
  swap; · intro a2 _ ha2; refine Finset.sum_eq_zero fun _ _ => by simp [ha2]
  swap; · simp
  simp only [↓reduceIte]
  let slotEmb := ccShSlot0Emb (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g
  have hstep_z2 : ∀ z2 : QubitVec (ccLocalTotal J q_b q_D (a_w + q_M + 1) (n + 1)),
      (Pᴴ * (Pad * Sel)) (idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1) (p_u.1, y0))
        (idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1) (p_v.1, z2)) * P_cc z2 x0 =
      if p_u.1 = p_v.1 then
        (P_ccᴴ * (Pad_cc * liftSubsetMat slotEmb (sweepUeff (a_w := a_w) G_mat gap Q p_v.1))) y0 z2 * P_cc z2 x0
      else 0 := by
    intro z2
    by_cases hPz2 : P_cc z2 x0 = 0
    · rw [hPz2, mul_zero]; split_ifs <;> simp
    · have hsh0 := sweep_ccPrep_preserves_shAnc g p_v.2 z2 hPz2
      rw [Matrix.mul_apply, ← Equiv.sum_comp (idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1)), Fintype.sum_prod_type]
      have hPH_e : ∀ a1 z1, Pᴴ (idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1) (p_u.1, y0))
          (idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1) (a1, z1)) =
          if a1 = p_u.1 then P_ccᴴ y0 z1 else 0 := fun a1 z1 => by
        rw [Matrix.conjTranspose_apply]; dsimp only [P]; rw [hlift_cc P_cc a1 p_u.1 z1 y0]
        split_ifs <;> simp [Matrix.conjTranspose_apply]
      simp_rw [hPH_e]
      rw [Finset.sum_eq_single p_u.1]
      swap; · intro a1 _ ha1; refine Finset.sum_eq_zero fun _ _ => by simp [ha1]
      swap; · simp
      simp only [↓reduceIte]
      have hPadSel : ∀ z1, (Pad * Sel) (idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1) (p_u.1, z1))
          (idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1) (p_v.1, z2)) =
          if p_u.1 = p_v.1 then
            (Pad_cc * liftSubsetMat slotEmb (sweepUeff (a_w := a_w) G_mat gap Q p_v.1)) z1 z2
          else 0 := fun z1 => by
        rw [Matrix.mul_apply, ← Equiv.sum_comp (idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1)), Fintype.sum_prod_type]
        have hPad_e : ∀ a' z', Pad (idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1) (p_u.1, z1))
            (idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1) (a', z')) =
            if p_u.1 = a' then Pad_cc z1 z' else 0 := fun a' z' => hlift_cc Pad_cc p_u.1 a' z1 z'
        simp_rw [hPad_e]
        rw [Finset.sum_eq_single p_u.1]
        swap; · intro a' _ ha'; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm ha']
        swap; · simp
        simp only [↓reduceIte]
        have hS_clean : ∀ z', Sel (idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1) (p_u.1, z'))
            (idxSplitAddrEquiv q_M J q_b q_D a_w (n + 1) (p_v.1, z2)) =
            if p_u.1 = p_v.1 then liftSubsetMat slotEmb (sweepUeff (a_w := a_w) G_mat gap Q p_v.1) z' z2 else 0 :=
          fun z' => sweep_sel_on_clean g G_circ G_mat hG_u hG_impl gap Q p_u.1 p_v.1 z' z2 hsh0
        simp_rw [hS_clean]
        by_cases hau : p_u.1 = p_v.1
        · simp only [hau, ↓reduceIte]; rfl
        · simp [hau]
      simp_rw [hPadSel]
      by_cases hau : p_u.1 = p_v.1
      · simp only [hau, ↓reduceIte]; rfl
      · simp [hau]
  simp_rw [hstep_z2]
  by_cases hau : p_u.1 = p_v.1
  · simp only [hau, ↓reduceIte]
    set N_d := ccLocalTotal J q_b q_D (a_w + q_M + 1) (n + 1) + 1
    let ctrl_d : Fin N_d := ⟨ccLocalTotal J q_b q_D (a_w + q_M + 1) (n + 1), by omega⟩
    let emb_d : Fin (ccLocalTotal J q_b q_D (a_w + q_M + 1) (n + 1)) ↪ Fin N_d :=
      offsetEmb N_d 0 (ccLocalTotal J q_b q_D (a_w + q_M + 1) (n + 1)) (by omega)
    have hctrl_d : ∀ r, ctrl_d ≠ emb_d r := offsetEmb_ne_wire _ _ (Or.inr (by omega))
    have hctrl_sh : ∀ r, ctrl_d ≠ (slotEmb.trans emb_d) r := fun r => hctrl_d _
    have hUeff_u := sweepUeff_unitary (a_w := a_w) G_mat hG_u gap Q p_v.1
    have hUeff_zb := sweepUeff_zeroBlock (a_w := a_w) G_mat gap Q p_v.1
    have hnorm_dummy : ‖(1 : Matrix (QubitVec N_d) (QubitVec N_d) ℂ) -
        ctrlEmbeddedMat ctrl_d (slotEmb.trans emb_d) (sweepUeff (a_w := a_w) G_mat gap Q p_v.1)‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      have h1 : ‖(1 : Matrix (QubitVec N_d) (QubitVec N_d) ℂ)‖ ≤ 1 := unitary_l2_opNorm_le_one (one_mem _)
      have h2 : ‖ctrlEmbeddedMat ctrl_d (slotEmb.trans emb_d) (sweepUeff (a_w := a_w) G_mat gap Q p_v.1)‖ ≤ 1 :=
        unitary_l2_opNorm_le_one (ctrlEmbeddedMat_mem_unitary ctrl_d _ hctrl_sh hUeff_u)
      linarith
    have hcc_zb := (evalCliffordTWord_commonClockGroupEncOf (N := N_d)
      (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1)
      ctrl_d emb_d hctrl_d g [] (sweepUeff (a_w := a_w) G_mat gap Q p_v.1) hUeff_u
      (sweepExtObs G_mat gap Q (qubitVecEquivFin q_M p_v.1)) hUeff_zb 0 (by simp) 2
      ⟨0, by simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, evalCliffordTWord]; exact hnorm_dummy⟩).2.2.2
    have hent := congrFun₂ hcc_zb p_u.2 p_v.2
    rw [hpad_ext]
    simpa [zeroBlock, commonClockGroupEncTarget, Matrix.mul_apply, y0, x0, P_cc, Pad_cc, slotEmb] using hent
  · simp [hau]

/-- **Main Theorem for Shared-Suffix Common-Clock Group Block-Encoding (`evalCliffordTWord_idxSweepCommonClockGroupEnc`):**
    Replaces `O(m S)` with `O(Ξ * gateCount)` directly inside the actual executed Clifford+T circuit,
    with exact accumulated synthesis error `≤ len * 2^{-p_g}` and exact `zeroBlock` equal to
    `idxCommonClockGroupHerm g (sweepExtObs G_mat gap Q)`! -/
theorem evalCliffordTWord_idxSweepCommonClockGroupEnc {R m n a_w N J q_b q_D : ℕ}
    (fsk : FiniteSynthSpec) (p_g : ℕ) (hp_g : 1 ≤ p_g)
    (ctrl : Fin N) (emb : Fin (idxLocalTotal (Nat.clog 2 m) J q_b q_D a_w (n + 1)) ↪ Fin N)
    (hctrl : ∀ r, ctrl ≠ emb r) (g : Fin J)
    (G_circ : Fin R → List (CliffordTGate (n + a_w)))
    (G_mat : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hG_u : ∀ r : Fin R, G_mat r ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (hG_impl : ∀ r : Fin R, LayerImplementsUnitary (G_circ r) (G_mat r))
    (gap : Fin m → Fin R) (Q : Fin m → PauliString n) :
    let q_M := Nat.clog 2 m
    let len := (singleSweepFlagCircuitWord G_circ gap Q).length
    let w_idx := idxSweepCommonClockGroupEncWord (J := J) (q_b := q_b) (q_D := q_D) fsk p_g ctrl emb hctrl g G_circ gap Q
    let U_idx := idxSweepCommonClockGroupEncTarget (J := J) (q_b := q_b) (q_D := q_D) g G_circ gap Q
    w_idx.length ≤ len * ctrl1CliffordTGateCount fsk p_g +
        34 * (2 ^ q_b - 1) * (n + 1) + 98 * q_D + 2 * q_b + 29 ∧
    U_idx ∈ Matrix.unitaryGroup (QubitVec (idxLocalTotal q_M J q_b q_D a_w (n + 1))) ℂ ∧
    (∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_idx -
        ctrlEmbeddedMat ctrl emb U_idx‖ ≤ (len : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ))) ∧
    zeroBlock (fun p q : QubitVec (idxAncWidth q_M q_b q_D a_w) × QubitVec (idxDataWidth q_M J q_b q_D (n + 1)) =>
      U_idx (splitAddEquiv (idxAncWidth q_M q_b q_D a_w) (idxDataWidth q_M J q_b q_D (n + 1)) p)
        (splitAddEquiv (idxAncWidth q_M q_b q_D a_w) (idxDataWidth q_M J q_b q_D (n + 1)) q)) =
      (idxCommonClockGroupHerm (M := 2 ^ q_M) (q_M := q_M) g (sweepExtObs G_mat gap Q)).mat := by
  intro q_M len w_idx U_idx
  set embCC := (idxCCEmb q_M J q_b q_D a_w (n + 1)).trans emb
  set P_cc := evalCliffordTWord (ccPrepWord (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g)
  set Pad_cc := evalCliffordTWord (ccLocalPadWord J q_b q_D (a_w + q_M + 1) (n + 1))
  set P := liftSubsetMat (idxCCEmb q_M J q_b q_D a_w (n + 1)) P_cc
  set Pad := liftSubsetMat (idxCCEmb q_M J q_b q_D a_w (n + 1)) Pad_cc
  set U_sw := evalCliffordTWord (singleSweepFlagCircuitWord G_circ gap Q)
  set Sel := liftSubsetMat (sweepInIdxEmb (m := m) (J := J) (q_b := q_b) (q_D := q_D) (n := n) (a_w := a_w) g) U_sw
  have hsel := evalCliffordTWord_ctrl1CliffordTWord fsk p_g hp_g ctrl
    ((sweepInIdxEmb (m := m) (J := J) (q_b := q_b) (q_D := q_D) (n := n) (a_w := a_w) g).trans emb)
    (fun r => hctrl (sweepInIdxEmb g r)) (singleSweepFlagCircuitWord G_circ gap Q)
  have hP_u : P ∈ Matrix.unitaryGroup _ ℂ := liftSubsetMat_mem_unitary _ (evalCliffordTWord_mem_unitary _)
  have hPH_u : Pᴴ ∈ Matrix.unitaryGroup _ ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    exact (Matrix.mem_unitaryGroup_iff').mp hP_u
  have hPad_u : Pad ∈ Matrix.unitaryGroup _ ℂ := liftSubsetMat_mem_unitary _ (evalCliffordTWord_mem_unitary _)
  have hSel_u : Sel ∈ Matrix.unitaryGroup _ ℂ := liftSubsetMat_mem_unitary _ (evalCliffordTWord_mem_unitary _)
  have hU_idx_u : U_idx ∈ Matrix.unitaryGroup _ ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hPH_u (Submonoid.mul_mem _ hPad_u hSel_u)) hP_u
  -- 1. Length bound
  have hprep_len := ccPrepWord_length (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1) g
  have hpad_len := ccCtrlPadWord_length (J := J) (q_b := q_b) (q_D := q_D) (a := a_w + q_M + 1) (n := n + 1)
    ctrl embCC (fun r => hctrl (idxCCEmb q_M J q_b q_D a_w (n + 1) r))
  have hlen : w_idx.length ≤ len * ctrl1CliffordTGateCount fsk p_g +
      34 * (2 ^ q_b - 1) * (n + 1) + 98 * q_D + 2 * q_b + 29 := by
    simp only [w_idx, idxSweepCommonClockGroupEncWord, List.length_append,
      WUP.GeneralTomography.adjointCliffordTWord_length, WUP.GeneralTomography.embedCliffordTWord_length]
    have h1 := hsel.1
    change (ccPrepWord (a := a_w + q_M + 1) g).length +
      ((ccCtrlPadWord ctrl embCC (fun r => hctrl (idxCCEmb q_M J q_b q_D a_w (n + 1) r))).length + _) +
      (ccPrepWord (a := a_w + q_M + 1) g).length ≤ _
    rw [hpad_len, hprep_len]
    linarith
  -- 2. Operator-norm error bound `≤ len * 2^{-p_g}`
  have hctrl_trans : ∀ {d1 d2 : ℕ} (f : Fin d1 ↪ Fin d2) (A : Matrix (QubitVec d1) (QubitVec d1) ℂ)
      (h : Fin d2 ↪ Fin N) (hc : ∀ r, ctrl ≠ h r),
      ctrlEmbeddedMat ctrl (f.trans h) A = ctrlEmbeddedMat ctrl h (liftSubsetMat f A) := by
    intro d1 d2 f A h hc; ext y x; unfold ctrlEmbeddedMat liftSubsetMat
    by_cases h1 : y ctrl = 1 ∧ x ctrl = 1
    · rw [ite_eq_left h1, ite_eq_left h1]
      have hiff : (∀ j, j ∉ Set.range (f.trans h) → y j = x j) ↔
          ((∀ j, j ∉ Set.range h → y j = x j) ∧ ∀ i, i ∉ Set.range f → y (h i) = x (h i)) := by
        constructor
        · intro hh; refine ⟨fun j hj => hh j (fun ⟨r, hr⟩ => hj ⟨f r, hr⟩),
            fun i hi => hh (h i) (fun ⟨r, hr⟩ => hi ⟨r, h.injective hr⟩)⟩
        · rintro ⟨ho, hi⟩ j hj
          by_cases hje : j ∈ Set.range h
          · obtain ⟨i, rfl⟩ := hje; exact hi i (fun ⟨r, hr⟩ => hj ⟨r, congrArg h hr⟩)
          · exact ho j hje
      by_cases hc' : ∀ j, j ∉ Set.range (f.trans h) → y j = x j
      · have hp := hiff.mp hc'; rw [ite_eq_left hc', ite_eq_left hp.1, ite_eq_left hp.2]; rfl
      · rw [ite_eq_right hc']
        by_cases ho : ∀ j, j ∉ Set.range h → y j = x j
        · rw [ite_eq_left ho, ite_eq_right (fun hi => hc' (hiff.mpr ⟨ho, hi⟩))]
        · rw [ite_eq_right ho]
    · rw [ite_eq_right h1, ite_eq_right h1]
  have hlift_trans : ∀ {d1 d2 d3 : ℕ} (f : Fin d1 ↪ Fin d2) (h : Fin d2 ↪ Fin d3)
      (A : Matrix (QubitVec d1) (QubitVec d1) ℂ),
      liftSubsetMat (f.trans h) A = liftSubsetMat h (liftSubsetMat f A) := by
    intro d1 d2 d3 f h A; ext y x; unfold liftSubsetMat
    have hiff : (∀ j, j ∉ Set.range (f.trans h) → y j = x j) ↔
        ((∀ j, j ∉ Set.range h → y j = x j) ∧ ∀ i, i ∉ Set.range f → y (h i) = x (h i)) := by
      constructor
      · intro hh; refine ⟨fun j hj => hh j (fun ⟨r, hr⟩ => hj ⟨f r, hr⟩),
          fun i hi => hh (h i) (fun ⟨r, hr⟩ => hi ⟨r, h.injective hr⟩)⟩
      · rintro ⟨ho, hi⟩ j hj
        by_cases hje : j ∈ Set.range h
        · obtain ⟨i, rfl⟩ := hje; exact hi i (fun ⟨r, hr⟩ => hj ⟨r, congrArg h hr⟩)
        · exact ho j hje
    by_cases hc' : ∀ j, j ∉ Set.range (f.trans h) → y j = x j
    · have hp := hiff.mp hc'; rw [ite_eq_left hc', ite_eq_left hp.1, ite_eq_left hp.2]; rfl
    · rw [ite_eq_right hc']
      by_cases ho : ∀ j, j ∉ Set.range h → y j = x j
      · rw [ite_eq_left ho, ite_eq_right (fun hi => hc' (hiff.mpr ⟨ho, hi⟩))]
      · rw [ite_eq_right ho]
  have herr : ∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_idx -
        ctrlEmbeddedMat ctrl emb U_idx‖ ≤ (len : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
    obtain ⟨φ, hφ⟩ := hsel.2
    rw [hctrl_trans (sweepInIdxEmb g) U_sw emb hctrl] at hφ
    refine ⟨φ, ?_⟩
    have hpad_eval : evalCliffordTWord (ccCtrlPadWord (J := J) (q_b := q_b) (q_D := q_D)
        (a := a_w + q_M + 1) (n := n + 1) ctrl embCC (fun r => hctrl (idxCCEmb q_M J q_b q_D a_w (n + 1) r))) =
        ctrlEmbeddedMat ctrl emb Pad := by
      rw [← hctrl_trans (idxCCEmb q_M J q_b q_D a_w (n + 1)) Pad_cc emb hctrl]
      have hctrl_cc : ∀ r, ctrl ≠ embCC r := fun r => hctrl (idxCCEmb q_M J q_b q_D a_w (n + 1) r)
      have henc_ne : ccEnCC J q_b q_D (a_w + q_M + 1) (n + 1) ≠ ccPad J q_b q_D (a_w + q_M + 1) (n + 1) := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      have hpad_local : Pad_cc =
          permMat (Equiv.mk
            (fun x => Function.update x (ccPad J q_b q_D (a_w + q_M + 1) (n + 1))
              (if x (ccEnCC J q_b q_D (a_w + q_M + 1) (n + 1)) = 0 then
                1 - x (ccPad J q_b q_D (a_w + q_M + 1) (n + 1)) else x (ccPad J q_b q_D (a_w + q_M + 1) (n + 1))))
            (fun x => Function.update x (ccPad J q_b q_D (a_w + q_M + 1) (n + 1))
              (if x (ccEnCC J q_b q_D (a_w + q_M + 1) (n + 1)) = 0 then
                1 - x (ccPad J q_b q_D (a_w + q_M + 1) (n + 1)) else x (ccPad J q_b q_D (a_w + q_M + 1) (n + 1))))
            (fun x => by
              funext u; dsimp only
              by_cases hu : u = ccPad J q_b q_D (a_w + q_M + 1) (n + 1)
              · subst hu; simp only [Function.update_self, Function.update_of_ne henc_ne]
                by_cases he : x (ccEnCC J q_b q_D (a_w + q_M + 1) (n + 1)) = 0
                · simp only [he, ↓reduceIte]; generalize hq : x (ccPad J q_b q_D (a_w + q_M + 1) (n + 1)) = q; fin_cases q <;> simp
                · simp [he]
              · rw [Function.update_of_ne hu, Function.update_of_ne hu])
            (fun x => by
              funext u; dsimp only
              by_cases hu : u = ccPad J q_b q_D (a_w + q_M + 1) (n + 1)
              · subst hu; simp only [Function.update_self, Function.update_of_ne henc_ne]
                by_cases he : x (ccEnCC J q_b q_D (a_w + q_M + 1) (n + 1)) = 0
                · simp only [he, ↓reduceIte]; generalize hq : x (ccPad J q_b q_D (a_w + q_M + 1) (n + 1)) = q; fin_cases q <;> simp
                · simp [he]
              · rw [Function.update_of_ne hu, Function.update_of_ne hu])) := by
        simp only [Pad_cc, ccLocalPadWord, evalCliffordTWord_append, evalCliffordTWord_pauliX,
          evalCliffordTWord, evalCliffordTGate, Matrix.mul_one]
        rw [cnotQubitGate_eq_permMat _ _ henc_ne, permMat_mul, permMat_mul]
        congr 1; ext x u
        dsimp only [Equiv.trans_apply, Equiv.coe_fn_mk, flipBitEquiv, cnotEquiv]
        by_cases hu : u = ccPad J q_b q_D (a_w + q_M + 1) (n + 1)
        · subst hu; simp only [Function.update_of_ne henc_ne.symm, Function.update_self, ↓reduceIte]
          generalize he : x (ccEnCC J q_b q_D (a_w + q_M + 1) (n + 1)) = e
          generalize hp : x (ccPad J q_b q_D (a_w + q_M + 1) (n + 1)) = p
          fin_cases e <;> fin_cases p <;> simp
        · by_cases he : u = ccEnCC J q_b q_D (a_w + q_M + 1) (n + 1)
          · subst he; simp only [Function.update_self, Function.update_of_ne henc_ne, henc_ne, ↓reduceIte]
            generalize hv : x (ccEnCC J q_b q_D (a_w + q_M + 1) (n + 1)) = v; fin_cases v <;> simp
          · simp [Function.update_of_ne he, hu]
      have hpad_ctrl : evalCliffordTWord (ccCtrlPadWord (J := J) (q_b := q_b) (q_D := q_D)
          (a := a_w + q_M + 1) (n := n + 1) ctrl embCC hctrl_cc) =
          permMat (Equiv.mk
            (fun x : QubitVec N => Function.update x (embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1)))
              (if x ctrl = 1 ∧ x (embCC (ccEnCC J q_b q_D (a_w + q_M + 1) (n + 1))) = 0 then
                1 - x (embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1)))
              else x (embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1)))))
            (fun x : QubitVec N => Function.update x (embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1)))
              (if x ctrl = 1 ∧ x (embCC (ccEnCC J q_b q_D (a_w + q_M + 1) (n + 1))) = 0 then
                1 - x (embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1)))
              else x (embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1)))))
            (fun x => by
              funext u; dsimp only
              by_cases hu : u = embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1))
              · subst hu
                simp only [Function.update_self, Function.update_of_ne (hctrl_cc _),
                  Function.update_of_ne (embCC.injective.ne henc_ne)]
                by_cases hcond : x ctrl = 1 ∧ x (embCC (ccEnCC J q_b q_D (a_w + q_M + 1) (n + 1))) = 0
                · simp only [hcond]; generalize hp : x (embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1))) = p
                  fin_cases p <;> simp
                · simp [hcond]
              · rw [Function.update_of_ne hu, Function.update_of_ne hu])
            (fun x => by
              funext u; dsimp only
              by_cases hu : u = embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1))
              · subst hu
                simp only [Function.update_self, Function.update_of_ne (hctrl_cc _),
                  Function.update_of_ne (embCC.injective.ne henc_ne)]
                by_cases hcond : x ctrl = 1 ∧ x (embCC (ccEnCC J q_b q_D (a_w + q_M + 1) (n + 1))) = 0
                · simp only [hcond]; generalize hp : x (embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1))) = p
                  fin_cases p <;> simp
                · simp [hcond]
              · rw [Function.update_of_ne hu, Function.update_of_ne hu])) := by
        simp only [ccCtrlPadWord, evalCliffordTWord_append, evalCliffordTWord_pauliX, evalCliffordTWord_toffoli]
        rw [permMat_mul, permMat_mul]
        congr 1; ext x u
        dsimp only [Equiv.trans_apply, Equiv.coe_fn_mk, flipBitEquiv, toffoliEquiv]
        by_cases hu : u = embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1))
        · subst hu
          simp only [Function.update_of_ne (embCC.injective.ne henc_ne.symm), Function.update_self,
            Function.update_of_ne (hctrl_cc _), ↓reduceIte]
          generalize hc : x ctrl = c
          generalize he : x (embCC (ccEnCC J q_b q_D (a_w + q_M + 1) (n + 1))) = e
          generalize hp : x (embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1))) = p
          fin_cases c <;> fin_cases e <;> fin_cases p <;> simp
        · by_cases he : u = embCC (ccEnCC J q_b q_D (a_w + q_M + 1) (n + 1))
          · subst he
            simp only [Function.update_self, Function.update_of_ne (embCC.injective.ne henc_ne),
              embCC.injective.ne henc_ne, ↓reduceIte]
            generalize hv : x (embCC (ccEnCC J q_b q_D (a_w + q_M + 1) (n + 1))) = v; fin_cases v <;> simp
          · simp [Function.update_of_ne he, hu]
      rw [hpad_ctrl, hpad_local]
      ext y x; unfold permMat ctrlEmbeddedMat; unfold liftSubsetMat; dsimp only
      change (if y = Function.update x (embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1)))
          (if x ctrl = 1 ∧ x (embCC (ccEnCC J q_b q_D (a_w + q_M + 1) (n + 1))) = 0 then
            1 - x (embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1)))
          else x (embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1)))) then 1 else 0) =
        if y ctrl = 1 ∧ x ctrl = 1 then
          if ∀ j, j ∉ Set.range embCC → y j = x j then
            if (fun i => y (embCC i)) = Function.update (fun i => x (embCC i)) (ccPad J q_b q_D (a_w + q_M + 1) (n + 1))
              (if x (embCC (ccEnCC J q_b q_D (a_w + q_M + 1) (n + 1))) = 0 then
                1 - x (embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1)))
              else x (embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1)))) then 1 else 0
          else 0
        else if y = x then 1 else 0
      by_cases h1 : y ctrl = 1 ∧ x ctrl = 1
      · rw [ite_eq_left h1]
        have hiff : y = Function.update x (embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1)))
            (if x ctrl = 1 ∧ x (embCC (ccEnCC J q_b q_D (a_w + q_M + 1) (n + 1))) = 0 then
              1 - x (embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1)))
            else x (embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1)))) ↔
            ((∀ j, j ∉ Set.range embCC → y j = x j) ∧
             (fun i => y (embCC i)) = Function.update (fun i => x (embCC i)) (ccPad J q_b q_D (a_w + q_M + 1) (n + 1))
               (if x (embCC (ccEnCC J q_b q_D (a_w + q_M + 1) (n + 1))) = 0 then
                 1 - x (embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1)))
               else x (embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1))))) := by
          constructor
          · intro hy; subst hy
            refine ⟨fun j hj => Function.update_of_ne (fun h => hj ⟨ccPad J q_b q_D (a_w + q_M + 1) (n + 1), h.symm⟩) _ _,
              funext fun i => ?_⟩
            by_cases hi : i = ccPad J q_b q_D (a_w + q_M + 1) (n + 1)
            · subst hi; simp [h1.2]
            · rw [Function.update_of_ne (embCC.injective.ne hi), Function.update_of_ne hi]
          · rintro ⟨ho, hin⟩; funext u
            by_cases hu : u ∈ Set.range embCC
            · obtain ⟨i, rfl⟩ := hu; have hi := congrFun hin i
              by_cases hip : i = ccPad J q_b q_D (a_w + q_M + 1) (n + 1)
              · subst hip; simpa [h1.2] using hi
              · rw [Function.update_of_ne (embCC.injective.ne hip)]; simpa [hip] using hi
            · rw [Function.update_of_ne (fun h => hu ⟨ccPad J q_b q_D (a_w + q_M + 1) (n + 1), h.symm⟩)]; exact ho u hu
        by_cases hy : y = Function.update x (embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1)))
            (if x ctrl = 1 ∧ x (embCC (ccEnCC J q_b q_D (a_w + q_M + 1) (n + 1))) = 0 then
              1 - x (embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1)))
            else x (embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1))))
        · have h2 := hiff.mp hy
          rw [ite_eq_left hy, ite_eq_left h2.1, ite_eq_left h2.2]
        · rw [ite_eq_right hy]
          by_cases ho : ∀ j, j ∉ Set.range embCC → y j = x j
          · rw [ite_eq_left ho, ite_eq_right (fun hin => hy (hiff.mpr ⟨ho, hin⟩))]
          · rw [ite_eq_right ho]
      · rw [ite_eq_right h1]
        by_cases hx1 : x ctrl = 1
        · have hy0 : y ctrl ≠ 1 := fun hy1 => h1 ⟨hy1, hx1⟩
          have hne1 : y ≠ x := fun h => hy0 (h ▸ hx1)
          have hne2 : y ≠ Function.update x (embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1)))
              (if x ctrl = 1 ∧ x (embCC (ccEnCC J q_b q_D (a_w + q_M + 1) (n + 1))) = 0 then
                1 - x (embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1)))
              else x (embCC (ccPad J q_b q_D (a_w + q_M + 1) (n + 1)))) := by
            intro h; apply hy0
            have := congrFun h ctrl; rw [Function.update_of_ne (hctrl_cc _), hx1] at this; exact this
          simp [hne1, hne2]
        · simp [hx1]
    have hprep_eval : evalCliffordTWord (WUP.GeneralTomography.embedCliffordTWord embCC (ccPrepWord (a := a_w + q_M + 1) g)) =
        liftSubsetMat emb P := by
      rw [WUP.GeneralTomography.evalCliffordTWord_embed]; exact hlift_trans _ _ _
    have hprep_adj : evalCliffordTWord (WUP.GeneralTomography.adjointCliffordTWord (WUP.GeneralTomography.embedCliffordTWord embCC (ccPrepWord (a := a_w + q_M + 1) g))) =
        liftSubsetMat emb Pᴴ := by
      rw [WUP.GeneralTomography.evalCliffordTWord_adjoint, hprep_eval, liftSubsetMat_conjTranspose]
    have hw_eval : Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_idx - ctrlEmbeddedMat ctrl emb U_idx =
        (liftSubsetMat emb Pᴴ * ctrlEmbeddedMat ctrl emb Pad) *
          (Complex.exp (Complex.I * (φ : ℂ)) •
            evalCliffordTWord (ctrl1CliffordTWord fsk p_g ctrl ((sweepInIdxEmb g).trans emb)
              (fun r => hctrl (sweepInIdxEmb g r)) (singleSweepFlagCircuitWord G_circ gap Q)) -
            ctrlEmbeddedMat ctrl emb Sel) *
          liftSubsetMat emb P := by
      have hconj := sweep_conj_ctrlEmbeddedMat ctrl emb hctrl P (Pad * Sel) hP_u
      dsimp only [w_idx, idxSweepCommonClockGroupEncWord, U_idx, idxSweepCommonClockGroupEncTarget]
      rw [evalCliffordTWord_append, evalCliffordTWord_append, evalCliffordTWord_append,
        hprep_adj, hpad_eval, hprep_eval, ← hconj, ctrlEmbeddedMat_mul ctrl emb hctrl]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [hw_eval]
    have hL_u : liftSubsetMat emb Pᴴ * ctrlEmbeddedMat ctrl emb Pad ∈ Matrix.unitaryGroup (QubitVec N) ℂ :=
      Submonoid.mul_mem _ (liftSubsetMat_mem_unitary emb hPH_u) (ctrlEmbeddedMat_mem_unitary ctrl emb hctrl hPad_u)
    have hR_u : liftSubsetMat emb P ∈ Matrix.unitaryGroup (QubitVec N) ℂ := liftSubsetMat_mem_unitary emb hP_u
    set M_mid := Complex.exp (Complex.I * (φ : ℂ)) •
        evalCliffordTWord (ctrl1CliffordTWord fsk p_g ctrl ((sweepInIdxEmb g).trans emb)
          (fun r => hctrl (sweepInIdxEmb g r)) (singleSweepFlagCircuitWord G_circ gap Q)) -
        ctrlEmbeddedMat ctrl emb Sel
    calc ‖(liftSubsetMat emb Pᴴ * ctrlEmbeddedMat ctrl emb Pad) * M_mid * liftSubsetMat emb P‖
        ≤ ‖(liftSubsetMat emb Pᴴ * ctrlEmbeddedMat ctrl emb Pad) * M_mid‖ * ‖liftSubsetMat emb P‖ :=
          Matrix.l2_opNorm_mul _ _
      _ ≤ (‖liftSubsetMat emb Pᴴ * ctrlEmbeddedMat ctrl emb Pad‖ * ‖M_mid‖) * 1 :=
          mul_le_mul (Matrix.l2_opNorm_mul _ _) (unitary_l2_opNorm_le_one hR_u) (norm_nonneg _) (by positivity)
      _ ≤ (1 * ‖M_mid‖) * 1 := by
          have := mul_le_mul_of_nonneg_right (unitary_l2_opNorm_le_one hL_u) (norm_nonneg M_mid)
          linarith
      _ = ‖M_mid‖ := by ring
      _ ≤ (len : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := hφ
  exact ⟨hlen, hU_idx_u, herr, sweep_idx_zeroBlock g G_circ G_mat hG_u hG_impl gap Q⟩

end SweepCommonClock

/-! ## Section 4: Shared-Suffix Grouped Projective-Phase Sampler, Coherent Effects, & Retained Gates (`SWEEP`) -/

section SweepCoherentEffects

/-- **Actual Shared-Suffix Projective-Phase Sampler Word (`compiledSweepPhaseSamplerWord`):**
    ONE single Clifford+T word serving ALL `l : Fin m` simultaneously in `Õ(K (n + 1) + √K Ξ)` gates
    (replacing `O(m S)` with `Ξ` directly inside the executed Clifford+T circuit)! -/
def compiledSweepPhaseSamplerWord {R m n a_w J q_b m_tay q_D : ℕ}
    (fsk : FiniteSynthSpec) (p_g m_win c_win r_g : ℕ)
    (G_circ : Fin R → List (CliffordTGate (n + a_w)))
    (gap : Fin m → Fin R) (Q : Fin m → PauliString n) :
    List (CliffordTGate (h1IdxTotal (Nat.clog 2 m) J q_b m_tay q_D a_w (n + 1))) :=
  let q_M := Nat.clog 2 m
  WUP.GeneralTomography.embedCliffordTWord (h1IdxJRegEmb q_M J q_b m_tay q_D a_w (n + 1)) (WUP.GeneralTomography.compiledInvQFTWord fsk p_g q_D) ++
  (List.finRange J).reverse.flatMap (fun g =>
    compiledCleanSimWord fsk p_g (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)) r_g
      (idxSweepCommonClockGroupEncWord (J := J) (q_b := q_b) (q_D := q_D) fsk p_g
        (h6En (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a_w) (idxDataWidth q_M J q_b q_D (n + 1)))
        (h6ShDataEmb (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a_w) (idxDataWidth q_M J q_b q_D (n + 1)))
        (h6En_ne_shData (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a_w) (idxDataWidth q_M J q_b q_D (n + 1))) g G_circ gap Q)) ++
  binaryTreePrepWord fsk p_g
    (h1IdxJRegEmb q_M J q_b m_tay q_D a_w (n + 1))
    (h1IdxPrepAncEmb q_M J q_b m_tay q_D a_w (n + 1))
    (h1IdxPrepFlag q_M J q_b m_tay q_D a_w (n + 1))
    (h1IdxJRegEmb q_M J q_b m_tay q_D a_w (n + 1)).injective
    (h1IdxPrepAncEmb q_M J q_b m_tay q_D a_w (n + 1)).injective
    (h1IdxJReg_disj_prepAnc q_M J q_b m_tay q_D a_w (n + 1))
    (h1IdxPrepFlag_ne_jReg q_M J q_b m_tay q_D a_w (n + 1))
    (h1IdxPrepFlag_ne_prepAnc q_M J q_b m_tay q_D a_w (n + 1))
    (fejerWindowAmpVec m_win c_win q_D)

/-- Address-specialized shared-suffix sampler word for label `l : Fin m` (wraps the ONE shared
    word `compiledSweepPhaseSamplerWord` in `≤ 12 * Nat.clog 2 m` Pauli-X gates). -/
def compiledSweepPhaseSamplerAtWord {R m n a_w J q_b m_tay q_D : ℕ}
    (fsk : FiniteSynthSpec) (p_g m_win c_win r_g : ℕ)
    (G_circ : Fin R → List (CliffordTGate (n + a_w)))
    (gap : Fin m → Fin R) (Q : Fin m → PauliString n) (l : Fin m) :
    List (CliffordTGate (h1IdxTotal (Nat.clog 2 m) J q_b m_tay q_D a_w (n + 1))) :=
  let q_M := Nat.clog 2 m
  let w_x := xorPatternWord (h1IdxAddrEmb q_M J q_b m_tay q_D a_w (n + 1)) (natToQubitVec q_M l.val)
  w_x ++ compiledSweepPhaseSamplerWord (J := J) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
    fsk p_g m_win c_win r_g G_circ gap Q ++ w_x

private lemma sweep_h1IdxSplitEquiv_outside_jReg (q_M J q_b m_tay q_D a n : ℕ)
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
        simpa [h1IdxSplitEquiv, h7FullVecEquiv, splitAddEquiv, hr] using ho _ hnot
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
            Fin (h1IdxAnc q_M m_tay q_b q_D a + q_M)) = r := Fin.ext (by dsimp only; omega)
        rwa [hr_eq] at h1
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
          Fin (ccDataWidth J q_b q_D n)) = ccDataCopyEmb J q_b q_D n c q :=
        Fin.ext (by dsimp only; rw [offsetEmb_apply, offsetEmb_apply]; omega)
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
            apply hu; refine ⟨⟨d.val - q_M, hlt⟩, ?_⟩
            have hu_eq : u = h7FullWireEquiv m_tay (idxAncWidth q_M q_b q_D a)
                (idxDataWidth q_M J q_b q_D n) (.inr d) := by rw [← hs, Equiv.apply_symm_apply]
            rw [hu_eq]
            change h7FullWireEquiv _ _ _ (.inr (idxDataJEmb q_M J q_b q_D n ⟨d.val - q_M, hlt⟩)) = _
            congr 2; exact Fin.ext (by dsimp only [idxDataJEmb]; rw [offsetEmb_apply]; dsimp only; omega)
          simp [ccDataEquiv, hnotj]

lemma sweep_list_finRange_reverse_flatMap_eval {N : ℕ} :
    ∀ (t : ℕ) (w_of : Fin t → List (CliffordTGate N)) (φ_of : Fin t → ℝ),
      Complex.exp (Complex.I * ((∑ g : Fin t, φ_of g : ℝ) : ℂ)) •
        evalCliffordTWord ((List.finRange t).reverse.flatMap w_of) =
      matFinProd t (fun g => Complex.exp (Complex.I * (φ_of g : ℂ)) • evalCliffordTWord (w_of g))
  | 0, _, _ => by simp [matFinProd, evalCliffordTWord]
  | k + 1, w_of, φ_of => by
      have hrev : (List.finRange (k + 1)).reverse =
          Fin.last k :: (List.finRange k).reverse.map Fin.castSucc := by
        have h1 : List.finRange (k + 1) = (List.finRange k).map Fin.castSucc ++ [Fin.last k] := by
          apply List.ext_getElem
          · simp
          · intro i h1 h2
            by_cases hik : i < k
            · simp [List.getElem_append_left, hik]
            · have hi : i = k := by simp at h1; omega
              subst hi; simp [List.getElem_append_right]; exact Fin.ext rfl
        rw [h1, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.singleton_append, List.map_reverse]
      rw [hrev, List.flatMap_cons, List.flatMap_map, evalCliffordTWord_append, Fin.sum_univ_castSucc,
        Complex.ofReal_add, mul_add, Complex.exp_add]
      have ih := sweep_list_finRange_reverse_flatMap_eval k (fun i => w_of i.castSucc) (fun i => φ_of i.castSucc)
      change (Complex.exp (Complex.I * ((∑ i : Fin k, φ_of i.castSucc : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (φ_of (Fin.last k) : ℂ))) •
          (evalCliffordTWord (w_of (Fin.last k)) *
            evalCliffordTWord ((List.finRange k).reverse.flatMap (fun i => w_of i.castSucc))) = _
      rw [mul_comm, ← smul_smul, ← Matrix.mul_smul, ← Matrix.smul_mul]
      dsimp only [matFinProd]
      exact congrArg (fun M => (Complex.exp (Complex.I * (φ_of (Fin.last k) : ℂ)) • evalCliffordTWord (w_of (Fin.last k))) * M) ih

private lemma sweep_three_stage_vec_err {α : Type} [Fintype α] [DecidableEq α]
    (U3 U2 U1 : Matrix α α ℂ)
    (hU3 : U3 ∈ Matrix.unitaryGroup α ℂ) (hU2 : U2 ∈ Matrix.unitaryGroup α ℂ)
    (v0 v1 v2 v3 : EuclideanSpace ℂ α) (ε1 ε2 ε3 : ℝ)
    (h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U1 v0 - v1‖ ≤ ε1)
    (h2 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U2 v1 - v2‖ ≤ ε2)
    (h3 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U3 v2 - v3‖ ≤ ε3) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (U3 * U2 * U1) v0 - v3‖ ≤ ε1 + ε2 + ε3 := by
  have hmul : ∀ (A B : Matrix α α ℂ) (w : EuclideanSpace ℂ α),
      Matrix.toEuclideanCLM (𝕜 := ℂ) (A * B) w =
        Matrix.toEuclideanCLM (𝕜 := ℂ) A (Matrix.toEuclideanCLM (𝕜 := ℂ) B w) := fun A B w => by
    ext i; simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec]
  have hdecomp : Matrix.toEuclideanCLM (𝕜 := ℂ) (U3 * U2 * U1) v0 - v3 =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (U3 * U2) (Matrix.toEuclideanCLM (𝕜 := ℂ) U1 v0 - v1) +
      Matrix.toEuclideanCLM (𝕜 := ℂ) U3 (Matrix.toEuclideanCLM (𝕜 := ℂ) U2 v1 - v2) +
      (Matrix.toEuclideanCLM (𝕜 := ℂ) U3 v2 - v3) := by
    rw [hmul, hmul, map_sub, map_sub, hmul, hmul]; abel
  rw [hdecomp]
  have hclm : ∀ (A : Matrix α α ℂ) (w : EuclideanSpace ℂ α), ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A w‖ ≤ ‖A‖ * ‖w‖ :=
    fun A w => by
      have := ContinuousLinearMap.le_opNorm ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A) w
      rwa [← Matrix.l2_opNorm_def] at this
  have ht1 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (U3 * U2) (Matrix.toEuclideanCLM (𝕜 := ℂ) U1 v0 - v1)‖ ≤ ε1 :=
    (hclm _ _).trans ((mul_le_mul_of_nonneg_right (unitary_l2_opNorm_le_one (Submonoid.mul_mem _ hU3 hU2)) (norm_nonneg _)).trans (by linarith))
  have ht2 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U3 (Matrix.toEuclideanCLM (𝕜 := ℂ) U2 v1 - v2)‖ ≤ ε2 :=
    (hclm _ _).trans ((mul_le_mul_of_nonneg_right (unitary_l2_opNorm_le_one hU3) (norm_nonneg _)).trans (by linarith))
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ht1 ht2)) h3)

/-- Generic vector-error theorem for ANY address-indexed group evolution word `w_groups`
    matching `idxCommonClockGroupHerm g O` across `J` groups. -/
lemma sweep_indexed_vec_err_of_groups {M J q_b m_tay q_D a n : ℕ}
    (fsk : FiniteSynthSpec) (p_g q_M : ℕ) (hqM : M ≤ 2 ^ q_M) (m_win c_win : ℕ)
    (hJ_pos : 0 < J) (hm_win_pos : 0 < m_win) (hc_win_pos : 0 < c_win) (hD_win : c_win * m_win ≤ 2 ^ q_D)
    (w_groups : List (CliffordTGate (h1IdxTotal q_M J q_b m_tay q_D a n)))
    (O : Fin M → HermitianMat (QubitVec n) ℂ) (i : Fin M)
    (φ_prep φ_groups φ_qft η_g : ℝ)
    (hU_prep_entry : ∀ y x : QubitVec (h1IdxTotal q_M J q_b m_tay q_D a n),
      (∀ r : Fin q_D, x (h1IdxJRegEmb q_M J q_b m_tay q_D a n r) = 0) →
      (∀ r : Fin q_D, x (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n r) = 0) →
      x (h1IdxPrepFlag q_M J q_b m_tay q_D a n) = 0 →
      binaryTreePrepTarget fsk p_g
        (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n)
        (h1IdxPrepFlag q_M J q_b m_tay q_D a n)
        (h1IdxJRegEmb q_M J q_b m_tay q_D a n).injective
        (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n).injective
        (h1IdxJReg_disj_prepAnc q_M J q_b m_tay q_D a n)
        (h1IdxPrepFlag_ne_jReg q_M J q_b m_tay q_D a n)
        (h1IdxPrepFlag_ne_prepAnc q_M J q_b m_tay q_D a n)
        (fejerWindowAmpVec m_win c_win q_D) y x =
        if ∀ u, u ∉ Set.range (h1IdxJRegEmb q_M J q_b m_tay q_D a n) → y u = x u then
          (fejerWindowAmpVec m_win c_win q_D (fun r => y (h1IdxJRegEmb q_M J q_b m_tay q_D a n r)) : ℂ)
        else 0)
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
        evalCliffordTWord (WUP.GeneralTomography.embedCliffordTWord (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (WUP.GeneralTomography.compiledInvQFTWord fsk p_g q_D)) -
        liftSubsetMat (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (qftBitMat q_D)ᴴ‖ ≤ ((q_D ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)))
    (hfejer_norm : ∑ v : QubitVec q_D, (fejerWindowAmpVec m_win c_win q_D v) ^ 2 = 1)
    (hgroups_vec :
      let U_groups := matFinProd J (fun g : Fin J => unitaryEvol (idxCommonClockGroupHerm (q_M := q_M) (J := J) (q_b := q_b)
        (q_D := q_D) g O) (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)))
      let e7 := h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
      ∀ φ : EuclideanSpace ℂ (QubitVec (idxDataWidth q_M J q_b q_D n)), ‖φ‖ = 1 →
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (WUP.GeneralTomography.reindexMat e7 (Complex.exp (Complex.I * (φ_groups : ℂ)) •
            evalCliffordTWord w_groups))
          (WithLp.toLp 2 (fun p : QubitVec (h1IdxAnc q_M m_tay q_b q_D a) × QubitVec (idxDataWidth q_M J q_b q_D n) =>
            if p.1 = 0 then φ.ofLp p.2 else 0)) -
          WithLp.toLp 2 (fun p : QubitVec (h1IdxAnc q_M m_tay q_b q_D a) × QubitVec (idxDataWidth q_M J q_b q_D n) =>
            if p.1 = 0 then (Matrix.toEuclideanCLM (𝕜 := ℂ) U_groups φ).ofLp p.2 else 0)‖ ≤ (J : ℝ) * η_g)
    (ψ : EuclideanSpace ℂ (Fin (J * 2 ^ q_b) → QubitVec n)) (hψ : ‖ψ‖ = 1) :
    let K : ℕ := J * 2 ^ q_b
    let eS := h1IdxSplitEquiv q_M J q_b m_tay q_D a n
    let w_x := xorPatternWord (h1IdxAddrEmb q_M J q_b m_tay q_D a n) (natToQubitVec q_M i.val)
    let w_idx :=
      WUP.GeneralTomography.embedCliffordTWord (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (WUP.GeneralTomography.compiledInvQFTWord fsk p_g q_D) ++
      w_groups ++
      binaryTreePrepWord fsk p_g
        (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n)
        (h1IdxPrepFlag q_M J q_b m_tay q_D a n)
        (h1IdxJRegEmb q_M J q_b m_tay q_D a n).injective
        (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n).injective
        (h1IdxJReg_disj_prepAnc q_M J q_b m_tay q_D a n)
        (h1IdxPrepFlag_ne_jReg q_M J q_b m_tay q_D a n)
        (h1IdxPrepFlag_ne_prepAnc q_M J q_b m_tay q_D a n)
        (fejerWindowAmpVec m_win c_win q_D)
    let V_real_i := WUP.GeneralTomography.reindexMat eS (evalCliffordTWord (w_x ++ w_idx ++ w_x))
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
  intro K eS w_x w_idx V_real_i V_id_i c_tot
  have hD_pos : 0 < 2 ^ q_D := Nat.pow_pos Nat.zero_lt_two
  let a_i : QubitVec q_M := natToQubitVec q_M i.val
  let e7 := h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
  let eA := splitAddEquiv q_M (ccDataWidth J q_b q_D n)
  let eD := ccDataEquiv J q_b q_D n
  let U_groups : Matrix (QubitVec (idxDataWidth q_M J q_b q_D n)) (QubitVec (idxDataWidth q_M J q_b q_D n)) ℂ :=
    matFinProd J (fun g : Fin J => unitaryEvol (idxCommonClockGroupHerm (q_M := q_M) (J := J) (q_b := q_b)
      (q_D := q_D) g O) (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)))
  let π_x := xorPatternEquiv (h1IdxAddrEmb q_M J q_b m_tay q_D a n) a_i
  have hw_x : evalCliffordTWord w_x = permMat π_x :=
    evalCliffordTWord_xorPattern (h1IdxAddrEmb q_M J q_b m_tay q_D a n)
      (h1IdxAddrEmb q_M J q_b m_tay q_D a n).injective a_i
  have hπ_inv : ∀ x, π_x (π_x x) = x := fun x => by
    funext u
    by_cases hu : u ∈ Set.range (h1IdxAddrEmb q_M J q_b m_tay q_D a n)
    · obtain ⟨r, rfl⟩ := hu
      dsimp only [π_x]
      rw [xorPatternEquiv_apply_reg _ (h1IdxAddrEmb q_M J q_b m_tay q_D a n).injective,
        xorPatternEquiv_apply_reg _ (h1IdxAddrEmb q_M J q_b m_tay q_D a n).injective]
      generalize hx : x (h1IdxAddrEmb q_M J q_b m_tay q_D a n r) = bx
      generalize ha : a_i r = ba; fin_cases bx <;> fin_cases ba <;> simp
    · dsimp only [π_x]
      rw [xorPatternEquiv_apply_out _ _ _ hu, xorPatternEquiv_apply_out _ _ _ hu]
  let av_i : QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) :=
    splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M (0, a_i)
  have hπ_eS : ∀ (j : Fin (2 ^ q_D)) (xs : Fin K → QubitVec n),
      π_x (eS ((0, j), xs)) = eS ((av_i, j), xs) := fun j xs => by
    let wA := h1IdxAnc q_M m_tay q_b q_D a
    let eW := splitAddEquiv wA q_M
    have haddr_eval : ∀ (av' : QubitVec (wA + q_M)) (r : Fin q_M),
        eS ((av', j), xs) (h1IdxAddrEmb q_M J q_b m_tay q_D a n r) = (eW.symm av').2 r := fun av' r => by
      change (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
        ((eW.symm av').1, splitAddEquiv q_M (ccDataWidth J q_b q_D n)
          ((eW.symm av').2, ccDataEquiv J q_b q_D n (j, xs))))
        (h7FullWireEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
          (.inr (idxDataAddrEmb q_M J q_b q_D n r))) = (eW.symm av').2 r
      simp only [h7FullVecEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply, splitAddEquiv]
      have hval_r : (idxDataAddrEmb q_M J q_b q_D n r).val = r.val := by rw [offsetEmb_apply]; simp
      have hlt : (idxDataAddrEmb q_M J q_b q_D n r).val < q_M := by rw [hval_r]; exact r.isLt
      simp only [hlt, ↓reduceDIte]
      exact congrArg (eW.symm av').2 (Fin.ext hval_r)
    have h0_symm : eW.symm (0 : QubitVec (wA + q_M)) = (0, 0) := by
      apply Prod.ext <;> (funext r; simp [eW, splitAddEquiv])
    have havi_symm : eW.symm av_i = (0, a_i) := eW.symm_apply_apply (0, a_i)
    funext u
    by_cases hu : u ∈ Set.range (h1IdxAddrEmb q_M J q_b m_tay q_D a n)
    · obtain ⟨r, rfl⟩ := hu
      dsimp only [π_x]
      rw [xorPatternEquiv_apply_reg _ (h1IdxAddrEmb q_M J q_b m_tay q_D a n).injective,
        haddr_eval 0 r, haddr_eval av_i r, h0_symm, havi_symm]
      dsimp only
      change (if a_i r = 1 then 1 - (0 : Qubit) else (0 : Qubit)) = a_i r
      generalize hv : a_i r = v; fin_cases v <;> simp
    · dsimp only [π_x]
      rw [xorPatternEquiv_apply_out _ _ _ hu]
      let su := (h7FullWireEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)).symm u
      have hu_eq : u = h7FullWireEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n) su :=
        ((h7FullWireEquiv _ _ _).apply_symm_apply u).symm
      rw [hu_eq]
      cases hsu : su with
      | inl r =>
          dsimp only [eS, h1IdxSplitEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, h7FullVecEquiv]
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          dsimp only
          exact congrFun (congrArg Prod.fst h0_symm) r
      | inr d =>
          have hd_ge : ¬ d.val < q_M := fun hlt => by
            apply hu
            refine ⟨⟨d.val, hlt⟩, ?_⟩
            rw [hu_eq, hsu]
            change h7FullWireEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
              (.inr (idxDataAddrEmb q_M J q_b q_D n ⟨d.val, hlt⟩)) = _
            congr 2; exact Fin.ext (by
              have h := offsetEmb_apply (idxDataWidth q_M J q_b q_D n) 0 q_M (by unfold idxDataWidth; omega) ⟨d.val, hlt⟩
              exact h.trans (Nat.zero_add _))
          dsimp only [eS, h1IdxSplitEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, h7FullVecEquiv]
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          simp only [splitAddEquiv, Equiv.coe_fn_mk, hd_ge, ↓reduceDIte]
  have hπ_eS_inv : ∀ (j : Fin (2 ^ q_D)) (xs : Fin K → QubitVec n),
      π_x (eS ((av_i, j), xs)) = eS ((0, j), xs) := fun j xs => by rw [← hπ_eS j xs, hπ_inv]
  let P_x := WUP.GeneralTomography.reindexMat eS (permMat π_x)
  have hPx_u : P_x ∈ Matrix.unitaryGroup _ ℂ :=
    WUP.GeneralTomography.reindexMat_mem_unitary eS (by rw [← hw_x]; exact evalCliffordTWord_mem_unitary _)
  let M_prp := WUP.GeneralTomography.reindexMat eS (Complex.exp (Complex.I * (φ_prep : ℂ)) •
    evalCliffordTWord (binaryTreePrepWord fsk p_g
      (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n)
      (h1IdxPrepFlag q_M J q_b m_tay q_D a n)
      (h1IdxJRegEmb q_M J q_b m_tay q_D a n).injective
      (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n).injective
      (h1IdxJReg_disj_prepAnc q_M J q_b m_tay q_D a n)
      (h1IdxPrepFlag_ne_jReg q_M J q_b m_tay q_D a n)
      (h1IdxPrepFlag_ne_prepAnc q_M J q_b m_tay q_D a n)
      (fejerWindowAmpVec m_win c_win q_D)))
  let M_grp := WUP.GeneralTomography.reindexMat eS (Complex.exp (Complex.I * (φ_groups : ℂ)) • evalCliffordTWord w_groups)
  let M_qft := WUP.GeneralTomography.reindexMat eS (Complex.exp (Complex.I * (φ_qft : ℂ)) •
    evalCliffordTWord (WUP.GeneralTomography.embedCliffordTWord (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (WUP.GeneralTomography.compiledInvQFTWord fsk p_g q_D)))
  have hphase_u : ∀ (φ : ℝ) (w : List (CliffordTGate (h1IdxTotal q_M J q_b m_tay q_D a n))),
      WUP.GeneralTomography.reindexMat eS (Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w) ∈ Matrix.unitaryGroup _ ℂ := by
    intro φ w; refine WUP.GeneralTomography.reindexMat_mem_unitary eS ?_
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have h1 : star (Complex.exp (Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ)) = 1 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        mul_comm Complex.I (φ : ℂ), Complex.norm_exp_ofReal_mul_I]; norm_num
    rw [h1, one_smul]; exact (Matrix.mem_unitaryGroup_iff').mp (evalCliffordTWord_mem_unitary w)
  have hMgrp_u : M_grp ∈ Matrix.unitaryGroup _ ℂ := hphase_u φ_groups w_groups
  have hMqft_u : M_qft ∈ Matrix.unitaryGroup _ ℂ := hphase_u φ_qft _
  have hV_fac : c_tot • V_real_i = P_x * (M_qft * M_grp * M_prp) * P_x := by
    dsimp only [V_real_i, w_idx, P_x, M_qft, M_grp, M_prp, c_tot]
    rw [← WUP.GeneralTomography.reindexMat_smul, evalCliffordTWord_append, evalCliffordTWord_append,
      evalCliffordTWord_append, evalCliffordTWord_append, hw_x]
    simp only [← WUP.GeneralTomography.reindexMat_mul]; congr 1
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]; congr 1
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  let v_in0 : EuclideanSpace ℂ ((QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) × Fin (2 ^ q_D)) × (Fin K → QubitVec n)) :=
    WithLp.toLp 2 (fun p => if p.1 = (0, 0) then ψ.ofLp p.2 else 0)
  let v0 : EuclideanSpace ℂ ((QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) × Fin (2 ^ q_D)) × (Fin K → QubitVec n)) :=
    WithLp.toLp 2 (fun p => if p.1 = (av_i, 0) then ψ.ofLp p.2 else 0)
  let v1 : EuclideanSpace ℂ ((QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) × Fin (2 ^ q_D)) × (Fin K → QubitVec n)) :=
    WithLp.toLp 2 (fun p =>
      if p.1.1 = av_i then (fejerWindowAmpVec m_win c_win q_D ((qubitVecEquivFin q_D).symm p.1.2) : ℂ) * ψ.ofLp p.2 else 0)
  let ψ_data : EuclideanSpace ℂ (QubitVec (idxDataWidth q_M J q_b q_D n)) :=
    WithLp.toLp 2 (fun dv =>
      let pa := eA.symm dv; let pd := eD.symm pa.2
      if pa.1 = a_i then (fejerWindowAmpVec m_win c_win q_D ((qubitVecEquivFin q_D).symm pd.1) : ℂ) * ψ.ofLp pd.2 else 0)
  let v2 : EuclideanSpace ℂ ((QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) × Fin (2 ^ q_D)) × (Fin K → QubitVec n)) :=
    WithLp.toLp 2 (fun p =>
      let sp := (splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).symm p.1.1
      if sp.1 = 0 then (Matrix.toEuclideanCLM (𝕜 := ℂ) U_groups ψ_data).ofLp (eA (sp.2, eD (p.1.2, p.2))) else 0)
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
  have hclm : ∀ {α : Type} [Fintype α] [DecidableEq α] (A : Matrix α α ℂ) (w : EuclideanSpace ℂ α),
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A w‖ ≤ ‖A‖ * ‖w‖ := fun A w => by
    have := ContinuousLinearMap.le_opNorm ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A) w
    rwa [← Matrix.l2_opNorm_def] at this
  have hPx_v0 : Matrix.toEuclideanCLM (𝕜 := ℂ) P_x v_in0 = v0 := by
    ext ⟨⟨av, j⟩, xs⟩
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, P_x, WUP.GeneralTomography.reindexMat, permMat,
      v_in0, v0, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (0 : QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M))]
    · rw [Finset.sum_eq_single (0 : Fin (2 ^ q_D))]
      · rw [Finset.sum_eq_single xs]
        · simp only [↓reduceIte, hπ_eS 0 xs]
          have hiff : eS ((av, j), xs) = eS ((av_i, 0), xs) ↔ (av, j) = (av_i, 0) :=
            ⟨fun h => congrArg Prod.fst (eS.injective h), fun h => by rw [h]⟩
          by_cases h : (av, j) = (av_i, 0) <;> simp [h, hiff]
        · intro xs' _ hxs'; simp only [↓reduceIte, hπ_eS 0 xs']
          have hne : eS ((av, j), xs) ≠ eS ((av_i, 0), xs') := fun h => hxs' (congrArg Prod.snd (eS.injective h)).symm
          simp [hne]
        · simp
      · intro j' _ hj'; refine Finset.sum_eq_zero fun _ _ => by simp [Prod.ext_iff, hj']
      · simp
    · intro av' _ hav'; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.ext_iff, hav']
    · simp
  have hPx_v3 : Matrix.toEuclideanCLM (𝕜 := ℂ) P_x v3 = v_out0 := by
    ext ⟨⟨av, j⟩, xs⟩
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, P_x, WUP.GeneralTomography.reindexMat, permMat,
      v3, v_out0, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single av_i]
    · rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single xs]
        · simp only [↓reduceIte, hπ_eS_inv j xs]
          have hiff : eS ((av, j), xs) = eS ((0, j), xs) ↔ av = 0 :=
            ⟨fun h => congrArg (fun p => p.1.1) (eS.injective h), fun h => by rw [h]⟩
          by_cases h : av = 0 <;> simp [h, hiff]
        · intro xs' _ hxs'; simp only [↓reduceIte, hπ_eS_inv j xs']
          have hne : eS ((av, j), xs) ≠ eS ((0, j), xs') := fun h => hxs' (congrArg Prod.snd (eS.injective h)).symm
          simp [hne]
        · simp
      · intro j' _ hj'; refine Finset.sum_eq_zero fun xs' _ => ?_
        simp only [↓reduceIte, hπ_eS_inv j' xs']
        have hne : eS ((av, j), xs) ≠ eS ((0, j'), xs') := fun h => hj' (congrArg (fun p => p.1.2) (eS.injective h)).symm
        simp [hne]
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
        intro a'; rw [← Equiv.sum_comp eD, Fintype.sum_prod_type]
        by_cases ha : a' = a_i
        · rw [ite_eq_left ha]
          have hinner : ∀ j' : Fin (2 ^ q_D),
              (∑ xs' : Fin K → QubitVec n, ‖ψ_data.ofLp (eA (a', eD (j', xs')))‖ ^ 2) =
              (fejerWindowAmpVec m_win c_win q_D ((qubitVecEquivFin q_D).symm j')) ^ 2 := fun j' => by
            have h1 : ∀ xs' : Fin K → QubitVec n, ‖ψ_data.ofLp (eA (a', eD (j', xs')))‖ ^ 2 =
                (fejerWindowAmpVec m_win c_win q_D ((qubitVecEquivFin q_D).symm j')) ^ 2 * ‖ψ.ofLp xs'‖ ^ 2 := fun xs' => by
              simp only [ψ_data, Equiv.symm_apply_apply, ha, ↓reduceIte, norm_mul, Complex.norm_real,
                Real.norm_eq_abs, mul_pow, sq_abs]
            simp_rw [h1, ← Finset.mul_sum]
            have hψ2 : ∑ xs' : Fin K → QubitVec n, ‖ψ.ofLp xs'‖ ^ 2 = 1 := by
              rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]
            rw [hψ2, mul_one]
          rw [Finset.sum_congr rfl fun j' _ => hinner j']
          rw [Equiv.sum_comp (qubitVecEquivFin q_D).symm (fun v => (fejerWindowAmpVec m_win c_win q_D v) ^ 2)]
          exact hfejer_norm
        · rw [ite_eq_right ha]
          refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
          dsimp only [ψ_data]; rw [Equiv.symm_apply_apply, ite_eq_right ha]; norm_num
      simp_rw [hstep]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← Real.sqrt_sq (norm_nonneg ψ_data), hsq, Real.sqrt_one]
  have hv2_norm : ‖v2‖ ≤ 1 := by
    have hU_u : U_groups ∈ Matrix.unitaryGroup _ ℂ := by
      dsimp only [U_groups]; rw [matFinProd_unitaryEvol_idxCommonClock hJ_pos O]
      refine WUP.GeneralTomography.reindexMat_mem_unitary _ ?_
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
      ext ⟨a1, d1⟩ ⟨a2, d2⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single a1]
      · by_cases ha : a1 = a2
        · subst ha
          have hcc_u : matFinProd J (fun g : Fin J => unitaryEvol
                (commonClockGroupHerm (J := J) (q_b := q_b) (q_D := q_D) g (padObs O (qubitVecToNat a1)))
                (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ))) ∈
              Matrix.unitaryGroup (QubitVec (ccDataWidth J q_b q_D n)) ℂ := by
            have h1 : ∀ t (F : Fin t → Matrix (QubitVec (ccDataWidth J q_b q_D n)) (QubitVec (ccDataWidth J q_b q_D n)) ℂ),
                (∀ i, F i ∈ Matrix.unitaryGroup (QubitVec (ccDataWidth J q_b q_D n)) ℂ) →
                matFinProd t F ∈ Matrix.unitaryGroup (QubitVec (ccDataWidth J q_b q_D n)) ℂ := by
              intro t; induction t with
              | zero => intro _ _; exact one_mem _
              | succ k ih => intro F hF; exact Submonoid.mul_mem _ (hF (Fin.last k)) (ih _ fun i => hF i.castSucc)
            exact h1 J _ fun g => unitaryEvol_unitary _ _
          have hu := congrFun₂ ((Matrix.mem_unitaryGroup_iff').mp hcc_u) d1 d2
          rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply] at hu
          simpa [Matrix.conjTranspose_apply, Matrix.one_apply] using hu
        · simp [ha]
      · intro a' _ ha'; refine Finset.sum_eq_zero fun _ _ => by simp [ha']
      · simp
    have hsq : ‖v2‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type,
        ← Equiv.sum_comp (splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M), Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (0 : QubitVec (h1IdxAnc q_M m_tay q_b q_D a))]
      · simp only [v2, Equiv.symm_apply_apply, ↓reduceIte]
        have heq : ∑ a' : QubitVec q_M, ∑ j' : Fin (2 ^ q_D), ∑ xs' : Fin K → QubitVec n,
            ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) U_groups ψ_data).ofLp (eA (a', eD (j', xs')))‖ ^ 2 =
            ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U_groups ψ_data‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp eA, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a' _ => by rw [← Equiv.sum_comp eD, Fintype.sum_prod_type]
        rw [heq]
        have h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U_groups ψ_data‖ ≤ 1 := by
          calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U_groups ψ_data‖
              ≤ ‖U_groups‖ * ‖ψ_data‖ := hclm U_groups ψ_data
            _ = ‖U_groups‖ := by rw [hψ_data_norm, mul_one]
            _ ≤ 1 := unitary_l2_opNorm_le_one hU_u
        nlinarith [h1, norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) U_groups ψ_data)]
      · intro av7 _ hav7; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          simp [v2, hav7]
      · simp
    nlinarith [norm_nonneg v2]
  -- Stage 1: Fejér prep
  have hstage1 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M_prp v0 - v1‖ ≤ ((2 ^ q_D : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
    let U_prep := binaryTreePrepTarget fsk p_g
      (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n)
      (h1IdxPrepFlag q_M J q_b m_tay q_D a n)
      (h1IdxJRegEmb q_M J q_b m_tay q_D a n).injective
      (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n).injective
      (h1IdxJReg_disj_prepAnc q_M J q_b m_tay q_D a n)
      (h1IdxPrepFlag_ne_jReg q_M J q_b m_tay q_D a n)
      (h1IdxPrepFlag_ne_prepAnc q_M J q_b m_tay q_D a n)
      (fejerWindowAmpVec m_win c_win q_D)
    have hUprep_v0 : Matrix.toEuclideanCLM (𝕜 := ℂ) (WUP.GeneralTomography.reindexMat eS U_prep) v0 = v1 := by
      ext ⟨⟨av, j⟩, xs⟩
      simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, WUP.GeneralTomography.reindexMat, v0, v1, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single av_i]
      · rw [Finset.sum_eq_single (0 : Fin (2 ^ q_D))]
        · have hclean_in : ∀ xs' : Fin K → QubitVec n,
              (∀ r : Fin q_D, eS ((av_i, 0), xs') (h1IdxJRegEmb q_M J q_b m_tay q_D a n r) = 0) ∧
              (∀ r : Fin q_D, eS ((av_i, 0), xs') (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n r) = 0) ∧
              eS ((av_i, 0), xs') (h1IdxPrepFlag q_M J q_b m_tay q_D a n) = 0 := fun xs' => by
            refine ⟨fun r => ?_, fun r => ?_, ?_⟩
            · rw [h1IdxSplitEquiv_jReg]
              have hq0 : ∀ w, qubitVecToNat (0 : QubitVec w) = 0 := fun w => by
                induction w with
                | zero => rfl
                | succ w ih => change (0 : ℕ) + 2 * qubitVecToNat (0 : QubitVec w) = 0; rw [ih]
              have h0 : (qubitVecEquivFin q_D).symm 0 = 0 :=
                (qubitVecEquivFin q_D).symm_apply_eq.mpr
                  (Fin.ext (by symm; exact hq0 q_D))
              rw [h0]; rfl
            · change (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
                (((splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).symm av_i).1, _))
                (h7FullWireEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n) (.inl ⟨r.val, _⟩)) = 0
              dsimp only [av_i]; rw [Equiv.symm_apply_apply]; simp [h7FullVecEquiv]
            · change (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
                (((splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).symm av_i).1, _))
                (h7FullWireEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n) (.inl ⟨q_D, _⟩)) = 0
              dsimp only [av_i]; rw [Equiv.symm_apply_apply]; simp [h7FullVecEquiv]
          rw [Finset.sum_eq_single xs]
          · simp only [↓reduceIte]
            have hc := hclean_in xs
            dsimp only [U_prep]; rw [hU_prep_entry _ _ hc.1 hc.2.1 hc.2.2]
            by_cases hav : av = av_i
            · rw [ite_eq_left ((sweep_h1IdxSplitEquiv_outside_jReg q_M J q_b m_tay q_D a n av av_i j 0 xs xs).mpr ⟨hav, rfl⟩),
                ite_eq_left hav]
              congr 3; funext r; exact h1IdxSplitEquiv_jReg q_M J q_b m_tay q_D a n av j xs r
            · rw [ite_eq_right (fun h => hav ((sweep_h1IdxSplitEquiv_outside_jReg q_M J q_b m_tay q_D a n av av_i j 0 xs xs).mp h).1),
                ite_eq_right hav, zero_mul]
          · intro xs' _ hxs'
            have hc := hclean_in xs'
            dsimp only [U_prep]
            rw [ite_eq_left rfl, hU_prep_entry _ _ hc.1 hc.2.1 hc.2.2,
              ite_eq_right (fun h => hxs' ((sweep_h1IdxSplitEquiv_outside_jReg q_M J q_b m_tay q_D a n av av_i j 0 xs xs').mp h).2.symm),
              zero_mul]
          · simp
        · intro j' _ hj'; refine Finset.sum_eq_zero fun _ _ => by simp [Prod.ext_iff, hj']
        · simp
      · intro av' _ hav'; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.ext_iff, hav']
      · simp
    rw [← hUprep_v0, show Matrix.toEuclideanCLM (𝕜 := ℂ) M_prp v0 - Matrix.toEuclideanCLM (𝕜 := ℂ) (WUP.GeneralTomography.reindexMat eS U_prep) v0 =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (M_prp - WUP.GeneralTomography.reindexMat eS U_prep) v0 from by ext u; simp [Matrix.ofLp_toEuclideanCLM]]
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (M_prp - WUP.GeneralTomography.reindexMat eS U_prep) v0‖
        ≤ ‖M_prp - WUP.GeneralTomography.reindexMat eS U_prep‖ * ‖v0‖ := hclm _ _
      _ = ‖WUP.GeneralTomography.reindexMat eS (Complex.exp (Complex.I * (φ_prep : ℂ)) • evalCliffordTWord _ - U_prep)‖ := by
            rw [hv0_norm, mul_one, WUP.GeneralTomography.reindexMat_sub]
      _ ≤ ‖Complex.exp (Complex.I * (φ_prep : ℂ)) • evalCliffordTWord _ - U_prep‖ := WUP.GeneralTomography.reindexMat_l2_opNorm_le _ _
      _ ≤ ((2 ^ q_D : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hφ_prep
  -- Stage 2: Group simulation
  have hstage2 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M_grp v1 - v2‖ ≤ (J : ℝ) * η_g := by
    have hnorm_eq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M_grp v1 - v2‖ =
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (WUP.GeneralTomography.reindexMat e7 (Complex.exp (Complex.I * (φ_groups : ℂ)) • evalCliffordTWord w_groups))
            (WithLp.toLp 2 (fun p : QubitVec (h1IdxAnc q_M m_tay q_b q_D a) × QubitVec (idxDataWidth q_M J q_b q_D n) =>
              if p.1 = 0 then ψ_data.ofLp p.2 else 0)) -
          WithLp.toLp 2 (fun p : QubitVec (h1IdxAnc q_M m_tay q_b q_D a) × QubitVec (idxDataWidth q_M J q_b q_D n) =>
            if p.1 = 0 then (Matrix.toEuclideanCLM (𝕜 := ℂ) U_groups ψ_data).ofLp p.2 else 0)‖ := by
      set uL := Matrix.toEuclideanCLM (𝕜 := ℂ) M_grp v1 - v2
      set uR := Matrix.toEuclideanCLM (𝕜 := ℂ)
          (WUP.GeneralTomography.reindexMat e7 (Complex.exp (Complex.I * (φ_groups : ℂ)) • evalCliffordTWord w_groups))
          (WithLp.toLp 2 (fun p => if p.1 = 0 then ψ_data.ofLp p.2 else 0)) -
        WithLp.toLp 2 (fun p => if p.1 = 0 then (Matrix.toEuclideanCLM (𝕜 := ℂ) U_groups ψ_data).ofLp p.2 else 0)
      suffices hsq : ‖uL‖ ^ 2 = ‖uR‖ ^ 2 by rw [← Real.sqrt_sq (norm_nonneg uL), hsq, Real.sqrt_sq (norm_nonneg uR)]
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
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (WUP.GeneralTomography.reindexMat e7 (Complex.exp (Complex.I * (φ_groups : ℂ)) • evalCliffordTWord w_groups))
            (WithLp.toLp 2 (fun p => if p.1 = 0 then ψ_data.ofLp p.2 else 0))).ofLp (av7, eA (a', eD (j', xs'))) := by
        simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, M_grp, WUP.GeneralTomography.reindexMat, v1, heS_e7, Fintype.sum_prod_type]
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
          simp only [hiff]
        · intro x7 _ hx7; refine Finset.sum_eq_zero fun _ _ => by simp [hx7]
        · simp
        · intro x7 _ hx7; refine Finset.sum_eq_zero fun ax _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
            have hne : splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M (x7, ax) ≠ av_i := fun h =>
              hx7 (congrArg Prod.fst ((splitAddEquiv _ _).injective h))
            simp [hne]
        · simp
      simp only [uL, uR, PiLp.sub_apply, hmv_eq, hv2_eq]
    rw [hnorm_eq]; exact hgroups_vec ψ_data hψ_data_norm
  -- Stage 3: InvQFT
  have hstage3 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M_qft v2 - v3‖ ≤ ((q_D ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
    let U_qft := liftSubsetMat (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (qftBitMat q_D)ᴴ
    have hUqft_v2 : Matrix.toEuclideanCLM (𝕜 := ℂ) (WUP.GeneralTomography.reindexMat eS U_qft) v2 = v3 := by
      ext ⟨⟨av, y⟩, xs⟩
      rw [Matrix.ofLp_toEuclideanCLM]
      simp only [Matrix.mulVec, dotProduct, WUP.GeneralTomography.reindexMat, Fintype.sum_prod_type]
      dsimp only [v2, v3]
      have hUqft_e : ∀ (av' : QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M)) (j' : Fin (2 ^ q_D))
          (xs' : Fin K → QubitVec n),
          U_qft (eS ((av, y), xs)) (eS ((av', j'), xs')) =
          if av = av' ∧ xs = xs' then (qftMat (2 ^ q_D))ᴴ y j' else 0 := fun av' j' xs' => by
        dsimp only [U_qft, liftSubsetMat]
        by_cases hc : av = av' ∧ xs = xs'
        · rw [ite_eq_left ((sweep_h1IdxSplitEquiv_outside_jReg q_M J q_b m_tay q_D a n av av' y j' xs xs').mpr hc),
            ite_eq_left hc, hqft1]
          have hy : (fun r => eS ((av, y), xs) (h1IdxJRegEmb q_M J q_b m_tay q_D a n r)) = (qubitVecEquivFin q_D).symm y :=
            funext fun r => h1IdxSplitEquiv_jReg q_M J q_b m_tay q_D a n av y xs r
          have hj' : (fun r => eS ((av', j'), xs') (h1IdxJRegEmb q_M J q_b m_tay q_D a n r)) = (qubitVecEquivFin q_D).symm j' :=
            funext fun r => h1IdxSplitEquiv_jReg q_M J q_b m_tay q_D a n av' j' xs' r
          rw [hy, hj', Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        · rw [ite_eq_right (mt (sweep_h1IdxSplitEquiv_outside_jReg q_M J q_b m_tay q_D a n av av' y j' xs xs').mp hc), ite_eq_right hc]
      simp_rw [hUqft_e]
      rw [Finset.sum_eq_single av]
      swap; · intro av' _ hav'; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hav']
      swap; · simp
      set sp := (splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).symm av
      have ha_nat : qubitVecToNat a_i = i.val := by
        dsimp only [a_i]; rw [qubitVecToNat_natToQubitVec, Nat.mod_eq_of_lt (lt_of_lt_of_le i.isLt hqM)]
      have hpad : padObs O (qubitVecToNat a_i) = O i := by simp only [padObs, ha_nat, i.isLt, ↓reduceDIte]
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
        swap; · simp
        rw [← Equiv.sum_comp eD, Fintype.sum_prod_type]
        have hUg_blk : ∀ (j'' : Fin (2 ^ q_D)) (xs' : Fin K → QubitVec n),
            U_groups (eA (sp.2, eD (j', xs))) (eA (a_i, eD (j'', xs'))) =
            if sp.2 = a_i then
              if j' = j'' then unitaryEvol (copyAvgHerm K (O i)) (-(j'.val : ℝ)) xs xs' else 0
            else 0 := fun j'' xs' => by
          dsimp only [U_groups]
          rw [matFinProd_unitaryEvol_idxCommonClock hJ_pos O]
          simp only [WUP.GeneralTomography.reindexMat, Matrix.of_apply, eA, Equiv.symm_apply_apply]
          by_cases ha : sp.2 = a_i
          · rw [ite_eq_left ha, ite_eq_left ha, ha, hpad, matFinProd_unitaryEvol_commonClockGroupHerm hJ_pos (O i)]
            simp only [WUP.GeneralTomography.reindexMat, Matrix.of_apply, eD, Equiv.symm_apply_apply]; rfl
          · rw [ite_eq_right ha, ite_eq_right ha]
        simp_rw [hUg_blk]
        by_cases ha : sp.2 = a_i
        · rw [ite_eq_left ha, Finset.sum_eq_single j']
          · refine Finset.sum_congr rfl fun xs' _ => by simp [ha, ψ_data]
          · intro j'' _ hj''; refine Finset.sum_eq_zero fun _ _ => by simp [ha, Ne.symm hj'']
          · simp
        · rw [ite_eq_right ha]; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [ha]
      by_cases hav : av = av_i
      · rw [ite_eq_left hav]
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
            · rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left hsp1, hUg_eval j', ite_eq_left hsp2, Finset.mul_sum]
              refine Finset.sum_congr rfl fun xs' _ => by ring
            · intro xs' _ hxs'; simp [Ne.symm hxs']
            · simp
          refine (Finset.sum_congr rfl fun j' _ => hs1 j').trans ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun xs' _ => (Finset.sum_mul _ _ _).symm
        rw [hlhs]
        simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single ()]
        · rw [Finset.sum_eq_single (0 : Fin (2 ^ q_D))]
          · refine Finset.sum_congr rfl fun xs' _ => ?_
            simp only [↓reduceIte]; congr 1
            dsimp only [V_id_i, idealPhaseUnitary]
            rw [Matrix.mul_assoc]; simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
            rw [Finset.sum_eq_single ()]
            · refine Finset.sum_congr rfl fun j'' _ => ?_
              rw [Finset.sum_eq_single xs]
              · simp only [↓reduceIte]; rw [Finset.sum_eq_single ()]
                · rw [Finset.sum_eq_single j'']
                  · simp only [↓reduceIte]; rw [Finset.sum_eq_single xs']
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
      · rw [ite_eq_right hav]
        refine Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun xs' _ => ?_
        by_cases hxs : xs = xs'
        · subst hxs
          by_cases hsp1 : sp.1 = 0
          · have hsp2 : sp.2 ≠ a_i := fun h => hav (by
              have h1 := ((splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).apply_symm_apply av).symm
              have h2 : sp = (0, a_i) := Prod.ext hsp1 h
              exact h1.trans (congrArg _ h2))
            have hev := hUg_eval j'
            rw [ite_eq_right hsp2] at hev
            change (if av = av ∧ xs = xs then (qftMat (2 ^ q_D))ᴴ y j' else 0) *
                (if sp.1 = 0 then (Matrix.toEuclideanCLM (𝕜 := ℂ) U_groups ψ_data).ofLp (eA (sp.2, eD (j', xs))) else 0) = 0
            rw [ite_eq_left hsp1, hev, mul_zero]
          · change (if av = av ∧ xs = xs then (qftMat (2 ^ q_D))ᴴ y j' else 0) *
                (if sp.1 = 0 then (Matrix.toEuclideanCLM (𝕜 := ℂ) U_groups ψ_data).ofLp (eA (sp.2, eD (j', xs))) else 0) = 0
            rw [ite_eq_right hsp1, mul_zero]
        · simp [hxs]
    rw [← hUqft_v2, show Matrix.toEuclideanCLM (𝕜 := ℂ) M_qft v2 - Matrix.toEuclideanCLM (𝕜 := ℂ) (WUP.GeneralTomography.reindexMat eS U_qft) v2 =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (M_qft - WUP.GeneralTomography.reindexMat eS U_qft) v2 from by ext u; simp [Matrix.ofLp_toEuclideanCLM]]
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (M_qft - WUP.GeneralTomography.reindexMat eS U_qft) v2‖
        ≤ ‖M_qft - WUP.GeneralTomography.reindexMat eS U_qft‖ * ‖v2‖ := hclm _ _
      _ ≤ ‖M_qft - WUP.GeneralTomography.reindexMat eS U_qft‖ * 1 := mul_le_mul_of_nonneg_left hv2_norm (norm_nonneg _)
      _ = ‖WUP.GeneralTomography.reindexMat eS (Complex.exp (Complex.I * (φ_qft : ℂ)) • evalCliffordTWord _ - U_qft)‖ := by rw [mul_one, WUP.GeneralTomography.reindexMat_sub]
      _ ≤ ‖Complex.exp (Complex.I * (φ_qft : ℂ)) • evalCliffordTWord _ - U_qft‖ := WUP.GeneralTomography.reindexMat_l2_opNorm_le _ _
      _ ≤ ((q_D ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := hφ_qft
  have h3 := sweep_three_stage_vec_err M_qft M_grp M_prp hMqft_u hMgrp_u v0 v1 v2 v3 _ _ _
    hstage1 hstage2 hstage3
  rw [hV_fac]
  have hmul_eq : Matrix.toEuclideanCLM (𝕜 := ℂ) (P_x * (M_qft * M_grp * M_prp) * P_x) v_in0 - v_out0 =
      Matrix.toEuclideanCLM (𝕜 := ℂ) P_x (Matrix.toEuclideanCLM (𝕜 := ℂ) (M_qft * M_grp * M_prp) v0 - v3) := by
    let α := (QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) × Fin (2 ^ q_D)) × (Fin K → QubitVec n)
    have hcomp : ∀ (A B : Matrix α α ℂ) (w : EuclideanSpace ℂ α),
        Matrix.toEuclideanCLM (𝕜 := ℂ) (A * B) w = Matrix.toEuclideanCLM (𝕜 := ℂ) A (Matrix.toEuclideanCLM (𝕜 := ℂ) B w) :=
      fun A B w => by ext u; simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec]
    rw [hcomp, hcomp, hPx_v0, ← hPx_v3, map_sub]
  rw [hmul_eq]
  exact (hclm P_x _).trans ((mul_le_mul_of_nonneg_right (unitary_l2_opNorm_le_one hPx_u) (norm_nonneg _)).trans (by linarith))

/-- **Shared-Suffix Coherent Indexed Effect Theorem (`lem_sweep_coherent_indexed_effect`, `SWEEP`):**
    Plugs the actual single-sweep Clifford+T circuit `singleSweepFlagCircuitWord G_circ gap Q`
    directly into the common-clock grouped projective-phase sampler `compiledSweepPhaseSamplerWord`
    and into `coherentIndexedEffectWord` (`WUP.GeneralTomography.IndexedCoherentEffect`), proving:
    1. Exact gate length replacing `m * S` with **`len = (singleSweepFlagCircuitWord ...).length ≤ Ξ`**;
    2. Exact TV `≤ 1 / (2 X)` and coupling `≤ 1 / X` to the ideal grouped projective sampler for
       `O l = liftFlagHerm (negYFlagOp (unitaryConjHerm (W (gap l)) (pauliHerm (Q l))))` on EVERY
       `l : Fin m` and EVERY mixed state `ρ : MState (QubitVec (n + 1))`;
    3. Exact (`scale = 1, error = 0`) coherent `IsBlockEncoding` of BOTH `E_l` (`flipOnReject = true`,
       padded `0`) and `I - E_l` (`flipOnReject = false`, padded `1`) on arbitrary coherent superpositions! -/
theorem lem_sweep_coherent_indexed_effect {R m n a_w : ℕ} (fsk : FiniteSynthSpec)
    (kExp xExp b_acc : ℕ) (hxExp : 1 ≤ xExp)
    (G_circ : Fin R → List (CliffordTGate (n + a_w)))
    (G_mat : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hG_u : ∀ r : Fin R, G_mat r ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (hG_impl : ∀ r : Fin R, LayerImplementsUnitary (G_circ r) (G_mat r))
    (gap : Fin m → Fin R) (Q : Fin m → PauliString n) :
    let q_M : ℕ := Nat.clog 2 m
    let hqM : m ≤ 2 ^ q_M := Nat.le_pow_clog (by norm_num) m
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
    let len : ℕ := (singleSweepFlagCircuitWord G_circ gap Q).length
    let p_g : ℕ := max 1 ⌈Real.logb 2 (4 * (X : ℝ) *
      (((q_D ^ 2 + D : ℕ) : ℝ) +
        3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * (len : ℝ) + 4 * ((m_tay : ℝ) + 2))))⌉₊
    let w_idx := compiledSweepPhaseSamplerWord (J := J) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
      fsk p_g m_win c_win r_g G_circ gap Q
    let w_at := fun l : Fin m => compiledSweepPhaseSamplerAtWord (J := J) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
      fsk p_g m_win c_win r_g G_circ gap Q l
    let eS := h1IdxSplitEquiv q_M J q_b m_tay q_D a_w (n + 1)
    let V_real := fun l : Fin m => WUP.GeneralTomography.reindexMat eS (evalCliffordTWord (w_at l))
    have hV_real : ∀ l, V_real l ∈ Matrix.unitaryGroup _ ℂ :=
      fun l => WUP.GeneralTomography.reindexMat_mem_unitary eS (evalCliffordTWord_mem_unitary (w_at l))
    let W : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ := fun r => ((List.ofFn G_mat).take r.val).prod
    let O : Fin m → HermitianMat (QubitVec (n + 1)) ℂ := fun l =>
      liftFlagHerm (negYFlagOp (unitaryConjHerm (W (gap l)) (pauliHerm (Q l))))
    let V_id := fun l : Fin m =>
      idealPhaseUnitary (K := K) (O l) m_win c_win (2 ^ q_D) (Nat.pow_pos Nat.zero_lt_two)
    K = 2 ^ kExp ∧
    w_idx.length ≤
      (q_D ^ 2 * fsk.gateCount 2 p_g + 3 * q_D) +
      J * (r_g * (3 * (m_tay * ((len * ctrl1CliffordTGateCount fsk p_g +
          34 * (2 ^ q_b - 1) * (n + 1) + 98 * q_D + 2 * q_b + 29) +
          120 * h7QLen m_tay + 108 * idxAncWidth q_M q_b q_D a_w + 31 * counterBits m_tay + 28) +
        2 * (2 ^ h7QLen m_tay * (fsk.gateCount 2 p_g + 108 * h7QLen m_tay + 12)) +
        54 * h7QLen m_tay + 8) + 2 * (108 * h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a_w) + 16))) +
      D * (fsk.gateCount 2 p_g + 108 * q_D + 12) ∧
    (∀ (l : Fin m) (ρ : MState (QubitVec (n + 1))),
      tvDist ((samplerPOVM (V_real l) (hV_real l)).measure (ρ ⊗ᴹ^ K))
        ((samplerPOVM (V_id l) (idealPhaseUnitary_unitary (O l) (Nat.pow_pos Nat.zero_lt_two) (by omega)
          (Nat.le_pow_clog (by norm_num) _))).measure (ρ ⊗ᴹ^ K)) ≤ 1 / (2 * (X : ℝ)) ∧
      ∃ ν : ProbDistribution (Fin (2 ^ q_D) × (Fin K → QubitVec (n + 1))),
        probMap Prod.fst ν = (samplerPOVM (V_real l) (hV_real l)).measure (ρ ⊗ᴹ^ K) ∧
        probMap Prod.snd ν = probProdPi (fun _ => spectralLaw (O l) ρ) ∧
        probEvent ν (fun p => 1 / (2 * Real.sqrt (K : ℝ)) <
            |dyadicPhase s_dyad (2 ^ q_D) p.1 - copyAvgEig K (O l) p.2|) ≤ 1 / (X : ℝ)) ∧
    (∀ (acc : Fin m → Fin (2 ^ q_D) → ℕ), (∀ l y, acc l y ≤ 2 ^ b_acc) → ∀ (flipOnReject : Bool),
      let w_coh := coherentIndexedEffectWord (b_acc := b_acc)
        (h1IdxAddrEmb q_M J q_b m_tay q_D a_w (n + 1)) (h1IdxJRegEmb q_M J q_b m_tay q_D a_w (n + 1))
        w_idx (padAccTable m hqM acc) flipOnReject
      let U_coh := WUP.GeneralTomography.reindexMat (cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) eS) (evalCliffordTWord w_coh)
      let E_target := paddedIndexedBlockDiag m hqM
        (fun l => if flipOnReject then (compiledEffect (b := b_acc) V_real hV_real acc l).mat
          else 1 - (compiledEffect (b := b_acc) V_real hV_real acc l).mat)
        (if flipOnReject then 0 else 1)
      w_coh.length ≤ 2 * w_idx.length + 2 * q_M + 2 * b_acc +
          2 ^ q_M * 2 ^ q_D * (108 * (q_M + q_D) + 120 * b_acc + 51) ∧
      effExtraWidth (q_M + q_D) b_acc = 3 * b_acc + q_M + q_D + 6 ∧
      IsBlockEncoding U_coh E_target 1 0) := by
  intro q_M hqM q_J q_b J K X c_win m_win q_D D s_dyad r_g m_tay len p_g w_idx w_at eS V_real hV_real W O V_id
  have hD_pos : 0 < D := Nat.pow_pos Nat.zero_lt_two
  have hK_eq : K = 2 ^ kExp := by
    dsimp only [K, J, q_J, q_b]; rw [← pow_add, Nat.add_sub_cancel' (Nat.div_le_self kExp 2)]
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
  let O_ext := sweepExtObs G_mat gap Q
  let G_cc : ℕ := len * ctrl1CliffordTGateCount fsk p_g + 34 * (2 ^ q_b - 1) * (n + 1) + 98 * q_D + 2 * q_b + 29
  let δ_cc : ℝ := (len : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ))
  let η_g : ℝ := 3 * (r_g : ℝ) * ((m_tay : ℝ) * δ_cc + 2 * ((2 : ℝ) ^ h7QLen m_tay * (2 : ℝ) ^ (-(p_g : ℝ)))) +
    (r_g : ℝ) * Real.sqrt (16 * (2 : ℝ) ^ (-(m_tay : ℤ)))
  let w_sim : Fin J → List (CliffordTGate (h1IdxTotal q_M J q_b m_tay q_D a_w (n + 1))) := fun g =>
    compiledCleanSimWord fsk p_g (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)) r_g
      (idxSweepCommonClockGroupEncWord (J := J) (q_b := q_b) (q_D := q_D) fsk p_g
        (h6En (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a_w) (idxDataWidth q_M J q_b q_D (n + 1)))
        (h6ShDataEmb (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a_w) (idxDataWidth q_M J q_b q_D (n + 1)))
        (h6En_ne_shData (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a_w) (idxDataWidth q_M J q_b q_D (n + 1))) g G_circ gap Q)
  have hsim_len : ∀ g : Fin J,
      (w_sim g).length ≤ r_g * (3 * (m_tay * (G_cc + 120 * h7QLen m_tay + 108 * idxAncWidth q_M q_b q_D a_w +
          31 * counterBits m_tay + 28) +
        2 * (2 ^ h7QLen m_tay * (fsk.gateCount 2 p_g + 108 * h7QLen m_tay + 12)) +
        54 * h7QLen m_tay + 8) + 2 * (108 * h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a_w) + 16)) := fun g => by
    have hcc := evalCliffordTWord_idxSweepCommonClockGroupEnc (J := J) (q_b := q_b) (q_D := q_D)
      fsk p_g hp_g1
      (h6En (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a_w) (idxDataWidth q_M J q_b q_D (n + 1)))
      (h6ShDataEmb (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a_w) (idxDataWidth q_M J q_b q_D (n + 1)))
      (h6En_ne_shData (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a_w) (idxDataWidth q_M J q_b q_D (n + 1))) g G_circ G_mat hG_u hG_impl gap Q
    exact (evalCliffordTWord_compiledCleanSim fsk p_g hp_g1
      (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)) r_g hr_g1 hx_step _ _ hcc.2.1 _ hcc.2.2.2 G_cc hcc.1 δ_cc (by positivity) hcc.2.2.1).1
  have hsim_each : ∀ g : Fin J, ∃ φ_g : ℝ,
      ∀ (φ : EuclideanSpace ℂ (QubitVec (idxDataWidth q_M J q_b q_D (n + 1)))), ‖φ‖ = 1 →
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
            (WUP.GeneralTomography.reindexMat (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a_w) (idxDataWidth q_M J q_b q_D (n + 1)))
              (Complex.exp (Complex.I * (φ_g : ℂ)) • evalCliffordTWord (w_sim g)))
            (WithLp.toLp 2 (fun p : QubitVec (h1IdxAnc q_M m_tay q_b q_D a_w) × QubitVec (idxDataWidth q_M J q_b q_D (n + 1)) =>
              if p.1 = 0 then φ.ofLp p.2 else 0)) -
          WithLp.toLp 2 (fun p : QubitVec (h1IdxAnc q_M m_tay q_b q_D a_w) × QubitVec (idxDataWidth q_M J q_b q_D (n + 1)) =>
            if p.1 = 0 then
              (Matrix.toEuclideanCLM (𝕜 := ℂ)
                (unitaryEvol (idxCommonClockGroupHerm (M := 2 ^ q_M) (q_M := q_M) g O_ext) (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ))) φ).ofLp p.2
            else 0)‖ ≤ η_g := fun g => by
    have hcc := evalCliffordTWord_idxSweepCommonClockGroupEnc (J := J) (q_b := q_b) (q_D := q_D)
      fsk p_g hp_g1
      (h6En (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a_w) (idxDataWidth q_M J q_b q_D (n + 1)))
      (h6ShDataEmb (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a_w) (idxDataWidth q_M J q_b q_D (n + 1)))
      (h6En_ne_shData (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a_w) (idxDataWidth q_M J q_b q_D (n + 1))) g G_circ G_mat hG_u hG_impl gap Q
    obtain ⟨φ_g, hφ_g⟩ := (evalCliffordTWord_compiledCleanSim fsk p_g hp_g1
      (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)) r_g hr_g1 hx_step _ _ hcc.2.1 _ hcc.2.2.2 G_cc hcc.1 δ_cc (by positivity) hcc.2.2.1).2.2
    refine ⟨φ_g, fun φ hφ => ?_⟩
    let φU : EuclideanSpace ℂ (QubitVec (idxDataWidth q_M J q_b q_D (n + 1)) × Unit) := WithLp.toLp 2 (fun p => φ.ofLp p.1)
    have hφU_norm : ‖φU‖ = 1 := by
      have hsq : ‖φU‖ ^ 2 = ‖φ‖ ^ 2 := by simp [EuclideanSpace.norm_sq_eq, φU, Fintype.sum_prod_type]
      rw [hφ] at hsq; nlinarith [norm_nonneg φU]
    have hspec := hφ_g Unit φU hφU_norm
    let vL : EuclideanSpace ℂ (QubitVec (h1IdxAnc q_M m_tay q_b q_D a_w) × QubitVec (idxDataWidth q_M J q_b q_D (n + 1))) :=
      Matrix.toEuclideanCLM (𝕜 := ℂ)
          (WUP.GeneralTomography.reindexMat (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a_w) (idxDataWidth q_M J q_b q_D (n + 1)))
            (Complex.exp (Complex.I * (φ_g : ℂ)) • evalCliffordTWord (w_sim g)))
          (WithLp.toLp 2 (fun p => if p.1 = 0 then φ.ofLp p.2 else 0)) -
        WithLp.toLp 2 (fun p =>
          if p.1 = 0 then
            (Matrix.toEuclideanCLM (𝕜 := ℂ)
              (unitaryEvol (idxCommonClockGroupHerm (M := 2 ^ q_M) (q_M := q_M) g O_ext) (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ))) φ).ofLp p.2
          else 0)
    let vR : EuclideanSpace ℂ (QubitVec (h1IdxAnc q_M m_tay q_b q_D a_w) × (QubitVec (idxDataWidth q_M J q_b q_D (n + 1)) × Unit)) :=
      Matrix.toEuclideanCLM (𝕜 := ℂ)
          (liftWorkRef (ref := Unit) (WUP.GeneralTomography.reindexMat (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a_w) (idxDataWidth q_M J q_b q_D (n + 1)))
            (Complex.exp (Complex.I * (φ_g : ℂ)) • evalCliffordTWord (w_sim g))))
          (embedClean φU) -
        embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ)
          (liftRef (ref := Unit) (unitaryEvol (idxCommonClockGroupHerm (M := 2 ^ q_M) (q_M := q_M) g O_ext) (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)))) φU)
    have hnorm_eq : ‖vL‖ = ‖vR‖ := by
      have hsq : ‖vL‖ ^ 2 = ‖vR‖ ^ 2 := by
        simp only [vL, vR, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.univ_unique,
          Finset.sum_singleton, PiLp.sub_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
          liftWorkRef, liftRef, embedClean, Matrix.of_apply, φU]
        refine Finset.sum_congr rfl fun av _ => Finset.sum_congr rfl fun dv _ => ?_; congr 2
      nlinarith [norm_nonneg vL, norm_nonneg vR]
    change ‖vL‖ ≤ η_g; rw [hnorm_eq]; exact hspec
  choose φ_g hφ_g using hsim_each
  let φ_groups : ℝ := ∑ g : Fin J, φ_g g
  let w_groups := (List.finRange J).reverse.flatMap w_sim
  let U_groups := matFinProd J (fun g =>
    unitaryEvol (idxCommonClockGroupHerm (M := 2 ^ q_M) (q_M := q_M) (q_b := q_b) (q_D := q_D) g O_ext)
      (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)))
  have hw_idx_len : w_idx.length ≤
      (q_D ^ 2 * fsk.gateCount 2 p_g + 3 * q_D) +
      J * (r_g * (3 * (m_tay * (G_cc + 120 * h7QLen m_tay + 108 * idxAncWidth q_M q_b q_D a_w +
          31 * counterBits m_tay + 28) +
        2 * (2 ^ h7QLen m_tay * (fsk.gateCount 2 p_g + 108 * h7QLen m_tay + 12)) +
        54 * h7QLen m_tay + 8) + 2 * (108 * h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a_w) + 16))) +
      D * (fsk.gateCount 2 p_g + 108 * q_D + 12) := by
    have hqft_len := WUP.GeneralTomography.compiledInvQFTWord_length_le fsk p_g hp_g1 q_D
    have hprep_len := binaryTreePrepWord_length_le fsk p_g hp_g1
      (h1IdxJRegEmb q_M J q_b m_tay q_D a_w (n + 1)) (h1IdxPrepAncEmb q_M J q_b m_tay q_D a_w (n + 1))
      (h1IdxPrepFlag q_M J q_b m_tay q_D a_w (n + 1))
      (h1IdxJRegEmb q_M J q_b m_tay q_D a_w (n + 1)).injective
      (h1IdxPrepAncEmb q_M J q_b m_tay q_D a_w (n + 1)).injective
      (h1IdxJReg_disj_prepAnc q_M J q_b m_tay q_D a_w (n + 1))
      (h1IdxPrepFlag_ne_jReg q_M J q_b m_tay q_D a_w (n + 1))
      (h1IdxPrepFlag_ne_prepAnc q_M J q_b m_tay q_D a_w (n + 1))
      (fejerWindowAmpVec m_win c_win q_D)
    have hfl : ∀ L : List (Fin J), (L.flatMap w_sim).length ≤
        L.length * (r_g * (3 * (m_tay * (G_cc + 120 * h7QLen m_tay + 108 * idxAncWidth q_M q_b q_D a_w +
            31 * counterBits m_tay + 28) +
          2 * (2 ^ h7QLen m_tay * (fsk.gateCount 2 p_g + 108 * h7QLen m_tay + 12)) +
          54 * h7QLen m_tay + 8) + 2 * (108 * h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a_w) + 16))) := by
      intro L; induction L with
      | nil => simp
      | cons g rest ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons]
          calc (w_sim g).length + (rest.flatMap w_sim).length ≤ _ + _ := Nat.add_le_add (hsim_len g) ih
            _ = _ := by ring
    have hgroups_len := hfl (List.finRange J).reverse
    rw [List.length_reverse, List.length_finRange] at hgroups_len
    simp only [w_idx, compiledSweepPhaseSamplerWord, List.length_append, WUP.GeneralTomography.embedCliffordTWord_length]
    change (WUP.GeneralTomography.compiledInvQFTWord fsk p_g q_D).length + ((List.finRange J).reverse.flatMap w_sim).length + _ ≤
      (q_D ^ 2 * fsk.gateCount 2 p_g + 3 * q_D) + _ + 2 ^ q_D * (fsk.gateCount 2 p_g + 108 * q_D + 12)
    exact Nat.add_le_add (Nat.add_le_add hqft_len hgroups_len) hprep_len
  -- Truncation & synthesis error `≤ 1 / (4 * X)` each
  have htrunc : (J : ℝ) * ((r_g : ℝ) * Real.sqrt (16 * (2 : ℝ) ^ (-(m_tay : ℤ)))) ≤ 1 / (4 * (X : ℝ)) := by
    have h16 : 16 * (2 : ℝ) ^ (-(m_tay : ℤ)) ≤ (1 / (4 * (J : ℝ) * (r_g : ℝ) * (X : ℝ))) ^ 2 := by
      have hm_ge : 2 * Real.logb 2 (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ)) ≤ (m_tay : ℝ) := Nat.le_ceil _
      have hpos : 0 < 16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ) := by positivity
      have hpow : (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ)) ^ 2 ≤ (2 : ℝ) ^ (m_tay : ℝ) := by
        calc (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ)) ^ 2
            = ((2 : ℝ) ^ Real.logb 2 (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ))) ^ (2 : ℝ) := by
                rw [Real.rpow_logb (by norm_num) (by norm_num) hpos]; norm_cast
          _ = (2 : ℝ) ^ (2 * Real.logb 2 (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ))) := by
                rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring_nf
          _ ≤ (2 : ℝ) ^ (m_tay : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hm_ge
      rw [_root_.zpow_neg, zpow_natCast, div_pow, one_pow]
      have h2m : (0 : ℝ) < (2 : ℝ) ^ m_tay := by positivity
      rw [mul_inv_le_iff₀ h2m]
      have hpow' : (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ)) ^ 2 ≤ (2 : ℝ) ^ m_tay := by
        simpa [Real.rpow_natCast] using hpow
      have h16_eq : 16 * (4 * (J : ℝ) * (r_g : ℝ) * (X : ℝ)) ^ 2 = (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ)) ^ 2 := by ring
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity : (0 : ℝ) < (4 * (J : ℝ) * (r_g : ℝ) * (X : ℝ)) ^ 2)]
      linarith
    have hsq := Real.sqrt_le_sqrt h16
    rw [Real.sqrt_sq (by positivity)] at hsq
    calc (J : ℝ) * ((r_g : ℝ) * Real.sqrt (16 * (2 : ℝ) ^ (-(m_tay : ℤ))))
        ≤ (J : ℝ) * ((r_g : ℝ) * (1 / (4 * (J : ℝ) * (r_g : ℝ) * (X : ℝ)))) := by gcongr
      _ = 1 / (4 * (X : ℝ)) := by field_simp [hJ_posR.ne', hr_posR.ne', hX_posR.ne']
  have hsynth : (((q_D ^ 2 + 2 ^ q_D : ℕ) : ℝ)) * (2 : ℝ) ^ (-(p_g : ℝ)) +
      (J : ℝ) * (3 * (r_g : ℝ) * ((m_tay : ℝ) * δ_cc +
        2 * ((2 : ℝ) ^ h7QLen m_tay * (2 : ℝ) ^ (-(p_g : ℝ))))) ≤ 1 / (4 * (X : ℝ)) := by
    have h2q' : (2 : ℝ) ^ h7QLen m_tay ≤ 2 * ((m_tay : ℝ) + 2) := by exact_mod_cast h7QLen_pow_le m_tay
    have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ (-(p_g : ℝ)) := by positivity
    let B : ℝ := ((q_D ^ 2 + D : ℕ) : ℝ) + 3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * (len : ℝ) + 4 * ((m_tay : ℝ) + 2))
    have hB_pos : 0 < B := by dsimp only [B]; positivity
    have hpg_ge : Real.logb 2 (4 * (X : ℝ) * B) ≤ (p_g : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    have hpow_pg : 4 * (X : ℝ) * B ≤ (2 : ℝ) ^ (p_g : ℝ) := by
      calc 4 * (X : ℝ) * B = (2 : ℝ) ^ (Real.logb 2 (4 * (X : ℝ) * B)) :=
            (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
        _ ≤ (2 : ℝ) ^ (p_g : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hpg_ge
    have h2neg : (2 : ℝ) ^ (-(p_g : ℝ)) ≤ 1 / (4 * (X : ℝ) * B) := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), one_div]; exact inv_anti₀ (by positivity) hpow_pg
    have hmid : (m_tay : ℝ) * δ_cc + 2 * ((2 : ℝ) ^ h7QLen m_tay * (2 : ℝ) ^ (-(p_g : ℝ))) ≤
        ((m_tay : ℝ) * (len : ℝ) + 4 * ((m_tay : ℝ) + 2)) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
      dsimp only [δ_cc]; nlinarith [h2q', h2p_pos]
    have hfac : (((q_D ^ 2 + 2 ^ q_D : ℕ) : ℝ)) * (2 : ℝ) ^ (-(p_g : ℝ)) +
        (J : ℝ) * (3 * (r_g : ℝ) * ((m_tay : ℝ) * δ_cc +
          2 * ((2 : ℝ) ^ h7QLen m_tay * (2 : ℝ) ^ (-(p_g : ℝ))))) ≤ B * (2 : ℝ) ^ (-(p_g : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmid (by positivity : 0 ≤ 3 * (r_g : ℝ))) hJ_posR.le
      have hrew : (((q_D ^ 2 + 2 ^ q_D : ℕ) : ℝ)) * (2 : ℝ) ^ (-(p_g : ℝ)) +
          (J : ℝ) * (3 * (r_g : ℝ) * (((m_tay : ℝ) * (len : ℝ) + 4 * ((m_tay : ℝ) + 2)) * (2 : ℝ) ^ (-(p_g : ℝ)))) =
          B * (2 : ℝ) ^ (-(p_g : ℝ)) := by dsimp only [B, D]; ring
      linarith
    calc _ ≤ B * (2 : ℝ) ^ (-(p_g : ℝ)) := hfac
      _ ≤ B * (1 / (4 * (X : ℝ) * B)) := mul_le_mul_of_nonneg_left h2neg hB_pos.le
      _ = 1 / (4 * (X : ℝ)) := by field_simp [hB_pos.ne', hX_posR.ne']
  have hgroups_vec : ∀ (φ : EuclideanSpace ℂ (QubitVec (idxDataWidth q_M J q_b q_D (n + 1)))), ‖φ‖ = 1 →
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
          (WUP.GeneralTomography.reindexMat (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a_w) (idxDataWidth q_M J q_b q_D (n + 1)))
            (Complex.exp (Complex.I * (φ_groups : ℂ)) • evalCliffordTWord w_groups))
          (WithLp.toLp 2 (fun p : QubitVec (h1IdxAnc q_M m_tay q_b q_D a_w) × QubitVec (idxDataWidth q_M J q_b q_D (n + 1)) =>
            if p.1 = 0 then φ.ofLp p.2 else 0)) -
        WithLp.toLp 2 (fun p : QubitVec (h1IdxAnc q_M m_tay q_b q_D a_w) × QubitVec (idxDataWidth q_M J q_b q_D (n + 1)) =>
          if p.1 = 0 then (Matrix.toEuclideanCLM (𝕜 := ℂ) U_groups φ).ofLp p.2 else 0)‖ ≤ (J : ℝ) * η_g := by
    intro φ hφ
    let Vg : Fin J → Matrix _ _ ℂ := fun g =>
      WUP.GeneralTomography.reindexMat (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a_w) (idxDataWidth q_M J q_b q_D (n + 1)))
        (Complex.exp (Complex.I * (φ_g g : ℂ)) • evalCliffordTWord (w_sim g))
    have hVg_u : ∀ g, Vg g ∈ Matrix.unitaryGroup _ ℂ := fun g => by
      refine WUP.GeneralTomography.reindexMat_mem_unitary _ ?_
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have h1 : star (Complex.exp (Complex.I * (φ_g g : ℂ))) * Complex.exp (Complex.I * (φ_g g : ℂ)) = 1 := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          mul_comm Complex.I (φ_g g : ℂ), Complex.norm_exp_ofReal_mul_I]; norm_num
      rw [h1, one_smul]; exact (Matrix.mem_unitaryGroup_iff').mp (evalCliffordTWord_mem_unitary _)
    have hprod_eq : WUP.GeneralTomography.reindexMat (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a_w) (idxDataWidth q_M J q_b q_D (n + 1)))
        (Complex.exp (Complex.I * (φ_groups : ℂ)) • evalCliffordTWord w_groups) = matFinProd J Vg := by
      rw [sweep_list_finRange_reverse_flatMap_eval J w_sim φ_g]
      have hrm : ∀ (t : ℕ) (F : Fin t → Matrix _ _ ℂ),
          WUP.GeneralTomography.reindexMat (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a_w) (idxDataWidth q_M J q_b q_D (n + 1))) (matFinProd t F) =
            matFinProd t (fun i => WUP.GeneralTomography.reindexMat (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a_w) (idxDataWidth q_M J q_b q_D (n + 1))) (F i)) := by
        intro t; induction t with
        | zero => intro _; ext p q; simp [matFinProd, WUP.GeneralTomography.reindexMat, Matrix.one_apply, (h7FullVecEquiv _ _ _).injective.eq_iff]
        | succ k ih => intro F; simp only [matFinProd]; rw [WUP.GeneralTomography.reindexMat_mul, ih (fun i => F i.castSucc)]
      exact hrm J _
    rw [hprod_eq]
    exact clean_prod_vec_error Vg hVg_u
      (fun g => unitaryEvol (idxCommonClockGroupHerm (M := 2 ^ q_M) (q_M := q_M) g O_ext) (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)))
      (fun g => unitaryEvol_unitary _ _) (by dsimp only [η_g]; positivity) hφ_g φ hφ
  have hfejer_nn := fejerWindowAmpVec_nonneg m_win c_win q_D
  have hfejer_norm := fejerWindowAmpVec_sq_sum hm_win_pos hc_win_pos hD_win
  have hprep_spec := evalCliffordTWord_binaryTreePrep fsk p_g hp_g1
    (h1IdxJRegEmb q_M J q_b m_tay q_D a_w (n + 1)) (h1IdxPrepAncEmb q_M J q_b m_tay q_D a_w (n + 1))
    (h1IdxPrepFlag q_M J q_b m_tay q_D a_w (n + 1))
    (h1IdxJRegEmb q_M J q_b m_tay q_D a_w (n + 1)).injective
    (h1IdxPrepAncEmb q_M J q_b m_tay q_D a_w (n + 1)).injective
    (h1IdxJReg_disj_prepAnc q_M J q_b m_tay q_D a_w (n + 1))
    (h1IdxPrepFlag_ne_jReg q_M J q_b m_tay q_D a_w (n + 1))
    (h1IdxPrepFlag_ne_prepAnc q_M J q_b m_tay q_D a_w (n + 1))
    (fejerWindowAmpVec m_win c_win q_D) hfejer_nn hfejer_norm
  obtain ⟨_, ⟨φ_prep, hφ_prep⟩, hU_prep_entry⟩ := hprep_spec
  have hqft_spec := WUP.GeneralTomography.evalCliffordTWord_compiledInvQFT fsk p_g hp_g1 q_D
  obtain ⟨φ_qft, hφ_qft_raw⟩ := hqft_spec.2
  have hφ_qft : ‖Complex.exp (Complex.I * (φ_qft : ℂ)) •
      evalCliffordTWord (WUP.GeneralTomography.embedCliffordTWord (h1IdxJRegEmb q_M J q_b m_tay q_D a_w (n + 1)) (WUP.GeneralTomography.compiledInvQFTWord fsk p_g q_D)) -
      liftSubsetMat (h1IdxJRegEmb q_M J q_b m_tay q_D a_w (n + 1)) (qftBitMat q_D)ᴴ‖ ≤
      ((q_D ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
    rw [WUP.GeneralTomography.evalCliffordTWord_embed, liftSubsetMat_smul, liftSubsetMat_sub]
    exact (liftSubsetMat_l2_opNorm_le _ _).trans hφ_qft_raw
  have htv_all : ∀ (l : Fin m) (ρ : MState (QubitVec (n + 1))),
      tvDist ((samplerPOVM (V_real l) (hV_real l)).measure (ρ ⊗ᴹ^ K))
        ((samplerPOVM (V_id l) (idealPhaseUnitary_unitary (O l) (Nat.pow_pos Nat.zero_lt_two) (by omega)
          (Nat.le_pow_clog (by norm_num) _))).measure (ρ ⊗ᴹ^ K)) ≤ 1 / (2 * (X : ℝ)) := by
    intro l ρ
    let l_ext : Fin (2 ^ q_M) := ⟨l.val, lt_of_lt_of_le l.isLt hqM⟩
    have hO_eq : O_ext l_ext = O l := by simp [O_ext, sweepExtObs, l_ext, l.isLt, O, W]
    set φ_tot : ℝ := φ_qft + φ_groups + φ_prep
    set c_tot : ℂ := Complex.exp (Complex.I * (φ_tot : ℂ))
    have hcV_real : c_tot • V_real l ∈ Matrix.unitaryGroup _ ℂ := by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have h1 : star c_tot * c_tot = 1 := by
        dsimp only [c_tot]; rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          mul_comm Complex.I (φ_tot : ℂ), Complex.norm_exp_ofReal_mul_I]; norm_num
      rw [h1, one_smul]; exact (Matrix.mem_unitaryGroup_iff').mp (hV_real l)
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
    have hvec_err : ∀ ψ : EuclideanSpace ℂ (Fin K → QubitVec (n + 1)), ‖ψ‖ = 1 →
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (c_tot • V_real l)
            (WithLp.toLp 2 (fun p : (QubitVec (h1IdxAnc q_M m_tay q_b q_D a_w + q_M) × Fin (2 ^ q_D)) ×
                (Fin K → QubitVec (n + 1)) => if p.1 = (0, 0) then ψ.ofLp p.2 else 0)) -
          WithLp.toLp 2 (fun p : (QubitVec (h1IdxAnc q_M m_tay q_b q_D a_w + q_M) × Fin (2 ^ q_D)) ×
              (Fin K → QubitVec (n + 1)) =>
            if p.1.1 = 0 then
              (Matrix.toEuclideanCLM (𝕜 := ℂ) (V_id l)
                (WithLp.toLp 2 (fun q : (Unit × Fin (2 ^ q_D)) × (Fin K → QubitVec (n + 1)) =>
                  if q.1 = ((), 0) then ψ.ofLp q.2 else 0))).ofLp (((), p.1.2), p.2)
            else 0)‖ ≤ ε_tot := fun ψ hψ => by
      have hv := sweep_indexed_vec_err_of_groups (M := 2 ^ q_M) fsk p_g q_M le_rfl m_win c_win
        hJ_pos hm_win_pos hc_win_pos hD_win w_groups O_ext l_ext φ_prep φ_groups φ_qft η_g
        (fun y x => hU_prep_entry x y) hφ_prep hqft_spec.1 hφ_qft hfejer_norm hgroups_vec ψ hψ
      simpa [V_real, V_id, hO_eq, w_at, w_idx, compiledSweepPhaseSamplerAtWord, compiledSweepPhaseSamplerWord,
        w_groups, w_sim, l_ext, eS, c_tot, φ_tot, ε_tot, List.append_assoc,
        WUP.GeneralTomography.reindexMat_smul, Complex.ofReal_add, mul_add] using hv
    have hsame : (samplerPOVM (V_real l) (hV_real l)).measure (ρ ⊗ᴹ^ K) =
        (samplerPOVM (c_tot • V_real l) hcV_real).measure (ρ ⊗ᴹ^ K) :=
      congrArg (fun M => M.measure (ρ ⊗ᴹ^ K)) (samplerPOVM_smul_phase (V_real l) (hV_real l) φ_tot).symm
    rw [hsame]
    exact (samplerPOVM_tvDist_le_vec_err hcV_real
      (idealPhaseUnitary_unitary (O l) hm_win_pos hc_win_pos hD_win)
      (by dsimp only [ε_tot]; positivity) hvec_err (ρ ⊗ᴹ^ K)).trans hε_le
  refine ⟨hK_eq, hw_idx_len, fun l ρ => ⟨htv_all l ρ, ?_⟩, fun acc hacc flipOnReject => ?_⟩
  · have hm_ge : 64 * Real.sqrt (K : ℝ) ≤ (m_win : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog (by norm_num) _)
    have hs_ge : 4 * Real.sqrt (K : ℝ) ≤ (2 : ℝ) ^ s_dyad :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog (by norm_num) _)
    have hO_norm : ‖(O l).mat‖ ≤ 1 := by
      have := sweepExtObs_norm_le G_mat hG_u gap Q ⟨l.val, lt_of_lt_of_le l.isLt hqM⟩
      simpa [sweepExtObs, l.isLt, O, W] using this
    exact (lem_projective_phase_ideal hK_ge1 hxExp hm_ge hD_win hs_ge (O l) hO_norm ρ).2
      ((samplerPOVM (V_real l) (hV_real l)).measure (ρ ⊗ᴹ^ K)) (htv_all l ρ)
  · have hcoh := evalCliffordTWord_coherentIndexedEffectWord hqM eS
      (h1IdxAddrEmb q_M J q_b m_tay q_D a_w (n + 1))
      (h1IdxJRegEmb q_M J q_b m_tay q_D a_w (n + 1))
      (h1IdxSplitEquiv_jReg q_M J q_b m_tay q_D a_w (n + 1))
      (h1IdxSplitEquiv_xorAddr q_M J q_b m_tay q_D a_w (n + 1))
      (h1IdxSplitEquiv_addrZero q_M J q_b m_tay q_D a_w (n + 1))
      w_idx acc hacc flipOnReject
    exact ⟨hcoh.1, hcoh.2.1, hcoh.2.2.1⟩

private lemma pow_clog_le_two_mul {k : ℕ} (hk : 1 ≤ k) : 2 ^ Nat.clog 2 k ≤ 2 * k := by
  by_cases h1 : k ≤ 1
  · have hk1 : k = 1 := by omega
    subst hk1; decide
  · have hpos : 1 ≤ Nat.clog 2 k := by
      by_contra h0; have hc0 : Nat.clog 2 k = 0 := by omega
      have hle := Nat.le_pow_clog (by norm_num : 1 < 2) k
      rw [hc0, pow_zero] at hle; omega
    have hlt' : 2 ^ (Nat.clog 2 k - 1) < k :=
      Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) (by omega : 1 < k)
    have hpow : 2 ^ Nat.clog 2 k = 2 * 2 ^ (Nat.clog 2 k - 1) := by
      conv_lhs => rw [show Nat.clog 2 k = (Nat.clog 2 k - 1) + 1 by omega, pow_succ']
    omega

private lemma paperLog_le_two_mul {x : ℝ} (hx : 1 ≤ x) : paperLog x ≤ 2 * x := by
  unfold paperLog
  refine max_le (by linarith) ?_
  have hln : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  rw [Real.logb, div_le_iff₀ (by positivity)]
  nlinarith

private lemma sweep_asymp_pg_bound
    (m n K X J q_D D r_g m_tay len Ξ : ℕ) (ε : ℝ)
    (hm : 1 ≤ m) (hε0 : 0 < ε) (hmeps2 : 2 ≤ (m : ℝ) / ε)
    (hK_poly : (K : ℝ) ≤ ((m : ℝ) / ε) ^ (29 : ℕ))
    (hX_poly : (X : ℝ) ≤ ((m : ℝ) / ε) ^ (29 : ℕ))
    (hX1_nat : 1 ≤ X) (hD1_nat : 1 ≤ D) (hlen_le_Ξ : len ≤ Ξ) (hΞ1_nat : 1 ≤ Ξ)
    (hD_le : (D : ℝ) ≤ 7800 * Real.sqrt (K : ℝ) * paperLog ((m : ℝ) / ε))
    (hqD_le : (q_D : ℝ) ≤ 40 * paperLog ((m : ℝ) / ε))
    (hJ_le : (J : ℝ) ≤ Real.sqrt (K : ℝ))
    (hrg_le : (r_g : ℝ) ≤ 31201 * paperLog ((m : ℝ) / ε))
    (hmtay_le : (m_tay : ℝ) ≤ 150 * paperLog ((m : ℝ) / ε)) :
    let L_gate : ℝ := paperLog (max 2 ((m : ℝ) * ((n + 2 : ℕ) : ℝ) * (Ξ : ℝ) / ε))
    let p_g : ℕ := max 1 ⌈Real.logb 2 (4 * (X : ℝ) *
      (((q_D ^ 2 + D : ℕ) : ℝ) +
        3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * (len : ℝ) + 4 * ((m_tay : ℝ) + 2))))⌉₊
    (p_g : ℝ) ≤ 380 * L_gate := by
  intro L_gate p_g
  have hΞ1 : (1 : ℝ) ≤ (Ξ : ℝ) := by exact_mod_cast hΞ1_nat
  have hn2 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 2 by omega)
  have hL1 : (1 : ℝ) ≤ L_gate := paperLog_ge_one _
  have hPL2 : paperLog ((m : ℝ) / ε) ≤ 2 * ((m : ℝ) / ε) := paperLog_le_two_mul (by linarith)
  set M_big : ℝ := max 2 ((m : ℝ) * ((n + 2 : ℕ) : ℝ) * (Ξ : ℝ) / ε)
  have hM2 : (2 : ℝ) ≤ M_big := le_max_left _ _
  have hM1 : (1 : ℝ) ≤ M_big := by linarith only [hM2]
  have hMeps_le : (m : ℝ) / ε ≤ M_big := le_max_of_le_right (by
    have hmul : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) * (Ξ : ℝ) := one_le_mul_of_one_le_of_one_le hn2 hΞ1
    calc (m : ℝ) / ε = (m : ℝ) * 1 / ε := by ring
      _ ≤ (m : ℝ) * (((n + 2 : ℕ) : ℝ) * (Ξ : ℝ)) / ε := by gcongr
      _ = (m : ℝ) * ((n + 2 : ℕ) : ℝ) * (Ξ : ℝ) / ε := by ring)
  have hlen_le_M : (len : ℝ) ≤ M_big := le_max_of_le_right (by
    have h1 : (len : ℝ) ≤ (Ξ : ℝ) := by exact_mod_cast hlen_le_Ξ
    have h2 : (1 : ℝ) ≤ (m : ℝ) * ((n + 2 : ℕ) : ℝ) / ε := by
      have : (1 : ℝ) ≤ (m : ℝ) / ε := by linarith only [hmeps2]
      calc (1 : ℝ) ≤ (m : ℝ) / ε := this
        _ ≤ ((m : ℝ) / ε) * ((n + 2 : ℕ) : ℝ) := le_mul_of_one_le_right (by positivity) hn2
        _ = (m : ℝ) * ((n + 2 : ℕ) : ℝ) / ε := by ring
    calc (len : ℝ) ≤ 1 * (Ξ : ℝ) := by linarith only [h1]
      _ ≤ ((m : ℝ) * ((n + 2 : ℕ) : ℝ) / ε) * (Ξ : ℝ) := by gcongr
      _ = (m : ℝ) * ((n + 2 : ℕ) : ℝ) * (Ξ : ℝ) / ε := by ring)
  have hPL_le_2M : paperLog ((m : ℝ) / ε) ≤ 2 * M_big := hPL2.trans (by linarith only [hMeps_le])
  have hX_M : (X : ℝ) ≤ M_big ^ (29 : ℕ) :=
    hX_poly.trans (pow_le_pow_left₀ (by positivity) hMeps_le 29)
  have hsqK_M : Real.sqrt (K : ℝ) ≤ M_big ^ (29 : ℕ) := by
    have hK_M : (K : ℝ) ≤ M_big ^ (29 : ℕ) :=
      hK_poly.trans (pow_le_pow_left₀ (by positivity) hMeps_le 29)
    have hM29 : (1 : ℝ) ≤ M_big ^ (29 : ℕ) := one_le_pow₀ hM1
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [hK_M, hM29]⟩
  have hJ_M : (J : ℝ) ≤ M_big ^ (29 : ℕ) := hJ_le.trans hsqK_M
  have hqD_M : (q_D : ℝ) ≤ 80 * M_big := by linarith only [hqD_le, hPL_le_2M]
  have hD_M : (D : ℝ) ≤ 15600 * M_big ^ (30 : ℕ) := by
    have hPL0 : 0 ≤ paperLog ((m : ℝ) / ε) := le_trans zero_le_one (paperLog_ge_one _)
    calc (D : ℝ) ≤ 7800 * Real.sqrt (K : ℝ) * paperLog ((m : ℝ) / ε) := hD_le
      _ ≤ 7800 * M_big ^ (29 : ℕ) * (2 * M_big) := by gcongr
      _ = 15600 * M_big ^ (30 : ℕ) := by ring
  have hrg_M : (r_g : ℝ) ≤ 62402 * M_big := by linarith only [hrg_le, hPL_le_2M]
  have hmt_M : (m_tay : ℝ) ≤ 300 * M_big := by linarith only [hmtay_le, hPL_le_2M]
  have hconst : (4 * (6400 + 15600 + 3 * 62402 * (300 + 4 * 302)) : ℝ) ≤ M_big ^ (35 : ℕ) :=
    (by norm_num : (4 * (6400 + 15600 + 3 * 62402 * (300 + 4 * 302)) : ℝ) ≤ (2 : ℝ) ^ (35 : ℕ)).trans
      (pow_le_pow_left₀ (by norm_num) hM2 35)
  have hqD2 : ((q_D ^ 2 + D : ℕ) : ℝ) ≤ (6400 + 15600) * M_big ^ (30 : ℕ) := by
    push_cast
    have h1 : (q_D : ℝ) ^ 2 ≤ 6400 * M_big ^ (30 : ℕ) := by
      have ha : (q_D : ℝ) ^ 2 ≤ (80 * M_big) ^ 2 := pow_le_pow_left₀ (by positivity) hqD_M 2
      have hb : M_big ^ (2 : ℕ) ≤ M_big ^ (30 : ℕ) := pow_le_pow_right₀ hM1 (by omega)
      nlinarith only [ha, hb]
    linarith only [h1, hD_M]
  have hterm2 : 3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * (len : ℝ) + 4 * ((m_tay : ℝ) + 2)) ≤
      (3 * 62402 * (300 + 4 * 302)) * M_big ^ (32 : ℕ) := by
    have hinner : (m_tay : ℝ) * (len : ℝ) + 4 * ((m_tay : ℝ) + 2) ≤ (300 + 4 * 302) * M_big ^ (2 : ℕ) := by
      have h1 : (m_tay : ℝ) * (len : ℝ) ≤ (300 * M_big) * M_big := by gcongr
      have h2 : (m_tay : ℝ) + 2 ≤ 302 * M_big ^ (2 : ℕ) := by nlinarith only [hmt_M, hM2]
      nlinarith only [h1, h2]
    calc 3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * (len : ℝ) + 4 * ((m_tay : ℝ) + 2))
        ≤ 3 * M_big ^ (29 : ℕ) * (62402 * M_big) * ((300 + 4 * 302) * M_big ^ (2 : ℕ)) := by gcongr
      _ = (3 * 62402 * (300 + 4 * 302)) * M_big ^ (32 : ℕ) := by ring
  have h30_32 : M_big ^ (30 : ℕ) ≤ M_big ^ (32 : ℕ) := pow_le_pow_right₀ hM1 (by omega)
  have hB_le : 4 * (X : ℝ) * (((q_D ^ 2 + D : ℕ) : ℝ) +
      3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * (len : ℝ) + 4 * ((m_tay : ℝ) + 2))) ≤ M_big ^ (370 : ℕ) := by
    have hsum : ((q_D ^ 2 + D : ℕ) : ℝ) + 3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * (len : ℝ) + 4 * ((m_tay : ℝ) + 2)) ≤
        (6400 + 15600 + 3 * 62402 * (300 + 4 * 302)) * M_big ^ (32 : ℕ) := by
      nlinarith only [hqD2, hterm2, h30_32]
    calc 4 * (X : ℝ) * (((q_D ^ 2 + D : ℕ) : ℝ) + 3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * (len : ℝ) + 4 * ((m_tay : ℝ) + 2)))
        ≤ 4 * M_big ^ (29 : ℕ) * ((6400 + 15600 + 3 * 62402 * (300 + 4 * 302)) * M_big ^ (32 : ℕ)) := by gcongr
      _ = (4 * (6400 + 15600 + 3 * 62402 * (300 + 4 * 302))) * M_big ^ (61 : ℕ) := by ring
      _ ≤ M_big ^ (35 : ℕ) * M_big ^ (61 : ℕ) := by gcongr
      _ = M_big ^ (96 : ℕ) := by ring
      _ ≤ M_big ^ (370 : ℕ) := pow_le_pow_right₀ hM1 (by omega)
  have h1 : (1 : ℝ) ≤ 4 * (X : ℝ) * (((q_D ^ 2 + D : ℕ) : ℝ) +
      3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * (len : ℝ) + 4 * ((m_tay : ℝ) + 2))) := by
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1_nat
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1_nat
    have hsum1 : (1 : ℝ) ≤ ((q_D ^ 2 + D : ℕ) : ℝ) +
        3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * (len : ℝ) + 4 * ((m_tay : ℝ) + 2)) := by
      have hqD_nn : (0 : ℝ) ≤ ((q_D ^ 2 : ℕ) : ℝ) := by positivity
      have hrem_nn : (0 : ℝ) ≤ 3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * (len : ℝ) + 4 * ((m_tay : ℝ) + 2)) := by positivity
      rw [Nat.cast_add]; linarith only [hD1, hqD_nn, hrem_nn]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hX1) hsum1
  have hlog := Real.logb_le_logb_of_le one_lt_two (by linarith only [h1]) hB_le
  rw [Real.logb_pow, Nat.cast_ofNat] at hlog
  have hlogM_le : Real.logb 2 M_big ≤ L_gate := le_max_right _ _
  have hceil := (Nat.ceil_lt_add_one (Real.logb_nonneg one_lt_two h1)).le
  dsimp only [p_g]; rw [Nat.cast_max, Nat.cast_one]
  exact max_le (by linarith only [hL1]) (by linarith only [hceil, hlog, hlogM_le, hL1])

lemma sweep_asymp_param_bounds (m n kExp xExp len Ξ : ℕ) (ε : ℝ)
    (hm : 1 ≤ m) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hmeps2 : 2 ≤ (m : ℝ) / ε)
    (hK_poly : ((2 ^ kExp : ℕ) : ℝ) ≤ ((m : ℝ) / ε) ^ (29 : ℕ))
    (hX_poly : ((2 ^ xExp : ℕ) : ℝ) ≤ ((m : ℝ) / ε) ^ (29 : ℕ))
    (hlen_le_Ξ : len ≤ Ξ) (hΞ1_nat : 1 ≤ Ξ) :
    let q_M : ℕ := Nat.clog 2 m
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
        3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * (len : ℝ) + 4 * ((m_tay : ℝ) + 2))))⌉₊
    let L_gate : ℝ := paperLog (max 2 ((m : ℝ) * ((n + 2 : ℕ) : ℝ) * (Ξ : ℝ) / ε))
    (kExp : ℝ) ≤ 29 * paperLog ((m : ℝ) / ε) ∧
    (xExp : ℝ) ≤ 29 * paperLog ((m : ℝ) / ε) ∧
    (q_M : ℝ) ≤ 2 * paperLog ((m : ℝ) / ε) ∧
    ((2 ^ q_M : ℕ) : ℝ) ≤ 2 * (m : ℝ) ∧
    (D : ℝ) ≤ 7800 * Real.sqrt (K : ℝ) * paperLog ((m : ℝ) / ε) ∧
    (q_D : ℝ) ≤ 40 * paperLog ((m : ℝ) / ε) ∧
    (Real.sqrt (K : ℝ) / 2 ≤ (J : ℝ) ∧ (J : ℝ) ≤ Real.sqrt (K : ℝ)) ∧
    ((2 ^ q_b : ℕ) : ℝ) ≤ 2 * Real.sqrt (K : ℝ) ∧
    (r_g : ℝ) ≤ 31201 * paperLog ((m : ℝ) / ε) ∧
    (m_tay : ℝ) ≤ 150 * paperLog ((m : ℝ) / ε) ∧
    (p_g : ℝ) ≤ 380 * L_gate := by
  intro q_M q_J q_b J K X c_win m_win q_D D r_g m_tay p_g L_gate
  have hqM : m ≤ 2 ^ q_M := Nat.le_pow_clog (by norm_num) m
  have hΞ1 : (1 : ℝ) ≤ (Ξ : ℝ) := by exact_mod_cast hΞ1_nat
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hn2 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 2 by omega)
  have hK_eq : K = 2 ^ kExp := by
    dsimp only [K, J, q_J, q_b]; rw [← pow_add, Nat.add_sub_cancel' (Nat.div_le_self kExp 2)]
  have hK_ge1 : 1 ≤ K := by rw [hK_eq]; exact Nat.one_le_pow _ _ (by norm_num)
  have hsqrtK1 : (1 : ℝ) ≤ Real.sqrt (K : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hK_ge1)
  have hPL_ge1 : (1 : ℝ) ≤ paperLog ((m : ℝ) / ε) := paperLog_ge_one _
  have hL1 : (1 : ℝ) ≤ L_gate := paperLog_ge_one _
  have hlog2_le : Real.logb 2 ((m : ℝ) / ε) ≤ paperLog ((m : ℝ) / ε) := le_max_right _ _
  have hPL2 : paperLog ((m : ℝ) / ε) ≤ 2 * ((m : ℝ) / ε) := paperLog_le_two_mul (by linarith)
  have hkExp_le : (kExp : ℝ) ≤ 29 * paperLog ((m : ℝ) / ε) := by
    have h1 : (2 : ℝ) ^ (kExp : ℝ) ≤ ((m : ℝ) / ε) ^ (29 : ℕ) := by rw [Real.rpow_natCast]; exact_mod_cast hK_poly
    have h2 := (Real.le_logb_iff_rpow_le one_lt_two (by positivity)).mpr h1
    rw [Real.logb_pow] at h2; linarith only [h2, hlog2_le]
  have hxExp_le : (xExp : ℝ) ≤ 29 * paperLog ((m : ℝ) / ε) := by
    have h1 : (2 : ℝ) ^ (xExp : ℝ) ≤ ((m : ℝ) / ε) ^ (29 : ℕ) := by rw [Real.rpow_natCast]; exact_mod_cast hX_poly
    have h2 := (Real.le_logb_iff_rpow_le one_lt_two (by positivity)).mpr h1
    rw [Real.logb_pow] at h2; linarith only [h2, hlog2_le]
  have hqM_le : (q_M : ℝ) ≤ 2 * paperLog ((m : ℝ) / ε) := by
    by_cases hm1' : m ≤ 1
    · have hmeq : m = 1 := by omega
      have hqM0 : q_M = 0 := by dsimp only [q_M]; rw [hmeq]; decide
      rw [hqM0, Nat.cast_zero]; linarith only [hPL_ge1]
    · have hpos : 1 ≤ q_M := by
        by_contra h0; have hc0 : q_M = 0 := by omega
        have hle := hqM; rw [hc0, pow_zero] at hle; omega
      have hlt : ((q_M - 1 : ℕ) : ℝ) < Real.logb 2 (m : ℝ) := by
        have hpow : (2 : ℝ) ^ ((q_M - 1 : ℕ) : ℝ) < (m : ℝ) := by
          rw [Real.rpow_natCast]; exact_mod_cast Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) (by omega : 1 < m)
        exact (Real.lt_logb_iff_rpow_lt one_lt_two (by positivity)).mpr hpow
      rw [Nat.cast_sub hpos, Nat.cast_one] at hlt
      have hm_le : (m : ℝ) ≤ (m : ℝ) / ε := by rw [le_div_iff₀ hε0]; nlinarith only [hm1, hε1]
      have hlogm := Real.logb_le_logb_of_le one_lt_two (by positivity) hm_le
      linarith only [hlt, hlogm, hlog2_le, hPL_ge1]
  have h2qM_le : ((2 ^ q_M : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast pow_clog_le_two_mul hm
  have hD_le : (D : ℝ) ≤ 7800 * Real.sqrt (K : ℝ) * paperLog ((m : ℝ) / ε) := by
    have hm_ceil : (⌈64 * Real.sqrt (K : ℝ)⌉₊ : ℝ) ≤ 65 * Real.sqrt (K : ℝ) := by
      have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 64 * Real.sqrt (K : ℝ))).le; linarith only [h1, hsqrtK1]
    have hm_pos : 1 ≤ ⌈64 * Real.sqrt (K : ℝ)⌉₊ :=
      Nat.one_le_iff_ne_zero.mpr fun h0 => by linarith only [Nat.ceil_eq_zero.mp h0, hsqrtK1]
    have hm_le : (m_win : ℝ) ≤ 130 * Real.sqrt (K : ℝ) := by
      have h1 : (m_win : ℝ) ≤ 2 * (⌈64 * Real.sqrt (K : ℝ)⌉₊ : ℝ) := by exact_mod_cast pow_clog_le_two_mul hm_pos
      linarith only [h1, hm_ceil]
    have hc_le : (c_win : ℝ) ≤ 30 * paperLog ((m : ℝ) / ε) := by dsimp only [c_win]; push_cast; linarith only [hxExp_le, hPL_ge1]
    have hcm_pos : 1 ≤ c_win * m_win :=
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by dsimp only [c_win]; omega) (Nat.pow_pos Nat.zero_lt_two).ne')
    have hD_2 : (D : ℝ) ≤ 2 * ((c_win : ℝ) * (m_win : ℝ)) := by
      have hR : (D : ℝ) ≤ 2 * ((c_win * m_win : ℕ) : ℝ) := by exact_mod_cast pow_clog_le_two_mul hcm_pos
      simpa only [Nat.cast_mul] using hR
    calc (D : ℝ) ≤ 2 * ((c_win : ℝ) * (m_win : ℝ)) := hD_2
      _ ≤ 2 * ((30 * paperLog ((m : ℝ) / ε)) * (130 * Real.sqrt (K : ℝ))) := by gcongr
      _ = 7800 * Real.sqrt (K : ℝ) * paperLog ((m : ℝ) / ε) := by ring
  have hqD_le : (q_D : ℝ) ≤ 40 * paperLog ((m : ℝ) / ε) := by
    have hD_lt : (D : ℝ) ≤ ((m : ℝ) / ε) ^ (30 : ℕ) := by
      have hsq : Real.sqrt (K : ℝ) ≤ ((m : ℝ) / ε) ^ (15 : ℕ) := by
        have hK_le : (K : ℝ) ≤ ((m : ℝ) / ε) ^ (30 : ℕ) := by
          rw [hK_eq]
          calc ((2 ^ kExp : ℕ) : ℝ) ≤ ((m : ℝ) / ε) ^ (29 : ℕ) := hK_poly
            _ ≤ ((m : ℝ) / ε) ^ (30 : ℕ) := pow_le_pow_right₀ (by linarith) (by omega)
        calc Real.sqrt (K : ℝ) ≤ Real.sqrt (((m : ℝ) / ε) ^ (30 : ℕ)) := Real.sqrt_le_sqrt hK_le
          _ = Real.sqrt ((((m : ℝ) / ε) ^ (15 : ℕ)) ^ 2) := by rw [← pow_mul]
          _ = ((m : ℝ) / ε) ^ (15 : ℕ) := Real.sqrt_sq (by positivity)
      have hPL_pow : 7800 * paperLog ((m : ℝ) / ε) ≤ ((m : ℝ) / ε) ^ (15 : ℕ) := by
        have h214 : (15600 : ℝ) ≤ ((m : ℝ) / ε) ^ (14 : ℕ) :=
          (by norm_num : (15600 : ℝ) ≤ (2 : ℝ) ^ (14 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hmeps2 14)
        calc 7800 * paperLog ((m : ℝ) / ε) ≤ 7800 * (2 * ((m : ℝ) / ε)) := by gcongr
          _ = 15600 * ((m : ℝ) / ε) := by ring
          _ ≤ ((m : ℝ) / ε) ^ (14 : ℕ) * ((m : ℝ) / ε) := by gcongr
          _ = ((m : ℝ) / ε) ^ (15 : ℕ) := by ring
      calc (D : ℝ) ≤ (7800 * paperLog ((m : ℝ) / ε)) * Real.sqrt (K : ℝ) := by linarith [hD_le]
        _ ≤ ((m : ℝ) / ε) ^ (15 : ℕ) * ((m : ℝ) / ε) ^ (15 : ℕ) := by gcongr
        _ = ((m : ℝ) / ε) ^ (30 : ℕ) := by ring
    have hpow : (2 : ℝ) ^ (q_D : ℝ) ≤ ((m : ℝ) / ε) ^ (30 : ℕ) := by rw [Real.rpow_natCast]; exact_mod_cast hD_lt
    have h2 := (Real.le_logb_iff_rpow_le one_lt_two (by positivity)).mpr hpow
    rw [Real.logb_pow] at h2; linarith only [h2, hlog2_le, hPL_ge1]
  have hJ_ge : Real.sqrt (K : ℝ) / 2 ≤ (J : ℝ) ∧ (J : ℝ) ≤ Real.sqrt (K : ℝ) := by
    have h2J : (J : ℝ) ^ 2 ≤ (K : ℝ) ∧ (K : ℝ) ≤ 2 * (J : ℝ) ^ 2 := by
      have h1 : J * J ≤ K := by
        dsimp only [K, J, q_J, q_b]; rw [← pow_add, ← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : K ≤ 2 * (J * J) := by
        dsimp only [K, J, q_J, q_b]; rw [← pow_add, ← pow_add, ← pow_succ']
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      exact ⟨by rw [sq]; exact_mod_cast h1, by rw [sq]; exact_mod_cast h2⟩
    constructor
    · have hsq : (Real.sqrt (K : ℝ)) ^ 2 ≤ (2 * (J : ℝ)) ^ 2 := by rw [Real.sq_sqrt (by positivity)]; nlinarith
      nlinarith [Real.sqrt_nonneg (K : ℝ), Nat.cast_nonneg (α := ℝ) J]
    · have hsq : (J : ℝ) ^ 2 ≤ (Real.sqrt (K : ℝ)) ^ 2 := by rw [Real.sq_sqrt (by positivity)]; exact h2J.1
      nlinarith [Real.sqrt_nonneg (K : ℝ), Nat.cast_nonneg (α := ℝ) J]
  have h2qb_le : ((2 ^ q_b : ℕ) : ℝ) ≤ 2 * Real.sqrt (K : ℝ) := by
    have hKJ : (K : ℝ) = (J : ℝ) * ((2 ^ q_b : ℕ) : ℝ) := by dsimp only [K]; push_cast; rfl
    have hJpos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos Nat.zero_lt_two)
    nlinarith [hJ_ge.1, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (K : ℝ))]
  have hrg_le : (r_g : ℝ) ≤ 31201 * paperLog ((m : ℝ) / ε) := by
    have hdiv : 2 * ((D : ℝ) / (J : ℝ)) ≤ 31200 * paperLog ((m : ℝ) / ε) := by
      have hJpos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos Nat.zero_lt_two)
      rw [mul_div_assoc', div_le_iff₀ hJpos]
      calc 2 * (D : ℝ) ≤ 2 * (7800 * Real.sqrt (K : ℝ) * paperLog ((m : ℝ) / ε)) := by gcongr
        _ = 31200 * paperLog ((m : ℝ) / ε) * (Real.sqrt (K : ℝ) / 2) := by ring
        _ ≤ 31200 * paperLog ((m : ℝ) / ε) * (J : ℝ) := by gcongr; exact hJ_ge.1
    have hceil : (⌈2 * ((D : ℝ) / (J : ℝ))⌉₊ : ℝ) ≤ 31201 * paperLog ((m : ℝ) / ε) := by
      have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * ((D : ℝ) / (J : ℝ)))).le
      linarith only [h1, hdiv, hPL_ge1]
    dsimp only [r_g]; rw [Nat.cast_max, Nat.cast_one]; exact max_le (by linarith only [hPL_ge1]) hceil
  have hmtay_le : (m_tay : ℝ) ≤ 150 * paperLog ((m : ℝ) / ε) := by
    have harg : 16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ) ≤ ((m : ℝ) / ε) ^ (65 : ℕ) := by
      have hJ_pow : (J : ℝ) ≤ ((m : ℝ) / ε) ^ (15 : ℕ) := by
        calc (J : ℝ) ≤ Real.sqrt (K : ℝ) := hJ_ge.2
          _ ≤ Real.sqrt (((m : ℝ) / ε) ^ (30 : ℕ)) := Real.sqrt_le_sqrt (by
              rw [hK_eq]; exact hK_poly.trans (pow_le_pow_right₀ (by linarith) (by omega)))
          _ = ((m : ℝ) / ε) ^ (15 : ℕ) := by rw [show (30 : ℕ) = 15 * 2 by rfl, pow_mul, Real.sqrt_sq (by positivity)]
      have hrg_pow : 16 * (r_g : ℝ) ≤ ((m : ℝ) / ε) ^ (21 : ℕ) := by
        have h998k : (32 * 31201 : ℝ) ≤ ((m : ℝ) / ε) ^ (20 : ℕ) :=
          (by norm_num : (32 * 31201 : ℝ) ≤ (2 : ℝ) ^ (20 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hmeps2 20)
        calc 16 * (r_g : ℝ) ≤ (16 * 31201 : ℝ) * paperLog ((m : ℝ) / ε) := by nlinarith [hrg_le]
          _ ≤ (16 * 31201 : ℝ) * (2 * ((m : ℝ) / ε)) := by gcongr
          _ = (32 * 31201 : ℝ) * ((m : ℝ) / ε) := by ring
          _ ≤ ((m : ℝ) / ε) ^ (20 : ℕ) * ((m : ℝ) / ε) := by gcongr
          _ = ((m : ℝ) / ε) ^ (21 : ℕ) := by ring
      have hX_le : (X : ℝ) ≤ ((m : ℝ) / ε) ^ (29 : ℕ) := by exact_mod_cast hX_poly
      calc 16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ) = (J : ℝ) * (16 * (r_g : ℝ)) * (X : ℝ) := by ring
        _ ≤ ((m : ℝ) / ε) ^ (15 : ℕ) * ((m : ℝ) / ε) ^ (21 : ℕ) * ((m : ℝ) / ε) ^ (29 : ℕ) := by gcongr
        _ = ((m : ℝ) / ε) ^ (65 : ℕ) := by ring
    have harg1 : (1 : ℝ) ≤ 16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ) := by
      have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast Nat.pow_pos (a := 2) (n := q_J) (by norm_num)
      have hr1 : (1 : ℝ) ≤ (r_g : ℝ) := by exact_mod_cast le_max_left 1 _
      have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.pow_pos (a := 2) (n := xExp) (by norm_num)
      exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hJ1) hr1) hX1
    have hlog := Real.logb_le_logb_of_le one_lt_two (by linarith only [harg1]) harg
    rw [Real.logb_pow] at hlog
    have hceil := (Nat.ceil_lt_add_one
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.logb_nonneg one_lt_two harg1))).le
    linarith only [hceil, hlog, hlog2_le, hPL_ge1]
  have hpg_le : (p_g : ℝ) ≤ 380 * L_gate :=
    sweep_asymp_pg_bound m n K X J q_D D r_g m_tay len Ξ ε hm hε0 hmeps2
      (by rw [hK_eq]; exact hK_poly) hX_poly (Nat.pow_pos (by norm_num)) (Nat.pow_pos (by norm_num))
      hlen_le_Ξ hΞ1_nat hD_le hqD_le hJ_ge.2 hrg_le hmtay_le
  exact ⟨hkExp_le, hxExp_le, hqM_le, h2qM_le, hD_le, hqD_le, hJ_ge, h2qb_le, hrg_le, hmtay_le, hpg_le⟩

lemma sweep_asymp_gate_bound
    (fsk : FiniteSynthSpec) (m n a_w q_M q_b J K q_D D r_g m_tay p_g b_acc c_acc len Ξ wIdxLen wCohLen : ℕ)
    (L_gate : ℝ)
    (hL1 : 1 ≤ L_gate) (hΞ1 : (1 : ℝ) ≤ (Ξ : ℝ)) (hsqrtK1 : (1 : ℝ) ≤ Real.sqrt (K : ℝ))
    (hlen_le_Ξ : len ≤ Ξ) (haw_le_Ξ : a_w ≤ Ξ) (hΞ_ge_2m : 2 * m ≤ Ξ) (hp_g1 : 1 ≤ p_g)
    (hD_eq : D = 2 ^ q_D)
    (hqM_le : (q_M : ℝ) ≤ 2 * L_gate)
    (h2qM_le : ((2 ^ q_M : ℕ) : ℝ) ≤ 2 * (m : ℝ))
    (hqb_le : (q_b : ℝ) ≤ 29 * L_gate)
    (hD_le : (D : ℝ) ≤ 7800 * Real.sqrt (K : ℝ) * L_gate)
    (hqD_le : (q_D : ℝ) ≤ 40 * L_gate)
    (hJ_le : (J : ℝ) ≤ Real.sqrt (K : ℝ))
    (h2qb_le : ((2 ^ q_b : ℕ) : ℝ) ≤ 2 * Real.sqrt (K : ℝ))
    (hrg_le : (r_g : ℝ) ≤ 31201 * L_gate)
    (hmtay_le : (m_tay : ℝ) ≤ 150 * L_gate)
    (hpg_le : (p_g : ℝ) ≤ 380 * L_gate)
    (hb_L : (b_acc : ℝ) ≤ 29 * (c_acc : ℝ) * L_gate)
    (hw_len : wIdxLen ≤
      (q_D ^ 2 * fsk.gateCount 2 p_g + 3 * q_D) +
      J * (r_g * (3 * (m_tay * ((len * ctrl1CliffordTGateCount fsk p_g + 34 * (2 ^ q_b - 1) * (n + 1) + 98 * q_D + 2 * q_b + 29) +
            120 * h7QLen m_tay + 108 * idxAncWidth q_M q_b q_D a_w + 31 * counterBits m_tay + 28) +
          2 * (2 ^ h7QLen m_tay * (fsk.gateCount 2 p_g + 108 * h7QLen m_tay + 12)) +
          54 * h7QLen m_tay + 8) + 2 * (108 * h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a_w) + 16))) +
      D * (fsk.gateCount 2 p_g + 108 * q_D + 12))
    (hcoh_len : wCohLen ≤ 2 * wIdxLen + (2 * q_M + 2 * b_acc + 2 ^ q_M * 2 ^ q_D * (108 * (q_M + q_D) + 120 * b_acc + 96))) :
    (wIdxLen : ℝ) ≤
      (2 : ℝ) ^ (42 : ℕ) * max 1 fsk.constC * (1520 : ℝ) ^ fsk.polyDeg *
        ((K : ℝ) * ((n + 1 : ℕ) : ℝ) + Real.sqrt (K : ℝ) * (Ξ : ℝ)) *
        L_gate ^ (fsk.polyDeg + 3) ∧
    (wCohLen : ℝ) ≤
      (2 : ℝ) ^ (44 : ℕ) * max 1 fsk.constC * ((c_acc + 1 : ℕ) : ℝ) * (1520 : ℝ) ^ fsk.polyDeg *
        ((K : ℝ) * ((n + 1 : ℕ) : ℝ) + Real.sqrt (K : ℝ) * (Ξ : ℝ)) *
        L_gate ^ (fsk.polyDeg + 3) := by
  have hC1 : (1 : ℝ) ≤ max 1 fsk.constC := le_max_left _ _
  have hgc2 : (fsk.gateCount 2 p_g : ℝ) ≤ max 1 fsk.constC * (1520 : ℝ) ^ fsk.polyDeg * L_gate ^ fsk.polyDeg := by
    have h1 := fsk.gateCount_poly 2 p_g hp_g1
    have h2 : ((2 : ℝ) ^ (2 : ℕ)) ^ fsk.polyDeg * (p_g : ℝ) ^ fsk.polyDeg ≤
        (1520 : ℝ) ^ fsk.polyDeg * L_gate ^ fsk.polyDeg := by
      rw [← mul_pow, ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      calc (2 : ℝ) ^ (2 : ℕ) * (p_g : ℝ) ≤ 4 * (380 * L_gate) := by linarith only [hpg_le]
        _ = 1520 * L_gate := by ring
    calc (fsk.gateCount 2 p_g : ℝ) ≤ fsk.constC * ((2 : ℝ) ^ (2 : ℕ)) ^ fsk.polyDeg * (p_g : ℝ) ^ fsk.polyDeg := h1
      _ ≤ max 1 fsk.constC * (((2 : ℝ) ^ (2 : ℕ)) ^ fsk.polyDeg * (p_g : ℝ) ^ fsk.polyDeg) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ ≤ max 1 fsk.constC * ((1520 : ℝ) ^ fsk.polyDeg * L_gate ^ fsk.polyDeg) := by gcongr
      _ = max 1 fsk.constC * (1520 : ℝ) ^ fsk.polyDeg * L_gate ^ fsk.polyDeg := by ring
  set F : ℝ := max 1 fsk.constC * (1520 : ℝ) ^ fsk.polyDeg * L_gate ^ fsk.polyDeg
  have hF1 : (1 : ℝ) ≤ F :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hC1 (one_le_pow₀ (by norm_num)))
      (one_le_pow₀ hL1)
  have hctrl1_le : (ctrl1CliffordTGateCount fsk p_g : ℝ) ≤ 15 * F := by
    dsimp only [ctrl1CliffordTGateCount]; rw [Nat.cast_max]; push_cast
    exact max_le (by linarith only [hF1]) (by linarith only [hgc2, hF1])
  have hidxAnc_le : (idxAncWidth q_M q_b q_D a_w : ℝ) ≤ (Ξ : ℝ) + 200 * L_gate := by
    unfold idxAncWidth ccAncWidth; push_cast
    have haw : (a_w : ℝ) ≤ (Ξ : ℝ) := by exact_mod_cast haw_le_Ξ
    linarith only [haw, hqM_le, hqb_le, hqD_le, hL1]
  have hh7q_le : (h7QLen m_tay : ℝ) ≤ 152 * L_gate := by
    unfold h7QLen
    have h1 : (Nat.clog 2 (m_tay + 2) : ℝ) ≤ (m_tay : ℝ) + 2 := by
      exact_mod_cast (Nat.clog_le_iff_le_pow one_lt_two).mpr (Nat.lt_two_pow_self.le)
    linarith only [h1, hmtay_le, hL1]
  have hh7pow_le : ((2 ^ h7QLen m_tay : ℕ) : ℝ) ≤ 304 * L_gate := by
    have h1 : ((2 ^ h7QLen m_tay : ℕ) : ℝ) ≤ 2 * ((m_tay : ℝ) + 2) := by exact_mod_cast h7QLen_pow_le m_tay
    linarith only [h1, hmtay_le, hL1]
  have hcnt_le : (counterBits m_tay : ℝ) ≤ 152 * L_gate := by
    unfold counterBits
    have h1 : (Nat.clog 2 (m_tay + 1) : ℝ) ≤ (m_tay : ℝ) + 1 := by
      exact_mod_cast (Nat.clog_le_iff_le_pow one_lt_two).mpr (Nat.lt_two_pow_self.le)
    linarith only [h1, hmtay_le, hL1]
  have hcore_le : (h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a_w) : ℝ) ≤ 2 * (Ξ : ℝ) + 1400 * L_gate := by
    unfold h7CoreAncCount h6WorkQubits; push_cast
    linarith only [hidxAnc_le, hh7q_le, hcnt_le, hL1]
  set S_scale : ℝ := (K : ℝ) * ((n + 1 : ℕ) : ℝ) + Real.sqrt (K : ℝ) * (Ξ : ℝ)
  have hS_ge_Ξ : Real.sqrt (K : ℝ) * (Ξ : ℝ) ≤ S_scale := by
    dsimp only [S_scale]; linarith only [show (0 : ℝ) ≤ (K : ℝ) * ((n + 1 : ℕ) : ℝ) by positivity]
  have hS_ge_Kn : (K : ℝ) * ((n + 1 : ℕ) : ℝ) ≤ S_scale := by
    dsimp only [S_scale]; linarith only [show (0 : ℝ) ≤ Real.sqrt (K : ℝ) * (Ξ : ℝ) by positivity]
  have hS_ge1 : (1 : ℝ) ≤ S_scale := (one_le_mul_of_one_le_of_one_le hsqrtK1 hΞ1).trans hS_ge_Ξ
  have hL2 : L_gate ≤ L_gate ^ (2 : ℕ) := by nlinarith only [hL1]
  have hL3 : L_gate ^ (2 : ℕ) ≤ L_gate ^ (3 : ℕ) := by nlinarith only [hL1]
  have hFL3 : F * L_gate ^ (3 : ℕ) = max 1 fsk.constC * (1520 : ℝ) ^ fsk.polyDeg * L_gate ^ (fsk.polyDeg + 3) := by
    dsimp only [F]; rw [pow_add]; ring
  set G_cc : ℕ := len * ctrl1CliffordTGateCount fsk p_g + 34 * (2 ^ q_b - 1) * (n + 1) + 98 * q_D + 2 * q_b + 29
  have hw_idx_R : (wIdxLen : ℝ) ≤ (2 : ℝ) ^ (42 : ℕ) * F * S_scale * L_gate ^ (3 : ℕ) := by
    have hqft_R : ((q_D ^ 2 * fsk.gateCount 2 p_g + 3 * q_D : ℕ) : ℝ) ≤ 1720 * F * L_gate ^ (2 : ℕ) := by
      push_cast
      have h1 : (q_D : ℝ) ^ 2 * (fsk.gateCount 2 p_g : ℝ) ≤ (40 * L_gate) ^ 2 * F :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hqD_le 2) hgc2 (by positivity) (by positivity)
      have h2 : 3 * (q_D : ℝ) ≤ 120 * F * L_gate ^ (2 : ℕ) := by nlinarith only [hqD_le, hF1, hL2, hL1]
      nlinarith only [h1, h2]
    have hD_term : ((D * (fsk.gateCount 2 p_g + 108 * q_D + 12) : ℕ) : ℝ) ≤ 35000000 * F * S_scale * L_gate ^ (2 : ℕ) := by
      push_cast
      have h1 : (D : ℝ) ≤ 7800 * S_scale * L_gate := by
        have h2' : Real.sqrt (K : ℝ) ≤ S_scale := (le_mul_of_one_le_right (by positivity) hΞ1).trans hS_ge_Ξ
        nlinarith only [hD_le, h2', hL1]
      have h2 : (fsk.gateCount 2 p_g : ℝ) + 108 * (q_D : ℝ) + 12 ≤ 4400 * F * L_gate := by
        nlinarith only [hgc2, hqD_le, hF1, hL1]
      calc (D : ℝ) * ((fsk.gateCount 2 p_g : ℝ) + 108 * (q_D : ℝ) + 12)
          ≤ (7800 * S_scale * L_gate) * (4400 * F * L_gate) := by gcongr
        _ = 34320000 * F * S_scale * L_gate ^ (2 : ℕ) := by ring
        _ ≤ 35000000 * F * S_scale * L_gate ^ (2 : ℕ) := by nlinarith only [show (0 : ℝ) ≤ F * S_scale * L_gate ^ (2 : ℕ) by positivity]
    have hGcc_le : (G_cc : ℝ) ≤ 15 * F * (Ξ : ℝ) + 68 * Real.sqrt (K : ℝ) * ((n + 1 : ℕ) : ℝ) + 4020 * L_gate := by
      dsimp only [G_cc]; push_cast
      have hlenR : (len : ℝ) ≤ (Ξ : ℝ) := by exact_mod_cast hlen_le_Ξ
      have h1 : (len : ℝ) * (ctrl1CliffordTGateCount fsk p_g : ℝ) ≤ 15 * F * (Ξ : ℝ) := by
        calc (len : ℝ) * (ctrl1CliffordTGateCount fsk p_g : ℝ) ≤ (Ξ : ℝ) * (15 * F) := by gcongr
          _ = 15 * F * (Ξ : ℝ) := by ring
      have h2 : 34 * (((2 ^ q_b - 1 : ℕ) : ℝ)) * ((n : ℝ) + 1) ≤ 68 * Real.sqrt (K : ℝ) * ((n : ℝ) + 1) := by
        have hsub : ((2 ^ q_b - 1 : ℕ) : ℝ) ≤ ((2 ^ q_b : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
        have hle : ((2 ^ q_b - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (K : ℝ) := hsub.trans h2qb_le
        nlinarith only [hle, show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity]
      linarith only [h1, h2, hqD_le, hqb_le, hL1]
    have hJ_term : (J : ℝ) * ((r_g : ℝ) * (3 * ((m_tay : ℝ) * ((G_cc : ℝ) + 120 * (h7QLen m_tay : ℝ) +
          108 * (idxAncWidth q_M q_b q_D a_w : ℝ) + 31 * (counterBits m_tay : ℝ) + 28) +
        2 * (((2 ^ h7QLen m_tay : ℕ) : ℝ) * ((fsk.gateCount 2 p_g : ℝ) + 108 * (h7QLen m_tay : ℝ) + 12)) +
        54 * (h7QLen m_tay : ℝ) + 8) + 2 * (108 * (h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a_w) : ℝ) + 16))) ≤
        (2 : ℝ) ^ (41 : ℕ) * F * S_scale * L_gate ^ (3 : ℕ) := by
      have hbody : (G_cc : ℝ) + 120 * (h7QLen m_tay : ℝ) + 108 * (idxAncWidth q_M q_b q_D a_w : ℝ) +
            31 * (counterBits m_tay : ℝ) + 28 ≤
          (123 * (Ξ : ℝ) + 68 * Real.sqrt (K : ℝ) * ((n + 1 : ℕ) : ℝ) + 49000 * L_gate) * F := by
        have hxF : (Ξ : ℝ) ≤ (Ξ : ℝ) * F := le_mul_of_one_le_right (by positivity) hF1
        have hkF : Real.sqrt (K : ℝ) * ((n + 1 : ℕ) : ℝ) ≤ Real.sqrt (K : ℝ) * ((n + 1 : ℕ) : ℝ) * F :=
          le_mul_of_one_le_right (by positivity) hF1
        have hLF : L_gate ≤ L_gate * F := le_mul_of_one_le_right (by positivity) hF1
        linarith only [hGcc_le, hh7q_le, hidxAnc_le, hcnt_le, hL1, hxF, hkF, hLF]
      have hmt_body : (m_tay : ℝ) * ((G_cc : ℝ) + 120 * (h7QLen m_tay : ℝ) + 108 * (idxAncWidth q_M q_b q_D a_w : ℝ) +
            31 * (counterBits m_tay : ℝ) + 28) ≤
          150 * L_gate * ((123 * (Ξ : ℝ) + 68 * Real.sqrt (K : ℝ) * ((n + 1 : ℕ) : ℝ) + 49000 * L_gate) * F) :=
        mul_le_mul hmtay_le hbody (by positivity) (by positivity)
      have h2h7 : 2 * (((2 ^ h7QLen m_tay : ℕ) : ℝ) * ((fsk.gateCount 2 p_g : ℝ) + 108 * (h7QLen m_tay : ℝ) + 12)) ≤
          10000000 * F * L_gate ^ (2 : ℕ) := by
        have h1 : (fsk.gateCount 2 p_g : ℝ) + 108 * (h7QLen m_tay : ℝ) + 12 ≤ 16430 * F * L_gate := by
          nlinarith only [hgc2, hh7q_le, hF1, hL1]
        calc 2 * (((2 ^ h7QLen m_tay : ℕ) : ℝ) * ((fsk.gateCount 2 p_g : ℝ) + 108 * (h7QLen m_tay : ℝ) + 12))
            ≤ 2 * ((304 * L_gate) * (16430 * F * L_gate)) := by gcongr
          _ = 9989440 * F * L_gate ^ (2 : ℕ) := by ring
          _ ≤ 10000000 * F * L_gate ^ (2 : ℕ) := by nlinarith only [show (0 : ℝ) ≤ F * L_gate ^ (2 : ℕ) by positivity]
      have hJ_S : (J : ℝ) ≤ S_scale := (hJ_le.trans (le_mul_of_one_le_right (by positivity) hΞ1)).trans hS_ge_Ξ
      have hJ_Ξ : (J : ℝ) * (Ξ : ℝ) ≤ S_scale := (mul_le_mul_of_nonneg_right hJ_le (by positivity)).trans hS_ge_Ξ
      have hJ_mul : (J : ℝ) * (123 * (Ξ : ℝ) + 68 * Real.sqrt (K : ℝ) * ((n + 1 : ℕ) : ℝ) + 49000 * L_gate) ≤
          49200 * S_scale * L_gate := by
        have h2 : (J : ℝ) * (Real.sqrt (K : ℝ) * ((n + 1 : ℕ) : ℝ)) ≤ S_scale := by
          calc (J : ℝ) * (Real.sqrt (K : ℝ) * ((n + 1 : ℕ) : ℝ))
              ≤ Real.sqrt (K : ℝ) * (Real.sqrt (K : ℝ) * ((n + 1 : ℕ) : ℝ)) := by gcongr
            _ = (Real.sqrt (K : ℝ)) ^ 2 * ((n + 1 : ℕ) : ℝ) := by ring
            _ = (K : ℝ) * ((n + 1 : ℕ) : ℝ) := by rw [Real.sq_sqrt (by positivity)]
            _ ≤ S_scale := hS_ge_Kn
        nlinarith only [hJ_Ξ, h2, hJ_S, hL1, hS_ge1]
      have hinner_tot : (J : ℝ) * (3 * ((m_tay : ℝ) * ((G_cc : ℝ) + 120 * (h7QLen m_tay : ℝ) +
            108 * (idxAncWidth q_M q_b q_D a_w : ℝ) + 31 * (counterBits m_tay : ℝ) + 28) +
          2 * (((2 ^ h7QLen m_tay : ℕ) : ℝ) * ((fsk.gateCount 2 p_g : ℝ) + 108 * (h7QLen m_tay : ℝ) + 12)) +
          54 * (h7QLen m_tay : ℝ) + 8) + 2 * (108 * (h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a_w) : ℝ) + 16)) ≤
          53000000 * F * S_scale * L_gate ^ (2 : ℕ) := by
        have hpart1 : (J : ℝ) * (3 * (m_tay : ℝ) * ((G_cc : ℝ) + 120 * (h7QLen m_tay : ℝ) +
            108 * (idxAncWidth q_M q_b q_D a_w : ℝ) + 31 * (counterBits m_tay : ℝ) + 28)) ≤
            22140000 * F * S_scale * L_gate ^ (2 : ℕ) := by
          calc _ = 3 * ((J : ℝ) * ((m_tay : ℝ) * ((G_cc : ℝ) + 120 * (h7QLen m_tay : ℝ) +
                  108 * (idxAncWidth q_M q_b q_D a_w : ℝ) + 31 * (counterBits m_tay : ℝ) + 28))) := by ring
            _ ≤ 3 * ((J : ℝ) * (150 * L_gate * ((123 * (Ξ : ℝ) + 68 * Real.sqrt (K : ℝ) * ((n + 1 : ℕ) : ℝ) + 49000 * L_gate) * F))) := by
                gcongr
            _ = 450 * L_gate * F * ((J : ℝ) * (123 * (Ξ : ℝ) + 68 * Real.sqrt (K : ℝ) * ((n + 1 : ℕ) : ℝ) + 49000 * L_gate)) := by ring
            _ ≤ 450 * L_gate * F * (49200 * S_scale * L_gate) := by gcongr
            _ = 22140000 * F * S_scale * L_gate ^ (2 : ℕ) := by ring
        have hpart2 : (J : ℝ) * (3 * (2 * (((2 ^ h7QLen m_tay : ℕ) : ℝ) * ((fsk.gateCount 2 p_g : ℝ) + 108 * (h7QLen m_tay : ℝ) + 12)) +
              54 * (h7QLen m_tay : ℝ) + 8) + 2 * (108 * (h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a_w) : ℝ) + 16)) ≤
            30330000 * F * S_scale * L_gate ^ (2 : ℕ) := by
          have h54 : (J : ℝ) * (3 * (54 * (h7QLen m_tay : ℝ) + 8) + 2 * (108 * (h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a_w) : ℝ) + 16)) ≤
              330000 * F * S_scale * L_gate ^ (2 : ℕ) := by
            have hlin : (J : ℝ) * (3 * (54 * (152 * L_gate) + 8) + 2 * (108 * (2 * (Ξ : ℝ) + 1400 * L_gate) + 16)) ≤
                330000 * S_scale * L_gate := by
              calc _ = 432 * ((J : ℝ) * (Ξ : ℝ)) + (327024 * L_gate + 56) * (J : ℝ) := by ring
                _ ≤ 432 * S_scale + (327024 * L_gate + 56) * S_scale := by gcongr
                _ ≤ 330000 * S_scale * L_gate := by nlinarith only [hL1, hS_ge1]
            have hmono : (J : ℝ) * (3 * (54 * (h7QLen m_tay : ℝ) + 8) + 2 * (108 * (h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a_w) : ℝ) + 16)) ≤
                (J : ℝ) * (3 * (54 * (152 * L_gate) + 8) + 2 * (108 * (2 * (Ξ : ℝ) + 1400 * L_gate) + 16)) := by
              gcongr
            calc _ ≤ 330000 * S_scale * L_gate := hmono.trans hlin
              _ = 330000 * 1 * S_scale * L_gate := by ring
              _ ≤ 330000 * F * S_scale * L_gate ^ (2 : ℕ) := by gcongr
          have h32 : (J : ℝ) * (3 * (2 * (((2 ^ h7QLen m_tay : ℕ) : ℝ) * ((fsk.gateCount 2 p_g : ℝ) + 108 * (h7QLen m_tay : ℝ) + 12)))) ≤
              30000000 * F * S_scale * L_gate ^ (2 : ℕ) := by
            have hmul := mul_le_mul hJ_S (mul_le_mul_of_nonneg_left h2h7 (by norm_num : (0 : ℝ) ≤ 3)) (by positivity) (by positivity)
            linarith only [hmul]
          have hrew : (J : ℝ) * (3 * (2 * (((2 ^ h7QLen m_tay : ℕ) : ℝ) * ((fsk.gateCount 2 p_g : ℝ) + 108 * (h7QLen m_tay : ℝ) + 12)) +
                54 * (h7QLen m_tay : ℝ) + 8) + 2 * (108 * (h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a_w) : ℝ) + 16)) =
              (J : ℝ) * (3 * (2 * (((2 ^ h7QLen m_tay : ℕ) : ℝ) * ((fsk.gateCount 2 p_g : ℝ) + 108 * (h7QLen m_tay : ℝ) + 12)))) +
              (J : ℝ) * (3 * (54 * (h7QLen m_tay : ℝ) + 8) + 2 * (108 * (h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a_w) : ℝ) + 16)) := by ring
          linarith only [h32, h54, hrew, show (0 : ℝ) ≤ F * S_scale * L_gate ^ (2 : ℕ) by positivity]
        have hsplit : (J : ℝ) * (3 * ((m_tay : ℝ) * ((G_cc : ℝ) + 120 * (h7QLen m_tay : ℝ) +
              108 * (idxAncWidth q_M q_b q_D a_w : ℝ) + 31 * (counterBits m_tay : ℝ) + 28) +
            2 * (((2 ^ h7QLen m_tay : ℕ) : ℝ) * ((fsk.gateCount 2 p_g : ℝ) + 108 * (h7QLen m_tay : ℝ) + 12)) +
            54 * (h7QLen m_tay : ℝ) + 8) + 2 * (108 * (h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a_w) : ℝ) + 16)) =
          (J : ℝ) * (3 * (m_tay : ℝ) * ((G_cc : ℝ) + 120 * (h7QLen m_tay : ℝ) +
              108 * (idxAncWidth q_M q_b q_D a_w : ℝ) + 31 * (counterBits m_tay : ℝ) + 28)) +
          (J : ℝ) * (3 * (2 * (((2 ^ h7QLen m_tay : ℕ) : ℝ) * ((fsk.gateCount 2 p_g : ℝ) + 108 * (h7QLen m_tay : ℝ) + 12)) +
              54 * (h7QLen m_tay : ℝ) + 8) + 2 * (108 * (h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a_w) : ℝ) + 16)) := by ring
        linarith only [hpart1, hpart2, hsplit, show (0 : ℝ) ≤ F * S_scale * L_gate ^ (2 : ℕ) by positivity]
      calc _ = (r_g : ℝ) * ((J : ℝ) * (3 * ((m_tay : ℝ) * ((G_cc : ℝ) + 120 * (h7QLen m_tay : ℝ) +
                108 * (idxAncWidth q_M q_b q_D a_w : ℝ) + 31 * (counterBits m_tay : ℝ) + 28) +
              2 * (((2 ^ h7QLen m_tay : ℕ) : ℝ) * ((fsk.gateCount 2 p_g : ℝ) + 108 * (h7QLen m_tay : ℝ) + 12)) +
              54 * (h7QLen m_tay : ℝ) + 8) + 2 * (108 * (h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a_w) : ℝ) + 16))) := by ring
        _ ≤ (31201 * L_gate) * (53000000 * F * S_scale * L_gate ^ (2 : ℕ)) := by gcongr
        _ ≤ (2 : ℝ) ^ (41 : ℕ) * F * S_scale * L_gate ^ (3 : ℕ) := by
            have hnum : (31201 * 53000000 : ℝ) ≤ (2 : ℝ) ^ (41 : ℕ) := by norm_num
            nlinarith only [hnum, show (0 : ℝ) ≤ F * S_scale * L_gate ^ (3 : ℕ) by positivity]
    have hw_cast : (wIdxLen : ℝ) ≤ ((q_D ^ 2 * fsk.gateCount 2 p_g + 3 * q_D : ℕ) : ℝ) +
        (J : ℝ) * ((r_g : ℝ) * (3 * ((m_tay : ℝ) * ((G_cc : ℝ) + 120 * (h7QLen m_tay : ℝ) +
            108 * (idxAncWidth q_M q_b q_D a_w : ℝ) + 31 * (counterBits m_tay : ℝ) + 28) +
          2 * (((2 ^ h7QLen m_tay : ℕ) : ℝ) * ((fsk.gateCount 2 p_g : ℝ) + 108 * (h7QLen m_tay : ℝ) + 12)) +
          54 * (h7QLen m_tay : ℝ) + 8) + 2 * (108 * (h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a_w) : ℝ) + 16))) +
        ((D * (fsk.gateCount 2 p_g + 108 * q_D + 12) : ℕ) : ℝ) := by
      exact_mod_cast hw_len
    have hFL23 : F * S_scale * L_gate ^ (2 : ℕ) ≤ F * S_scale * L_gate ^ (3 : ℕ) := by
      nlinarith only [hL3, show (0 : ℝ) ≤ F * S_scale by positivity]
    have hFL23' : F * L_gate ^ (2 : ℕ) ≤ F * S_scale * L_gate ^ (3 : ℕ) := by
      nlinarith only [hFL23, hS_ge1, show (0 : ℝ) ≤ F * L_gate ^ (2 : ℕ) by positivity]
    have hpow42 : (2 : ℝ) ^ (41 : ℕ) + 35000000 + 1720 ≤ (2 : ℝ) ^ (42 : ℕ) := by norm_num
    nlinarith only [hw_cast, hqft_R, hJ_term, hD_term, hFL23, hFL23', hpow42, show (0 : ℝ) ≤ F * S_scale * L_gate ^ (3 : ℕ) by positivity]
  constructor
  · refine hw_idx_R.trans_eq ?_
    linear_combination (2 : ℝ) ^ (42 : ℕ) * S_scale * hFL3
  have htab_R : ((2 * q_M + 2 * b_acc + 2 ^ q_M * 2 ^ q_D * (108 * (q_M + q_D) + 120 * b_acc + 96) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (43 : ℕ) * ((c_acc + 1 : ℕ) : ℝ) * F * S_scale * L_gate ^ (3 : ℕ) := by
    have h2qM_Ξ : ((2 ^ q_M : ℕ) : ℝ) ≤ (Ξ : ℝ) := h2qM_le.trans (by exact_mod_cast hΞ_ge_2m)
    have h2qM_D : ((2 ^ q_M : ℕ) : ℝ) * ((2 ^ q_D : ℕ) : ℝ) ≤ 7800 * S_scale * L_gate := by
      rw [← hD_eq]
      calc ((2 ^ q_M : ℕ) : ℝ) * (D : ℝ) ≤ (Ξ : ℝ) * (7800 * Real.sqrt (K : ℝ) * L_gate) :=
              mul_le_mul h2qM_Ξ hD_le (by positivity) (by positivity)
        _ = 7800 * (Real.sqrt (K : ℝ) * (Ξ : ℝ)) * L_gate := by ring
        _ ≤ 7800 * S_scale * L_gate := by gcongr
    have hfac : 108 * ((q_M : ℝ) + (q_D : ℝ)) + 120 * (b_acc : ℝ) + 96 ≤ 5000 * ((c_acc : ℝ) + 1) * L_gate := by
      nlinarith only [hqM_le, hqD_le, hb_L, hL1, show (0 : ℝ) ≤ (c_acc : ℝ) by positivity]
    have hprod : ((2 ^ q_M : ℕ) : ℝ) * ((2 ^ q_D : ℕ) : ℝ) * (108 * ((q_M : ℝ) + (q_D : ℝ)) + 120 * (b_acc : ℝ) + 96) ≤
        39000000 * ((c_acc : ℝ) + 1) * S_scale * L_gate ^ (2 : ℕ) := by
      calc _ ≤ (7800 * S_scale * L_gate) * (5000 * ((c_acc : ℝ) + 1) * L_gate) := by gcongr
        _ = 39000000 * ((c_acc : ℝ) + 1) * S_scale * L_gate ^ (2 : ℕ) := by ring
    have hlin : 2 * (q_M : ℝ) + 2 * (b_acc : ℝ) ≤ 100 * ((c_acc : ℝ) + 1) * S_scale * L_gate ^ (2 : ℕ) := by
      have h1 : 2 * (q_M : ℝ) + 2 * (b_acc : ℝ) ≤ 100 * ((c_acc : ℝ) + 1) * L_gate := by
        nlinarith only [hqM_le, hb_L, hL1, show (0 : ℝ) ≤ (c_acc : ℝ) by positivity]
      calc 2 * (q_M : ℝ) + 2 * (b_acc : ℝ) ≤ 100 * ((c_acc : ℝ) + 1) * 1 * L_gate := by linarith only [h1]
        _ ≤ 100 * ((c_acc : ℝ) + 1) * S_scale * L_gate ^ (2 : ℕ) := by gcongr
    have hnum : (39000100 : ℝ) ≤ (2 : ℝ) ^ (43 : ℕ) := by norm_num
    have hcF : ((c_acc : ℝ) + 1) * S_scale * L_gate ^ (2 : ℕ) ≤ ((c_acc : ℝ) + 1) * F * S_scale * L_gate ^ (3 : ℕ) := by
      have h1 : S_scale * L_gate ^ (2 : ℕ) ≤ F * S_scale * L_gate ^ (3 : ℕ) := by
        calc S_scale * L_gate ^ (2 : ℕ) = 1 * S_scale * L_gate ^ (2 : ℕ) := by ring
          _ ≤ F * S_scale * L_gate ^ (3 : ℕ) := by gcongr
      calc ((c_acc : ℝ) + 1) * S_scale * L_gate ^ (2 : ℕ) = ((c_acc : ℝ) + 1) * (S_scale * L_gate ^ (2 : ℕ)) := by ring
        _ ≤ ((c_acc : ℝ) + 1) * (F * S_scale * L_gate ^ (3 : ℕ)) := by gcongr
        _ = ((c_acc : ℝ) + 1) * F * S_scale * L_gate ^ (3 : ℕ) := by ring
    push_cast at hprod ⊢
    nlinarith only [hprod, hlin, hnum, hcF, show (0 : ℝ) ≤ ((c_acc : ℝ) + 1) * F * S_scale * L_gate ^ (3 : ℕ) by positivity]
  have hcoh_cast : (wCohLen : ℝ) ≤ 2 * (wIdxLen : ℝ) +
      ((2 * q_M + 2 * b_acc + 2 ^ q_M * 2 ^ q_D * (108 * (q_M + q_D) + 120 * b_acc + 96) : ℕ) : ℝ) := by
    exact_mod_cast hcoh_len
  have hc1 : (1 : ℝ) ≤ ((c_acc + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ c_acc + 1 by omega)
  have h2w : 2 * (wIdxLen : ℝ) ≤ (2 : ℝ) ^ (43 : ℕ) * ((c_acc + 1 : ℕ) : ℝ) * F * S_scale * L_gate ^ (3 : ℕ) := by
    have h1 : 2 * (wIdxLen : ℝ) ≤ (2 : ℝ) ^ (43 : ℕ) * F * S_scale * L_gate ^ (3 : ℕ) := by
      have heq : 2 * (2 : ℝ) ^ (42 : ℕ) = (2 : ℝ) ^ (43 : ℕ) := by norm_num
      nlinarith only [hw_idx_R, heq]
    calc 2 * (wIdxLen : ℝ) ≤ (2 : ℝ) ^ (43 : ℕ) * 1 * F * S_scale * L_gate ^ (3 : ℕ) := by linarith only [h1]
      _ ≤ (2 : ℝ) ^ (43 : ℕ) * ((c_acc + 1 : ℕ) : ℝ) * F * S_scale * L_gate ^ (3 : ℕ) := by gcongr
  have hpow44 : (2 : ℝ) ^ (43 : ℕ) + (2 : ℝ) ^ (43 : ℕ) ≤ (2 : ℝ) ^ (44 : ℕ) := by norm_num
  calc (wCohLen : ℝ)
      ≤ ((2 : ℝ) ^ (43 : ℕ) + (2 : ℝ) ^ (43 : ℕ)) * ((c_acc + 1 : ℕ) : ℝ) * F * S_scale * L_gate ^ (3 : ℕ) := by
        linarith only [hcoh_cast, h2w, htab_R]
    _ ≤ (2 : ℝ) ^ (44 : ℕ) * ((c_acc + 1 : ℕ) : ℝ) * F * S_scale * L_gate ^ (3 : ℕ) := by gcongr
    _ = (2 : ℝ) ^ (44 : ℕ) * max 1 fsk.constC * ((c_acc + 1 : ℕ) : ℝ) * (1520 : ℝ) ^ fsk.polyDeg *
          S_scale * L_gate ^ (fsk.polyDeg + 3) := by
        have := hFL3; linear_combination (2 : ℝ) ^ (44 : ℕ) * ((c_acc + 1 : ℕ) : ℝ) * S_scale * this

/-- **Asymptotic Shared-Suffix Coherent Effect Gate & Ancilla Bound (`lem_sweep_coherent_indexed_effect_asymptotic`):**
    Proves directly on the ACTUAL executed coherent shared-suffix effect word `w_coh`
    (with `Ξ := (singleSweepFlagCircuitWord G_circ gap Q).length + a_w`) that:
    - `(w_coh.length : ℝ) ≤ Õ(K (n + 1) + √K Ξ)` (**literally replacing `m S` with `Ξ`!**),
    - Total clean ancilla width `≤ 75 * (a_w + (454 + 2 c_acc) * paperLog (m / ε))` (`= O(a_w + log(m / ε))`)! -/
theorem lem_sweep_coherent_indexed_effect_asymptotic {R m n a_w : ℕ} {ε : ℝ}
    (fsk : FiniteSynthSpec) (kExp xExp b_acc c_acc : ℕ)
    (hm : 1 ≤ m) (hk1 : 1 ≤ kExp) (hx1 : 1 ≤ xExp) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hmeps2 : 2 ≤ (m : ℝ) / ε)
    (hK_poly : ((2 ^ kExp : ℕ) : ℝ) ≤ ((m : ℝ) / ε) ^ (29 : ℕ))
    (hX_poly : ((2 ^ xExp : ℕ) : ℝ) ≤ ((m : ℝ) / ε) ^ (29 : ℕ))
    (hb_acc : b_acc ≤ c_acc * xExp)
    (G_circ : Fin R → List (CliffordTGate (n + a_w)))
    (G_mat : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hG_u : ∀ r : Fin R, G_mat r ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (hG_impl : ∀ r : Fin R, LayerImplementsUnitary (G_circ r) (G_mat r))
    (gap : Fin m → Fin R) (Q : Fin m → PauliString n) :
    let q_M : ℕ := Nat.clog 2 m
    let hqM : m ≤ 2 ^ q_M := Nat.le_pow_clog (by norm_num) m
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
    let len : ℕ := (singleSweepFlagCircuitWord G_circ gap Q).length
    let Ξ : ℕ := len + a_w
    let p_g : ℕ := max 1 ⌈Real.logb 2 (4 * (X : ℝ) *
      (((q_D ^ 2 + D : ℕ) : ℝ) +
        3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * (len : ℝ) + 4 * ((m_tay : ℝ) + 2))))⌉₊
    let w_idx := compiledSweepPhaseSamplerWord (J := J) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
      fsk p_g m_win c_win r_g G_circ gap Q
    let L_gate : ℝ := paperLog (max 2 ((m : ℝ) * ((n + 2 : ℕ) : ℝ) * (Ξ : ℝ) / ε))
    ∀ (acc : Fin m → Fin (2 ^ q_D) → ℕ), (∀ l y, acc l y ≤ 2 ^ b_acc) → ∀ (flipOnReject : Bool),
      let w_coh := coherentIndexedEffectWord (b_acc := b_acc)
        (h1IdxAddrEmb q_M J q_b m_tay q_D a_w (n + 1)) (h1IdxJRegEmb q_M J q_b m_tay q_D a_w (n + 1))
        w_idx (padAccTable m hqM acc) flipOnReject
      (w_coh.length : ℝ) ≤
        (2 : ℝ) ^ (45 : ℕ) * max 1 fsk.constC * ((c_acc + 1 : ℕ) : ℝ) * (1520 : ℝ) ^ fsk.polyDeg *
          ((K : ℝ) * ((n + 1 : ℕ) : ℝ) + Real.sqrt (K : ℝ) * (Ξ : ℝ)) *
          L_gate ^ (fsk.polyDeg + 3) ∧
      ((h1IdxAnc q_M m_tay q_b q_D a_w + q_M + q_D + effExtraWidth (q_M + q_D) b_acc : ℕ) : ℝ) ≤
        75 * ((a_w : ℝ) + (454 + 2 * (c_acc : ℝ)) * paperLog ((m : ℝ) / ε)) := by
  intro q_M hqM q_J q_b J K X c_win m_win q_D D r_g m_tay len Ξ p_g w_idx L_gate acc hacc flipOnReject w_coh
  have hlen_bd := singleSweepFlagCircuitWord_length_bounds G_circ gap Q
  have hlen_ge_2m : 2 * m ≤ len := by have := hlen_bd.1; dsimp only [len]; omega
  have hΞ_ge_2m : 2 * m ≤ Ξ := by dsimp only [Ξ]; omega
  have hlen_le_Ξ : len ≤ Ξ := Nat.le_add_right _ _
  have haw_le_Ξ : a_w ≤ Ξ := Nat.le_add_left _ _
  have hΞ1 : (1 : ℝ) ≤ (Ξ : ℝ) := by exact_mod_cast (show 1 ≤ Ξ by omega)
  have hn2 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 2 by omega)
  have hmain := lem_sweep_coherent_indexed_effect fsk kExp xExp b_acc hx1 G_circ G_mat hG_u hG_impl gap Q
  have hK_eq : K = 2 ^ kExp := hmain.1
  have hK_ge1 : 1 ≤ K := by rw [hK_eq]; exact Nat.one_le_pow _ _ (by norm_num)
  have hsqrtK1 : (1 : ℝ) ≤ Real.sqrt (K : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hK_ge1)
  have hPL_ge1 : (1 : ℝ) ≤ paperLog ((m : ℝ) / ε) := paperLog_ge_one _
  have hPL_le_L : paperLog ((m : ℝ) / ε) ≤ L_gate := by
    apply WUP.Foundations.paperLog_mono (by positivity)
    have hmul : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) * (Ξ : ℝ) := one_le_mul_of_one_le_of_one_le hn2 hΞ1
    have h1 : (m : ℝ) / ε ≤ (m : ℝ) * ((n + 2 : ℕ) : ℝ) * (Ξ : ℝ) / ε := by
      calc (m : ℝ) / ε = (m : ℝ) * 1 / ε := by ring
        _ ≤ (m : ℝ) * (((n + 2 : ℕ) : ℝ) * (Ξ : ℝ)) / ε := by gcongr
        _ = (m : ℝ) * ((n + 2 : ℕ) : ℝ) * (Ξ : ℝ) / ε := by ring
    exact le_max_of_le_right h1
  have hL1 : (1 : ℝ) ≤ L_gate := hPL_ge1.trans hPL_le_L
  obtain ⟨hkExp_le, hxExp_le, hqM_le, h2qM_le, hD_le, hqD_le, hJ_ge, h2qb_le, hrg_le, hmtay_le, hpg_le⟩ :=
    sweep_asymp_param_bounds m n kExp xExp len Ξ ε hm hε0 hε1 hmeps2 hK_poly hX_poly hlen_le_Ξ (by omega)
  -- Clean ancilla bound (part 2)
  have hanc_bd : ((h1IdxAnc q_M m_tay q_b q_D a_w + q_M + q_D + effExtraWidth (q_M + q_D) b_acc : ℕ) : ℝ) ≤
      75 * ((a_w : ℝ) + (454 + 2 * (c_acc : ℝ)) * paperLog ((m : ℝ) / ε)) := by
    have hf := h1IdxAnc_formula q_M m_tay q_b q_D a_w
    have he := effExtraWidth_formula (q_M + q_D) b_acc
    have hclog_mt : (Nat.clog 2 (m_tay + 2) : ℝ) ≤ (m_tay : ℝ) + 2 := by
      exact_mod_cast (Nat.clog_le_iff_le_pow one_lt_two).mpr (Nat.lt_two_pow_self.le)
    have hcnt : (counterBits m_tay : ℝ) ≤ (m_tay : ℝ) + 2 := by
      unfold counterBits
      have : (Nat.clog 2 (m_tay + 1) : ℝ) ≤ (m_tay : ℝ) + 1 := by
        exact_mod_cast (Nat.clog_le_iff_le_pow one_lt_two).mpr (Nat.lt_two_pow_self.le)
      linarith
    have hqb_le : (q_b : ℝ) ≤ 29 * paperLog ((m : ℝ) / ε) := by
      have : (q_b : ℝ) ≤ (kExp : ℝ) := by exact_mod_cast (show q_b ≤ kExp by dsimp only [q_b]; omega)
      linarith only [this, hkExp_le]
    have hb_le : (b_acc : ℝ) ≤ 29 * (c_acc : ℝ) * paperLog ((m : ℝ) / ε) := by
      have : (b_acc : ℝ) ≤ (c_acc : ℝ) * (xExp : ℝ) := by exact_mod_cast hb_acc
      nlinarith [hxExp_le, Nat.cast_nonneg (α := ℝ) c_acc]
    rw [hf, he]; push_cast
    linarith [hclog_mt, hcnt, hmtay_le, hqM_le, hqb_le, hqD_le, hb_le, hPL_ge1]
  refine ⟨?_, hanc_bd⟩
  -- Gate length bound (part 1): `w_coh.length ≤ Õ(K (n + 1) + √K Ξ)`
  have hcoh_len := (hmain.2.2.2 acc hacc flipOnReject).1
  have hw_len := hmain.2.1
  have hqb_L : (q_b : ℝ) ≤ 29 * L_gate := by
    have : (q_b : ℝ) ≤ (kExp : ℝ) := by exact_mod_cast (show q_b ≤ kExp by dsimp only [q_b]; omega)
    linarith only [this, hkExp_le, hPL_le_L]
  have hb_L : (b_acc : ℝ) ≤ 29 * (c_acc : ℝ) * L_gate := by
    have : (b_acc : ℝ) ≤ (c_acc : ℝ) * (xExp : ℝ) := by exact_mod_cast hb_acc
    nlinarith only [this, hxExp_le, hPL_le_L, show (0 : ℝ) ≤ (c_acc : ℝ) by positivity]
  have hcoh_len' : w_coh.length ≤ 2 * w_idx.length + (2 * q_M + 2 * b_acc + 2 ^ q_M * 2 ^ q_D * (108 * (q_M + q_D) + 120 * b_acc + 96)) := by
    have h := hcoh_len
    change w_coh.length ≤ 2 * w_idx.length + 2 * q_M + 2 * b_acc + 2 ^ q_M * 2 ^ q_D * (108 * (q_M + q_D) + 120 * b_acc + 51) at h
    refine h.trans ?_
    rw [add_assoc (2 * w_idx.length) (2 * q_M) (2 * b_acc), add_assoc]
    gcongr; norm_num
  have htotal := sweep_asymp_gate_bound fsk m n a_w q_M q_b J K q_D D r_g m_tay p_g b_acc c_acc len Ξ
    w_idx.length w_coh.length L_gate hL1 hΞ1 hsqrtK1 hlen_le_Ξ haw_le_Ξ hΞ_ge_2m (le_max_left 1 _) rfl
    (by linarith only [hqM_le, hPL_le_L]) h2qM_le hqb_L
    (by nlinarith only [hD_le, hPL_le_L, hsqrtK1])
    (by linarith only [hqD_le, hPL_le_L]) hJ_ge.2 h2qb_le
    (by linarith only [hrg_le, hPL_le_L])
    (by linarith only [hmtay_le, hPL_le_L]) hpg_le hb_L hw_len hcoh_len'
  refine htotal.2.trans ?_
  have hC : 0 ≤ max 1 fsk.constC := zero_le_one.trans (le_max_left _ _)
  gcongr <;> norm_num

/-- **Retained Shared-Suffix Sweep Theorem (`thm_sweep_shared_suffix_retained_gates`, `SWEEP`):**
    Combines:
    1. The ACTUAL executed shared-suffix coherent grouped effect circuit `w_coh`
       (`lem_sweep_coherent_indexed_effect` + `lem_sweep_coherent_indexed_effect_asymptotic`)
       achieving exact `scale = 1, error = 0` `IsBlockEncoding` of `E_l` and `I - E_l` at executed
       Clifford+T length `Õ(K (n + 1) + √K Ξ)` and clean ancillas `O(a_w + log(m / ε))` (NO `m * S`!);
    2. Composing with the retained peeling call count (`O(m / √K_j)` calls at each peeling level `j`,
       summing to `Õ(m Ξ β L + m n (β L)²)` Clifford+T gates per run!) AND the unconditional
       mixed-state protocol `thm_indexed_sweep_retained_gradients` (exact `b_runs`, copies,
       shift gate allowance `N(τ) * (8 n + 2)`, peak qubits, and simultaneous `≥ 1 - δ/2` accuracy)! -/
theorem thm_sweep_shared_suffix_retained_gates
    {R m n a_w T_H B_tied : ℕ} (hm : 2 ≤ m)
    (G_circ : Fin R → List (CliffordTGate (n + a_w)))
    (G_mat : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hG_u : ∀ r : Fin R, G_mat r ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (hG_impl : ∀ r : Fin R, LayerImplementsUnitary (G_circ r) (G_mat r))
    (gap : Fin m → Fin R) (Q : Fin m → PauliString n)
    (h0 : ℝ) (c : Fin T_H → ℝ) (P_H : Fin T_H → PauliString n)
    (hlam : 0 < ∑ l : Fin T_H, |c l|)
    (β_mat : Fin B_tied → Fin m → ℝ) {β : ℝ} (hβ : 1 ≤ β)
    (hβ_row : ∀ b : Fin B_tied, ∑ l : Fin m, |β_mat b l| ≤ β)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let H : HermitianMat (QubitVec n) ℂ := h0 • 1 + ∑ l : Fin T_H, c l • pauliHerm (P_H l)
    let lamH : ℝ := ∑ l : Fin T_H, |c l|
    let L : ℝ := lamH / ε
    let W : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ := fun r => ((List.ofFn G_mat).take r.val).prod
    let len : ℕ := (singleSweepFlagCircuitWord G_circ gap Q).length
    let Ξ : ℕ := len + a_w
    let ε_eff : ℝ := min 1 (1 / (2 * β * L))
    let L_gate : ℝ := paperLog (max 2 ((m : ℝ) * ((n + 2 : ℕ) : ℝ) * (Ξ : ℝ) / ε_eff))
    let fsk : FiniteSynthSpec := unconditionalFiniteSynthSpec
    -- (1) ACTUAL coherent grouped effect circuit at every peeling batch exponent `kExp`, `xExp`
    (∀ (kExp xExp b_acc c_acc : ℕ), 1 ≤ kExp → 1 ≤ xExp →
      ((2 ^ kExp : ℕ) : ℝ) ≤ ((m : ℝ) / ε_eff) ^ (29 : ℕ) →
      ((2 ^ xExp : ℕ) : ℝ) ≤ ((m : ℝ) / ε_eff) ^ (29 : ℕ) →
      b_acc ≤ c_acc * xExp →
      let q_M : ℕ := Nat.clog 2 m
      let hqM : m ≤ 2 ^ q_M := Nat.le_pow_clog (by norm_num) m
      let q_J : ℕ := kExp / 2; let q_b : ℕ := kExp - kExp / 2; let J : ℕ := 2 ^ q_J; let K : ℕ := J * 2 ^ q_b
      let X : ℕ := 2 ^ xExp; let c_win : ℕ := 1 + xExp; let m_win : ℕ := 2 ^ Nat.clog 2 ⌈64 * Real.sqrt (K : ℝ)⌉₊
      let q_D : ℕ := Nat.clog 2 (c_win * m_win); let D : ℕ := 2 ^ q_D
      let r_g : ℕ := max 1 ⌈2 * ((D : ℝ) / (J : ℝ))⌉₊
      let m_tay : ℕ := ⌈2 * Real.logb 2 (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ))⌉₊
      let p_g : ℕ := max 1 ⌈Real.logb 2 (4 * (X : ℝ) *
        (((q_D ^ 2 + D : ℕ) : ℝ) + 3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * (len : ℝ) + 4 * ((m_tay : ℝ) + 2))))⌉₊
      let w_idx := compiledSweepPhaseSamplerWord (J := J) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
        fsk p_g m_win c_win r_g G_circ gap Q
      ∀ (acc : Fin m → Fin (2 ^ q_D) → ℕ), (∀ l y, acc l y ≤ 2 ^ b_acc) → ∀ (flipOnReject : Bool),
        let w_coh := coherentIndexedEffectWord (b_acc := b_acc)
          (h1IdxAddrEmb q_M J q_b m_tay q_D a_w (n + 1)) (h1IdxJRegEmb q_M J q_b m_tay q_D a_w (n + 1))
          w_idx (padAccTable m hqM acc) flipOnReject
        -- (a) Exact `scale = 1, error = 0` coherent block encoding of `E_l` / `I - E_l`
        IsBlockEncoding
          (WUP.GeneralTomography.reindexMat (cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) (h1IdxSplitEquiv q_M J q_b m_tay q_D a_w (n + 1)))
            (evalCliffordTWord w_coh))
          (paddedIndexedBlockDiag m hqM
            (fun l =>
              let V_r := fun l' : Fin m => WUP.GeneralTomography.reindexMat (h1IdxSplitEquiv q_M J q_b m_tay q_D a_w (n + 1))
                (evalCliffordTWord (compiledSweepPhaseSamplerAtWord (J := J) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
                  fsk p_g m_win c_win r_g G_circ gap Q l'))
              let hV_r : ∀ l', V_r l' ∈ Matrix.unitaryGroup _ ℂ := fun _ => WUP.GeneralTomography.reindexMat_mem_unitary _ (evalCliffordTWord_mem_unitary _)
              if flipOnReject then (compiledEffect (b := b_acc) V_r hV_r acc l).mat
              else 1 - (compiledEffect (b := b_acc) V_r hV_r acc l).mat)
            (if flipOnReject then 0 else 1)) 1 0 ∧
        -- (b) Executed Clifford+T length `Õ(K (n + 1) + √K Ξ)` (literally `Ξ`, NOT `m S`!)
        (w_coh.length : ℝ) ≤
          (2 : ℝ) ^ (45 : ℕ) * max 1 fsk.constC * ((c_acc + 1 : ℕ) : ℝ) * (1520 : ℝ) ^ fsk.polyDeg *
            ((K : ℝ) * ((n + 1 : ℕ) : ℝ) + Real.sqrt (K : ℝ) * (Ξ : ℝ)) * L_gate ^ (fsk.polyDeg + 3) ∧
        -- (c) Clean ancillas `O(a_w + log(m / ε_eff))`
        ((h1IdxAnc q_M m_tay q_b q_D a_w + q_M + q_D + effExtraWidth (q_M + q_D) b_acc : ℕ) : ℝ) ≤
          75 * ((a_w : ℝ) + (454 + 2 * (c_acc : ℝ)) * paperLog ((m : ℝ) / ε_eff)) ∧
        -- (d) Composing with `m / √K` calls per peeling level gives `Õ(m Ξ √(K) / √K + m n √K)` ->
        --     when `K ≤ (2 β L)²`, `m · w_coh.length / √K ≤ Õ(m Ξ + m n β L)`, and across `O(β L)` steps `Õ(m Ξ β L + m n (β L)²)`!
        ((m : ℝ) * (w_coh.length : ℝ) ≤
          (2 : ℝ) ^ (45 : ℕ) * max 1 fsk.constC * ((c_acc + 1 : ℕ) : ℝ) * (1520 : ℝ) ^ fsk.polyDeg *
            ((m : ℝ) * (K : ℝ) * ((n + 1 : ℕ) : ℝ) + (m : ℝ) * Real.sqrt (K : ℝ) * (Ξ : ℝ)) * L_gate ^ (fsk.polyDeg + 3))) ∧
    -- (2) Full mixed-state retained protocol with `Õ(m Ξ β L + m n (β L)²)` gates/run + `N(τ) * (8 n + 2)` shifts
    (∃ (B_r b_runs : ℕ) (singleRunGatesCap : ℝ)
      (P_final : CostedBatchProtocol (QubitVec n) (Fin B_tied → ℝ) B_r),
      (b_runs : ℝ) ≤ 11 + 8 * Real.logb 2 (1 / δ) / paperLog (m : ℝ) ∧
      singleRunGatesCap ≤
        retainedStageWorkConst * max 1 solovayKitaevInstance.constC *
          (8400 : ℝ) ^ solovayKitaevInstance.polyDeg * (2 : ℝ) ^ (164 : ℕ) *
          ((m : ℝ) * (Ξ : ℝ) * (max 1 (β * L)) + (m : ℝ) * ((n + 1 : ℕ) : ℝ) * (max 1 (β * L)) ^ 2) *
          (paperLog (max 2 ((m : ℝ) * ((n + 2 : ℕ) : ℝ) * (Ξ : ℝ) * max 2 (2 * β * L)))) ^ (solovayKitaevInstance.polyDeg + 13) ∧
      (∀ τ : P_final.Transcript,
        (CostedBatchProtocol.transcriptGates τ : ℝ) ≤
          (b_runs : ℝ) * singleRunGatesCap +
            (CostedBatchProtocol.transcriptCopies τ : ℝ) * ((8 * n + 2 : ℕ) : ℝ)) ∧
      (∀ ρ : MState (QubitVec n),
        1 - δ / 2 ≤ probEvent (P_final.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
          ∀ b : Fin B_tied,
            |CostedBatchProtocol.transcriptOut τ b -
              ∑ l : Fin m, β_mat b l * gradDir H ρ (unitaryConjHerm (W (gap l)) (pauliHerm (Q l)))| ≤ ε))) := by
  intro H lamH L W len Ξ ε_eff L_gate fsk
  have hL_pos : 0 < L := div_pos hlam hε
  have hε_eff0 : 0 < ε_eff := lt_min zero_lt_one (by positivity)
  have hε_eff1 : ε_eff ≤ 1 := min_le_left _ _
  have hmeps2 : 2 ≤ (m : ℝ) / ε_eff := by
    rw [le_div_iff₀ hε_eff0]
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  refine ⟨?_, ?_⟩
  · intro kExp xExp b_acc c_acc hk1 hx1 hK_poly hX_poly hb_acc q_M hqM q_J q_b J K X c_win m_win q_D D r_g m_tay p_g w_idx acc hacc flipOnReject w_coh
    have h1 := (lem_sweep_coherent_indexed_effect fsk kExp xExp b_acc hx1 G_circ G_mat hG_u hG_impl gap Q).2.2.2 acc hacc flipOnReject
    have h2 := lem_sweep_coherent_indexed_effect_asymptotic fsk kExp xExp b_acc c_acc (by omega) hk1 hx1
      hε_eff0 hε_eff1 hmeps2 hK_poly hX_poly hb_acc G_circ G_mat hG_u hG_impl gap Q acc hacc flipOnReject
    refine ⟨h1.2.2, h2.1, h2.2, ?_⟩
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := by positivity
    calc (m : ℝ) * (w_coh.length : ℝ)
        ≤ (m : ℝ) * ((2 : ℝ) ^ (45 : ℕ) * max 1 fsk.constC * ((c_acc + 1 : ℕ) : ℝ) * (1520 : ℝ) ^ fsk.polyDeg *
            ((K : ℝ) * ((n + 1 : ℕ) : ℝ) + Real.sqrt (K : ℝ) * (Ξ : ℝ)) * L_gate ^ (fsk.polyDeg + 3)) :=
          mul_le_mul_of_nonneg_left h2.1 hm_nn
      _ = (2 : ℝ) ^ (45 : ℕ) * max 1 fsk.constC * ((c_acc + 1 : ℕ) : ℝ) * (1520 : ℝ) ^ fsk.polyDeg *
            ((m : ℝ) * (K : ℝ) * ((n + 1 : ℕ) : ℝ) + (m : ℝ) * Real.sqrt (K : ℝ) * (Ξ : ℝ)) * L_gate ^ (fsk.polyDeg + 3) := by ring
  · obtain ⟨_, B_r, b_runs, cap, P_final, hbr, hcap, _, _, hgt, _, hacc⟩ :=
      thm_indexed_sweep_retained_gradients hm G_circ G_mat hG_u hG_impl gap Q h0 c P_H hlam β_mat hβ hβ_row hε hδ0 hδ1
    exact ⟨B_r, b_runs, cap, P_final, hbr, hcap, hgt, hacc⟩

end SweepCoherentEffects

/-! ## Section 5: Concrete `SWEEP` Same-Word-Two-Gaps Check through `StructuralCostModel` -/

section SweepRegression

/-- **Concrete `SWEEP` Check (`regression_SWEEP_same_word_two_gaps`,
    the paper correspondence review):**
    Uses the **EXACT SAME Pauli word** `P_same = X₀ I₁` at **TWO DIFFERENT GAPS** (`gap = ![0, 1]`)
    in the nontrivial 2-qubit Clifford+T circuit `G_circ = ![[.H 0, .CNOT 0 1], [.T 0, .H 1]]`
    (`R = 2, m = 2, n = 2, a_w = 0`), verifying:
    1. `Q 0 = Q 1 = ![X, I]` (identical Pauli word at distinct gaps `0 ≠ 1`);
    2. Distinct conjugated operations: at gap `0`, `W 0 * X₀ I₁ * W 0† = X₀ I₁` (`(00, 10)` entry `= 1`,
       `(00, 01)` entry `= 0`), while at gap `1`, `W 1 * X₀ I₁ * W 1† = Z₀ X₁ ≠ X₀ I₁` (`(00, 01)` entry `= 1`,
       `(00, 10)` entry `= 0`);
    3. Exact cancellation & clean output for BOTH labels `l = 0, 1` (`evalCliffordTWord_singleSweepFlagCircuit`);
    4. Exact gate total `22 ≤ (singleSweepFlagCircuitWord G_circ gap Q).length ≤ 286`;
    5. Direct structural instantiation inside `RealizedQuantumStep` and `RealizedProtocol` from
       `WUP.Foundations.StructuralCostModel` (`stepGateCount = len`, `stepLiveQubits = 6 = sweepTotalQubits 2 2 0`,
       and `toCosted_transcriptGates_le`, `toCosted_transcriptPeakQubits_le` verified directly in the
       primitive cost model!), PLUS direct instantiation of `lem_sweep_coherent_indexed_effect`! -/
theorem regression_SWEEP_same_word_two_gaps :
    let G_circ : Fin 2 → List (CliffordTGate (2 + 0)) :=
      ![[.H 0, .CNOT 0 1 (by decide)], [.T 0, .H 1]]
    let G_mat : Fin 2 → Matrix (QubitVec 2) (QubitVec 2) ℂ := fun r => evalCliffordTWord (G_circ r)
    let gap : Fin 2 → Fin 2 := ![0, 1]
    let P_same : PauliString 2 := ![Pauli1.X, Pauli1.I]
    let Q : Fin 2 → PauliString 2 := ![P_same, P_same]
    let W : Fin 2 → Matrix (QubitVec 2) (QubitVec 2) ℂ := fun r => ((List.ofFn G_mat).take r.val).prod
    let sw := singleSweepFlagCircuitWord G_circ gap Q
    -- (1) Same Pauli word at two distinct gaps
    (Q 0 = Q 1 ∧ gap 0 ≠ gap 1) ∧
    -- (2) Distinct conjugated actions (`X₀ I₁` at gap 0 vs `Z₀ X₁` at gap 1)
    ((W (gap 0) * pauliMat (Q 0) * (W (gap 0))ᴴ) ![0, 0] ![1, 0] = 1 ∧
     (W (gap 0) * pauliMat (Q 0) * (W (gap 0))ᴴ) ![0, 0] ![0, 1] = 0 ∧
     (W (gap 1) * pauliMat (Q 1) * (W (gap 1))ᴴ) ![0, 0] ![0, 1] = 1 ∧
     (W (gap 1) * pauliMat (Q 1) * (W (gap 1))ᴴ) ![0, 0] ![1, 0] = 0 ∧
     W (gap 0) * pauliMat (Q 0) * (W (gap 0))ᴴ ≠ W (gap 1) * pauliMat (Q 1) * (W (gap 1))ᴴ) ∧
    -- (3) Exact cancellation & clean output for BOTH labels `l = 0, 1`
    (∀ (l : Fin 2) (flag : Qubit) (data : QubitVec 2) (x : QubitVec (sweepTotalQubits 2 2 0)),
      evalCliffordTWord sw x (sweepPackClean 2 2 0 (natToQubitVec (Nat.clog 2 2) l.val) flag data) =
        if ∃ (f' : Qubit) (d' : QubitVec 2),
            x = sweepPackClean 2 2 0 (natToQubitVec (Nat.clog 2 2) l.val) f' d' then
          (-(pauli1Mat .Y)) (x (sweepFlagWire 2 2 0)) flag *
            (W (gap l) * pauliMat (Q l) * (W (gap l))ᴴ) (fun q => x (sweepDataEmb 2 2 0 q)) data
        else 0) ∧
    -- (4) Exact gate total `22 ≤ sw.length ≤ 286`
    (22 ≤ sw.length ∧ sw.length ≤ 286) ∧
    -- (5) Structural `RealizedQuantumStep` / `RealizedProtocol` witness in `StructuralCostModel`
    (∃ (step : RealizedQuantumStep 6 1) (P : RealizedProtocol 6 1 4 4 8),
      step.stepGateCount = sw.length ∧
      step.stepLiveQubits = sweepTotalQubits 2 2 0 ∧
      P.worstGates = sw.length ∧
      P.worstPeakQubits = sweepTotalQubits 2 2 0 ∧
      (∀ (init : SRamState 4 4 8) (τ : (P.toCosted init).Transcript),
        CostedBatchProtocol.transcriptGates τ ≤ sw.length ∧
        CostedBatchProtocol.transcriptPeakQubits τ ≤ sweepTotalQubits 2 2 0)) := by
  intro G_circ G_mat gap P_same Q W sw
  have hG_u : ∀ r : Fin 2, G_mat r ∈ Matrix.unitaryGroup (QubitVec 2) ℂ := fun r => evalCliffordTWord_mem_unitary _
  have hG_impl : ∀ r : Fin 2, LayerImplementsUnitary (G_circ r) (G_mat r) := by
    intro r x y
    have h0 : ∀ j : Fin 0, x ⟨2 + j.val, by omega⟩ = 0 := fun j => Fin.elim0 j
    rw [ite_eq_left h0]
    have h1 : joinDataWork y (0 : QubitVec 0) = y := funext fun q => by unfold joinDataWork; simp [q.isLt]
    have h2 : (fun q : Fin 2 => x ⟨q.val, by omega⟩) = x := funext fun q => by congr 1
    rw [h1, h2]
  have hW0 : W (gap 0) = 1 := by simp [W, gap]
  have hW1 : W (gap 1) = evalCliffordTGate (.H (0 : Fin 2)) * evalCliffordTGate (.CNOT 0 1 (by decide)) := by
    simp [W, gap, G_mat, G_circ, List.ofFn_succ, evalCliffordTWord]
  have hsum2 : ∀ f : QubitVec 2 → ℂ, ∑ x : QubitVec 2, f x = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
    intro f
    let e2 : (Qubit × Qubit) ≃ QubitVec 2 :=
      { toFun := fun p => ![p.1, p.2]
        invFun := fun v => (v 0, v 1)
        left_inv := fun ⟨_, _⟩ => Prod.ext rfl rfl
        right_inv := fun v => funext fun i => by fin_cases i <;> rfl }
    rw [← Equiv.sum_comp e2, Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, e2]; ring
  have hP0_mat : ∀ u v : QubitVec 2, pauliMat P_same u v = (if u 0 ≠ v 0 then 1 else 0) * (if u 1 = v 1 then 1 else 0) := by
    intro u v
    have hu : u = ![u 0, u 1] := funext fun i => by fin_cases i <;> rfl
    have hv : v = ![v 0, v 1] := funext fun i => by fin_cases i <;> rfl
    rw [hu, hv]
    generalize u 0 = a0; generalize u 1 = a1; generalize v 0 = b0; generalize v 1 = b1
    fin_cases a0 <;> fin_cases a1 <;> fin_cases b0 <;> fin_cases b1 <;>
      simp [pauliMat, P_same, Fin.prod_univ_two, pauli1Mat, Qubit.X, Matrix.one_apply]
  have hhad : ∀ u v : Qubit, hadamard1Mat u v =
      if u = 1 ∧ v = 1 then -((Real.sqrt 2 : ℝ)⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by
    intro u v; fin_cases u <;> fin_cases v <;> simp [hadamard1Mat]
  have hW1_ent : ∀ (u v : QubitVec 2),
      W (gap 1) u v =
        hadamard1Mat (u 0) (v 0) * (if u 1 = (if v 0 = 1 then 1 - v 1 else v 1) then 1 else 0) := by
    intro u v
    rw [hW1, Matrix.mul_apply, hsum2]
    generalize hu0 : u 0 = a0; generalize hu1 : u 1 = a1; generalize hv0 : v 0 = b0; generalize hv1 : v 1 = b1
    have hu_eq : u = ![a0, a1] := funext fun i => by fin_cases i <;> simp [hu0, hu1]
    have hv_eq : v = ![b0, b1] := funext fun i => by fin_cases i <;> simp [hv0, hv1]
    rw [hu_eq, hv_eq]
    fin_cases a0 <;> fin_cases a1 <;> fin_cases b0 <;> fin_cases b1 <;>
      simp [evalCliffordTGate, liftSingleQubitGate, cnotQubitGate, hhad]
  have hgap0_00_10 : (W (gap 0) * pauliMat (Q 0) * (W (gap 0))ᴴ) ![0, 0] ![1, 0] = 1 := by
    rw [hW0, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
    change pauliMat P_same ![0, 0] ![1, 0] = 1; rw [hP0_mat]; simp
  have hgap0_00_01 : (W (gap 0) * pauliMat (Q 0) * (W (gap 0))ᴴ) ![0, 0] ![0, 1] = 0 := by
    rw [hW0, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
    change pauliMat P_same ![0, 0] ![0, 1] = 0; rw [hP0_mat]; simp
  have hgap1_00_01 : (W (gap 1) * pauliMat (Q 1) * (W (gap 1))ᴴ) ![0, 0] ![0, 1] = 1 := by
    have hsq2 : (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) = (1 / 2 : ℂ) := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; push_cast; ring
    have hQ1 : Q 1 = P_same := rfl
    rw [hQ1, Matrix.mul_apply, hsum2]
    simp only [Matrix.mul_apply, hsum2, Matrix.conjTranspose_apply, hW1_ent, hhad, hP0_mat]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def]
    norm_num; linear_combination 2 * hsq2
  have hgap1_00_10 : (W (gap 1) * pauliMat (Q 1) * (W (gap 1))ᴴ) ![0, 0] ![1, 0] = 0 := by
    have hQ1 : Q 1 = P_same := rfl
    rw [hQ1, Matrix.mul_apply, hsum2]
    simp only [Matrix.mul_apply, hsum2, Matrix.conjTranspose_apply, hW1_ent, hhad, hP0_mat]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def]
    norm_num
  have hne_ops : W (gap 0) * pauliMat (Q 0) * (W (gap 0))ᴴ ≠ W (gap 1) * pauliMat (Q 1) * (W (gap 1))ᴴ := by
    intro h; have h1 := congrFun₂ h ![0, 0] ![1, 0]; rw [hgap0_00_10, hgap1_00_10] at h1; exact one_ne_zero h1
  have hlen := singleSweepFlagCircuitWord_length_bounds G_circ gap Q
  have hs_star : ∑ r : Fin 2, (G_circ r).length = 4 := by simp [Fin.sum_univ_two, G_circ]
  have hwt_sum : ∑ l : Fin 2, (5 * pauliWeight (Q l) + 108 * Nat.clog 2 2 + 12) = 250 := by
    have hclog2 : Nat.clog 2 2 = 1 := by decide
    have hwt : pauliWeight P_same = 1 := by
      unfold pauliWeight pauliSupport; decide
    simp [Fin.sum_univ_two, Q, hwt, hclog2]
  have hsw_dim : sweepTotalQubits 2 2 0 = 6 := by
    have hclog2 : Nat.clog 2 2 = 1 := by decide
    unfold sweepTotalQubits; rw [hclog2]
  have hsw_len_bd : 22 ≤ sw.length ∧ sw.length ≤ 286 := by
    have h1 := hlen.1; have h2 := hlen.2; rw [hs_star] at h1 h2; rw [hwt_sum] at h2
    dsimp only [sw]; exact ⟨by omega, by omega⟩
  refine ⟨⟨rfl, by decide⟩, ⟨hgap0_00_10, hgap0_00_01, hgap1_00_01, hgap1_00_10, hne_ops⟩,
    fun l flag data x => evalCliffordTWord_singleSweepFlagCircuit G_circ G_mat hG_u hG_impl gap Q l flag data x,
    hsw_len_bd, ?_⟩
  -- Structural `RealizedQuantumStep` and `RealizedProtocol` directly wrapping `sw`!
  let sw6 : List (CliffordTGate (1 * 6 + 0)) := WUP.GeneralTomography.embedCliffordTWord (finCongr hsw_dim).toEmbedding sw
  let step : RealizedQuantumStep 6 1 :=
    { k := 1
      hk := le_rfl
      q_anc := 0
      circuit := sw6 }
  let P : RealizedProtocol 6 1 4 4 8 := .qMeasureStatic step 0 .halt
  have hstep_gt : step.stepGateCount = sw.length := by
    dsimp only [RealizedQuantumStep.stepGateCount, step, sw6]; exact WUP.GeneralTomography.embedCliffordTWord_length _ _
  have hstep_q : step.stepLiveQubits = sweepTotalQubits 2 2 0 := by
    dsimp only [RealizedQuantumStep.stepLiveQubits, step]; omega
  refine ⟨step, P, hstep_gt, hstep_q, by simp [P, RealizedProtocol.worstGates, hstep_gt],
    by simp [P, RealizedProtocol.worstPeakQubits, hstep_q], fun init τ => ?_⟩
  refine ⟨?_, ?_⟩
  · have h1 := RealizedProtocol.toCosted_transcriptGates_le P init τ
    simpa [P, RealizedProtocol.worstGates, hstep_gt] using h1
  · have h1 := RealizedProtocol.toCosted_transcriptPeakQubits_le P init τ
    simpa [P, RealizedProtocol.worstPeakQubits, hstep_q] using h1

end SweepRegression

end

end WUP.ADAPTGradients
