import WUP.Foundations
import WUP.Foundations.CompiledProtocol
import WUP.GeneralTomography.GatesCore
import WUP.PauliTomography.Core
import WUP.FermionicPool.UpperCore
import WUP.FermionicPool.UpperFullList
import WUP.FermionicPool.UpperSelection

/-!
# Ancilla-Free Clifford Compiler, Dyadic Samplers & Table 3 Schedule Core (`WUP.FermionicPool.Table3CliffordCore`)

Core compilation infrastructure for **Item 13 (Table 3 Rows 1–3, `sec_applications.tex:159–186`,
`app_selection.tex:143–150`)**:

1. **Exact Ancilla-Free Clifford+T Engine (`≤ 2 * n` qubits, ZERO synthesis error):**
   - Exact Pauli conjugation rules for `H`, `S = [T, T]`, `S† = [Tdag, Tdag]`, and `CNOT` inside
     `CliffordTGate q`.
   - `majoranaShiftWord n S s : List (CliffordTGate n)` (`≤ 8 * n + 2` gates, 0 ancillas):
     exact realization of the reversed-shift unitary `reversedShiftUnitary (majoranaWordHerm n S) s`
     up to a global phase (so `uConj` is identical).
   - `commutingPauliDiagWord` / `commutingMajoranaDiagWord` (`≤ 4 * n ^ 2` gates, 0 ancillas):
     exact simultaneous Clifford diagonalization of ANY commuting Majorana/Pauli family, proving
     that computational-basis measurement `stdBasisPOVM (QubitVec n)` + classical parity readout
     reproduces `commutingInvolutionPOVM` with **zero** quantum TV error.
   - `bellBasisCliffordT n : List (CliffordTGate (2 * n))` (`= 2 * n` gates, 0 ancillas):
     exact realization of `bellPOVM n` and EVERY `bellMajoranaHerm n S` (`Q_S ⊗ Q_S`) via
     computational-basis measurement `stdBasisPOVM (QubitVec (2 * n))` + classical Bell-parity
     readout with **zero** quantum TV error.
2. **Polynomial-Time `pBits`-Bit Dyadic Samplers (`dyadicRoundDist`, `dyadicPermDist`):**
   - `dyadicRoundDist p pBits`: exact `pBits`-bit dyadic rational weights `m / 2^pBits` with
     `tvDist (dyadicRoundDist p pBits) p ≤ |α| * 2^(-pBits)`.
   - `dyadicFisherYatesDist` & `dyadicPermDist n pBits`: polynomial-time `2 * n`-step Fisher-Yates
     dyadic permutation sampler (each step draws from `≤ 2 * n` outcomes — zero `(2n)!` table!),
     proving `tvDist (dyadicPermDist n pBits) (uniformPermDist n) ≤ (2 * n)^2 * 2^(-pBits)`.
3. **Universal Table-3 Clifford+Dyadic Schedule Compiler (`Table3Schedule`):**
   - Compiles any adaptive Table-3 Row 1 / Row 2 schedule into a genuine
     `CostedBatchProtocol (QubitVec n) Out B` whose raw quantum measurements are literally
     ancilla-free `n`-qubit / `2 * n`-qubit Clifford+T circuits + `stdBasisPOVM` preceded by
     `pBits`-bit dyadic / Fisher-Yates draws, proving:
     - exact copy preservation,
     - peak width `≤ B * n` (`≤ n` for Row 1, `≤ 2 * n` for Row 2),
     - `0` oracle calls, polynomial total executed work,
     - uniform event-level TV slack `≤ N_max * (2 * |H.ι| + 4 * n^2) * 2^(-pBits)`.
4. **Exact Lifting of All 8 Public Protocol Building Blocks** (`randomMatchingProtocol`,
   `poolPairsStage2Pos`, `measurePartitionProtocol`, `pruneStepProtocol`, `pruneRoundsProtocol`,
   `measureSingletonsProtocol`, `recoveryTriplesProtocol`, `measureSubSingletonsProtocol`).
5. **Row-Norm-2 Signed Gradient Postprocessing, Deterministic `argmaxList`, & Regression Check**
   (`item13_regression_repeated_tie_neartie`: repeated label, exact equal/opposite-sign tied
   maximum, near-tie winner swap within `ε`, and row-norm-2 single/double excitation propagation).
-/

noncomputable section

namespace WUP.FermionicPool

open BigOperators Finset Matrix WUP.Foundations
open scoped ComplexOrder Kronecker RealInnerProductSpace

/-! ## Section 1: Ancilla-Free Clifford+T Engine on `q` Qubits -/

section CliffordEngine

/-- Exact append law for `evalCliffordTWord`. -/
lemma evalCliffordTWord_append {q : ℕ} (w₁ w₂ : List (CliffordTGate q)) :
    evalCliffordTWord (w₁ ++ w₂) = evalCliffordTWord w₁ * evalCliffordTWord w₂ := by
  induction w₁ with
  | nil => simp [evalCliffordTWord]
  | cons g gs ih => simp [evalCliffordTWord, ih, Matrix.mul_assoc]

/-- Inverse of a single `CliffordTGate`. -/
def cliffordTGateInv {q : ℕ} : CliffordTGate q → CliffordTGate q
  | .H i => .H i
  | .T i => .Tdag i
  | .Tdag i => .T i
  | .CNOT c t hne => .CNOT c t hne

/-- Inverse of a `CliffordTGate` word. -/
def cliffordTWordInv {q : ℕ} (w : List (CliffordTGate q)) : List (CliffordTGate q) :=
  (w.map cliffordTGateInv).reverse

@[simp]
lemma cliffordTWordInv_length {q : ℕ} (w : List (CliffordTGate q)) :
    (cliffordTWordInv w).length = w.length := by
  simp [cliffordTWordInv]

lemma liftSingleQubitGate_conjTranspose {q : ℕ} (i : Fin q) (G : Matrix Qubit Qubit ℂ) :
    (liftSingleQubitGate i G)ᴴ = liftSingleQubitGate i Gᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, liftSingleQubitGate]
  by_cases h : ∀ j : Fin q, j ≠ i → x j = y j
  · have h' : ∀ j : Fin q, j ≠ i → y j = x j := fun j hj => (h j hj).symm
    rw [ite_eq_left h', ite_eq_left h]
  · have h' : ¬ ∀ j : Fin q, j ≠ i → y j = x j := fun h1 => h fun j hj => (h1 j hj).symm
    rw [ite_eq_right h', ite_eq_right h, star_zero]

lemma hadamard1Mat_herm : hadamard1Matᴴ = hadamard1Mat := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [hadamard1Mat, Matrix.conjTranspose_apply]

lemma tGate1Mat_conjTranspose : tGate1Matᴴ = tDagGate1Mat := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [tGate1Mat, tDagGate1Mat, Matrix.conjTranspose_apply, ← Complex.exp_conj]
  congr 1; simp [neg_div, map_ofNat]

lemma tDagGate1Mat_conjTranspose : tDagGate1Matᴴ = tGate1Mat := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [tGate1Mat, tDagGate1Mat, Matrix.conjTranspose_apply, ← Complex.exp_conj]
  congr 1; simp [map_ofNat]

lemma cnotQubitGate_conjTranspose {q : ℕ} (c t : Fin q) (hne : c ≠ t) :
    (cnotQubitGate c t)ᴴ = cnotQubitGate c t := by
  ext x y
  simp only [Matrix.conjTranspose_apply, cnotQubitGate]
  have hiff :
      ((∀ j : Fin q, j ≠ t → y j = x j) ∧ y t = if x c = 1 then 1 - x t else x t) ↔
      ((∀ j : Fin q, j ≠ t → x j = y j) ∧ x t = if y c = 1 then 1 - y t else y t) := by
    constructor
    · rintro ⟨hother, ht⟩
      have hother' : ∀ j : Fin q, j ≠ t → x j = y j := fun j hj => (hother j hj).symm
      have hc : y c = x c := hother c hne
      refine ⟨hother', ?_⟩
      rw [hc, ht]
      generalize x c = a; generalize x t = b
      fin_cases a <;> fin_cases b <;> decide
    · rintro ⟨hother, ht⟩
      have hother' : ∀ j : Fin q, j ≠ t → y j = x j := fun j hj => (hother j hj).symm
      have hc : x c = y c := hother c hne
      refine ⟨hother', ?_⟩
      rw [hc, ht]
      generalize y c = a; generalize y t = b
      fin_cases a <;> fin_cases b <;> decide
  by_cases h : (∀ j : Fin q, j ≠ t → x j = y j) ∧ x t = if y c = 1 then 1 - y t else y t
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, star_one]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h, star_zero]

lemma evalCliffordTGate_inv {q : ℕ} (g : CliffordTGate q) :
    evalCliffordTGate (cliffordTGateInv g) = (evalCliffordTGate g)ᴴ := by
  cases g with
  | H i =>
    simp [evalCliffordTGate, cliffordTGateInv, liftSingleQubitGate_conjTranspose, hadamard1Mat_herm]
  | T i =>
    simp [evalCliffordTGate, cliffordTGateInv, liftSingleQubitGate_conjTranspose,
      tGate1Mat_conjTranspose]
  | Tdag i =>
    simp [evalCliffordTGate, cliffordTGateInv, liftSingleQubitGate_conjTranspose,
      tDagGate1Mat_conjTranspose]
  | CNOT c t hne =>
    simp [evalCliffordTGate, cliffordTGateInv, cnotQubitGate_conjTranspose c t hne]

lemma evalCliffordTWord_inv {q : ℕ} (w : List (CliffordTGate q)) :
    evalCliffordTWord (cliffordTWordInv w) = (evalCliffordTWord w)ᴴ := by
  induction w with
  | nil => simp [cliffordTWordInv, evalCliffordTWord]
  | cons g gs ih =>
    simp only [cliffordTWordInv, List.map_cons, List.reverse_cons, evalCliffordTWord_append,
      evalCliffordTWord, Matrix.mul_one, Matrix.conjTranspose_mul]
    rw [show evalCliffordTWord (gs.map cliffordTGateInv).reverse =
        evalCliffordTWord (cliffordTWordInv gs) from rfl, ih, evalCliffordTGate_inv]

/-- Single-qubit `S = T^2 = diag(1, i)` matrix. -/
def sGate1Mat : Matrix Qubit Qubit ℂ :=
  Matrix.diagonal ![1, Complex.I]

/-- Single-qubit `S† = (T†)^2 = diag(1, -i)` matrix. -/
def sDagGate1Mat : Matrix Qubit Qubit ℂ :=
  Matrix.diagonal ![1, -Complex.I]

lemma tGate1Mat_mul_self : tGate1Mat * tGate1Mat = sGate1Mat := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [tGate1Mat, sGate1Mat, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add]
  have h : Complex.I * Real.pi / 4 + Complex.I * Real.pi / 4 = (Real.pi / 2 : ℝ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_mul_I]
  simp

lemma tDagGate1Mat_mul_self : tDagGate1Mat * tDagGate1Mat = sDagGate1Mat := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [tDagGate1Mat, sDagGate1Mat, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add]
  have h : -(Complex.I * Real.pi) / 4 + -(Complex.I * Real.pi) / 4 =
      (-(Real.pi / 2) : ℝ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_mul_I]
  simp

lemma liftSingleQubitGate_mul {q : ℕ} (i : Fin q) (A B : Matrix Qubit Qubit ℂ) :
    liftSingleQubitGate i A * liftSingleQubitGate i B = liftSingleQubitGate i (A * B) := by
  ext x y
  simp only [Matrix.mul_apply, liftSingleQubitGate]
  by_cases hxy : ∀ j : Fin q, j ≠ i → x j = y j
  · rw [ite_eq_left hxy]
    let f : Qubit → QubitVec q := fun a j => if j = i then a else x j
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.image f Finset.univ))]
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun a _ => ?_
        have h1 : ∀ j, j ≠ i → x j = f a j := fun j hj => by simp [f, hj]
        have h2 : ∀ j, j ≠ i → f a j = y j := fun j hj => by simp [f, hj, hxy j hj]
        have hfi : f a i = a := by simp [f]
        rw [ite_eq_left h1, ite_eq_left h2, hfi]
      · intro a _ b _ hab
        simpa [f] using congrFun hab i
    · intro z _ hz
      by_cases hxz : ∀ j, j ≠ i → x j = z j
      · exfalso; apply hz; rw [Finset.mem_image]
        refine ⟨z i, Finset.mem_univ _, funext fun j => ?_⟩
        by_cases hji : j = i
        · subst hji; simp [f]
        · simp [f, hji, hxz j hji]
      · rw [ite_eq_right hxz, zero_mul]
  · rw [ite_eq_right hxy]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hxz : ∀ j, j ≠ i → x j = z j
    · have hzy : ¬ ∀ j, j ≠ i → z j = y j := fun h => hxy fun j hj => (hxz j hj).trans (h j hj)
      rw [ite_eq_right hzy, mul_zero]
    · rw [ite_eq_right hxz, zero_mul]

/-- Single-qubit Pauli conjugation by `liftSingleQubitGate i G`: only changes factor `i`. -/
lemma liftSingleQubitGate_conj_pauli {q : ℕ} (i : Fin q) (G : Matrix Qubit Qubit ℂ)
    (P : PauliString q) (s : ℂ) (p' : Pauli1)
    (h1 : G * pauli1Mat (P i) * Gᴴ = s • pauli1Mat p') :
    liftSingleQubitGate i G * pauliMat P * (liftSingleQubitGate i G)ᴴ =
      s • pauliMat (Function.update P i p') := by
  have hstep : ∀ (A B : Matrix Qubit Qubit ℂ) (Q : PauliString q),
      (liftSingleQubitGate i A * pauliMat Q * liftSingleQubitGate i B) =
      fun x y => (A * pauli1Mat (Q i) * B) (x i) (y i) *
        ∏ j ∈ Finset.univ.erase i, pauli1Mat (Q j) (x j) (y j) := by
    intro A B Q
    ext x y
    let fx : Qubit → QubitVec q := fun a j => if j = i then a else x j
    let fy : Qubit → QubitVec q := fun b j => if j = i then b else y j
    have hL : ∀ z : QubitVec q, (liftSingleQubitGate i A * pauliMat Q) x z =
        (A * pauli1Mat (Q i)) (x i) (z i) *
          ∏ j ∈ Finset.univ.erase i, pauli1Mat (Q j) (x j) (z j) := by
      intro z
      simp only [Matrix.mul_apply, liftSingleQubitGate, pauliMat_apply]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.image fx Finset.univ))]
      · rw [Finset.sum_image]
        · have hterm : ∀ a : Qubit,
              (if ∀ j, j ≠ i → x j = fx a j then A (x i) (fx a i) else 0) *
                ∏ j : Fin q, pauli1Mat (Q j) (fx a j) (z j) =
              (A (x i) a * pauli1Mat (Q i) a (z i)) *
                ∏ j ∈ Finset.univ.erase i, pauli1Mat (Q j) (x j) (z j) := by
            intro a
            have h1' : ∀ j, j ≠ i → x j = fx a j := fun j hj => by simp [fx, hj]
            have hfi : fx a i = a := by simp [fx]
            rw [ite_eq_left h1', hfi,
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hfi]
            have hprod : ∏ j ∈ Finset.univ.erase i, pauli1Mat (Q j) (fx a j) (z j) =
                ∏ j ∈ Finset.univ.erase i, pauli1Mat (Q j) (x j) (z j) := by
              refine Finset.prod_congr rfl fun j hj => ?_
              have hji : j ≠ i := Finset.ne_of_mem_erase hj
              simp [fx, hji]
            rw [hprod]; ring
          simp_rw [hterm, ← Finset.sum_mul]
        · intro a _ b _ hab; simpa [fx] using congrFun hab i
      · intro w _ hw
        by_cases hxw : ∀ j, j ≠ i → x j = w j
        · exfalso; apply hw; rw [Finset.mem_image]
          refine ⟨w i, Finset.mem_univ _, funext fun j => ?_⟩
          by_cases hji : j = i
          · subst hji; simp [fx]
          · simp [fx, hji, hxw j hji]
        · rw [ite_eq_right hxw, zero_mul]
    rw [Matrix.mul_apply]
    simp_rw [hL, liftSingleQubitGate]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.image fy Finset.univ))]
    · rw [Finset.sum_image]
      · have hterm : ∀ b : Qubit,
            ((A * pauli1Mat (Q i)) (x i) (fy b i) *
              ∏ j ∈ Finset.univ.erase i, pauli1Mat (Q j) (x j) (fy b j)) *
            (if ∀ j, j ≠ i → fy b j = y j then B (fy b i) (y i) else 0) =
            ((A * pauli1Mat (Q i)) (x i) b * B b (y i)) *
              ∏ j ∈ Finset.univ.erase i, pauli1Mat (Q j) (x j) (y j) := by
          intro b
          have h1' : ∀ j, j ≠ i → fy b j = y j := fun j hj => by simp [fy, hj]
          have hfi : fy b i = b := by simp [fy]
          rw [ite_eq_left h1', hfi]
          have hprod : ∏ j ∈ Finset.univ.erase i, pauli1Mat (Q j) (x j) (fy b j) =
              ∏ j ∈ Finset.univ.erase i, pauli1Mat (Q j) (x j) (y j) := by
            refine Finset.prod_congr rfl fun j hj => ?_
            have hji : j ≠ i := Finset.ne_of_mem_erase hj
            simp [fy, hji]
          rw [hprod]; ring
        simp_rw [hterm, ← Finset.sum_mul]
        rw [Matrix.mul_apply]
      · intro a _ b _ hab; simpa [fy] using congrFun hab i
    · intro w _ hw
      by_cases hwy : ∀ j, j ≠ i → w j = y j
      · exfalso; apply hw; rw [Finset.mem_image]
        refine ⟨w i, Finset.mem_univ _, funext fun j => ?_⟩
        by_cases hji : j = i
        · subst hji; simp [fy]
        · simp [fy, hji, hwy j hji]
      · rw [ite_eq_right hwy, mul_zero]
  rw [liftSingleQubitGate_conjTranspose, hstep G Gᴴ P]
  ext x y
  simp only [Matrix.smul_apply, pauliMat_apply, smul_eq_mul]
  rw [h1, Matrix.smul_apply, smul_eq_mul,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
  have hrest : ∏ j ∈ Finset.univ.erase i, pauli1Mat (Function.update P i p' j) (x j) (y j) =
      ∏ j ∈ Finset.univ.erase i, pauli1Mat (P j) (x j) (y j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest]; ring

/-- Single-qubit Hadamard conjugation of Pauli labels (`H P H†`). -/
def hadConjPauli1 : Pauli1 → Pauli1
  | .I => .I
  | .X => .Z
  | .Y => .Y
  | .Z => .X

/-- Single-qubit Hadamard conjugation sign (`±1`). -/
def hadConjSign : Pauli1 → ℝ
  | .Y => -1
  | _ => 1

lemma hadamard1_conj_pauli1 (p : Pauli1) :
    hadamard1Mat * pauli1Mat p * hadamard1Matᴴ = (hadConjSign p : ℂ) • pauli1Mat (hadConjPauli1 p) := by
  have hsq : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  cases p <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [hadamard1Mat, pauli1Mat, Qubit.X, Qubit.Y, Qubit.Z, hadConjSign, hadConjPauli1,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp [hsq] <;> ring

/-- Single-qubit `S` conjugation of Pauli labels (`S P S†`). -/
def sConjPauli1 : Pauli1 → Pauli1
  | .I => .I
  | .X => .Y
  | .Y => .X
  | .Z => .Z

def sConjSign : Pauli1 → ℝ
  | .Y => -1
  | _ => 1

lemma sGate1_conj_pauli1 (p : Pauli1) :
    sGate1Mat * pauli1Mat p * sGate1Matᴴ = (sConjSign p : ℂ) • pauli1Mat (sConjPauli1 p) := by
  cases p <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [sGate1Mat, pauli1Mat, Qubit.X, Qubit.Y, Qubit.Z, sConjSign, sConjPauli1,
      Matrix.mul_apply, Fin.sum_univ_two]

/-- Single-qubit `S†` conjugation of Pauli labels (`S† P S`). -/
def sDagConjPauli1 : Pauli1 → Pauli1
  | .I => .I
  | .X => .Y
  | .Y => .X
  | .Z => .Z

def sDagConjSign : Pauli1 → ℝ
  | .X => -1
  | _ => 1

lemma sDagGate1_conj_pauli1 (p : Pauli1) :
    sDagGate1Mat * pauli1Mat p * sDagGate1Matᴴ = (sDagConjSign p : ℂ) • pauli1Mat (sDagConjPauli1 p) := by
  cases p <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [sDagGate1Mat, pauli1Mat, Qubit.X, Qubit.Y, Qubit.Z, sDagConjSign, sDagConjPauli1,
      Matrix.mul_apply, Fin.sum_univ_two]

/-- Two-qubit CNOT conjugation target Pauli pair (`CNOT (pC ⊗ pT) CNOT†`). -/
def cnotConjPauli2 : Pauli1 → Pauli1 → Pauli1 × Pauli1
  | .I, .I => (.I, .I)
  | .I, .X => (.I, .X)
  | .I, .Y => (.Z, .Y)
  | .I, .Z => (.Z, .Z)
  | .X, .I => (.X, .X)
  | .X, .X => (.X, .I)
  | .X, .Y => (.Y, .Z)
  | .X, .Z => (.Y, .Y)
  | .Y, .I => (.Y, .X)
  | .Y, .X => (.Y, .I)
  | .Y, .Y => (.X, .Z)
  | .Y, .Z => (.X, .Y)
  | .Z, .I => (.Z, .I)
  | .Z, .X => (.Z, .X)
  | .Z, .Y => (.I, .Y)
  | .Z, .Z => (.I, .Z)

/-- Two-qubit CNOT conjugation sign (`±1`). -/
def cnotConjSign2 : Pauli1 → Pauli1 → ℝ
  | .X, .Z => -1
  | .Y, .Y => -1
  | _, _ => 1

private def cnot2Mat : Matrix (Qubit × Qubit) (Qubit × Qubit) ℂ :=
  fun x y => if x.1 = y.1 ∧ x.2 = (if y.1 = 1 then 1 - y.2 else y.2) then 1 else 0

private lemma cnot2Mat_mul_conj_apply (M : Matrix (Qubit × Qubit) (Qubit × Qubit) ℂ)
    (x y : Qubit × Qubit) :
    (cnot2Mat * M * cnot2Matᴴ) x y =
      M (x.1, if x.1 = 1 then 1 - x.2 else x.2) (y.1, if y.1 = 1 then 1 - y.2 else y.2) := by
  rcases x with ⟨x1, x2⟩
  rcases y with ⟨y1, y2⟩
  simp only [cnot2Mat, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases x1 <;> fin_cases x2 <;> fin_cases y1 <;> fin_cases y2 <;> simp

private lemma cnot2Mat_conj_pauli (pC pT : Pauli1) :
    cnot2Mat * (pauli1Mat pC ⊗ₖ pauli1Mat pT) * cnot2Matᴴ =
      (cnotConjSign2 pC pT : ℂ) •
        (pauli1Mat (cnotConjPauli2 pC pT).1 ⊗ₖ pauli1Mat (cnotConjPauli2 pC pT).2) := by
  ext ⟨x1, x2⟩ ⟨y1, y2⟩
  rw [cnot2Mat_mul_conj_apply]
  simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
  fin_cases x1 <;> fin_cases x2 <;> fin_cases y1 <;> fin_cases y2 <;>
    cases pC <;> cases pT <;>
    simp [pauli1Mat, Qubit.X, Qubit.Y, Qubit.Z, cnotConjSign2, cnotConjPauli2, Matrix.one_apply]

/-- Multi-qubit CNOT action on basis indices: flips `tgt` if `ctrl = 1`. -/
def cnotFlip {q : ℕ} (c t : Fin q) (x : QubitVec q) : QubitVec q :=
  Function.update x t (if x c = 1 then 1 - x t else x t)

lemma cnotFlip_involutive {q : ℕ} {c t : Fin q} (hne : c ≠ t) (x : QubitVec q) :
    cnotFlip c t (cnotFlip c t x) = x := by
  funext j
  by_cases hjt : j = t
  · subst hjt
    simp only [cnotFlip, Function.update_self, Function.update_of_ne hne]
    generalize x c = a; generalize x j = b
    fin_cases a <;> fin_cases b <;> decide
  · simp [cnotFlip, hjt]

lemma cnotQubitGate_eq_perm {q : ℕ} {c t : Fin q} (hne : c ≠ t) (x y : QubitVec q) :
    cnotQubitGate c t x y = if x = cnotFlip c t y then 1 else 0 := by
  unfold cnotQubitGate
  have hiff :
      ((∀ j : Fin q, j ≠ t → x j = y j) ∧ x t = if y c = 1 then 1 - y t else y t) ↔
      x = cnotFlip c t y := by
    constructor
    · rintro ⟨hother, ht⟩
      funext j
      by_cases hjt : j = t
      · subst hjt; simp [cnotFlip, ht]
      · simp [cnotFlip, hjt, hother j hjt]
    · intro h; subst h
      exact ⟨fun j hjt => by simp [cnotFlip, hjt], by simp [cnotFlip]⟩
  by_cases h : x = cnotFlip c t y
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

lemma cnotQubitGate_conj_pauli {q : ℕ} {c t : Fin q} (hne : c ≠ t) (P : PauliString q) :
    cnotQubitGate c t * pauliMat P * (cnotQubitGate c t)ᴴ =
      (cnotConjSign2 (P c) (P t) : ℂ) •
        pauliMat (Function.update (Function.update P c (cnotConjPauli2 (P c) (P t)).1)
          t (cnotConjPauli2 (P c) (P t)).2) := by
  rw [cnotQubitGate_conjTranspose c t hne]
  have hmul : ∀ (M : Matrix (QubitVec q) (QubitVec q) ℂ) (x y : QubitVec q),
      (cnotQubitGate c t * M * cnotQubitGate c t) x y = M (cnotFlip c t x) (cnotFlip c t y) := by
    intro M x y
    simp only [Matrix.mul_apply, cnotQubitGate_eq_perm hne]
    have hL : ∀ z, (∑ w : QubitVec q, (if x = cnotFlip c t w then (1 : ℂ) else 0) * M w z) =
        M (cnotFlip c t x) z := by
      intro z
      rw [Finset.sum_eq_single (cnotFlip c t x)]
      · simp [cnotFlip_involutive hne]
      · intro w _ hne'
        have hnot : x ≠ cnotFlip c t w := fun heq =>
          hne' (by rw [heq, cnotFlip_involutive hne])
        simp [hnot]
      · simp
    simp_rw [hL]
    rw [Finset.sum_eq_single (cnotFlip c t y)]
    · simp
    · intro z _ hne'; simp [hne']
    · simp
  ext x y
  rw [hmul]
  -- Compare with 2-qubit `cnot2Mat` identity
  have h2 := congrFun₂ (cnot2Mat_conj_pauli (P c) (P t)) (x c, x t) (y c, y t)
  have h2L : (cnot2Mat * (pauli1Mat (P c) ⊗ₖ pauli1Mat (P t)) * cnot2Matᴴ) (x c, x t) (y c, y t) =
      pauli1Mat (P c) ((cnotFlip c t x) c) ((cnotFlip c t y) c) *
      pauli1Mat (P t) ((cnotFlip c t x) t) ((cnotFlip c t y) t) := by
    rw [cnot2Mat_mul_conj_apply]
    simp [cnotFlip, Function.update_of_ne hne, Function.update_self, Matrix.kroneckerMap_apply]
  rw [h2L] at h2
  simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul] at h2
  simp only [pauliMat_apply, Matrix.smul_apply, smul_eq_mul]
  let S2 : Finset (Fin q) := (Finset.univ.erase c).erase t
  have hc_mem : c ∈ (Finset.univ : Finset (Fin q)) := Finset.mem_univ c
  have ht_mem : t ∈ (Finset.univ : Finset (Fin q)).erase c := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ t⟩
  rw [← Finset.mul_prod_erase Finset.univ _ hc_mem,
      ← Finset.mul_prod_erase (Finset.univ.erase c) _ ht_mem,
      ← Finset.mul_prod_erase Finset.univ _ hc_mem,
      ← Finset.mul_prod_erase (Finset.univ.erase c) _ ht_mem]
  have hrest : ∏ j ∈ S2, pauli1Mat (P j) (cnotFlip c t x j) (cnotFlip c t y j) =
      ∏ j ∈ S2, pauli1Mat
        (Function.update (Function.update P c (cnotConjPauli2 (P c) (P t)).1)
          t (cnotConjPauli2 (P c) (P t)).2 j) (x j) (y j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hjt : j ≠ t := (Finset.mem_erase.mp hj).1
    have hjc : j ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    simp [cnotFlip, hjt, hjc]
  rw [Function.update_of_ne hne, Function.update_self, Function.update_self]
  change (pauli1Mat (P c) (cnotFlip c t x c) (cnotFlip c t y c) *
      (pauli1Mat (P t) (cnotFlip c t x t) (cnotFlip c t y t) *
        ∏ j ∈ S2, pauli1Mat (P j) (cnotFlip c t x j) (cnotFlip c t y j))) = _
  rw [← mul_assoc, h2, hrest]
  ring

/-- Inductive predicate certifying that a `CliffordTGate` word is purely Clifford
    (built from `H`, `S = [T, T]`, `S† = [Tdag, Tdag]`, and `CNOT`), so it normalizes the
    multi-qubit Pauli group with exact `±1` signs. -/
inductive IsPureClifford {q : ℕ} : List (CliffordTGate q) → Prop
  | nil : IsPureClifford []
  | H (i : Fin q) {w} : IsPureClifford w → IsPureClifford (.H i :: w)
  | S (i : Fin q) {w} : IsPureClifford w → IsPureClifford (.T i :: .T i :: w)
  | Sdag (i : Fin q) {w} : IsPureClifford w → IsPureClifford (.Tdag i :: .Tdag i :: w)
  | CNOT (c t : Fin q) (hne : c ≠ t) {w} : IsPureClifford w → IsPureClifford (.CNOT c t hne :: w)

lemma IsPureClifford.append {q : ℕ} {w₁ w₂ : List (CliffordTGate q)}
    (h₁ : IsPureClifford w₁) (h₂ : IsPureClifford w₂) :
    IsPureClifford (w₁ ++ w₂) := by
  induction h₁ with
  | nil => exact h₂
  | H i _ ih => exact .H i ih
  | S i _ ih => exact .S i ih
  | Sdag i _ ih => exact .Sdag i ih
  | CNOT c t hne _ ih => exact .CNOT c t hne ih

/-- Pure Clifford words conjugate EVERY Pauli string `P` to `(s : ℂ) • pauliMat P'` (`s ∈ {±1}`). -/
theorem IsPureClifford.conj_pauli {q : ℕ} {w : List (CliffordTGate q)} (hw : IsPureClifford w) :
    ∀ P : PauliString q, ∃ (s : ℝ) (P' : PauliString q), (s = 1 ∨ s = -1) ∧
      evalCliffordTWord w * pauliMat P * (evalCliffordTWord w)ᴴ = (s : ℂ) • pauliMat P' := by
  induction hw with
  | nil =>
    intro P; exact ⟨1, P, Or.inl rfl, by simp [evalCliffordTWord]⟩
  | @H i ws _ ih =>
    intro P
    rcases ih P with ⟨s, P', hs, heq⟩
    refine ⟨s * hadConjSign (P' i), Function.update P' i (hadConjPauli1 (P' i)), ?_, ?_⟩
    · rcases hs with rfl | rfl <;> cases P' i <;> simp [hadConjSign]
    · simp only [evalCliffordTWord, evalCliffordTGate, Matrix.conjTranspose_mul]
      calc liftSingleQubitGate i hadamard1Mat * evalCliffordTWord ws * pauliMat P *
            ((evalCliffordTWord ws)ᴴ * (liftSingleQubitGate i hadamard1Mat)ᴴ)
          = liftSingleQubitGate i hadamard1Mat *
              (evalCliffordTWord ws * pauliMat P * (evalCliffordTWord ws)ᴴ) *
              (liftSingleQubitGate i hadamard1Mat)ᴴ := by simp only [Matrix.mul_assoc]
        _ = (s : ℂ) • (liftSingleQubitGate i hadamard1Mat * pauliMat P' *
              (liftSingleQubitGate i hadamard1Mat)ᴴ) := by
            rw [heq, Matrix.mul_smul, Matrix.smul_mul]
        _ = (s : ℂ) • ((hadConjSign (P' i) : ℂ) • pauliMat (Function.update P' i (hadConjPauli1 (P' i)))) := by
            rw [liftSingleQubitGate_conj_pauli i hadamard1Mat P' _ _ (hadamard1_conj_pauli1 (P' i))]
        _ = ((s * hadConjSign (P' i) : ℝ) : ℂ) • pauliMat _ := by rw [smul_smul]; push_cast; rfl
  | @S i ws _ ih =>
    intro P
    rcases ih P with ⟨s, P', hs, heq⟩
    refine ⟨s * sConjSign (P' i), Function.update P' i (sConjPauli1 (P' i)), ?_, ?_⟩
    · rcases hs with rfl | rfl <;> cases P' i <;> simp [sConjSign]
    · have hS : evalCliffordTGate (.T i) * evalCliffordTGate (.T i) = liftSingleQubitGate i sGate1Mat := by
        simp [evalCliffordTGate, liftSingleQubitGate_mul, tGate1Mat_mul_self]
      have hW : evalCliffordTWord (.T i :: .T i :: ws) = liftSingleQubitGate i sGate1Mat * evalCliffordTWord ws := by
        simp only [evalCliffordTWord, ← Matrix.mul_assoc, hS]
      rw [hW, Matrix.conjTranspose_mul]
      calc liftSingleQubitGate i sGate1Mat * evalCliffordTWord ws * pauliMat P *
            ((evalCliffordTWord ws)ᴴ * (liftSingleQubitGate i sGate1Mat)ᴴ)
          = liftSingleQubitGate i sGate1Mat *
              (evalCliffordTWord ws * pauliMat P * (evalCliffordTWord ws)ᴴ) *
              (liftSingleQubitGate i sGate1Mat)ᴴ := by simp only [Matrix.mul_assoc]
        _ = (s : ℂ) • (liftSingleQubitGate i sGate1Mat * pauliMat P' *
              (liftSingleQubitGate i sGate1Mat)ᴴ) := by
            rw [heq, Matrix.mul_smul, Matrix.smul_mul]
        _ = (s : ℂ) • ((sConjSign (P' i) : ℂ) • pauliMat (Function.update P' i (sConjPauli1 (P' i)))) := by
            rw [liftSingleQubitGate_conj_pauli i sGate1Mat P' _ _ (sGate1_conj_pauli1 (P' i))]
        _ = ((s * sConjSign (P' i) : ℝ) : ℂ) • pauliMat _ := by rw [smul_smul]; push_cast; rfl
  | @Sdag i ws _ ih =>
    intro P
    rcases ih P with ⟨s, P', hs, heq⟩
    refine ⟨s * sDagConjSign (P' i), Function.update P' i (sDagConjPauli1 (P' i)), ?_, ?_⟩
    · rcases hs with rfl | rfl <;> cases P' i <;> simp [sDagConjSign]
    · have hS : evalCliffordTGate (.Tdag i) * evalCliffordTGate (.Tdag i) = liftSingleQubitGate i sDagGate1Mat := by
        simp [evalCliffordTGate, liftSingleQubitGate_mul, tDagGate1Mat_mul_self]
      have hW : evalCliffordTWord (.Tdag i :: .Tdag i :: ws) = liftSingleQubitGate i sDagGate1Mat * evalCliffordTWord ws := by
        simp only [evalCliffordTWord, ← Matrix.mul_assoc, hS]
      rw [hW, Matrix.conjTranspose_mul]
      calc liftSingleQubitGate i sDagGate1Mat * evalCliffordTWord ws * pauliMat P *
            ((evalCliffordTWord ws)ᴴ * (liftSingleQubitGate i sDagGate1Mat)ᴴ)
          = liftSingleQubitGate i sDagGate1Mat *
              (evalCliffordTWord ws * pauliMat P * (evalCliffordTWord ws)ᴴ) *
              (liftSingleQubitGate i sDagGate1Mat)ᴴ := by simp only [Matrix.mul_assoc]
        _ = (s : ℂ) • (liftSingleQubitGate i sDagGate1Mat * pauliMat P' *
              (liftSingleQubitGate i sDagGate1Mat)ᴴ) := by
            rw [heq, Matrix.mul_smul, Matrix.smul_mul]
        _ = (s : ℂ) • ((sDagConjSign (P' i) : ℂ) • pauliMat (Function.update P' i (sDagConjPauli1 (P' i)))) := by
            rw [liftSingleQubitGate_conj_pauli i sDagGate1Mat P' _ _ (sDagGate1_conj_pauli1 (P' i))]
        _ = ((s * sDagConjSign (P' i) : ℝ) : ℂ) • pauliMat _ := by rw [smul_smul]; push_cast; rfl
  | @CNOT c t hne ws _ ih =>
    intro P
    rcases ih P with ⟨s, P', hs, heq⟩
    refine ⟨s * cnotConjSign2 (P' c) (P' t),
      Function.update (Function.update P' c (cnotConjPauli2 (P' c) (P' t)).1)
        t (cnotConjPauli2 (P' c) (P' t)).2, ?_, ?_⟩
    · rcases hs with rfl | rfl <;> cases P' c <;> cases P' t <;> simp [cnotConjSign2]
    · simp only [evalCliffordTWord, evalCliffordTGate, Matrix.conjTranspose_mul]
      calc cnotQubitGate c t * evalCliffordTWord ws * pauliMat P *
            ((evalCliffordTWord ws)ᴴ * (cnotQubitGate c t)ᴴ)
          = cnotQubitGate c t *
              (evalCliffordTWord ws * pauliMat P * (evalCliffordTWord ws)ᴴ) *
              (cnotQubitGate c t)ᴴ := by simp only [Matrix.mul_assoc]
        _ = (s : ℂ) • (cnotQubitGate c t * pauliMat P' * (cnotQubitGate c t)ᴴ) := by
            rw [heq, Matrix.mul_smul, Matrix.smul_mul]
        _ = (s : ℂ) • ((cnotConjSign2 (P' c) (P' t) : ℂ) • pauliMat _) := by
            rw [cnotQubitGate_conj_pauli hne P']
        _ = ((s * cnotConjSign2 (P' c) (P' t) : ℝ) : ℂ) • pauliMat _ := by rw [smul_smul]; push_cast; rfl

/-- Single-qubit Pauli `Z` on coordinate `q₀`, identity elsewhere. -/
def singleZPauli (n : ℕ) (q₀ : Fin n) : PauliString n :=
  fun j => if j = q₀ then .Z else .I

/-- Pure-`Z` Pauli string with `Z` on every coordinate where `P j ≠ .I`. -/
def pauliZSupport {n : ℕ} (P : PauliString n) : PauliString n :=
  fun j => if P j = .I then .I else .Z

/-- Single-qubit basis-change word mapping `X ↦ Z`, `Y ↦ Z`, `Z ↦ Z`, `I ↦ I` on qubit `j`. -/
def basisToZGate {n : ℕ} (p : Pauli1) (j : Fin n) : List (CliffordTGate n) :=
  match p with
  | .X => [.H j]
  | .Y => [.H j, .Tdag j, .Tdag j]
  | _ => []

lemma basisToZGate_length_le {n : ℕ} (p : Pauli1) (j : Fin n) :
    (basisToZGate p j).length ≤ 3 := by
  cases p <;> simp [basisToZGate]

lemma basisToZGate_pureClifford {n : ℕ} (p : Pauli1) (j : Fin n) :
    IsPureClifford (basisToZGate p j) := by
  cases p <;> simp only [basisToZGate]
  · exact .nil
  · exact .H j .nil
  · exact .H j (.Sdag j .nil)
  · exact .nil

lemma basisToZGate_conj_pauli {n : ℕ} (P : PauliString n) (j : Fin n) :
    evalCliffordTWord (basisToZGate (P j) j) * pauliMat P *
      (evalCliffordTWord (basisToZGate (P j) j))ᴴ =
      pauliMat (Function.update P j (if P j = .I then .I else .Z)) := by
  cases h : P j
  · simp only [basisToZGate, evalCliffordTWord, Matrix.one_mul, Matrix.mul_one,
      Matrix.conjTranspose_one, ↓reduceIte]
    congr 1; funext k; by_cases hk : k = j <;> simp [hk, h]
  · simp only [basisToZGate, evalCliffordTWord, evalCliffordTGate, Matrix.mul_one,
      reduceCtorEq, ↓reduceIte]
    have h1 := liftSingleQubitGate_conj_pauli j hadamard1Mat P 1 .Z (by
      rw [h]; simpa [hadConjSign, hadConjPauli1] using hadamard1_conj_pauli1 .X)
    simpa using h1
  · simp only [basisToZGate, reduceCtorEq, ↓reduceIte]
    have hS : evalCliffordTWord ([.H j, .Tdag j, .Tdag j] : List (CliffordTGate n)) =
        liftSingleQubitGate j (hadamard1Mat * sDagGate1Mat) := by
      simp [evalCliffordTWord, evalCliffordTGate, liftSingleQubitGate_mul, tDagGate1Mat_mul_self]
    rw [hS]
    have h1 : (hadamard1Mat * sDagGate1Mat) * pauli1Mat (P j) * (hadamard1Mat * sDagGate1Mat)ᴴ =
        (1 : ℂ) • pauli1Mat .Z := by
      rw [h, Matrix.conjTranspose_mul]
      calc hadamard1Mat * sDagGate1Mat * pauli1Mat .Y * (sDagGate1Matᴴ * hadamard1Matᴴ)
          = hadamard1Mat * (sDagGate1Mat * pauli1Mat .Y * sDagGate1Matᴴ) * hadamard1Matᴴ := by
            simp only [Matrix.mul_assoc]
        _ = hadamard1Mat * pauli1Mat .X * hadamard1Matᴴ := by
            simpa [sDagConjSign, sDagConjPauli1] using congrArg (fun M => hadamard1Mat * M * hadamard1Matᴴ)
              (sDagGate1_conj_pauli1 .Y)
        _ = (1 : ℂ) • pauli1Mat .Z := by
            simpa [hadConjSign, hadConjPauli1] using hadamard1_conj_pauli1 .X
    simpa using liftSingleQubitGate_conj_pauli j (hadamard1Mat * sDagGate1Mat) P 1 .Z h1
  · simp only [basisToZGate, evalCliffordTWord, Matrix.one_mul, Matrix.mul_one,
      Matrix.conjTranspose_one, reduceCtorEq, ↓reduceIte]
    congr 1; funext k; by_cases hk : k = j <;> simp [hk, h]

/-- Full basis-change Clifford word mapping every Pauli coordinate of `P` to `I` or `Z`. -/
def pauliBasisToZAux {n : ℕ} (P : PauliString n) : List (Fin n) → List (CliffordTGate n)
  | [] => []
  | j :: js => basisToZGate (P j) j ++ pauliBasisToZAux P js

lemma pauliBasisToZAux_length_le {n : ℕ} (P : PauliString n) (js : List (Fin n)) :
    (pauliBasisToZAux P js).length ≤ 3 * js.length := by
  induction js with
  | nil => simp [pauliBasisToZAux]
  | cons j rest ih =>
    simp only [pauliBasisToZAux, List.length_append, List.length_cons]
    have := basisToZGate_length_le (P j) j
    omega

lemma pauliBasisToZAux_pureClifford {n : ℕ} (P : PauliString n) (js : List (Fin n)) :
    IsPureClifford (pauliBasisToZAux P js) := by
  induction js with
  | nil => exact .nil
  | cons j rest ih => exact (basisToZGate_pureClifford (P j) j).append ih

lemma pauliBasisToZAux_conj {n : ℕ} (P : PauliString n) :
    ∀ (js : List (Fin n)), js.Nodup →
      evalCliffordTWord (pauliBasisToZAux P js) * pauliMat P *
        (evalCliffordTWord (pauliBasisToZAux P js))ᴴ =
        pauliMat (fun k => if k ∈ js then (if P k = .I then .I else .Z) else P k)
  | [], _ => by simp [pauliBasisToZAux, evalCliffordTWord]
  | j :: rest, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [pauliBasisToZAux, evalCliffordTWord_append, Matrix.conjTranspose_mul]
    set Q : PauliString n := fun k => if k ∈ rest then (if P k = .I then .I else .Z) else P k
    have hQj : Q j = P j := by simp [Q, hnd.1]
    calc evalCliffordTWord (basisToZGate (P j) j) * evalCliffordTWord (pauliBasisToZAux P rest) *
          pauliMat P * ((evalCliffordTWord (pauliBasisToZAux P rest))ᴴ *
            (evalCliffordTWord (basisToZGate (P j) j))ᴴ)
        = evalCliffordTWord (basisToZGate (P j) j) *
            (evalCliffordTWord (pauliBasisToZAux P rest) * pauliMat P *
              (evalCliffordTWord (pauliBasisToZAux P rest))ᴴ) *
            (evalCliffordTWord (basisToZGate (P j) j))ᴴ := by simp only [Matrix.mul_assoc]
      _ = evalCliffordTWord (basisToZGate (Q j) j) * pauliMat Q *
            (evalCliffordTWord (basisToZGate (Q j) j))ᴴ := by
          rw [pauliBasisToZAux_conj P rest hnd.2, hQj]
      _ = pauliMat (Function.update Q j (if Q j = .I then .I else .Z)) :=
          basisToZGate_conj_pauli Q j
      _ = pauliMat (fun k => if k ∈ j :: rest then (if P k = .I then .I else .Z) else P k) := by
          congr 1; funext k
          by_cases hkj : k = j
          · subst hkj; simp [hQj]
          · simp [Q, hkj]

/-- CNOT ladder cancelling every `Z` outside `q₀` into `Z_{q₀}`. -/
def cnotLadderAux {n : ℕ} (P : PauliString n) (q₀ : Fin n) : List (Fin n) → List (CliffordTGate n)
  | [] => []
  | j :: rest =>
      (if h : j ≠ q₀ ∧ P j ≠ .I then [.CNOT j q₀ h.1] else []) ++ cnotLadderAux P q₀ rest

lemma cnotLadderAux_length_le {n : ℕ} (P : PauliString n) (q₀ : Fin n) (js : List (Fin n)) :
    (cnotLadderAux P q₀ js).length ≤ js.length := by
  induction js with
  | nil => simp [cnotLadderAux]
  | cons j rest ih =>
    simp only [cnotLadderAux, List.length_append, List.length_cons]
    split_ifs <;> simp <;> omega

lemma cnotLadderAux_pureClifford {n : ℕ} (P : PauliString n) (q₀ : Fin n) (js : List (Fin n)) :
    IsPureClifford (cnotLadderAux P q₀ js) := by
  induction js with
  | nil => exact .nil
  | cons j rest ih =>
    simp only [cnotLadderAux]
    split_ifs with h
    · exact .CNOT j q₀ h.1 ih
    · exact ih

lemma cnotLadderAux_conj {n : ℕ} (P : PauliString n) (q₀ : Fin n) (hq₀ : P q₀ ≠ .I) :
    ∀ (js : List (Fin n)), js.Nodup →
      evalCliffordTWord (cnotLadderAux P q₀ js) * pauliMat (pauliZSupport P) *
        (evalCliffordTWord (cnotLadderAux P q₀ js))ᴴ =
        pauliMat (fun k => if k ∈ js ∧ k ≠ q₀ then .I else pauliZSupport P k)
  | [], _ => by simp [cnotLadderAux, evalCliffordTWord]
  | j :: rest, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [cnotLadderAux, evalCliffordTWord_append, Matrix.conjTranspose_mul]
    set Q : PauliString n := fun k => if k ∈ rest ∧ k ≠ q₀ then .I else pauliZSupport P k
    have hQq0 : Q q₀ = .Z := by simp [Q, pauliZSupport, hq₀]
    have hQj : Q j = pauliZSupport P j := by simp [Q, hnd.1]
    have hstep :
        evalCliffordTWord (if h : j ≠ q₀ ∧ P j ≠ .I then [.CNOT j q₀ h.1] else []) *
          pauliMat Q *
          (evalCliffordTWord (if h : j ≠ q₀ ∧ P j ≠ .I then [.CNOT j q₀ h.1] else []))ᴴ =
        pauliMat (fun k => if k ∈ j :: rest ∧ k ≠ q₀ then .I else pauliZSupport P k) := by
      split_ifs with h
      · simp only [evalCliffordTWord, evalCliffordTGate, Matrix.mul_one]
        have hQjZ : Q j = .Z := by rw [hQj]; simp [pauliZSupport, h.2]
        rw [cnotQubitGate_conj_pauli h.1 Q, hQjZ, hQq0]
        simp only [cnotConjSign2, cnotConjPauli2, Complex.ofReal_one, one_smul]
        congr 1; funext k
        by_cases hkq : k = q₀
        · subst hkq; simp [Function.update_self, pauliZSupport, hq₀]
        · by_cases hkj : k = j
          · subst hkj; simp [Function.update_self, h.1]
          · simp [Function.update_of_ne hkq, Q, hkj]
      · simp only [evalCliffordTWord, Matrix.conjTranspose_one, Matrix.one_mul,
          Matrix.mul_one]
        congr 1; funext k
        by_cases hkj : k = j
        · subst hkj
          by_cases hkq : k = q₀
          · subst hkq; simp [Q]
          · have hPI : P k = .I := by by_contra hne; exact h ⟨hkq, hne⟩
            dsimp only [Q]
            split_ifs <;> simp [pauliZSupport, hPI]
        · simp [Q, hkj]
    calc evalCliffordTWord (if h : j ≠ q₀ ∧ P j ≠ .I then [.CNOT j q₀ h.1] else []) *
          evalCliffordTWord (cnotLadderAux P q₀ rest) * pauliMat (pauliZSupport P) *
          ((evalCliffordTWord (cnotLadderAux P q₀ rest))ᴴ *
            (evalCliffordTWord (if h : j ≠ q₀ ∧ P j ≠ .I then [.CNOT j q₀ h.1] else []))ᴴ)
        = evalCliffordTWord (if h : j ≠ q₀ ∧ P j ≠ .I then [.CNOT j q₀ h.1] else []) *
            (evalCliffordTWord (cnotLadderAux P q₀ rest) * pauliMat (pauliZSupport P) *
              (evalCliffordTWord (cnotLadderAux P q₀ rest))ᴴ) *
            (evalCliffordTWord (if h : j ≠ q₀ ∧ P j ≠ .I then [.CNOT j q₀ h.1] else []))ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = evalCliffordTWord (if h : j ≠ q₀ ∧ P j ≠ .I then [.CNOT j q₀ h.1] else []) *
            pauliMat Q *
            (evalCliffordTWord (if h : j ≠ q₀ ∧ P j ≠ .I then [.CNOT j q₀ h.1] else []))ᴴ := by
          rw [cnotLadderAux_conj P q₀ hq₀ rest hnd.2]
      _ = _ := hstep

/-- Exact ancilla-free Clifford word (`≤ 4 * n` gates) mapping any non-identity Pauli string `P`
    (with `P q₀ ≠ .I`) to `singleZPauli n q₀`. -/
def singlePauliToZ {n : ℕ} (P : PauliString n) (q₀ : Fin n) : List (CliffordTGate n) :=
  cnotLadderAux P q₀ (List.finRange n) ++ pauliBasisToZAux P (List.finRange n)

lemma singlePauliToZ_length_le {n : ℕ} (P : PauliString n) (q₀ : Fin n) :
    (singlePauliToZ P q₀).length ≤ 4 * n := by
  unfold singlePauliToZ
  rw [List.length_append]
  have h1 := cnotLadderAux_length_le P q₀ (List.finRange n)
  have h2 := pauliBasisToZAux_length_le P (List.finRange n)
  rw [List.length_finRange] at h1 h2
  omega

lemma singlePauliToZ_pureClifford {n : ℕ} (P : PauliString n) (q₀ : Fin n) :
    IsPureClifford (singlePauliToZ P q₀) :=
  (cnotLadderAux_pureClifford P q₀ _).append (pauliBasisToZAux_pureClifford P _)

lemma singlePauliToZ_conj {n : ℕ} (P : PauliString n) (q₀ : Fin n) (hq₀ : P q₀ ≠ .I) :
    evalCliffordTWord (singlePauliToZ P q₀) * pauliMat P *
      (evalCliffordTWord (singlePauliToZ P q₀))ᴴ = pauliMat (singleZPauli n q₀) := by
  unfold singlePauliToZ
  rw [evalCliffordTWord_append, Matrix.conjTranspose_mul]
  have h1 : evalCliffordTWord (pauliBasisToZAux P (List.finRange n)) * pauliMat P *
      (evalCliffordTWord (pauliBasisToZAux P (List.finRange n)))ᴴ = pauliMat (pauliZSupport P) := by
    rw [pauliBasisToZAux_conj P (List.finRange n) (List.nodup_finRange n)]
    congr 1; funext k; simp [pauliZSupport, List.mem_finRange]
  have h2 : evalCliffordTWord (cnotLadderAux P q₀ (List.finRange n)) * pauliMat (pauliZSupport P) *
      (evalCliffordTWord (cnotLadderAux P q₀ (List.finRange n)))ᴴ = pauliMat (singleZPauli n q₀) := by
    rw [cnotLadderAux_conj P q₀ hq₀ (List.finRange n) (List.nodup_finRange n)]
    congr 1; funext k
    by_cases hkq : k = q₀
    · subst hkq; simp [singleZPauli, pauliZSupport, hq₀]
    · simp [singleZPauli, List.mem_finRange, hkq]
  calc evalCliffordTWord (cnotLadderAux P q₀ (List.finRange n)) *
        evalCliffordTWord (pauliBasisToZAux P (List.finRange n)) * pauliMat P *
        ((evalCliffordTWord (pauliBasisToZAux P (List.finRange n)))ᴴ *
          (evalCliffordTWord (cnotLadderAux P q₀ (List.finRange n)))ᴴ)
      = evalCliffordTWord (cnotLadderAux P q₀ (List.finRange n)) *
          (evalCliffordTWord (pauliBasisToZAux P (List.finRange n)) * pauliMat P *
            (evalCliffordTWord (pauliBasisToZAux P (List.finRange n)))ᴴ) *
          (evalCliffordTWord (cnotLadderAux P q₀ (List.finRange n)))ᴴ := by simp only [Matrix.mul_assoc]
    _ = pauliMat (singleZPauli n q₀) := by rw [h1, h2]

/-- Exact ancilla-free Clifford+T word (`≤ 8 * n + 2` gates) realizing
    `reversedShiftUnitary (pauliHerm P) s = exp(+i s (π/4) P)` up to a global phase. -/
def pauliExpPi4Word {n : ℕ} (P : PauliString n) (s : ℝ) : List (CliffordTGate n) :=
  if h : ∃ q₀ : Fin n, P q₀ ≠ .I then
    let q₀ := Classical.choose h
    let w₀ := singlePauliToZ P q₀
    cliffordTWordInv w₀ ++ (if 0 ≤ s then [.Tdag q₀, .Tdag q₀] else [.T q₀, .T q₀]) ++ w₀
  else []

lemma pauliExpPi4Word_length_le {n : ℕ} (P : PauliString n) (s : ℝ) :
    (pauliExpPi4Word P s).length ≤ 8 * n + 2 := by
  unfold pauliExpPi4Word
  split_ifs with h h2
  · simp only [List.length_append, cliffordTWordInv_length, List.length_cons, List.length_nil]
    have := singlePauliToZ_length_le P (Classical.choose h)
    omega
  · simp only [List.length_append, cliffordTWordInv_length, List.length_cons, List.length_nil]
    have := singlePauliToZ_length_le P (Classical.choose h)
    omega
  · simp

private lemma pauli1Mat_Z_apply (a b : Qubit) :
    pauli1Mat .Z a b = if a = b then (if a = 0 then (1 : ℂ) else -1) else 0 := by
  fin_cases a <;> fin_cases b <;> simp [pauli1Mat, Qubit.Z]

private lemma singleZ_expPi4_eq {n : ℕ} (q₀ : Fin n) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∃ φ : ℝ, Complex.exp (Complex.I * (φ : ℂ)) •
      evalCliffordTWord (if 0 ≤ s then [.Tdag q₀, .Tdag q₀] else [.T q₀, .T q₀]) =
      reversedShiftUnitary (pauliHerm (singleZPauli n q₀)) s := by
  have hR : reversedShiftUnitary (pauliHerm (singleZPauli n q₀)) s =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) • (1 : Matrix (QubitVec n) (QubitVec n) ℂ) +
      (Complex.I * ((s * (Real.sqrt 2 / 2) : ℝ) : ℂ)) • pauliMat (singleZPauli n q₀) := by
    unfold reversedShiftUnitary
    rw [unitaryEvol_involution (pauliHerm (singleZPauli n q₀)) (pauliMat_sq_one _)]
    rcases hs with rfl | rfl
    · simp [Real.cos_pi_div_four, Real.sin_pi_div_four]
    · simp only [neg_neg, one_mul, Real.cos_pi_div_four, Real.sin_pi_div_four,
        pauliHerm_mat, neg_mul, Complex.ofReal_neg]
      congr 2; ring
  have hdiag : ∀ x y : QubitVec n,
      pauliMat (singleZPauli n q₀) x y =
      if x = y then (if x q₀ = 0 then (1 : ℂ) else -1) else 0 := by
    intro x y
    rw [pauliMat_apply]
    by_cases hxy : x = y
    · subst hxy
      rw [ite_eq_left rfl, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q₀)]
      have hrest : ∏ j ∈ Finset.univ.erase q₀, pauli1Mat (singleZPauli n q₀ j) (x j) (x j) = 1 := by
        refine Finset.prod_eq_one fun j hj => ?_
        simp [singleZPauli, Finset.ne_of_mem_erase hj, pauli1Mat]
      rw [hrest, mul_one]
      simp [singleZPauli, pauli1Mat_Z_apply]
    · rw [ite_eq_right hxy]
      have hex : ∃ j : Fin n, x j ≠ y j := by
        by_contra hall; push Not at hall; exact hxy (funext hall)
      rcases hex with ⟨j, hj⟩
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      by_cases hjq : j = q₀
      · subst hjq; simp [singleZPauli, pauli1Mat_Z_apply, hj]
      · simp [singleZPauli, hjq, pauli1Mat, hj]
  rcases hs with rfl | rfl
  · refine ⟨Real.pi / 4, ?_⟩
    simp only [show (0 : ℝ) ≤ 1 by norm_num, ↓reduceIte]
    have hS : evalCliffordTWord ([.Tdag q₀, .Tdag q₀] : List (CliffordTGate n)) =
        liftSingleQubitGate q₀ sDagGate1Mat := by
      simp [evalCliffordTWord, evalCliffordTGate, liftSingleQubitGate_mul, tDagGate1Mat_mul_self]
    rw [hS, hR]
    ext x y
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, hdiag,
      liftSingleQubitGate, one_mul]
    have he : Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) =
        ((Real.sqrt 2 / 2 : ℝ) : ℂ) + Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_four, Real.sin_pi_div_four]
      ring
    by_cases hxy : x = y
    · subst hxy
      have hother : ∀ j : Fin n, j ≠ q₀ → x j = x j := fun _ _ => rfl
      rw [ite_eq_left hother, ite_eq_left rfl, ite_eq_left rfl, he]
      generalize x q₀ = a
      fin_cases a
      · simp [sDagGate1Mat]
      · simp [sDagGate1Mat]; ring_nf; simp; ring
    · rw [ite_eq_right hxy, ite_eq_right hxy, mul_zero, mul_zero, add_zero]
      by_cases hother : ∀ j : Fin n, j ≠ q₀ → x j = y j
      · have hne : x q₀ ≠ y q₀ := fun hq => hxy (funext fun j => by
          by_cases h : j = q₀; exact h ▸ hq; exact hother j h)
        rw [ite_eq_left hother]
        simp [sDagGate1Mat, hne]
      · rw [ite_eq_right hother, mul_zero]
  · refine ⟨-(Real.pi / 4), ?_⟩
    simp only [show ¬ ((0 : ℝ) ≤ -1) by norm_num, ↓reduceIte]
    have hS : evalCliffordTWord ([.T q₀, .T q₀] : List (CliffordTGate n)) =
        liftSingleQubitGate q₀ sGate1Mat := by
      simp [evalCliffordTWord, evalCliffordTGate, liftSingleQubitGate_mul, tGate1Mat_mul_self]
    rw [hS, hR]
    ext x y
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, hdiag,
      liftSingleQubitGate]
    have he : Complex.exp (Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ)) =
        ((Real.sqrt 2 / 2 : ℝ) : ℂ) - Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
      push_cast; ring
    by_cases hxy : x = y
    · subst hxy
      have hother : ∀ j : Fin n, j ≠ q₀ → x j = x j := fun _ _ => rfl
      rw [ite_eq_left hother, ite_eq_left rfl, ite_eq_left rfl, he]
      generalize x q₀ = a
      fin_cases a
      · simp [sGate1Mat]; ring
      · simp [sGate1Mat]; ring_nf; simp; ring
    · rw [ite_eq_right hxy, ite_eq_right hxy, mul_zero, mul_zero, add_zero]
      by_cases hother : ∀ j : Fin n, j ≠ q₀ → x j = y j
      · have hne : x q₀ ≠ y q₀ := fun hq => hxy (funext fun j => by
          by_cases h : j = q₀; exact h ▸ hq; exact hother j h)
        rw [ite_eq_left hother]
        simp [sGate1Mat, hne]
      · rw [ite_eq_right hother, mul_zero]

/-- Exact realization of `reversedShiftUnitary (pauliHerm P) s` up to global phase. -/
theorem pauliExpPi4Word_spec {n : ℕ} (P : PauliString n) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∃ φ : ℝ, Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord (pauliExpPi4Word P s) =
      reversedShiftUnitary (pauliHerm P) s := by
  unfold pauliExpPi4Word
  by_cases h : ∃ q₀ : Fin n, P q₀ ≠ .I
  · simp only [h, ↓reduceDIte]
    set q₀ := Classical.choose h
    have hq₀ : P q₀ ≠ .I := Classical.choose_spec h
    set w₀ := singlePauliToZ P q₀
    set U₀ := evalCliffordTWord w₀
    have hU₀_mem : U₀ ∈ Matrix.unitaryGroup (QubitVec n) ℂ := evalCliffordTWord_mem_unitary w₀
    have hU₀L : U₀ᴴ * U₀ = 1 := (Matrix.mem_unitaryGroup_iff').mp hU₀_mem
    have hU₀R : U₀ * U₀ᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hU₀_mem
    obtain ⟨φ, hφ⟩ := singleZ_expPi4_eq q₀ hs
    refine ⟨φ, ?_⟩
    rw [evalCliffordTWord_append, evalCliffordTWord_append, evalCliffordTWord_inv]
    have hmid : Complex.exp (Complex.I * (φ : ℂ)) •
        (U₀ᴴ * evalCliffordTWord (if 0 ≤ s then [.Tdag q₀, .Tdag q₀] else [.T q₀, .T q₀]) * U₀) =
        U₀ᴴ * reversedShiftUnitary (pauliHerm (singleZPauli n q₀)) s * U₀ := by
      rw [← hφ, Matrix.mul_smul, Matrix.smul_mul]
    rw [hmid]
    have hconj : U₀ᴴ * pauliMat (singleZPauli n q₀) * U₀ = pauliMat P := by
      have hc := singlePauliToZ_conj P q₀ hq₀
      calc U₀ᴴ * pauliMat (singleZPauli n q₀) * U₀
          = U₀ᴴ * (U₀ * pauliMat P * U₀ᴴ) * U₀ := by rw [hc]
        _ = (U₀ᴴ * U₀) * pauliMat P * (U₀ᴴ * U₀) := by simp only [Matrix.mul_assoc]
        _ = pauliMat P := by rw [hU₀L, Matrix.one_mul, Matrix.mul_one]
    unfold reversedShiftUnitary
    rw [unitaryEvol_involution (pauliHerm (singleZPauli n q₀)) (pauliMat_sq_one _),
        unitaryEvol_involution (pauliHerm P) (pauliMat_sq_one _)]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      pauliHerm_mat, hU₀L, hconj]
  · simp only [h, ↓reduceDIte, evalCliffordTWord]
    push Not at h
    have hP1 : pauliMat P = 1 := by
      ext x y
      rw [pauliMat_apply, Matrix.one_apply]
      by_cases hxy : x = y
      · subst hxy; simp [h, pauli1Mat]
      · simp only [hxy, ↓reduceIte]
        have hex : ∃ j, x j ≠ y j := by by_contra hall; push Not at hall; exact hxy (funext hall)
        rcases hex with ⟨j, hj⟩
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [h j, pauli1Mat, hj])
    refine ⟨s * (Real.pi / 4), ?_⟩
    unfold reversedShiftUnitary
    rw [unitaryEvol_involution (pauliHerm P) (pauliMat_sq_one P), pauliHerm_mat, hP1, ← add_smul]
    congr 1
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rcases hs with rfl | rfl
    · simp [Real.cos_pi_div_four, Real.sin_pi_div_four]; ring
    · simp [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring

/-- Every canonical Majorana word `majoranaWord n S` equals `(σ : ℂ) • pauliMat P` with `σ ∈ {±1}`. -/
lemma majoranaWord_eq_sign_pauliMat_core (n : ℕ) (S : Finset (Fin (2 * n))) :
    ∃ (σ : ℝ) (P : PauliString n), (σ = 1 ∨ σ = -1) ∧
      majoranaWord n S = (σ : ℂ) • pauliMat P := by
  -- Prove by induction on sorted list of Majorana indices using `pauli1Mat` product closure.
  have h1mul : ∀ (p q : Pauli1), ∃ (c : ℂ) (r : Pauli1),
      (c = 1 ∨ c = -1 ∨ c = Complex.I ∨ c = -Complex.I) ∧
      pauli1Mat p * pauli1Mat q = c • pauli1Mat r := by
    intro p q
    cases p <;> cases q
    · exact ⟨1, .I, Or.inl rfl, by simp [pauli1Mat]⟩
    · exact ⟨1, .X, Or.inl rfl, by simp [pauli1Mat]⟩
    · exact ⟨1, .Y, Or.inl rfl, by simp [pauli1Mat]⟩
    · exact ⟨1, .Z, Or.inl rfl, by simp [pauli1Mat]⟩
    · exact ⟨1, .X, Or.inl rfl, by simp [pauli1Mat]⟩
    · exact ⟨1, .I, Or.inl rfl, by simpa [pauli1Mat] using pauli1Mat_sq_one .X⟩
    · exact ⟨Complex.I, .Z, Or.inr (Or.inr (Or.inl rfl)), by
        ext a b; fin_cases a <;> fin_cases b <;>
          simp [pauli1Mat, Qubit.X, Qubit.Y, Qubit.Z, Matrix.mul_apply, Fin.sum_univ_two]⟩
    · exact ⟨-Complex.I, .Y, Or.inr (Or.inr (Or.inr rfl)), by
        ext a b; fin_cases a <;> fin_cases b <;>
          simp [pauli1Mat, Qubit.X, Qubit.Y, Qubit.Z, Matrix.mul_apply, Fin.sum_univ_two]⟩
    · exact ⟨1, .Y, Or.inl rfl, by simp [pauli1Mat]⟩
    · exact ⟨-Complex.I, .Z, Or.inr (Or.inr (Or.inr rfl)), by
        ext a b; fin_cases a <;> fin_cases b <;>
          simp [pauli1Mat, Qubit.X, Qubit.Y, Qubit.Z, Matrix.mul_apply, Fin.sum_univ_two]⟩
    · exact ⟨1, .I, Or.inl rfl, by simpa [pauli1Mat] using pauli1Mat_sq_one .Y⟩
    · exact ⟨Complex.I, .X, Or.inr (Or.inr (Or.inl rfl)), by
        ext a b; fin_cases a <;> fin_cases b <;>
          simp [pauli1Mat, Qubit.X, Qubit.Y, Qubit.Z, Matrix.mul_apply, Fin.sum_univ_two]⟩
    · exact ⟨1, .Z, Or.inl rfl, by simp [pauli1Mat]⟩
    · exact ⟨Complex.I, .Y, Or.inr (Or.inr (Or.inl rfl)), by
        ext a b; fin_cases a <;> fin_cases b <;>
          simp [pauli1Mat, Qubit.X, Qubit.Y, Qubit.Z, Matrix.mul_apply, Fin.sum_univ_two]⟩
    · exact ⟨-Complex.I, .X, Or.inr (Or.inr (Or.inr rfl)), by
        ext a b; fin_cases a <;> fin_cases b <;>
          simp [pauli1Mat, Qubit.X, Qubit.Y, Qubit.Z, Matrix.mul_apply, Fin.sum_univ_two]⟩
    · exact ⟨1, .I, Or.inl rfl, by simpa [pauli1Mat] using pauli1Mat_sq_one .Z⟩
  have hmulP : ∀ (P Q : PauliString n), ∃ (c : ℂ) (R : PauliString n),
      (c = 1 ∨ c = -1 ∨ c = Complex.I ∨ c = -Complex.I) ∧
      pauliMat P * pauliMat Q = c • pauliMat R := by
    intro P Q
    choose c R hc hR using fun j : Fin n => h1mul (P j) (Q j)
    refine ⟨∏ j : Fin n, c j, R, ?_, ?_⟩
    · have hprod : ∀ (s : Finset (Fin n)),
          (∏ j ∈ s, c j) = 1 ∨ (∏ j ∈ s, c j) = -1 ∨
          (∏ j ∈ s, c j) = Complex.I ∨ (∏ j ∈ s, c j) = -Complex.I := by
        intro s; induction s using Finset.induction_on with
        | empty => exact Or.inl (by simp)
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha]
          rcases hc a with h1 | h1 | h1 | h1 <;> rcases ih with h2 | h2 | h2 | h2 <;>
            simp [h1, h2]
      exact hprod Finset.univ
    · ext x y
      rw [pauliMat_mul_apply]
      simp only [Matrix.smul_apply, pauliMat_apply, smul_eq_mul, hR, ← Finset.prod_mul_distrib]
  have hlist : ∀ (L : List (Fin (2 * n))), ∃ (c : ℂ) (P : PauliString n),
      (c = 1 ∨ c = -1 ∨ c = Complex.I ∨ c = -Complex.I) ∧
      majoranaListProd n L = c • pauliMat P := by
    intro L; induction L with
    | nil =>
      refine ⟨1, fun _ => .I, Or.inl rfl, ?_⟩
      ext x y
      simp only [majoranaListProd, one_smul, pauliMat_apply, pauli1Mat, Matrix.one_apply]
      by_cases hxy : x = y
      · subst hxy; simp
      · simp only [hxy, ↓reduceIte]
        have hex : ∃ j, x j ≠ y j := by by_contra hall; push Not at hall; exact hxy (funext hall)
        rcases hex with ⟨j, hj⟩
        exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])).symm
    | cons a rest ih =>
      rcases ih with ⟨c1, P1, hc1, h1⟩
      rcases hmulP (majoranaPauli n a) P1 with ⟨c2, P2, hc2, h2⟩
      refine ⟨c1 * c2, P2, ?_, ?_⟩
      · rcases hc1 with rfl | rfl | rfl | rfl <;> rcases hc2 with rfl | rfl | rfl | rfl <;> simp
      · simp only [majoranaListProd, h1, majoranaMat, Matrix.mul_smul, h2, smul_smul]
  rcases hlist (S.sort (· ≤ ·)) with ⟨c, P, hc, hL⟩
  have hW : majoranaWord n S = (majoranaPhase S.card * c) • pauliMat P := by
    unfold majoranaWord; rw [hL, smul_smul]
  -- Since both `majoranaWord n S` and `pauliMat P` are Hermitian involutions, `majoranaPhase * c ∈ {±1}`!
  set α : ℂ := majoranaPhase S.card * c
  have hα_fourth : α = 1 ∨ α = -1 ∨ α = Complex.I ∨ α = -Complex.I := by
    have hph : majoranaPhase S.card = 1 ∨ majoranaPhase S.card = Complex.I := by
      unfold majoranaPhase; split_ifs <;> simp
    rcases hph with h1 | h1 <;> rcases hc with rfl | rfl | rfl | rfl <;> simp [α, h1]
  have hstar : star α = α := by
    have hH : (α • pauliMat P)ᴴ = α • pauliMat P := by
      rw [← hW]; exact (majoranaWord_hermitian n S).eq
    rw [Matrix.conjTranspose_smul, (pauliMat_hermitian P).eq] at hH
    have h1 : (star α) • (1 : Matrix (QubitVec n) (QubitVec n) ℂ) = α • 1 := by
      calc (star α) • (1 : Matrix (QubitVec n) (QubitVec n) ℂ)
          = ((star α) • pauliMat P) * pauliMat P := by rw [Matrix.smul_mul, pauliMat_sq_one]
        _ = (α • pauliMat P) * pauliMat P := by rw [hH]
        _ = α • 1 := by rw [Matrix.smul_mul, pauliMat_sq_one]
    simpa using congrFun₂ h1 (fun _ => 0) (fun _ => 0)
  rcases hα_fourth with h1 | h1 | h1 | h1
  · exact ⟨1, P, Or.inl rfl, by simpa [h1] using hW⟩
  · exact ⟨-1, P, Or.inr rfl, by simpa [h1] using hW⟩
  · exfalso; have := congrArg Complex.im hstar; rw [h1] at this; norm_num at this
  · exfalso; have := congrArg Complex.im hstar; rw [h1] at this; norm_num at this

/-- Canonical sign `±1` of `majoranaWord n S` relative to `majoranaWordPauli n S`. -/
def majoranaWordSign (n : ℕ) (S : Finset (Fin (2 * n))) : ℝ :=
  Classical.choose (majoranaWord_eq_sign_pauliMat_core n S)

/-- Canonical `n`-qubit Pauli string of `majoranaWord n S`. -/
def majoranaWordPauli (n : ℕ) (S : Finset (Fin (2 * n))) : PauliString n :=
  Classical.choose (Classical.choose_spec (majoranaWord_eq_sign_pauliMat_core n S))

lemma majoranaWordSign_cases (n : ℕ) (S : Finset (Fin (2 * n))) :
    majoranaWordSign n S = 1 ∨ majoranaWordSign n S = -1 :=
  (Classical.choose_spec (Classical.choose_spec (majoranaWord_eq_sign_pauliMat_core n S))).1

lemma majoranaWord_eq_sign_pauli (n : ℕ) (S : Finset (Fin (2 * n))) :
    majoranaWord n S = (majoranaWordSign n S : ℂ) • pauliMat (majoranaWordPauli n S) :=
  (Classical.choose_spec (Classical.choose_spec (majoranaWord_eq_sign_pauliMat_core n S))).2

/-- Exact ancilla-free Clifford+T word (`≤ 8 * n + 2` gates) realizing
    `reversedShiftUnitary (majoranaWordHerm n S) s` up to global phase. -/
def majoranaShiftWord (n : ℕ) (S : Finset (Fin (2 * n))) (s : ℝ) : List (CliffordTGate n) :=
  pauliExpPi4Word (majoranaWordPauli n S) (s * majoranaWordSign n S)

lemma majoranaShiftWord_length_le (n : ℕ) (S : Finset (Fin (2 * n))) (s : ℝ) :
    (majoranaShiftWord n S s).length ≤ 8 * n + 2 :=
  pauliExpPi4Word_length_le _ _

theorem majoranaShiftWord_spec (n : ℕ) (S : Finset (Fin (2 * n))) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∃ φ : ℝ, Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord (majoranaShiftWord n S s) =
      reversedShiftUnitary (majoranaWordHerm n S) s := by
  have hσ := majoranaWordSign_cases n S
  have hsσ : s * majoranaWordSign n S = 1 ∨ s * majoranaWordSign n S = -1 := by
    rcases hs with rfl | rfl <;> rcases hσ with h | h <;> simp [h]
  obtain ⟨φ, hφ⟩ := pauliExpPi4Word_spec (majoranaWordPauli n S) hsσ
  refine ⟨φ, hφ.trans ?_⟩
  unfold reversedShiftUnitary
  rw [unitaryEvol_involution (pauliHerm _) (pauliMat_sq_one _),
      unitaryEvol_involution (majoranaWordHerm n S) (majoranaWord_sq_one n S)]
  simp only [pauliHerm_mat, majoranaWordHerm_mat, majoranaWord_eq_sign_pauli n S]
  rcases hσ with h | h <;> rw [h]
  · simp
  · simp [Real.cos_neg, Real.sin_neg]

/-- Diagonal `±1` Pauli-`Z` matrix specified by a Boolean mask `mask : Fin n → Bool`. -/
def diagZMat {n : ℕ} (mask : Fin n → Bool) : Matrix (QubitVec n) (QubitVec n) ℂ :=
  Matrix.diagonal fun x => ∏ j : Fin n, if mask j ∧ x j = 1 then (-1 : ℂ) else 1

lemma pauliMat_eq_diagZMat {n : ℕ} (P : PauliString n) (hZ : ∀ j, P j = .I ∨ P j = .Z) :
    pauliMat P = diagZMat (fun j => decide (P j = .Z)) := by
  ext x y
  rw [pauliMat_apply, diagZMat, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [ite_eq_left rfl]
    refine Finset.prod_congr rfl fun j _ => ?_
    rcases hZ j with hj | hj <;> rw [hj]
    · simp [pauli1Mat]
    · rw [pauli1Mat_Z_apply, ite_eq_left rfl]
      generalize x j = a
      fin_cases a <;> simp
  · rw [ite_eq_right hxy]
    have hex : ∃ j, x j ≠ y j := by by_contra hall; push Not at hall; exact hxy (funext hall)
    rcases hex with ⟨j, hj⟩
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rcases hZ j with h | h <;> rw [h]
    · simp [pauli1Mat, hj]
    · simp [pauli1Mat_Z_apply, hj]

/-- Embed a `CliffordTGate q₁` into `CliffordTGate q₂` along an injective qubit map `f`. -/
def embedCliffordTGate {q₁ q₂ : ℕ} (f : Fin q₁ ↪ Fin q₂) : CliffordTGate q₁ → CliffordTGate q₂
  | .H i => .H (f i)
  | .T i => .T (f i)
  | .Tdag i => .Tdag (f i)
  | .CNOT c t hne => .CNOT (f c) (f t) (fun h => hne (f.injective h))

/-- Embed a `CliffordTGate` word along an injective qubit map `f`. -/
def embedCliffordTWord {q₁ q₂ : ℕ} (f : Fin q₁ ↪ Fin q₂) (w : List (CliffordTGate q₁)) :
    List (CliffordTGate q₂) :=
  w.map (embedCliffordTGate f)

@[simp]
lemma embedCliffordTWord_length {q₁ q₂ : ℕ} (f : Fin q₁ ↪ Fin q₂) (w : List (CliffordTGate q₁)) :
    (embedCliffordTWord f w).length = w.length := by
  simp [embedCliffordTWord]

lemma embedCliffordTWord_append {q₁ q₂ : ℕ} (f : Fin q₁ ↪ Fin q₂) (w₁ w₂ : List (CliffordTGate q₁)) :
    embedCliffordTWord f (w₁ ++ w₂) = embedCliffordTWord f w₁ ++ embedCliffordTWord f w₂ :=
  List.map_append

/-- Shift an `n`-qubit Clifford+T word onto qubits `1 .. n` of an `(n + 1)`-qubit register. -/
def shiftCliffordTWord {n : ℕ} (w : List (CliffordTGate n)) : List (CliffordTGate (n + 1)) :=
  embedCliffordTWord ⟨Fin.succ, Fin.succ_injective n⟩ w

private lemma shiftCliffordTGate_apply {n : ℕ} (g : CliffordTGate n) (x y : QubitVec (n + 1)) :
    evalCliffordTGate (embedCliffordTGate ⟨Fin.succ, Fin.succ_injective n⟩ g) x y =
      if x 0 = y 0 then evalCliffordTGate g (fun j => x j.succ) (fun j => y j.succ) else 0 := by
  have hiff_gen : ∀ (i : Fin n),
      (∀ j : Fin (n + 1), j ≠ i.succ → x j = y j) ↔
      (x 0 = y 0 ∧ ∀ j : Fin n, j ≠ i → x j.succ = y j.succ) := fun i => by
    constructor
    · intro h
      exact ⟨h 0 (Fin.succ_ne_zero i).symm, fun j hj => h j.succ (fun heq => hj (Fin.succ_injective n heq))⟩
    · rintro ⟨h0, hrest⟩ j hj
      cases j using Fin.cases with
      | zero => exact h0
      | succ k => exact hrest k (fun heq => hj (congrArg Fin.succ heq))
  cases g with
  | H i =>
    simp only [embedCliffordTGate, evalCliffordTGate, liftSingleQubitGate, Function.Embedding.coeFn_mk]
    by_cases h0 : x 0 = y 0 <;> by_cases hr : ∀ j : Fin n, j ≠ i → x j.succ = y j.succ
    · rw [ite_eq_left ((hiff_gen i).mpr ⟨h0, hr⟩), ite_eq_left h0, ite_eq_left hr]
    · rw [ite_eq_right (fun h => hr ((hiff_gen i).mp h).2), ite_eq_left h0, ite_eq_right hr]
    · rw [ite_eq_right (fun h => h0 ((hiff_gen i).mp h).1), ite_eq_right h0]
    · rw [ite_eq_right (fun h => h0 ((hiff_gen i).mp h).1), ite_eq_right h0]
  | T i =>
    simp only [embedCliffordTGate, evalCliffordTGate, liftSingleQubitGate, Function.Embedding.coeFn_mk]
    by_cases h0 : x 0 = y 0 <;> by_cases hr : ∀ j : Fin n, j ≠ i → x j.succ = y j.succ
    · rw [ite_eq_left ((hiff_gen i).mpr ⟨h0, hr⟩), ite_eq_left h0, ite_eq_left hr]
    · rw [ite_eq_right (fun h => hr ((hiff_gen i).mp h).2), ite_eq_left h0, ite_eq_right hr]
    · rw [ite_eq_right (fun h => h0 ((hiff_gen i).mp h).1), ite_eq_right h0]
    · rw [ite_eq_right (fun h => h0 ((hiff_gen i).mp h).1), ite_eq_right h0]
  | Tdag i =>
    simp only [embedCliffordTGate, evalCliffordTGate, liftSingleQubitGate, Function.Embedding.coeFn_mk]
    by_cases h0 : x 0 = y 0 <;> by_cases hr : ∀ j : Fin n, j ≠ i → x j.succ = y j.succ
    · rw [ite_eq_left ((hiff_gen i).mpr ⟨h0, hr⟩), ite_eq_left h0, ite_eq_left hr]
    · rw [ite_eq_right (fun h => hr ((hiff_gen i).mp h).2), ite_eq_left h0, ite_eq_right hr]
    · rw [ite_eq_right (fun h => h0 ((hiff_gen i).mp h).1), ite_eq_right h0]
    · rw [ite_eq_right (fun h => h0 ((hiff_gen i).mp h).1), ite_eq_right h0]
  | CNOT c t hne =>
    simp only [embedCliffordTGate, evalCliffordTGate, cnotQubitGate, Function.Embedding.coeFn_mk]
    by_cases h0 : x 0 = y 0
    · rw [ite_eq_left h0]
      by_cases hr : (∀ j : Fin n, j ≠ t → x j.succ = y j.succ) ∧
          x t.succ = if y c.succ = 1 then 1 - y t.succ else y t.succ
      · rw [ite_eq_left ⟨(hiff_gen t).mpr ⟨h0, hr.1⟩, hr.2⟩, ite_eq_left hr]
      · rw [ite_eq_right (fun h => hr ⟨((hiff_gen t).mp h.1).2, h.2⟩), ite_eq_right hr]
    · rw [ite_eq_right (fun h => h0 ((hiff_gen t).mp h.1).1), ite_eq_right h0]

lemma shiftCliffordTWord_apply {n : ℕ} (w : List (CliffordTGate n)) (x y : QubitVec (n + 1)) :
    evalCliffordTWord (shiftCliffordTWord w) x y =
      if x 0 = y 0 then evalCliffordTWord w (fun j => x j.succ) (fun j => y j.succ) else 0 := by
  induction w generalizing x y with
  | nil =>
    simp only [shiftCliffordTWord, embedCliffordTWord, List.map_nil, evalCliffordTWord, Matrix.one_apply]
    by_cases h0 : x 0 = y 0
    · simp only [h0, ↓reduceIte]
      have hiff : x = y ↔ (fun j : Fin n => x j.succ) = (fun j : Fin n => y j.succ) := by
        constructor
        · intro h; subst h; rfl
        · intro h; funext k; refine Fin.cases h0 (fun j => congrFun h j) k
      by_cases hxy : x = y <;> simp [hiff, hxy]
    · have hne : x ≠ y := fun h => h0 (congrFun h 0)
      simp [h0, hne]
  | cons g gs ih =>
    simp only [shiftCliffordTWord, embedCliffordTWord, List.map_cons, evalCliffordTWord, Matrix.mul_apply]
    have hterm : ∀ z : QubitVec (n + 1),
        evalCliffordTGate (embedCliffordTGate ⟨Fin.succ, Fin.succ_injective n⟩ g) x z *
          evalCliffordTWord (shiftCliffordTWord gs) z y =
        if x 0 = z 0 ∧ z 0 = y 0 then
          evalCliffordTGate g (fun j => x j.succ) (fun j => z j.succ) *
            evalCliffordTWord gs (fun j => z j.succ) (fun j => y j.succ)
        else 0 := by
      intro z
      rw [shiftCliffordTGate_apply, ih]
      by_cases h1 : x 0 = z 0 <;> by_cases h2 : z 0 = y 0 <;> simp [h1, h2]
    change ∑ z : QubitVec (n + 1),
      evalCliffordTGate (embedCliffordTGate ⟨Fin.succ, Fin.succ_injective n⟩ g) x z *
        evalCliffordTWord (shiftCliffordTWord gs) z y = _
    simp_rw [hterm]
    let e : Qubit × QubitVec n ≃ QubitVec (n + 1) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun v => (v 0, fun j => v j.succ)
        left_inv := fun ⟨b, v⟩ => by ext <;> simp
        right_inv := fun v => by funext k; refine Fin.cases ?_ ?_ k <;> simp }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    by_cases h0 : x 0 = y 0
    · simp only [h0, ↓reduceIte]
      rw [Finset.sum_eq_single (y 0)]
      · refine Finset.sum_congr rfl fun v _ => by simp [e]
      · intro b _ hb; exact Finset.sum_eq_zero fun v _ => by simp [e, hb]
      · simp
    · simp only [h0, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun v _ => ?_
      have : ¬ (x 0 = b ∧ b = y 0) := fun ⟨h1, h2⟩ => h0 (h1.trans h2)
      simp [e, this]

lemma shiftCliffordTWord_conj_pauli {n : ℕ} (w : List (CliffordTGate n)) (P : PauliString (n + 1))
    (h0 : P 0 = .I ∨ P 0 = .Z) (s : ℂ) (mask : Fin n → Bool)
    (hdiag : evalCliffordTWord w * pauliMat (fun j : Fin n => P j.succ) * (evalCliffordTWord w)ᴴ =
      s • diagZMat mask) :
    evalCliffordTWord (shiftCliffordTWord w) * pauliMat P *
      (evalCliffordTWord (shiftCliffordTWord w))ᴴ =
      s • diagZMat (Fin.cons (decide (P 0 = .Z)) mask) := by
  let e : Qubit × QubitVec n ≃ QubitVec (n + 1) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun v => (v 0, fun j => v j.succ)
      left_inv := fun ⟨b, v⟩ => by ext <;> simp
      right_inv := fun v => by funext k; refine Fin.cases ?_ ?_ k <;> simp }
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul]
  have h1 : ∀ z : QubitVec (n + 1),
      (∑ u : QubitVec (n + 1),
        evalCliffordTWord (shiftCliffordTWord w) x u * pauliMat P u z) *
        star (evalCliffordTWord (shiftCliffordTWord w) y z) =
      if x 0 = z 0 ∧ z 0 = y 0 then
        pauli1Mat (P 0) (x 0) (y 0) *
          ((∑ v : QubitVec n, evalCliffordTWord w (fun j => x j.succ) v *
              pauliMat (fun j => P j.succ) v (fun j => z j.succ)) *
            star (evalCliffordTWord w (fun j => y j.succ) (fun j => z j.succ)))
      else 0 := by
    intro z
    rw [shiftCliffordTWord_apply w y z]
    by_cases hzy : y 0 = z 0
    · simp only [hzy, ↓reduceIte]
      have hxz_iff : ∀ u : QubitVec (n + 1),
          evalCliffordTWord (shiftCliffordTWord w) x u * pauliMat P u z =
          if x 0 = u 0 ∧ u 0 = z 0 then
            pauli1Mat (P 0) (x 0) (z 0) *
              (evalCliffordTWord w (fun j => x j.succ) (fun j => u j.succ) *
                pauliMat (fun j => P j.succ) (fun j => u j.succ) (fun j => z j.succ))
          else 0 := by
        intro u
        rw [shiftCliffordTWord_apply w x u, pauliMat_apply, Fin.prod_univ_succ]
        by_cases hxu : x 0 = u 0
        · rw [ite_eq_left hxu]
          by_cases huz : u 0 = z 0
          · rw [ite_eq_left ⟨hxu, huz⟩, hxu, pauliMat_apply]
            ring
          · rw [ite_eq_right (fun h => huz h.2)]
            have h0z : pauli1Mat (P 0) (u 0) (z 0) = 0 := by
              rcases h0 with h | h <;> rw [h]
              · simp [pauli1Mat, huz]
              · simp [pauli1Mat_Z_apply, huz]
            simp [h0z]
        · rw [ite_eq_right hxu, ite_eq_right (fun h => hxu h.1), zero_mul]
      simp_rw [hxz_iff]
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      by_cases hxz : x 0 = z 0
      · rw [ite_eq_left ⟨hxz, trivial⟩]
        rw [Finset.sum_eq_single (z 0)]
        · simp only [e, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, hxz, and_self, ↓reduceIte,
            ← Finset.mul_sum]
          ring
        · intro b _ hb
          refine Finset.sum_eq_zero fun v _ => ?_
          have hne : ¬ (x 0 = b ∧ b = z 0) := fun h => hb h.2
          simp [e, hne]
        · simp
      · simp only [hxz, false_and, ↓reduceIte]
        rw [Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero fun b _ => by
          have : ¬ (x 0 = a ∧ a = z 0) := fun ⟨ha, hb⟩ => hxz (ha.trans hb)
          simp [e, this]), zero_mul]
    · have hnot : ¬ (x 0 = z 0 ∧ z 0 = y 0) := fun h => hzy h.2.symm
      simp [hzy, hnot]
  simp_rw [h1]
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  by_cases hxy0 : x 0 = y 0
  · rw [Finset.sum_eq_single (y 0)]
    · have hsum_v : ∑ v : QubitVec n,
          (if x 0 = (e (y 0, v)) 0 ∧ (e (y 0, v)) 0 = y 0 then
            pauli1Mat (P 0) (x 0) (y 0) *
              ((∑ u : QubitVec n, evalCliffordTWord w (fun j => x j.succ) u *
                pauliMat (fun j => P j.succ) u (fun j => (e (y 0, v)) j.succ)) *
              star (evalCliffordTWord w (fun j => y j.succ) (fun j => (e (y 0, v)) j.succ)))
          else 0) =
          pauli1Mat (P 0) (x 0) (y 0) *
            (evalCliffordTWord w * pauliMat (fun j => P j.succ) * (evalCliffordTWord w)ᴴ)
              (fun j => x j.succ) (fun j => y j.succ) := by
        simp only [e, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, hxy0, and_self, ↓reduceIte,
          ← Finset.mul_sum, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [hsum_v, hdiag, Matrix.smul_apply, smul_eq_mul, diagZMat, diagZMat,
        Matrix.diagonal_apply, Matrix.diagonal_apply]
      have hiff : x = y ↔ (fun j : Fin n => x j.succ) = (fun j : Fin n => y j.succ) := by
        constructor
        · intro h; subst h; rfl
        · intro h; funext k; refine Fin.cases hxy0 (fun j => congrFun h j) k
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
        have hp0 : pauli1Mat (P 0) (x 0) (x 0) =
            if decide (P 0 = .Z) = true ∧ x 0 = 1 then (-1 : ℂ) else 1 := by
          rcases h0 with h | h <;> rw [h]
          · simp [pauli1Mat]
          · rw [pauli1Mat_Z_apply, ite_eq_left rfl]
            generalize x 0 = a
            fin_cases a <;> simp
        rw [hp0]; ring
      · have hne : (fun j : Fin n => x j.succ) ≠ (fun j : Fin n => y j.succ) := mt hiff.mpr hxy
        simp [hxy, hne]
    · intro b _ hb; exact Finset.sum_eq_zero fun v _ => by simp [e, hb]
    · simp
  · rw [Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero fun v _ => by
      have : ¬ (x 0 = a ∧ a = y 0) := fun ⟨h1', h2'⟩ => hxy0 (h1'.trans h2')
      simp [e, this])]
    have hxy : x ≠ y := fun h => hxy0 (congrFun h 0)
    simp [diagZMat, hxy]

private lemma pauliSymplectic_eq_zero_of_comm {n : ℕ} (P Q : PauliString n)
    (h : pauliMat P * pauliMat Q = pauliMat Q * pauliMat P) :
    pauliSymplectic P Q = 0 := by
  rw [pauliMat_comm_or_anticomm P Q] at h
  rcases (show pauliSymplectic P Q = 0 ∨ pauliSymplectic P Q = 1 by
    have hlt : (pauliSymplectic P Q).val < 2 := ZMod.val_lt _
    by_cases h0 : (pauliSymplectic P Q).val = 0
    · exact Or.inl ((ZMod.val_eq_zero _).mp h0)
    · exact Or.inr (ZMod.val_injective 2 (by change (pauliSymplectic P Q).val = 1; omega))) with h0 | h1
  · exact h0
  · exfalso
    rw [h1] at h
    simp only [ZMod.val_one, pow_one, neg_smul, one_smul] at h
    have h2 : (2 : ℂ) • (pauliMat Q * pauliMat P) = 0 := by
      rw [two_smul]; exact neg_eq_iff_add_eq_zero.mp h
    have hunit : (pauliMat Q * pauliMat P) * (pauliMat P * pauliMat Q) = 1 := by
      calc pauliMat Q * pauliMat P * (pauliMat P * pauliMat Q)
          = pauliMat Q * (pauliMat P * pauliMat P) * pauliMat Q := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [pauliMat_sq_one, Matrix.mul_one, pauliMat_sq_one]
    have hmul : (2 : ℂ) • (1 : Matrix (QubitVec n) (QubitVec n) ℂ) = 0 := by
      calc (2 : ℂ) • (1 : Matrix (QubitVec n) (QubitVec n) ℂ)
          = ((2 : ℂ) • (pauliMat Q * pauliMat P)) * (pauliMat P * pauliMat Q) := by
              rw [Matrix.smul_mul, hunit]
        _ = 0 := by rw [h2, Matrix.zero_mul]
    have h00 := congrFun₂ hmul (fun _ => 0) (fun _ => 0)
    simp at h00

/-- **Simultaneous ancilla-free Clifford diagonalization (`≤ 4 * n^2` gates, 0 ancillas):**
    For ANY pairwise commuting family of `n`-qubit Pauli strings `P : Fin k → PauliString n`,
    there exists a pure Clifford word `w : List (CliffordTGate n)` (`w.length ≤ 4 * n^2`)
    simultaneously mapping EVERY `pauliMat (P r)` to `(sgn r : ℂ) • diagZMat (mask r)`. -/
theorem commutingPauliDiag_exists :
    ∀ (n k : ℕ) (P : Fin k → PauliString n)
      (_hcomm : ∀ r s : Fin k, pauliMat (P r) * pauliMat (P s) = pauliMat (P s) * pauliMat (P r)),
      ∃ (w : List (CliffordTGate n)) (sgn : Fin k → ℝ) (mask : Fin k → Fin n → Bool),
        w.length ≤ 4 * n ^ 2 ∧
        (∀ r, sgn r = 1 ∨ sgn r = -1) ∧
        ∀ r : Fin k,
          evalCliffordTWord w * pauliMat (P r) * (evalCliffordTWord w)ᴴ =
            (sgn r : ℂ) • diagZMat (mask r)
  | 0, k, P, _ => by
    refine ⟨[], fun _ => 1, fun _ _ => false, by simp, fun _ => Or.inl rfl, fun r => ?_⟩
    ext x y
    have hxy : x = y := funext fun j => j.elim0
    subst hxy
    simp [evalCliffordTWord, pauliMat_apply, diagZMat]
  | n + 1, k, P, hcomm => by
    by_cases hallZ : ∀ r : Fin k, P r 0 = .I ∨ P r 0 = .Z
    · -- All `P r` are already `I` or `Z` on qubit `0`; tails still commute!
      have hcomm' : ∀ r s : Fin k,
          pauliMat (fun j : Fin n => P r j.succ) * pauliMat (fun j : Fin n => P s j.succ) =
          pauliMat (fun j : Fin n => P s j.succ) * pauliMat (fun j : Fin n => P r j.succ) := by
        intro r s
        have hsym : pauliSymplectic (P r) (P s) = 0 := pauliSymplectic_eq_zero_of_comm (P r) (P s) (hcomm r s)
        have hsym0 : pauli1Symplectic (P r 0) (P s 0) = 0 := by
          rcases hallZ r with h1 | h1 <;> rcases hallZ s with h2 | h2 <;>
            simp [h1, h2, pauli1Symplectic, pauli1X, pauli1Z]
        have hsym' : pauliSymplectic (fun j : Fin n => P r j.succ) (fun j : Fin n => P s j.succ) = 0 := by
          unfold pauliSymplectic at hsym ⊢
          rw [Fin.sum_univ_succ, hsym0, zero_add] at hsym
          exact hsym
        rw [pauliMat_comm_or_anticomm, hsym']; simp
      obtain ⟨w', sgn', mask', hw'_len, hsgn', hdiag'⟩ :=
        commutingPauliDiag_exists n k (fun r j => P r j.succ) hcomm'
      refine ⟨shiftCliffordTWord w', sgn', fun r => Fin.cons (decide (P r 0 = .Z)) (mask' r),
        ?_, hsgn', fun r => shiftCliffordTWord_conj_pauli w' (P r) (hallZ r) (sgn' r) (mask' r) (hdiag' r)⟩
      rw [shiftCliffordTWord, embedCliffordTWord_length]
      have hsq : n ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ n) 2
      omega
    · -- Some `P r₀` has `X` or `Y` on qubit `0`; map `P r₀ ↦ Z_0` in `≤ 4 * (n + 1)` gates!
      push Not at hallZ
      rcases hallZ with ⟨r₀, hneI, hneZ⟩
      set w₀ := singlePauliToZ (P r₀) 0
      set U₀ := evalCliffordTWord w₀
      have hU₀_mem : U₀ ∈ Matrix.unitaryGroup (QubitVec (n + 1)) ℂ := evalCliffordTWord_mem_unitary w₀
      have hU₀L : U₀ᴴ * U₀ = 1 := (Matrix.mem_unitaryGroup_iff').mp hU₀_mem
      have hPure : IsPureClifford w₀ := singlePauliToZ_pureClifford (P r₀) 0
      choose s₀ Q hs₀ hQ using fun r : Fin k => hPure.conj_pauli (P r)
      have hQr₀ : U₀ * pauliMat (P r₀) * U₀ᴴ = pauliMat (singleZPauli (n + 1) 0) :=
        singlePauliToZ_conj (P r₀) 0 hneI
      have hQ_comm : ∀ r s : Fin k, pauliMat (Q r) * pauliMat (Q s) = pauliMat (Q s) * pauliMat (Q r) := by
        intro r s
        have h1 : (s₀ r : ℂ) • pauliMat (Q r) * ((s₀ s : ℂ) • pauliMat (Q s)) =
            (s₀ s : ℂ) • pauliMat (Q s) * ((s₀ r : ℂ) • pauliMat (Q r)) := by
          rw [← hQ r, ← hQ s]
          calc U₀ * pauliMat (P r) * U₀ᴴ * (U₀ * pauliMat (P s) * U₀ᴴ)
              = U₀ * pauliMat (P r) * (U₀ᴴ * U₀) * pauliMat (P s) * U₀ᴴ := by simp only [Matrix.mul_assoc]
            _ = U₀ * (pauliMat (P r) * pauliMat (P s)) * U₀ᴴ := by rw [hU₀L, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = U₀ * (pauliMat (P s) * pauliMat (P r)) * U₀ᴴ := by rw [hcomm r s]
            _ = U₀ * pauliMat (P s) * (U₀ᴴ * U₀) * pauliMat (P r) * U₀ᴴ := by rw [hU₀L, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = U₀ * pauliMat (P s) * U₀ᴴ * (U₀ * pauliMat (P r) * U₀ᴴ) := by simp only [Matrix.mul_assoc]
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul] at h1
        have hne0 : (s₀ r : ℂ) * (s₀ s : ℂ) ≠ 0 := by
          rcases hs₀ r with hr | hr <;> rcases hs₀ s with hs | hs <;> simp [hr, hs]
        rw [mul_comm (s₀ s : ℂ) (s₀ r : ℂ)] at h1
        exact smul_right_injective _ hne0 h1
      -- Every `Q r` commutes with `Z_0`, hence `Q r 0 ∈ {I, Z}`!
      have hQ_zero : ∀ r : Fin k, Q r 0 = .I ∨ Q r 0 = .Z := by
        intro r
        have hcommZ0 : pauliMat (Q r) * pauliMat (singleZPauli (n + 1) 0) =
            pauliMat (singleZPauli (n + 1) 0) * pauliMat (Q r) := by
          have h1 : (s₀ r : ℂ) • pauliMat (Q r) * pauliMat (singleZPauli (n + 1) 0) =
              pauliMat (singleZPauli (n + 1) 0) * ((s₀ r : ℂ) • pauliMat (Q r)) := by
            rw [← hQ r, ← hQr₀]
            calc U₀ * pauliMat (P r) * U₀ᴴ * (U₀ * pauliMat (P r₀) * U₀ᴴ)
                = U₀ * (pauliMat (P r) * pauliMat (P r₀)) * U₀ᴴ := by
                  calc _ = U₀ * pauliMat (P r) * (U₀ᴴ * U₀) * pauliMat (P r₀) * U₀ᴴ := by simp only [Matrix.mul_assoc]
                    _ = _ := by rw [hU₀L, Matrix.mul_one]; simp only [Matrix.mul_assoc]
              _ = U₀ * (pauliMat (P r₀) * pauliMat (P r)) * U₀ᴴ := by rw [hcomm r r₀]
              _ = U₀ * pauliMat (P r₀) * U₀ᴴ * (U₀ * pauliMat (P r) * U₀ᴴ) := by
                  calc _ = U₀ * pauliMat (P r₀) * (U₀ᴴ * U₀) * pauliMat (P r) * U₀ᴴ := by
                        rw [hU₀L, Matrix.mul_one]; simp only [Matrix.mul_assoc]
                    _ = _ := by simp only [Matrix.mul_assoc]
          simp only [Matrix.smul_mul, Matrix.mul_smul] at h1
          have hne0 : (s₀ r : ℂ) ≠ 0 := by rcases hs₀ r with hr | hr <;> simp [hr]
          exact smul_right_injective _ hne0 h1
        have hsym : pauliSymplectic (Q r) (singleZPauli (n + 1) 0) = 0 :=
          pauliSymplectic_eq_zero_of_comm (Q r) (singleZPauli (n + 1) 0) hcommZ0
        unfold pauliSymplectic at hsym
        rw [Fin.sum_univ_succ] at hsym
        have htail0 : ∑ j : Fin n, pauli1Symplectic (Q r j.succ) (singleZPauli (n + 1) 0 j.succ) = 0 :=
          Finset.sum_eq_zero fun j _ => by simp [singleZPauli, pauli1Symplectic, pauli1X, pauli1Z]
        rw [htail0, add_zero] at hsym
        cases hq : Q r 0 <;> simp [hq, singleZPauli, pauli1Symplectic, pauli1X, pauli1Z] at hsym ⊢
      -- Tails of `Q` commute, so apply IH on `n`!
      have hQ_tail_comm : ∀ r s : Fin k,
          pauliMat (fun j : Fin n => Q r j.succ) * pauliMat (fun j : Fin n => Q s j.succ) =
          pauliMat (fun j : Fin n => Q s j.succ) * pauliMat (fun j : Fin n => Q r j.succ) := by
        intro r s
        have hsym : pauliSymplectic (Q r) (Q s) = 0 := pauliSymplectic_eq_zero_of_comm (Q r) (Q s) (hQ_comm r s)
        have hsym0 : pauli1Symplectic (Q r 0) (Q s 0) = 0 := by
          rcases hQ_zero r with h1 | h1 <;> rcases hQ_zero s with h2 | h2 <;>
            simp [h1, h2, pauli1Symplectic, pauli1X, pauli1Z]
        have hsym' : pauliSymplectic (fun j : Fin n => Q r j.succ) (fun j : Fin n => Q s j.succ) = 0 := by
          unfold pauliSymplectic at hsym ⊢
          rw [Fin.sum_univ_succ, hsym0, zero_add] at hsym; exact hsym
        rw [pauliMat_comm_or_anticomm, hsym']; simp
      obtain ⟨w', sgn', mask', hw'_len, hsgn', hdiag'⟩ :=
        commutingPauliDiag_exists n k (fun r j => Q r j.succ) hQ_tail_comm
      refine ⟨shiftCliffordTWord w' ++ w₀, fun r => s₀ r * sgn' r,
        fun r => Fin.cons (decide (Q r 0 = .Z)) (mask' r), ?_, ?_, fun r => ?_⟩
      · rw [List.length_append, shiftCliffordTWord, embedCliffordTWord_length]
        have hw₀ : w₀.length ≤ 4 * (n + 1) := singlePauliToZ_length_le (P r₀) 0
        have h1 : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
        rw [h1]
        omega
      · intro r; rcases hs₀ r with h1 | h1 <;> rcases hsgn' r with h2 | h2 <;> simp [h1, h2]
      · rw [evalCliffordTWord_append, Matrix.conjTranspose_mul]
        calc evalCliffordTWord (shiftCliffordTWord w') * U₀ * pauliMat (P r) *
              (U₀ᴴ * (evalCliffordTWord (shiftCliffordTWord w'))ᴴ)
            = evalCliffordTWord (shiftCliffordTWord w') * (U₀ * pauliMat (P r) * U₀ᴴ) *
                (evalCliffordTWord (shiftCliffordTWord w'))ᴴ := by simp only [Matrix.mul_assoc]
          _ = (s₀ r : ℂ) • (evalCliffordTWord (shiftCliffordTWord w') * pauliMat (Q r) *
                (evalCliffordTWord (shiftCliffordTWord w'))ᴴ) := by
              rw [hQ r, Matrix.mul_smul, Matrix.smul_mul]
          _ = (s₀ r : ℂ) • ((sgn' r : ℂ) • diagZMat (Fin.cons (decide (Q r 0 = .Z)) (mask' r))) := by
              rw [shiftCliffordTWord_conj_pauli w' (Q r) (hQ_zero r) (sgn' r) (mask' r) (hdiag' r)]
          _ = ((s₀ r * sgn' r : ℝ) : ℂ) • diagZMat _ := by rw [smul_smul]; push_cast; rfl

/-- Universal diagonal-POVM realization identity: if a unitary `U` simultaneously diagonalizes
    commuting Hermitian involutions `A : Fin k → HermitianMat D ℂ` with computational-basis
    eigenvalues `f x r ∈ {±1}`, then measuring `directUnitaryPOVM U hU (stdBasisPOVM D)` and
    classically applying `f` reproduces `commutingInvolutionPOVM A` **identically**! -/
theorem diagUnit_realizes_commutingInvolutionPOVM {D : Type} [Fintype D] [DecidableEq D]
    {k : ℕ} (U : Matrix D D ℂ) (hU : U ∈ Matrix.unitaryGroup D ℂ)
    (A : Fin k → HermitianMat D ℂ)
    (hsq : ∀ r : Fin k, (A r).mat * (A r).mat = 1)
    (hcomm : ∀ r s : Fin k, (A r).mat * (A s).mat = (A s).mat * (A r).mat)
    (f : D → Fin k → Bool)
    (hdiag : ∀ r : Fin k,
      U * (A r).mat * Uᴴ = Matrix.diagonal (fun x : D => if f x r then (1 : ℂ) else -1))
    (σ : MState D) (y : Fin k → Bool) :
    (probMap f ((directUnitaryPOVM U hU (stdBasisPOVM D)).measure σ) y : ℝ) =
      ((commutingInvolutionPOVM A hsq hcomm).measure σ y : ℝ) := by
  have hUL : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  have hUR : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hU
  have hproj : ∀ (r : Fin k) (b : Bool),
      U * involutionProjMat (A r).mat b * Uᴴ =
        Matrix.diagonal (fun x : D => if f x r = b then (1 : ℂ) else 0) := by
    intro r b
    unfold involutionProjMat
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hUR,
      Matrix.mul_smul, Matrix.smul_mul, hdiag r]
    ext x z
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul]
    by_cases hxz : x = z
    · subst hxz; cases b <;> cases f x r <;> norm_num
    · simp [hxz]
  have heff : U * commutingInvolutionEffectMat A y * Uᴴ =
      Matrix.diagonal (fun x : D => if f x = y then (1 : ℂ) else 0) := by
    unfold commutingInvolutionEffectMat
    have hlist : ∀ (l : List (Fin k)),
        U * matListProd (l.map fun r => involutionProjMat (A r).mat (y r)) * Uᴴ =
        Matrix.diagonal (fun x : D => if ∀ r ∈ l, f x r = y r then (1 : ℂ) else 0) := by
      intro l; induction l with
      | nil => simp [matListProd, hUR, Matrix.diagonal_one]
      | cons r rest ih =>
        simp only [List.map_cons, matListProd]
        set R := matListProd (rest.map fun s => involutionProjMat (A s).mat (y s))
        calc U * (involutionProjMat (A r).mat (y r) * R) * Uᴴ
            = (U * involutionProjMat (A r).mat (y r) * Uᴴ) *
              (U * R * Uᴴ) := by
              calc _ = U * involutionProjMat (A r).mat (y r) * (Uᴴ * U) * R * Uᴴ := by
                      rw [hUL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
                _ = _ := by simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun x : D => if f x r = y r then (1 : ℂ) else 0) *
              Matrix.diagonal (fun x : D => if ∀ s ∈ rest, f x s = y s then (1 : ℂ) else 0) := by
              rw [hproj r (y r), ih]
          _ = Matrix.diagonal (fun x : D => if ∀ s ∈ r :: rest, f x s = y s then (1 : ℂ) else 0) := by
              rw [Matrix.diagonal_mul_diagonal]
              congr 1; funext x
              simp only [List.mem_cons, forall_eq_or_imp]
              by_cases h1 : f x r = y r <;> by_cases h2 : ∀ s ∈ rest, f x s = y s <;> simp [h1, h2]
    rw [hlist (List.finRange k)]
    congr 1; funext x
    have hiff : (∀ r ∈ List.finRange k, f x r = y r) ↔ f x = y := by
      simp [List.mem_finRange, funext_iff]
    by_cases h : f x = y
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
  have hsum_std : ∑ x ∈ Finset.univ.filter (fun x : D => f x = y),
      ((stdBasisPOVM D).mats x).mat =
      Matrix.diagonal (fun x : D => if f x = y then (1 : ℂ) else 0) := by
    ext a b
    simp only [Matrix.sum_apply, stdBasisPOVM, MState.mat_M, MState.pure_apply, stdBasisKet_apply,
      Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      by_cases hfa : f a = y
      · rw [Finset.sum_eq_single a]
        · simp [hfa]
        · intro x _ hxa; simp [Ne.symm hxa]
        · intro hnot; exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hfa⟩))
      · simp only [hfa, ↓reduceIte]
        refine Finset.sum_eq_zero fun x hx => ?_
        have hxa : a ≠ x := fun h => hfa (h ▸ (Finset.mem_filter.mp hx).2)
        simp [hxa]
    · simp only [hab, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hax : a = x
      · subst hax; simp [Ne.symm hab]
      · simp [hax]
  rw [probMap_apply]
  simp_rw [directUnitaryPOVM_measure_eq]
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, hsum_std, ← heff]
  have hcyc : ((U * commutingInvolutionEffectMat A y * Uᴴ) * (U * σ.m * Uᴴ)).trace =
      (commutingInvolutionEffectMat A y * σ.m).trace := by
    calc ((U * commutingInvolutionEffectMat A y * Uᴴ) * (U * σ.m * Uᴴ)).trace
        = (U * commutingInvolutionEffectMat A y * (Uᴴ * U) * σ.m * Uᴴ).trace := by
            simp only [Matrix.mul_assoc]
      _ = (U * (commutingInvolutionEffectMat A y * σ.m) * Uᴴ).trace := by
            rw [hUL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (Uᴴ * (U * (commutingInvolutionEffectMat A y * σ.m))).trace := Matrix.trace_mul_comm _ _
      _ = ((Uᴴ * U) * (commutingInvolutionEffectMat A y * σ.m)).trace := by simp only [Matrix.mul_assoc]
      _ = (commutingInvolutionEffectMat A y * σ.m).trace := by rw [hUL, Matrix.one_mul]
  rw [hcyc]
  rfl

/-- Exact Clifford diagonalization realization of ANY commuting Majorana family on `n` qubits
    (`≤ 4 * n^2` gates, 0 ancillas, 0 quantum error). -/
theorem commutingMajorana_cliffordRealization {n k : ℕ}
    (G : Fin k → Finset (Fin (2 * n)))
    (hcomm : ∀ r s : Fin k, majoranaWord n (G r) * majoranaWord n (G s) =
      majoranaWord n (G s) * majoranaWord n (G r)) :
    ∃ (w : List (CliffordTGate n)) (readout : QubitVec n → Fin k → Bool),
      w.length ≤ 4 * n ^ 2 ∧
      ∀ (σ : MState (QubitVec n)) (y : Fin k → Bool),
        (probMap readout
          ((directUnitaryPOVM (evalCliffordTWord w) (evalCliffordTWord_mem_unitary w)
            (stdBasisPOVM (QubitVec n))).measure σ) y : ℝ) =
        ((commutingInvolutionPOVM (fun r => majoranaWordHerm n (G r))
          (fun r => majoranaWord_sq_one n (G r)) hcomm).measure σ y : ℝ) := by
  let P : Fin k → PauliString n := fun r => majoranaWordPauli n (G r)
  have hPcomm : ∀ r s : Fin k, pauliMat (P r) * pauliMat (P s) = pauliMat (P s) * pauliMat (P r) := by
    intro r s
    have h1 := hcomm r s
    rw [majoranaWord_eq_sign_pauli n (G r), majoranaWord_eq_sign_pauli n (G s),
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
      mul_comm (majoranaWordSign n (G s) : ℂ)] at h1
    have hne : (majoranaWordSign n (G r) : ℂ) * (majoranaWordSign n (G s) : ℂ) ≠ 0 := by
      rcases majoranaWordSign_cases n (G r) with hr | hr <;>
        rcases majoranaWordSign_cases n (G s) with hs | hs <;> simp [hr, hs]
    exact smul_right_injective _ hne h1
  obtain ⟨w, sgn, mask, hw_len, hsgn, hdiag⟩ := commutingPauliDiag_exists n k P hPcomm
  let readout : QubitVec n → Fin k → Bool := fun x r =>
    decide ((majoranaWordSign n (G r) * sgn r) *
      (∏ j : Fin n, if mask r j ∧ x j = 1 then (-1 : ℝ) else 1) = 1)
  refine ⟨w, readout, hw_len, fun σ y => ?_⟩
  refine diagUnit_realizes_commutingInvolutionPOVM (evalCliffordTWord w)
    (evalCliffordTWord_mem_unitary w) (fun r => majoranaWordHerm n (G r))
    (fun r => majoranaWord_sq_one n (G r)) hcomm readout ?_ σ y
  intro r
  rw [majoranaWordHerm_mat, majoranaWord_eq_sign_pauli n (G r), Matrix.mul_smul, Matrix.smul_mul,
    hdiag r, smul_smul]
  ext x z
  simp only [Matrix.smul_apply, diagZMat, Matrix.diagonal_apply, smul_eq_mul]
  by_cases hxz : x = z
  · subst hxz
    simp only [↓reduceIte, readout]
    have hprod_pm : (∏ j : Fin n, if mask r j ∧ x j = 1 then (-1 : ℝ) else 1) = 1 ∨
        (∏ j : Fin n, if mask r j ∧ x j = 1 then (-1 : ℝ) else 1) = -1 := by
      have : ∀ (s : Finset (Fin n)), (∏ j ∈ s, if mask r j ∧ x j = 1 then (-1 : ℝ) else 1) = 1 ∨
          (∏ j ∈ s, if mask r j ∧ x j = 1 then (-1 : ℝ) else 1) = -1 := by
        intro s; induction s using Finset.induction_on with
        | empty => exact Or.inl (by simp)
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha]
          split_ifs <;> rcases ih with h | h <;> simp [h]
      exact this Finset.univ
    have hcast : (∏ j : Fin n, if mask r j ∧ x j = 1 then (-1 : ℂ) else 1) =
        ((∏ j : Fin n, if mask r j ∧ x j = 1 then (-1 : ℝ) else 1 : ℝ) : ℂ) := by
      push_cast
      refine Finset.prod_congr rfl fun j _ => by split_ifs <;> simp
    rw [hcast]
    rcases majoranaWordSign_cases n (G r) with h1 | h1 <;>
      rcases hsgn r with h2 | h2 <;> rcases hprod_pm with h3 | h3 <;>
      simp [h1, h2, h3] <;> norm_num
  · simp [hxz]

/-! ### Exact `2 * n`-Qubit Bell-Basis Clifford Circuit (`bellBasisCliffordT n`) -/

/-- Canonical equivalence splitting `QubitVec (2 * n)` into `(QubitVec n × QubitVec n)`. -/
def splitTwoCopiesEquiv (n : ℕ) : QubitVec (2 * n) ≃ QubitVec n × QubitVec n where
  toFun v := (fun k => v ⟨k.val, by omega⟩, fun k => v ⟨n + k.val, by omega⟩)
  invFun pq i := if h : i.val < n then pq.1 ⟨i.val, h⟩ else pq.2 ⟨i.val - n, by omega⟩
  left_inv v := by
    funext i
    by_cases h : i.val < n
    · simp [h]
    · simp only [h, ↓reduceDIte]
      congr 1; ext; dsimp; omega
  right_inv pq := by
    rcases pq with ⟨p, q⟩
    ext k
    · simp [k.isLt]
    · have hnot : ¬ (n + k.val < n) := by omega
      simp [hnot]

/-- Equivalence between `QubitVec (2 * n)` and per-qubit Bell outcomes `Fin n → Qubit × Qubit`. -/
def bellOutcomeEquiv (n : ℕ) : QubitVec (2 * n) ≃ (Fin n → Qubit × Qubit) where
  toFun v k := (v ⟨k.val, by omega⟩, v ⟨n + k.val, by omega⟩)
  invFun o i := if h : i.val < n then (o ⟨i.val, h⟩).1 else (o ⟨i.val - n, by omega⟩).2
  left_inv v := by
    funext i
    by_cases h : i.val < n
    · simp [h]
    · simp only [h, ↓reduceDIte]
      congr 1; ext; dsimp; omega
  right_inv o := by
    funext k
    ext
    · simp [k.isLt]
    · have hnot : ¬ (n + k.val < n) := by omega
      simp [hnot]

private def leftQubitEmb (n : ℕ) : Fin n ↪ Fin (2 * n) :=
  ⟨fun k => ⟨k.val, by omega⟩, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩

private def rightQubitEmb (n : ℕ) : Fin n ↪ Fin (2 * n) :=
  ⟨fun k => ⟨n + k.val, by omega⟩, fun _ _ h => Fin.ext (by
    have hv := congrArg Fin.val h; dsimp at hv; omega)⟩

@[simp]
private lemma leftQubitEmb_apply (n : ℕ) (k : Fin n) : leftQubitEmb n k = ⟨k.val, by omega⟩ := rfl

@[simp]
private lemma rightQubitEmb_apply (n : ℕ) (k : Fin n) : rightQubitEmb n k = ⟨n + k.val, by omega⟩ := rfl

/-- Embed an `n`-qubit Clifford+T word onto the left `n` qubits (`0 .. n - 1`) of `2 * n` qubits. -/
def leftCliffordTWord {n : ℕ} (w : List (CliffordTGate n)) : List (CliffordTGate (2 * n)) :=
  embedCliffordTWord (leftQubitEmb n) w

/-- Embed an `n`-qubit Clifford+T word onto the right `n` qubits (`n .. 2n - 1`) of `2 * n` qubits. -/
def rightCliffordTWord {n : ℕ} (w : List (CliffordTGate n)) : List (CliffordTGate (2 * n)) :=
  embedCliffordTWord (rightQubitEmb n) w

private lemma leftCliffordTGate_apply {n : ℕ} (g : CliffordTGate n) (x y : QubitVec (2 * n)) :
    let e := splitTwoCopiesEquiv n
    evalCliffordTGate (embedCliffordTGate (leftQubitEmb n) g) x y =
      if (e x).2 = (e y).2 then evalCliffordTGate g (e x).1 (e y).1 else 0 := by
  intro e
  have hiff_gen : ∀ (i : Fin n),
      (∀ j : Fin (2 * n), j ≠ leftQubitEmb n i → x j = y j) ↔
      ((e x).2 = (e y).2 ∧ ∀ k : Fin n, k ≠ i → (e x).1 k = (e y).1 k) := fun i => by
    constructor
    · intro h
      refine ⟨funext fun k => h ⟨n + k.val, by omega⟩ (fun heq => by
        have hv := congrArg Fin.val heq; simp only [leftQubitEmb_apply, Fin.val_mk] at hv; omega),
        fun k hk => h ⟨k.val, by omega⟩ (fun heq => hk (Fin.ext (by
          have hv := congrArg Fin.val heq; simpa only [leftQubitEmb_apply, Fin.val_mk] using hv)))⟩
    · rintro ⟨h2, h1⟩ j hj
      by_cases hlt : j.val < n
      · exact h1 ⟨j.val, hlt⟩ (fun heq => hj (Fin.ext (by
          have hv := congrArg Fin.val heq; simpa only [leftQubitEmb_apply, Fin.val_mk] using hv)))
      · have := congrFun h2 ⟨j.val - n, by omega⟩
        simpa [e, splitTwoCopiesEquiv, show n + (j.val - n) = j.val by omega] using this
  cases g with
  | H i =>
    simp only [embedCliffordTGate, evalCliffordTGate, liftSingleQubitGate]
    by_cases h2 : (e x).2 = (e y).2 <;> by_cases h1 : ∀ k : Fin n, k ≠ i → (e x).1 k = (e y).1 k
    · rw [ite_eq_left ((hiff_gen i).mpr ⟨h2, h1⟩), ite_eq_left h2, ite_eq_left h1]; rfl
    · rw [ite_eq_right (fun h => h1 ((hiff_gen i).mp h).2), ite_eq_left h2, ite_eq_right h1]
    · rw [ite_eq_right (fun h => h2 ((hiff_gen i).mp h).1), ite_eq_right h2]
    · rw [ite_eq_right (fun h => h2 ((hiff_gen i).mp h).1), ite_eq_right h2]
  | T i =>
    simp only [embedCliffordTGate, evalCliffordTGate, liftSingleQubitGate]
    by_cases h2 : (e x).2 = (e y).2 <;> by_cases h1 : ∀ k : Fin n, k ≠ i → (e x).1 k = (e y).1 k
    · rw [ite_eq_left ((hiff_gen i).mpr ⟨h2, h1⟩), ite_eq_left h2, ite_eq_left h1]; rfl
    · rw [ite_eq_right (fun h => h1 ((hiff_gen i).mp h).2), ite_eq_left h2, ite_eq_right h1]
    · rw [ite_eq_right (fun h => h2 ((hiff_gen i).mp h).1), ite_eq_right h2]
    · rw [ite_eq_right (fun h => h2 ((hiff_gen i).mp h).1), ite_eq_right h2]
  | Tdag i =>
    simp only [embedCliffordTGate, evalCliffordTGate, liftSingleQubitGate]
    by_cases h2 : (e x).2 = (e y).2 <;> by_cases h1 : ∀ k : Fin n, k ≠ i → (e x).1 k = (e y).1 k
    · rw [ite_eq_left ((hiff_gen i).mpr ⟨h2, h1⟩), ite_eq_left h2, ite_eq_left h1]; rfl
    · rw [ite_eq_right (fun h => h1 ((hiff_gen i).mp h).2), ite_eq_left h2, ite_eq_right h1]
    · rw [ite_eq_right (fun h => h2 ((hiff_gen i).mp h).1), ite_eq_right h2]
    · rw [ite_eq_right (fun h => h2 ((hiff_gen i).mp h).1), ite_eq_right h2]
  | CNOT c t hne =>
    simp only [embedCliffordTGate, evalCliffordTGate, cnotQubitGate]
    by_cases h2 : (e x).2 = (e y).2
    · rw [ite_eq_left h2]
      by_cases h1 : (∀ k : Fin n, k ≠ t → (e x).1 k = (e y).1 k) ∧
          (e x).1 t = if (e y).1 c = 1 then 1 - (e y).1 t else (e y).1 t
      · rw [ite_eq_left ⟨(hiff_gen t).mpr ⟨h2, h1.1⟩, h1.2⟩, ite_eq_left h1]
      · rw [ite_eq_right (fun h => h1 ⟨((hiff_gen t).mp h.1).2, h.2⟩), ite_eq_right h1]
    · rw [ite_eq_right (fun h => h2 ((hiff_gen t).mp h.1).1), ite_eq_right h2]

private lemma rightCliffordTGate_apply {n : ℕ} (g : CliffordTGate n) (x y : QubitVec (2 * n)) :
    let e := splitTwoCopiesEquiv n
    evalCliffordTGate (embedCliffordTGate (rightQubitEmb n) g) x y =
      if (e x).1 = (e y).1 then evalCliffordTGate g (e x).2 (e y).2 else 0 := by
  intro e
  have hiff_gen : ∀ (i : Fin n),
      (∀ j : Fin (2 * n), j ≠ rightQubitEmb n i → x j = y j) ↔
      ((e x).1 = (e y).1 ∧ ∀ k : Fin n, k ≠ i → (e x).2 k = (e y).2 k) := fun i => by
    constructor
    · intro h
      refine ⟨funext fun k => h ⟨k.val, by omega⟩ (fun heq => by
        have hv := congrArg Fin.val heq; simp only [rightQubitEmb_apply, Fin.val_mk] at hv; omega),
        fun k hk => h ⟨n + k.val, by omega⟩ (fun heq => hk (Fin.ext (by
          have hv := congrArg Fin.val heq; simp only [rightQubitEmb_apply, Fin.val_mk] at hv; omega)))⟩
    · rintro ⟨h1, h2⟩ j hj
      by_cases hlt : j.val < n
      · exact congrFun h1 ⟨j.val, hlt⟩
      · have := h2 ⟨j.val - n, by omega⟩ (fun heq => hj (Fin.ext (by
          have hv := congrArg Fin.val heq; simp only [rightQubitEmb_apply, Fin.val_mk] at hv ⊢; omega)))
        simpa [e, splitTwoCopiesEquiv, show n + (j.val - n) = j.val by omega] using this
  cases g with
  | H i =>
    simp only [embedCliffordTGate, evalCliffordTGate, liftSingleQubitGate]
    by_cases h1 : (e x).1 = (e y).1 <;> by_cases h2 : ∀ k : Fin n, k ≠ i → (e x).2 k = (e y).2 k
    · rw [ite_eq_left ((hiff_gen i).mpr ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2]; rfl
    · rw [ite_eq_right (fun h => h2 ((hiff_gen i).mp h).2), ite_eq_left h1, ite_eq_right h2]
    · rw [ite_eq_right (fun h => h1 ((hiff_gen i).mp h).1), ite_eq_right h1]
    · rw [ite_eq_right (fun h => h1 ((hiff_gen i).mp h).1), ite_eq_right h1]
  | T i =>
    simp only [embedCliffordTGate, evalCliffordTGate, liftSingleQubitGate]
    by_cases h1 : (e x).1 = (e y).1 <;> by_cases h2 : ∀ k : Fin n, k ≠ i → (e x).2 k = (e y).2 k
    · rw [ite_eq_left ((hiff_gen i).mpr ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2]; rfl
    · rw [ite_eq_right (fun h => h2 ((hiff_gen i).mp h).2), ite_eq_left h1, ite_eq_right h2]
    · rw [ite_eq_right (fun h => h1 ((hiff_gen i).mp h).1), ite_eq_right h1]
    · rw [ite_eq_right (fun h => h1 ((hiff_gen i).mp h).1), ite_eq_right h1]
  | Tdag i =>
    simp only [embedCliffordTGate, evalCliffordTGate, liftSingleQubitGate]
    by_cases h1 : (e x).1 = (e y).1 <;> by_cases h2 : ∀ k : Fin n, k ≠ i → (e x).2 k = (e y).2 k
    · rw [ite_eq_left ((hiff_gen i).mpr ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2]; rfl
    · rw [ite_eq_right (fun h => h2 ((hiff_gen i).mp h).2), ite_eq_left h1, ite_eq_right h2]
    · rw [ite_eq_right (fun h => h1 ((hiff_gen i).mp h).1), ite_eq_right h1]
    · rw [ite_eq_right (fun h => h1 ((hiff_gen i).mp h).1), ite_eq_right h1]
  | CNOT c t hne =>
    simp only [embedCliffordTGate, evalCliffordTGate, cnotQubitGate]
    by_cases h1 : (e x).1 = (e y).1
    · rw [ite_eq_left h1]
      by_cases h2 : (∀ k : Fin n, k ≠ t → (e x).2 k = (e y).2 k) ∧
          (e x).2 t = if (e y).2 c = 1 then 1 - (e y).2 t else (e y).2 t
      · rw [ite_eq_left ⟨(hiff_gen t).mpr ⟨h1, h2.1⟩, h2.2⟩, ite_eq_left h2]
      · rw [ite_eq_right (fun h => h2 ⟨((hiff_gen t).mp h.1).2, h.2⟩), ite_eq_right h2]
    · rw [ite_eq_right (fun h => h1 ((hiff_gen t).mp h.1).1), ite_eq_right h1]

lemma leftCliffordTWord_apply {n : ℕ} (w : List (CliffordTGate n)) (x y : QubitVec (2 * n)) :
    let e := splitTwoCopiesEquiv n
    evalCliffordTWord (leftCliffordTWord w) x y =
      if (e x).2 = (e y).2 then evalCliffordTWord w (e x).1 (e y).1 else 0 := by
  intro e
  induction w generalizing x y with
  | nil =>
    simp only [leftCliffordTWord, embedCliffordTWord, List.map_nil, evalCliffordTWord, Matrix.one_apply]
    by_cases h2 : (e x).2 = (e y).2
    · simp only [h2, ↓reduceIte]
      have hiff : x = y ↔ (e x).1 = (e y).1 := ⟨fun h => by subst h; rfl, fun h1 =>
        e.injective (Prod.ext h1 h2)⟩
      by_cases hxy : x = y
      · rw [ite_eq_left hxy, ite_eq_left (hiff.mp hxy)]
      · rw [ite_eq_right hxy, ite_eq_right (mt hiff.mpr hxy)]
    · have hne : x ≠ y := fun h => h2 (by subst h; rfl)
      rw [ite_eq_right hne, ite_eq_right h2]
  | cons g gs ih =>
    simp only [leftCliffordTWord, embedCliffordTWord, List.map_cons, evalCliffordTWord, Matrix.mul_apply]
    change ∑ z : QubitVec (2 * n),
      evalCliffordTGate (embedCliffordTGate (leftQubitEmb n) g) x z *
        evalCliffordTWord (leftCliffordTWord gs) z y = _
    simp_rw [leftCliffordTGate_apply, ih]
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have he_inv : ∀ p, splitTwoCopiesEquiv n (e.symm p) = p := fun p => e.apply_symm_apply p
    simp_rw [he_inv, e.apply_symm_apply]
    by_cases h2 : (e x).2 = (e y).2
    · rw [ite_eq_left h2, Finset.sum_comm, Finset.sum_eq_single (e y).2]
      · refine Finset.sum_congr rfl fun v _ => ?_
        rw [ite_eq_left h2, ite_eq_left rfl]
      · intro b _ hb; exact Finset.sum_eq_zero fun v _ => by simp [hb]
      · simp
    · rw [ite_eq_right h2]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      by_cases h1 : (e x).2 = b
      · have hne : b ≠ (e y).2 := fun h => h2 (h1.trans h)
        rw [ite_eq_right hne, mul_zero]
      · rw [ite_eq_right h1, zero_mul]

lemma rightCliffordTWord_apply {n : ℕ} (w : List (CliffordTGate n)) (x y : QubitVec (2 * n)) :
    let e := splitTwoCopiesEquiv n
    evalCliffordTWord (rightCliffordTWord w) x y =
      if (e x).1 = (e y).1 then evalCliffordTWord w (e x).2 (e y).2 else 0 := by
  intro e
  induction w generalizing x y with
  | nil =>
    simp only [rightCliffordTWord, embedCliffordTWord, List.map_nil, evalCliffordTWord, Matrix.one_apply]
    by_cases h1 : (e x).1 = (e y).1
    · simp only [h1, ↓reduceIte]
      have hiff : x = y ↔ (e x).2 = (e y).2 := ⟨fun h => by subst h; rfl, fun h2 =>
        e.injective (Prod.ext h1 h2)⟩
      by_cases hxy : x = y
      · rw [ite_eq_left hxy, ite_eq_left (hiff.mp hxy)]
      · rw [ite_eq_right hxy, ite_eq_right (mt hiff.mpr hxy)]
    · have hne : x ≠ y := fun h => h1 (by subst h; rfl)
      rw [ite_eq_right hne, ite_eq_right h1]
  | cons g gs ih =>
    simp only [rightCliffordTWord, embedCliffordTWord, List.map_cons, evalCliffordTWord, Matrix.mul_apply]
    change ∑ z : QubitVec (2 * n),
      evalCliffordTGate (embedCliffordTGate (rightQubitEmb n) g) x z *
        evalCliffordTWord (rightCliffordTWord gs) z y = _
    simp_rw [rightCliffordTGate_apply, ih]
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have he_inv : ∀ p, splitTwoCopiesEquiv n (e.symm p) = p := fun p => e.apply_symm_apply p
    simp_rw [he_inv, e.apply_symm_apply]
    by_cases h1 : (e x).1 = (e y).1
    · rw [ite_eq_left h1, Finset.sum_eq_single (e y).1]
      · refine Finset.sum_congr rfl fun v _ => ?_
        rw [ite_eq_left h1, ite_eq_left rfl]
      · intro b _ hb; exact Finset.sum_eq_zero fun v _ => by simp [hb]
      · simp
    · rw [ite_eq_right h1]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      by_cases h1' : (e x).1 = a
      · have hne : a ≠ (e y).1 := fun h => h1 (h1'.trans h)
        rw [ite_eq_right hne, mul_zero]
      · rw [ite_eq_right h1', zero_mul]

/-- Tensor-product realization of `w₁ ⊗ w₂` on `2 * n` qubits (`left ++ right`). -/
lemma tensorCliffordTWord_apply {n : ℕ} (w₁ w₂ : List (CliffordTGate n)) (x y : QubitVec (2 * n)) :
    let e := splitTwoCopiesEquiv n
    evalCliffordTWord (leftCliffordTWord w₁ ++ rightCliffordTWord w₂) x y =
      evalCliffordTWord w₁ (e x).1 (e y).1 * evalCliffordTWord w₂ (e x).2 (e y).2 := by
  intro e
  rw [evalCliffordTWord_append, Matrix.mul_apply]
  simp_rw [leftCliffordTWord_apply, rightCliffordTWord_apply]
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have he_inv : ∀ p, splitTwoCopiesEquiv n (e.symm p) = p := fun p => e.apply_symm_apply p
  simp_rw [he_inv]
  rw [Finset.sum_eq_single (e y).1]
  · rw [Finset.sum_eq_single (e x).2]
    · change (if (e x).2 = (e x).2 then evalCliffordTWord w₁ (e x).1 (e y).1 else 0) *
          (if (e y).1 = (e y).1 then evalCliffordTWord w₂ (e x).2 (e y).2 else 0) = _
      rw [ite_eq_left rfl, ite_eq_left rfl]
    · intro b _ hb
      change (if (e x).2 = b then evalCliffordTWord w₁ (e x).1 (e y).1 else 0) * _ = 0
      rw [ite_eq_right (Ne.symm hb), zero_mul]
    · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    change _ * (if a = (e y).1 then evalCliffordTWord w₂ b (e y).2 else 0) = 0
    rw [ite_eq_right ha, mul_zero]
  · simp

/-- Exact `2 * n`-gate, 0-ancilla Bell-basis Clifford circuit on `2 * n` qubits:
    applies `CNOT k (n + k)` then `H k` on each qubit pair `k : Fin n`. -/
def bellBasisCliffordAux (n : ℕ) : List (Fin n) → List (CliffordTGate (2 * n))
  | [] => []
  | k :: rest =>
      .H ⟨k.val, by omega⟩ ::
      .CNOT ⟨k.val, by omega⟩ ⟨n + k.val, by omega⟩ (by
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega) ::
      bellBasisCliffordAux n rest

def bellBasisCliffordT (n : ℕ) : List (CliffordTGate (2 * n)) :=
  bellBasisCliffordAux n (List.finRange n)

lemma bellBasisCliffordAux_length (n : ℕ) (ks : List (Fin n)) :
    (bellBasisCliffordAux n ks).length = 2 * ks.length := by
  induction ks with
  | nil => simp [bellBasisCliffordAux]
  | cons _ rest ih => simp [bellBasisCliffordAux, ih]; omega

lemma bellBasisCliffordT_length (n : ℕ) : (bellBasisCliffordT n).length = 2 * n := by
  unfold bellBasisCliffordT
  rw [bellBasisCliffordAux_length, List.length_finRange]

private lemma bellPairGate_apply {n : ℕ} (k : Fin n) (x y : QubitVec (2 * n)) :
    let e := bellOutcomeEquiv n
    evalCliffordTWord ([.H ⟨k.val, by omega⟩,
      .CNOT ⟨k.val, by omega⟩ ⟨n + k.val, by omega⟩ (by
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega)] : List (CliffordTGate (2 * n))) x y =
      if ∀ j : Fin n, j ≠ k → e x j = e y j then
        WUP.PauliTomography.bell1Vec (e x k) (e y k)
      else 0 := by
  intro e
  set c : Fin (2 * n) := ⟨k.val, by omega⟩
  set t : Fin (2 * n) := ⟨n + k.val, by omega⟩
  have hne : c ≠ t := fun h => by have hv := congrArg Fin.val h; dsimp [c, t] at hv; omega
  change evalCliffordTWord ([.H c, .CNOT c t hne] : List (CliffordTGate (2 * n))) x y = _
  simp only [evalCliffordTWord, Matrix.mul_one, Matrix.mul_apply,
    evalCliffordTGate, liftSingleQubitGate, cnotQubitGate_eq_perm hne]
  rw [Finset.sum_eq_single (cnotFlip c t y)]
  · rw [ite_eq_left rfl, mul_one]
    have hother_iff : (∀ j : Fin (2 * n), j ≠ c → x j = cnotFlip c t y j) ↔
        ((∀ j : Fin n, j ≠ k → e x j = e y j) ∧
          x t = if y c = 1 then 1 - y t else y t) := by
      constructor
      · intro h
        refine ⟨fun j hj => ?_, by simpa [cnotFlip] using h t hne.symm⟩
        have h1 : x ⟨j.val, by omega⟩ = cnotFlip c t y ⟨j.val, by omega⟩ :=
          h ⟨j.val, by omega⟩ (fun heq => hj (Fin.ext (by
            have hv := congrArg Fin.val heq; simpa only [c, Fin.val_mk] using hv)))
        have h2 : x ⟨n + j.val, by omega⟩ = cnotFlip c t y ⟨n + j.val, by omega⟩ :=
          h ⟨n + j.val, by omega⟩ (fun heq => by have hv := congrArg Fin.val heq; dsimp [c] at hv; omega)
        have hne1 : (⟨j.val, by omega⟩ : Fin (2 * n)) ≠ t := fun heq => by
          have hv := congrArg Fin.val heq; dsimp [t] at hv; omega
        have hne2 : (⟨n + j.val, by omega⟩ : Fin (2 * n)) ≠ t := fun heq => by
          have hv := congrArg Fin.val heq; dsimp [t] at hv; exact hj (Fin.ext (by omega))
        simp only [cnotFlip, Function.update_of_ne hne1, Function.update_of_ne hne2] at h1 h2
        exact Prod.ext h1 h2
      · rintro ⟨hother, hxt⟩ j hj
        by_cases hjt : j = t
        · subst hjt; simpa [cnotFlip] using hxt
        · simp only [cnotFlip, Function.update_of_ne hjt]
          by_cases hlt : j.val < n
          · have hjk : (⟨j.val, hlt⟩ : Fin n) ≠ k := fun heq => hj (Fin.ext (by
              have hv := congrArg Fin.val heq; simpa only [c, Fin.val_mk] using hv))
            exact congrArg Prod.fst (hother ⟨j.val, hlt⟩ hjk)
          · have hjk : (⟨j.val - n, by omega⟩ : Fin n) ≠ k := fun heq => hjt (Fin.ext (by
              have hv := congrArg Fin.val heq; simp only [t] at hv ⊢; omega))
            have h2 := congrArg Prod.snd (hother ⟨j.val - n, by omega⟩ hjk)
            simpa [e, bellOutcomeEquiv, show n + (j.val - n) = j.val by omega] using h2
    by_cases hother : ∀ j : Fin n, j ≠ k → e x j = e y j
    · rw [ite_eq_left hother]
      have hcond_iff : (∀ j : Fin (2 * n), j ≠ c → x j = cnotFlip c t y j) ↔
          x t = if y c = 1 then 1 - y t else y t := by
        rw [hother_iff, and_iff_right hother]
      have hxc_eq : cnotFlip c t y c = y c := by simp [cnotFlip, Function.update_of_ne hne]
      rw [hxc_eq]
      by_cases hxt : x t = if y c = 1 then 1 - y t else y t
      · rw [ite_eq_left (hcond_iff.mpr hxt)]
        change hadamard1Mat (x c) (y c) = WUP.PauliTomography.bell1Vec (x c, x t) (y c, y t)
        rw [hxt]
        generalize x c = a; generalize y c = d; generalize y t = f
        fin_cases a <;> fin_cases d <;> fin_cases f <;>
          simp [hadamard1Mat, WUP.PauliTomography.bell1Vec]
      · rw [ite_eq_right (mt hcond_iff.mp hxt)]
        change (0 : ℂ) = WUP.PauliTomography.bell1Vec (x c, x t) (y c, y t)
        generalize x c = a at hxt ⊢; generalize x t = b at hxt ⊢
        generalize y c = d at hxt ⊢; generalize y t = f at hxt ⊢
        fin_cases a <;> fin_cases b <;> fin_cases d <;> fin_cases f <;>
          simp_all [WUP.PauliTomography.bell1Vec]
    · rw [ite_eq_right hother, ite_eq_right (fun h => hother (hother_iff.mp h).1)]
  · intro z _ hne'
    rw [ite_eq_right hne', mul_zero]
  · simp

lemma bellBasisCliffordAux_apply (n : ℕ) :
    ∀ (ks : List (Fin n)), ks.Nodup →
      ∀ (x y : QubitVec (2 * n)),
        evalCliffordTWord (bellBasisCliffordAux n ks) x y =
          if ∀ j : Fin n, j ∉ ks → bellOutcomeEquiv n x j = bellOutcomeEquiv n y j then
            ∏ k ∈ ks.toFinset, WUP.PauliTomography.bell1Vec (bellOutcomeEquiv n x k) (bellOutcomeEquiv n y k)
          else 0
  | [], _, x, y => by
    simp only [bellBasisCliffordAux, evalCliffordTWord, Matrix.one_apply, List.not_mem_nil,
      not_false_eq_true, forall_const, List.toFinset_nil, Finset.prod_empty]
    have hiff : x = y ↔ ∀ j : Fin n, bellOutcomeEquiv n x j = bellOutcomeEquiv n y j :=
      ⟨fun h j => by rw [h], fun h => (bellOutcomeEquiv n).injective (funext h)⟩
    by_cases h : x = y
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
  | k :: rest, hnd, x, y => by
    rw [List.nodup_cons] at hnd
    have hcons : evalCliffordTWord (bellBasisCliffordAux n (k :: rest)) =
        evalCliffordTWord ([.H ⟨k.val, by omega⟩,
          .CNOT ⟨k.val, by omega⟩ ⟨n + k.val, by omega⟩ (by
            intro h; have hv := congrArg Fin.val h; dsimp at hv; omega)] : List (CliffordTGate (2 * n))) *
        evalCliffordTWord (bellBasisCliffordAux n rest) := by
      simp [bellBasisCliffordAux, evalCliffordTWord, Matrix.mul_assoc]
    rw [hcons, Matrix.mul_apply]
    simp_rw [bellPairGate_apply k, bellBasisCliffordAux_apply n rest hnd.2]
    let e := bellOutcomeEquiv n
    let fz : Qubit × Qubit → QubitVec (2 * n) := fun q =>
      e.symm (Function.update (e x) k q)
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.image fz Finset.univ))]
    · rw [Finset.sum_image]
      · by_cases hrest : ∀ j : Fin n, j ∉ k :: rest → bellOutcomeEquiv n x j = bellOutcomeEquiv n y j
        · rw [ite_eq_left hrest, List.toFinset_cons,
            Finset.prod_insert (by simp [List.mem_toFinset, hnd.1])]
          rw [Finset.sum_eq_single (e y k)]
          · have h1 : ∀ j : Fin n, j ≠ k → bellOutcomeEquiv n x j = bellOutcomeEquiv n (fz (e y k)) j := fun j hj => by
              simp [fz, e, Function.update_of_ne hj]
            have h2 : ∀ j : Fin n, j ∉ rest → bellOutcomeEquiv n (fz (e y k)) j = bellOutcomeEquiv n y j := by
              intro j hj
              by_cases hjk : j = k
              · subst hjk; simp [fz, e]
              · simp [fz, e, Function.update_of_ne hjk, hrest j (by simp [hjk, hj])]
            have hfk : bellOutcomeEquiv n (fz (e y k)) k = bellOutcomeEquiv n y k := by simp [fz, e]
            have hprod : ∏ r ∈ rest.toFinset,
                WUP.PauliTomography.bell1Vec (bellOutcomeEquiv n (fz (e y k)) r) (bellOutcomeEquiv n y r) =
                ∏ r ∈ rest.toFinset, WUP.PauliTomography.bell1Vec (bellOutcomeEquiv n x r) (bellOutcomeEquiv n y r) := by
              refine Finset.prod_congr rfl fun r hr => ?_
              have hrk : r ≠ k := fun h => hnd.1 (h ▸ List.mem_toFinset.mp hr)
              simp [fz, e, Function.update_of_ne hrk]
            rw [ite_eq_left h1, ite_eq_left h2, hfk, hprod]
          · intro q _ hq
            have hnot : ¬ ∀ j : Fin n, j ∉ rest → bellOutcomeEquiv n (fz q) j = bellOutcomeEquiv n y j := fun h =>
              hq (by simpa [fz, e] using h k hnd.1)
            rw [ite_eq_right hnot, mul_zero]
          · simp
        · rw [ite_eq_right hrest]
          refine Finset.sum_eq_zero fun q _ => ?_
          have hnot : ¬ ∀ j : Fin n, j ∉ rest → bellOutcomeEquiv n (fz q) j = bellOutcomeEquiv n y j := by
            intro h; apply hrest; intro j hj
            simp only [List.mem_cons, not_or] at hj
            have := h j hj.2
            simpa [fz, e, Function.update_of_ne hj.1] using this
          rw [ite_eq_right hnot, mul_zero]
      · intro a _ b _ hab
        have := congrFun (congrArg e hab) k
        simpa [fz] using this
    · intro z _ hz
      by_cases h1 : ∀ j : Fin n, j ≠ k → bellOutcomeEquiv n x j = bellOutcomeEquiv n z j
      · exfalso; apply hz; rw [Finset.mem_image]
        refine ⟨e z k, Finset.mem_univ _, e.injective (funext fun j => ?_)⟩
        by_cases hjk : j = k
        · subst hjk; simp [fz]
        · simp [fz, Function.update_of_ne hjk, show e x j = e z j from h1 j hjk]
      · rw [ite_eq_right h1, zero_mul]

/-- Exact matrix entry identity for `bellBasisCliffordT n`:
    `evalCliffordTWord (bellBasisCliffordT n) x y = bellBasisKet n (bellOutcomeEquiv n x) (splitTwoCopiesEquiv n y)`! -/
theorem bellBasisCliffordT_apply (n : ℕ) (x y : QubitVec (2 * n)) :
    evalCliffordTWord (bellBasisCliffordT n) x y =
      (WUP.PauliTomography.bellBasisKet n (bellOutcomeEquiv n x)).vec (splitTwoCopiesEquiv n y) := by
  unfold bellBasisCliffordT
  rw [bellBasisCliffordAux_apply n (List.finRange n) (List.nodup_finRange n)]
  have h1 : ∀ j : Fin n, j ∉ List.finRange n → bellOutcomeEquiv n x j = bellOutcomeEquiv n y j :=
    fun j hj => False.elim (hj (List.mem_finRange j))
  rw [ite_eq_left h1]
  simp only [WUP.PauliTomography.bellBasisKet, List.toFinset_finRange]
  rfl

/-- Exact diagonalization of EVERY `bellMajoranaHerm n S` (`Q_S ⊗ Q_S`, lifted to `QubitVec (2 * n)`)
    by `bellBasisCliffordT n` (`2 * n` gates, 0 ancillas)! -/
theorem bellBasisCliffordT_diag_bellMajorana (n : ℕ) (S : Finset (Fin (2 * n))) :
    let e := splitTwoCopiesEquiv n
    let U := evalCliffordTWord (bellBasisCliffordT n)
    let M : Matrix (QubitVec (2 * n)) (QubitVec (2 * n)) ℂ :=
      (bellMajoranaHerm n S).mat.submatrix e e
    U * M * Uᴴ =
      Matrix.diagonal (fun x : QubitVec (2 * n) =>
        (WUP.PauliTomography.bellPauliSign (majoranaWordPauli n S) (bellOutcomeEquiv n x) : ℂ)) := by
  intro e U M
  set P := majoranaWordPauli n S
  have hM_eq : ∀ u v : QubitVec (2 * n), M u v =
      ∏ k : Fin n, pauli1Mat (P k) ((e u).1 k) ((e v).1 k) *
        pauli1Mat (P k) ((e u).2 k) ((e v).2 k) := by
    intro u v
    change ((majoranaWord n S) ⊗ₖ (majoranaWord n S)) (e u) (e v) = _
    rw [majoranaWord_eq_sign_pauli n S,
      Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
    have hsq : (majoranaWordSign n S : ℂ) * (majoranaWordSign n S : ℂ) = 1 := by
      rcases majoranaWordSign_cases n S with h | h <;> simp [h]
    rw [hsq, one_smul, Matrix.kroneckerMap_apply, pauliMat_apply, pauliMat_apply,
      ← Finset.prod_mul_distrib]
  -- Expand `(U * M * Uᴴ) x y` in the Bell basis using `pauli1_kron_eq_bell_sum` and `bell1Vec_inner`
  have hreal_bell : ∀ (o q : Qubit × Qubit), star (WUP.PauliTomography.bell1Vec o q) =
      WUP.PauliTomography.bell1Vec o q := by
    rintro ⟨a, b⟩ ⟨q1, q2⟩
    fin_cases a <;> fin_cases b <;> fin_cases q1 <;> fin_cases q2 <;>
      simp [WUP.PauliTomography.bell1Vec]
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  have hsum : ∑ z : QubitVec (2 * n), (∑ u : QubitVec (2 * n), U x u * M u z) * star (U y z) =
      ∏ k : Fin n, ∑ q1 : Qubit × Qubit, ∑ q2 : Qubit × Qubit,
        WUP.PauliTomography.bell1Vec (bellOutcomeEquiv n x k) q1 *
        (pauli1Mat (P k) q1.1 q2.1 * pauli1Mat (P k) q1.2 q2.2) *
        star (WUP.PauliTomography.bell1Vec (bellOutcomeEquiv n y k) q2) := by
    have hLHS : ∑ z : QubitVec (2 * n), (∑ u : QubitVec (2 * n), U x u * M u z) * star (U y z) =
        ∑ u : QubitVec (2 * n), ∑ z : QubitVec (2 * n),
          ∏ k : Fin n,
            WUP.PauliTomography.bell1Vec (bellOutcomeEquiv n x k) (bellOutcomeEquiv n u k) *
            (pauli1Mat (P k) (bellOutcomeEquiv n u k).1 (bellOutcomeEquiv n z k).1 *
              pauli1Mat (P k) (bellOutcomeEquiv n u k).2 (bellOutcomeEquiv n z k).2) *
            star (WUP.PauliTomography.bell1Vec (bellOutcomeEquiv n y k) (bellOutcomeEquiv n z k)) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun z _ => ?_
      dsimp only [U]
      rw [bellBasisCliffordT_apply n x u, bellBasisCliffordT_apply n y z, hM_eq u z]
      simp only [WUP.PauliTomography.bellBasisKet, star_prod, ← Finset.prod_mul_distrib]
      rfl
    rw [hLHS]
    rw [← Equiv.sum_comp (bellOutcomeEquiv n).symm]
    simp_rw [← Equiv.sum_comp (bellOutcomeEquiv n).symm, Equiv.apply_symm_apply]
    have hprod_sum :
        ∏ k : Fin n, ∑ q : (Qubit × Qubit) × (Qubit × Qubit),
          WUP.PauliTomography.bell1Vec (bellOutcomeEquiv n x k) q.1 *
          (pauli1Mat (P k) q.1.1 q.2.1 * pauli1Mat (P k) q.1.2 q.2.2) *
          star (WUP.PauliTomography.bell1Vec (bellOutcomeEquiv n y k) q.2) =
        ∑ f : Fin n → (Qubit × Qubit) × (Qubit × Qubit),
          ∏ k : Fin n,
            WUP.PauliTomography.bell1Vec (bellOutcomeEquiv n x k) (f k).1 *
            (pauli1Mat (P k) (f k).1.1 (f k).2.1 * pauli1Mat (P k) (f k).1.2 (f k).2.2) *
            star (WUP.PauliTomography.bell1Vec (bellOutcomeEquiv n y k) (f k).2) :=
      Fintype.prod_sum _
    have hrhs_eq :
        ∏ k : Fin n, ∑ q1 : Qubit × Qubit, ∑ q2 : Qubit × Qubit,
          WUP.PauliTomography.bell1Vec (bellOutcomeEquiv n x k) q1 *
          (pauli1Mat (P k) q1.1 q2.1 * pauli1Mat (P k) q1.2 q2.2) *
          star (WUP.PauliTomography.bell1Vec (bellOutcomeEquiv n y k) q2) =
        ∑ f : Fin n → (Qubit × Qubit) × (Qubit × Qubit),
          ∏ k : Fin n,
            WUP.PauliTomography.bell1Vec (bellOutcomeEquiv n x k) (f k).1 *
            (pauli1Mat (P k) (f k).1.1 (f k).2.1 * pauli1Mat (P k) (f k).1.2 (f k).2.2) *
            star (WUP.PauliTomography.bell1Vec (bellOutcomeEquiv n y k) (f k).2) := by
      rw [← hprod_sum]
      refine Finset.prod_congr rfl fun k _ =>
        (Fintype.sum_prod_type (fun q : (Qubit × Qubit) × (Qubit × Qubit) =>
          WUP.PauliTomography.bell1Vec (bellOutcomeEquiv n x k) q.1 *
          (pauli1Mat (P k) q.1.1 q.2.1 * pauli1Mat (P k) q.1.2 q.2.2) *
          star (WUP.PauliTomography.bell1Vec (bellOutcomeEquiv n y k) q.2))).symm
    rw [hrhs_eq]
    let ePair : ((Fin n → Qubit × Qubit) × (Fin n → Qubit × Qubit)) ≃
        (Fin n → (Qubit × Qubit) × (Qubit × Qubit)) :=
      { toFun := fun p k => (p.1 k, p.2 k)
        invFun := fun f => (fun k => (f k).1, fun k => (f k).2)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun f => funext fun k => Prod.eta (f k) }
    rw [← Fintype.sum_prod_type (fun p : (Fin n → Qubit × Qubit) × (Fin n → Qubit × Qubit) =>
        ∏ k : Fin n,
          WUP.PauliTomography.bell1Vec (bellOutcomeEquiv n x k) (p.1 k) *
          (pauli1Mat (P k) (p.1 k).1 (p.2 k).1 * pauli1Mat (P k) (p.1 k).2 (p.2 k).2) *
          star (WUP.PauliTomography.bell1Vec (bellOutcomeEquiv n y k) (p.2 k))),
      ← Equiv.sum_comp ePair.symm]
    refine Finset.sum_congr rfl fun f _ => Finset.prod_congr rfl fun k _ => rfl
  rw [hsum]
  have h1q : ∀ k : Fin n,
      ∑ q1 : Qubit × Qubit, ∑ q2 : Qubit × Qubit,
        WUP.PauliTomography.bell1Vec (bellOutcomeEquiv n x k) q1 *
        (pauli1Mat (P k) q1.1 q2.1 * pauli1Mat (P k) q1.2 q2.2) *
        star (WUP.PauliTomography.bell1Vec (bellOutcomeEquiv n y k) q2) =
      if bellOutcomeEquiv n x k = bellOutcomeEquiv n y k then
        (WUP.PauliTomography.bellPauli1Sign (P k) (bellOutcomeEquiv n x k) : ℂ)
      else 0 := by
    intro k
    simp_rw [WUP.PauliTomography.pauli1_kron_eq_bell_sum (P k)]
    calc ∑ q1 : Qubit × Qubit, ∑ q2 : Qubit × Qubit,
            WUP.PauliTomography.bell1Vec (bellOutcomeEquiv n x k) q1 *
            (∑ o : Qubit × Qubit, (WUP.PauliTomography.bellPauli1Sign (P k) o : ℂ) *
              (WUP.PauliTomography.bell1Vec o q1 * star (WUP.PauliTomography.bell1Vec o q2))) *
            star (WUP.PauliTomography.bell1Vec (bellOutcomeEquiv n y k) q2)
        = ∑ o : Qubit × Qubit, (WUP.PauliTomography.bellPauli1Sign (P k) o : ℂ) *
            ((∑ q1 : Qubit × Qubit, star (WUP.PauliTomography.bell1Vec (bellOutcomeEquiv n x k) q1) *
                WUP.PauliTomography.bell1Vec o q1) *
             (∑ q2 : Qubit × Qubit, star (WUP.PauliTomography.bell1Vec o q2) *
                WUP.PauliTomography.bell1Vec (bellOutcomeEquiv n y k) q2)) := by
          have hL :
              ∑ q1 : Qubit × Qubit, ∑ q2 : Qubit × Qubit,
                WUP.PauliTomography.bell1Vec (bellOutcomeEquiv n x k) q1 *
                (∑ o : Qubit × Qubit, (WUP.PauliTomography.bellPauli1Sign (P k) o : ℂ) *
                  (WUP.PauliTomography.bell1Vec o q1 * star (WUP.PauliTomography.bell1Vec o q2))) *
                star (WUP.PauliTomography.bell1Vec (bellOutcomeEquiv n y k) q2) =
              ∑ o : Qubit × Qubit, ∑ q1 : Qubit × Qubit, ∑ q2 : Qubit × Qubit,
                (WUP.PauliTomography.bellPauli1Sign (P k) o : ℂ) *
                ((WUP.PauliTomography.bell1Vec (bellOutcomeEquiv n x k) q1 * WUP.PauliTomography.bell1Vec o q1) *
                 (WUP.PauliTomography.bell1Vec o q2 * WUP.PauliTomography.bell1Vec (bellOutcomeEquiv n y k) q2)) := by
            have h1 : ∀ q1 q2 : Qubit × Qubit,
                WUP.PauliTomography.bell1Vec (bellOutcomeEquiv n x k) q1 *
                (∑ o : Qubit × Qubit, (WUP.PauliTomography.bellPauli1Sign (P k) o : ℂ) *
                  (WUP.PauliTomography.bell1Vec o q1 * star (WUP.PauliTomography.bell1Vec o q2))) *
                star (WUP.PauliTomography.bell1Vec (bellOutcomeEquiv n y k) q2) =
                ∑ o : Qubit × Qubit,
                  (WUP.PauliTomography.bellPauli1Sign (P k) o : ℂ) *
                  ((WUP.PauliTomography.bell1Vec (bellOutcomeEquiv n x k) q1 * WUP.PauliTomography.bell1Vec o q1) *
                   (WUP.PauliTomography.bell1Vec o q2 * WUP.PauliTomography.bell1Vec (bellOutcomeEquiv n y k) q2)) := by
              intro q1 q2
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun o _ => by rw [hreal_bell, hreal_bell]; ring
            simp_rw [h1]
            trans ∑ q1 : Qubit × Qubit, ∑ o : Qubit × Qubit, ∑ q2 : Qubit × Qubit,
                (WUP.PauliTomography.bellPauli1Sign (P k) o : ℂ) *
                ((WUP.PauliTomography.bell1Vec (bellOutcomeEquiv n x k) q1 * WUP.PauliTomography.bell1Vec o q1) *
                 (WUP.PauliTomography.bell1Vec o q2 * WUP.PauliTomography.bell1Vec (bellOutcomeEquiv n y k) q2))
            · refine Finset.sum_congr rfl fun q1 _ => Finset.sum_comm
            · exact Finset.sum_comm
          have hR :
              ∑ o : Qubit × Qubit, (WUP.PauliTomography.bellPauli1Sign (P k) o : ℂ) *
                ((∑ q1 : Qubit × Qubit, star (WUP.PauliTomography.bell1Vec (bellOutcomeEquiv n x k) q1) *
                    WUP.PauliTomography.bell1Vec o q1) *
                 (∑ q2 : Qubit × Qubit, star (WUP.PauliTomography.bell1Vec o q2) *
                    WUP.PauliTomography.bell1Vec (bellOutcomeEquiv n y k) q2)) =
              ∑ o : Qubit × Qubit, ∑ q1 : Qubit × Qubit, ∑ q2 : Qubit × Qubit,
                (WUP.PauliTomography.bellPauli1Sign (P k) o : ℂ) *
                ((WUP.PauliTomography.bell1Vec (bellOutcomeEquiv n x k) q1 * WUP.PauliTomography.bell1Vec o q1) *
                 (WUP.PauliTomography.bell1Vec o q2 * WUP.PauliTomography.bell1Vec (bellOutcomeEquiv n y k) q2)) := by
            refine Finset.sum_congr rfl fun o _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q1 _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q2 _ => by rw [hreal_bell, hreal_bell]
          exact hL.trans hR.symm
      _ = ∑ o : Qubit × Qubit, (WUP.PauliTomography.bellPauli1Sign (P k) o : ℂ) *
            ((if bellOutcomeEquiv n x k = o then (1 : ℂ) else 0) *
             (if o = bellOutcomeEquiv n y k then (1 : ℂ) else 0)) := by
          simp_rw [WUP.PauliTomography.bell1Vec_inner]
      _ = if bellOutcomeEquiv n x k = bellOutcomeEquiv n y k then
            (WUP.PauliTomography.bellPauli1Sign (P k) (bellOutcomeEquiv n x k) : ℂ) else 0 := by
          rw [Finset.sum_eq_single (bellOutcomeEquiv n x k)]
          · simp
          · intro o _ ho; simp [Ne.symm ho]
          · simp
  simp_rw [h1q]
  by_cases hxy : x = y
  · subst hxy
    simp [WUP.PauliTomography.bellPauliSign]
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ k : Fin n, bellOutcomeEquiv n x k ≠ bellOutcomeEquiv n y k := by
      by_contra hall; push Not at hall
      exact hxy ((bellOutcomeEquiv n).injective (funext hall))
    rcases hex with ⟨k, hk⟩
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

/-- Classical Bell-parity Boolean readout for a list `L : Fin m → Finset (Fin (2 * n))`. -/
def bellMajoranaReadout {n m : ℕ} (L : Fin m → Finset (Fin (2 * n)))
    (x : QubitVec (2 * n)) (r : Fin m) : Bool :=
  decide (WUP.PauliTomography.bellPauliSign (majoranaWordPauli n (L r)) (bellOutcomeEquiv n x) = 1)

/-- Exact `2 * n`-qubit Clifford Bell-circuit realization of `commutingInvolutionPOVM (bellMajoranaHerm n ∘ L)`:
    `bellBasisCliffordT n` (`2 * n` gates, 0 ancillas) + `stdBasisPOVM (QubitVec (2 * n))` +
    classical `bellMajoranaReadout` reproduces the Bell Majorana POVM with **ZERO** quantum error! -/
theorem bellBasisCliffordT_realizes_bellMajoranaPOVM {n m : ℕ}
    (L : Fin m → Finset (Fin (2 * n))) (σ : MState (QubitVec n × QubitVec n)) (y : Fin m → Bool) :
    (probMap (bellMajoranaReadout L)
      ((directUnitaryPOVM (evalCliffordTWord (bellBasisCliffordT n))
        (evalCliffordTWord_mem_unitary (bellBasisCliffordT n))
        (stdBasisPOVM (QubitVec (2 * n)))).measure (σ.relabel (splitTwoCopiesEquiv n))) y : ℝ) =
    ((commutingInvolutionPOVM (fun r => bellMajoranaHerm n (L r))
      (fun r => bellMajoranaHerm_sq_one n (L r))
      (fun r s => bellMajoranaHerm_comm n (L r) (L s))).measure σ y : ℝ) := by
  let e := splitTwoCopiesEquiv n
  let A : Fin m → HermitianMat (QubitVec (2 * n)) ℂ := fun r =>
    ⟨(bellMajoranaHerm n (L r)).mat.submatrix e e, by
      show ((bellMajoranaHerm n (L r)).mat.submatrix e e)ᴴ = _
      ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply]
      exact congrFun₂ (bellMajoranaHerm n (L r)).H.eq (e i) (e j)⟩
  have hAsq : ∀ r : Fin m, (A r).mat * (A r).mat = 1 := fun r => by
    ext i j
    change ∑ k : QubitVec (2 * n),
        (bellMajoranaHerm n (L r)).mat (e i) (e k) * (bellMajoranaHerm n (L r)).mat (e k) (e j) =
      (1 : Matrix (QubitVec (2 * n)) (QubitVec (2 * n)) ℂ) i j
    rw [Equiv.sum_comp e (fun pq => (bellMajoranaHerm n (L r)).mat (e i) pq *
      (bellMajoranaHerm n (L r)).mat pq (e j))]
    have h := congrFun₂ (bellMajoranaHerm_sq_one n (L r)) (e i) (e j)
    simpa [Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using h
  have hAcomm : ∀ r s : Fin m, (A r).mat * (A s).mat = (A s).mat * (A r).mat := fun r s => by
    ext i j
    change ∑ k : QubitVec (2 * n),
        (bellMajoranaHerm n (L r)).mat (e i) (e k) * (bellMajoranaHerm n (L s)).mat (e k) (e j) =
      ∑ k : QubitVec (2 * n),
        (bellMajoranaHerm n (L s)).mat (e i) (e k) * (bellMajoranaHerm n (L r)).mat (e k) (e j)
    rw [Equiv.sum_comp e (fun pq => (bellMajoranaHerm n (L r)).mat (e i) pq *
          (bellMajoranaHerm n (L s)).mat pq (e j)),
        Equiv.sum_comp e (fun pq => (bellMajoranaHerm n (L s)).mat (e i) pq *
          (bellMajoranaHerm n (L r)).mat pq (e j))]
    exact congrFun₂ (bellMajoranaHerm_comm n (L r) (L s)) (e i) (e j)
  have hreal := diagUnit_realizes_commutingInvolutionPOVM
    (evalCliffordTWord (bellBasisCliffordT n)) (evalCliffordTWord_mem_unitary _)
    A hAsq hAcomm (bellMajoranaReadout L) (fun r => by
      have h := bellBasisCliffordT_diag_bellMajorana n (L r)
      refine h.trans ?_
      congr 1; funext x
      have hpm : WUP.PauliTomography.bellPauliSign (majoranaWordPauli n (L r)) (bellOutcomeEquiv n x) = 1 ∨
          WUP.PauliTomography.bellPauliSign (majoranaWordPauli n (L r)) (bellOutcomeEquiv n x) = -1 := by
        have hsq : WUP.PauliTomography.bellPauliSign (majoranaWordPauli n (L r)) (bellOutcomeEquiv n x) *
            WUP.PauliTomography.bellPauliSign (majoranaWordPauli n (L r)) (bellOutcomeEquiv n x) = 1 := by
          unfold WUP.PauliTomography.bellPauliSign
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_eq_one fun k _ => WUP.PauliTomography.bellPauli1Sign_sq_one _ _
        rcases mul_self_eq_one_iff.mp hsq with h1 | h1 <;> [exact Or.inl h1; exact Or.inr h1]
      rcases hpm with h1 | h1
      · simp [bellMajoranaReadout, h1]
      · simp [bellMajoranaReadout, h1]; norm_num)
    (σ.relabel e) y
  rw [hreal]
  -- Reindexing `σ.relabel e` preserves `commutingInvolutionPOVM` measurement probabilities!
  change RCLike.re (((commutingInvolutionEffectMat A y) * (σ.relabel e).m).trace) =
    RCLike.re (((commutingInvolutionEffectMat (fun r => bellMajoranaHerm n (L r)) y) * σ.m).trace)
  congr 1
  have heff_sub : commutingInvolutionEffectMat A y =
      (commutingInvolutionEffectMat (fun r => bellMajoranaHerm n (L r)) y).submatrix e e := by
    unfold commutingInvolutionEffectMat
    have hgen : ∀ l : List (Fin m),
        matListProd (l.map fun r => involutionProjMat (A r).mat (y r)) =
        (matListProd (l.map fun r => involutionProjMat (bellMajoranaHerm n (L r)).mat (y r))).submatrix e e := by
      intro l; induction l with
      | nil => ext i j; simp [matListProd, Matrix.one_apply, e.injective.eq_iff]
      | cons r rest ih =>
        simp only [List.map_cons, matListProd, ih]
        ext i j
        simp only [Matrix.mul_apply, Matrix.submatrix_apply]
        have hproj_sub : ∀ k, involutionProjMat (A r).mat (y r) i k =
            involutionProjMat (bellMajoranaHerm n (L r)).mat (y r) (e i) (e k) := fun k => by
          unfold involutionProjMat
          change (1 / 2 : ℂ) * ((1 : Matrix (QubitVec (2 * n)) _ ℂ) i k +
              (if y r = true then (1 : ℂ) else -1) * (bellMajoranaHerm n (L r)).mat (e i) (e k)) =
            (1 / 2 : ℂ) * ((1 : Matrix (QubitVec n × QubitVec n) _ ℂ) (e i) (e k) +
              (if y r = true then (1 : ℂ) else -1) * (bellMajoranaHerm n (L r)).mat (e i) (e k))
          simp [Matrix.one_apply, e.injective.eq_iff]
        simp_rw [hproj_sub]
        exact Equiv.sum_comp e (fun pq =>
          involutionProjMat (bellMajoranaHerm n (L r)).mat (y r) (e i) pq *
            matListProd (rest.map fun r => involutionProjMat (bellMajoranaHerm n (L r)).mat (y r)) pq (e j))
    exact hgen (List.finRange m)
  rw [heff_sub, MState.relabel_m]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.submatrix_apply]
  have hinner : ∀ i : QubitVec (2 * n),
      ∑ j : QubitVec (2 * n),
        commutingInvolutionEffectMat (fun r => bellMajoranaHerm n (L r)) y (e i) (e j) * σ.m (e j) (e i) =
      ∑ pq : QubitVec n × QubitVec n,
        commutingInvolutionEffectMat (fun r => bellMajoranaHerm n (L r)) y (e i) pq * σ.m pq (e i) := fun i =>
    Equiv.sum_comp e (fun pq =>
      commutingInvolutionEffectMat (fun r => bellMajoranaHerm n (L r)) y (e i) pq * σ.m pq (e i))
  simp_rw [hinner]
  exact Equiv.sum_comp e (fun pq₁ => ∑ pq₂,
    commutingInvolutionEffectMat (fun r => bellMajoranaHerm n (L r)) y pq₁ pq₂ * σ.m pq₂ pq₁)

end CliffordEngine

/-! ## Section 2: Exact `pBits`-Bit Dyadic Samplers & Fisher-Yates Dyadic Permutation -/

section DyadicSamplers

/-- Exact `pBits`-bit dyadic rounding of any finite `ProbDistribution α`. -/
def dyadicRoundDist {α : Type} [Fintype α] [DecidableEq α]
    (p : ProbDistribution α) (pBits : ℕ) : ProbDistribution α :=
  let e := Fintype.equivFin α
  ProbDistribution.congr e.symm
    (WUP.GeneralTomography.roundCumProbDist (ProbDistribution.congr e p) pBits)

/-- Every entry of `dyadicRoundDist p pBits` is an exact `pBits`-bit dyadic rational `m / 2^pBits`. -/
theorem dyadicRoundDist_is_dyadic {α : Type} [Fintype α] [DecidableEq α]
    (p : ProbDistribution α) (pBits : ℕ) (a : α) :
    ∃ m : ℕ, m ≤ 2 ^ pBits ∧ (dyadicRoundDist p pBits a : ℝ) = (m : ℝ) / (2 : ℝ) ^ pBits := by
  let e := Fintype.equivFin α
  let q := ProbDistribution.congr e p
  set k : Fin (Fintype.card α) := e a
  have hval : (dyadicRoundDist p pBits a : ℝ) =
      WUP.GeneralTomography.roundCumProbTable q pBits k.succ -
        WUP.GeneralTomography.roundCumProbTable q pBits k.castSucc := by
    change (WUP.GeneralTomography.roundCumProbDist q pBits (e.symm.symm a) : ℝ) = _
    rfl
  rw [hval]
  have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ pBits := by positivity
  have hfloor_nn : ∀ j : Fin (Fintype.card α + 1),
      0 ≤ ⌊WUP.GeneralTomography.cumProb q j * (2 : ℝ) ^ pBits⌋ := fun j =>
    Int.floor_nonneg.mpr (mul_nonneg (by
      unfold WUP.GeneralTomography.cumProb
      exact Finset.sum_nonneg fun i _ => by split_ifs; exact prob_nonneg q i; exact le_rfl) h2p_pos.le)
  have hfloor_le : ∀ j : Fin (Fintype.card α + 1),
      ⌊WUP.GeneralTomography.cumProb q j * (2 : ℝ) ^ pBits⌋ ≤ ((2 ^ pBits : ℕ) : ℤ) := fun j => by
    have h1 : WUP.GeneralTomography.cumProb q j ≤ 1 := by
      rw [← WUP.GeneralTomography.cumProb_last q]
      exact WUP.GeneralTomography.cumProb_mono q (Fin.le_last j)
    have h2 : WUP.GeneralTomography.cumProb q j * (2 : ℝ) ^ pBits ≤ (((2 ^ pBits : ℕ) : ℤ) : ℝ) := by
      push_cast; nlinarith
    exact Int.floor_le_iff.mpr (by linarith)
  have htable_nat : ∀ j : Fin (Fintype.card α + 1),
      ∃ n : ℕ, n ≤ 2 ^ pBits ∧
        WUP.GeneralTomography.roundCumProbTable q pBits j = (n : ℝ) / (2 : ℝ) ^ pBits := by
    intro j
    unfold WUP.GeneralTomography.roundCumProbTable
    by_cases hj : j = Fin.last (Fintype.card α)
    · refine ⟨2 ^ pBits, le_rfl, ?_⟩
      simp only [hj, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat, div_self h2p_pos.ne']
    · simp only [hj, ↓reduceIte]
      set z : ℤ := ⌊WUP.GeneralTomography.cumProb q j * (2 : ℝ) ^ pBits⌋
      refine ⟨z.toNat, Int.toNat_le.mpr (hfloor_le j), ?_⟩
      congr 1
      have heq : (z.toNat : ℤ) = z := Int.toNat_of_nonneg (hfloor_nn j)
      exact_mod_cast heq.symm
  obtain ⟨n1, hn1_le, hn1_eq⟩ := htable_nat k.castSucc
  obtain ⟨n2, hn2_le, hn2_eq⟩ := htable_nat k.succ
  have hmono : (n1 : ℝ) ≤ (n2 : ℝ) := by
    have hge : 0 ≤ WUP.GeneralTomography.roundCumProbTable q pBits k.succ -
        WUP.GeneralTomography.roundCumProbTable q pBits k.castSucc := by
      rw [← hval]; exact prob_nonneg _ a
    rw [hn1_eq, hn2_eq, ← sub_div] at hge
    have hsub_nn : 0 ≤ (n2 : ℝ) - (n1 : ℝ) := by
      by_contra hlt; push Not at hlt
      have := div_neg_of_neg_of_pos hlt h2p_pos
      linarith
    linarith
  have hn12 : n1 ≤ n2 := by exact_mod_cast hmono
  refine ⟨n2 - n1, by omega, ?_⟩
  rw [hn1_eq, hn2_eq, ← sub_div, Nat.cast_sub hn12]

/-- Total variation bound for `dyadicRoundDist p pBits`. -/
theorem dyadicRoundDist_tvDist_le {α : Type} [Fintype α] [DecidableEq α]
    (p : ProbDistribution α) (pBits : ℕ) :
    tvDist (dyadicRoundDist p pBits) p ≤ (Fintype.card α : ℝ) * (2 : ℝ) ^ (-(pBits : ℝ)) := by
  let e := Fintype.equivFin α
  have heq : p = ProbDistribution.congr e.symm (ProbDistribution.congr e p) := by
    ext x; change (p x : ℝ) = (p (e.symm (e x)) : ℝ); rw [Equiv.symm_apply_apply]
  have htv : tvDist (dyadicRoundDist p pBits) p =
      tvDist (WUP.GeneralTomography.roundCumProbDist (ProbDistribution.congr e p) pBits)
             (ProbDistribution.congr e p) := by
    have h2 := WUP.GeneralTomography.tvDist_congr e.symm
      (WUP.GeneralTomography.roundCumProbDist (ProbDistribution.congr e p) pBits)
      (ProbDistribution.congr e p)
    rw [← h2, ← heq]; rfl
  rw [htv]
  exact WUP.GeneralTomography.roundCumProbDist_tvDist_le (ProbDistribution.congr e p) pBits

/-- Uniform distribution on `Fin d` (`0 < d`). -/
def unifFinDist (d : ℕ) (hd : 0 < d) : ProbDistribution (Fin d) :=
  ProbDistribution.mk' (fun _ => (d : ℝ)⁻¹) (fun _ => by positivity) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    exact mul_inv_cancel₀ hd_pos.ne')

/-- Tuple of Fisher-Yates choices `(j_0, ..., j_{m-1})` with `j_k ∈ Fin (m - k)`. -/
abbrev FisherYatesTuple (m : ℕ) : Type := (k : Fin m) → Fin (m - k.val)

/-- Recursive bijection `FisherYatesTuple m ≃ Equiv.Perm (Fin m)`:
    at step `0`, pick `j_0 : Fin (m + 1)` to swap `0` and `j_0`, then permute `1..m` recursively. -/
def fisherYatesEquiv : (m : ℕ) → FisherYatesTuple m ≃ Equiv.Perm (Fin m)
  | 0 =>
      { toFun := fun _ => Equiv.refl _
        invFun := fun _ k => k.elim0
        left_inv := fun f => funext fun k => k.elim0
        right_inv := fun π => Equiv.ext fun k => k.elim0 }
  | m + 1 =>
      let eSplit : FisherYatesTuple (m + 1) ≃ Fin (m + 1) × FisherYatesTuple m :=
        { toFun := fun f =>
            (f 0, fun k => ⟨(f k.succ).val, by have := (f k.succ).isLt; dsimp at this; omega⟩)
          invFun := fun ⟨j₀, rest⟩ k =>
            if h : k.val = 0 then ⟨j₀.val, by omega⟩
            else ⟨(rest ⟨k.val - 1, by omega⟩).val,
              by have := (rest ⟨k.val - 1, by omega⟩).isLt; dsimp at this ⊢; omega⟩
          left_inv := fun f => funext fun k => by
            by_cases h : k.val = 0
            · have hk0 : k = 0 := Fin.ext h
              subst hk0; ext; simp
            · ext
              simp only [h, ↓reduceDIte]
              have hk : (⟨k.val - 1, by omega⟩ : Fin m).succ = k := by ext; simp; omega
              rw [hk]
          right_inv := fun ⟨j₀, rest⟩ => by
            apply Prod.ext
            · ext; simp
            · funext k'; ext; simp }
      let ePerm : Fin (m + 1) × Equiv.Perm (Fin m) ≃ Equiv.Perm (Fin (m + 1)) :=
        { toFun := fun ⟨j₀, σ⟩ =>
            (Equiv.Perm.decomposeFin.symm (j₀, σ))
          invFun := fun π => Equiv.Perm.decomposeFin π
          left_inv := fun p => Equiv.Perm.decomposeFin.apply_symm_apply p
          right_inv := fun π => Equiv.Perm.decomposeFin.symm_apply_apply π }
      eSplit.trans ((Equiv.prodCongr (Equiv.refl (Fin (m + 1))) (fisherYatesEquiv m)).trans ePerm)

/-- Exact uniform distribution on `FisherYatesTuple m`: product of `m` independent uniform draws
    of size `m - k ≤ m`. -/
def unifFisherYatesDist (m : ℕ) : ProbDistribution (FisherYatesTuple m) :=
  probProdPi (fun k : Fin m => unifFinDist (m - k.val) (by omega))

/-- Polynomial-time `pBits`-bit dyadic Fisher-Yates distribution on `FisherYatesTuple m`:
    each of the `m` coordinates is rounded independently to `pBits` bits (support size `≤ m`). -/
def dyadicFisherYatesDist (m pBits : ℕ) : ProbDistribution (FisherYatesTuple m) :=
  probProdPi (fun k : Fin m =>
    WUP.GeneralTomography.roundCumProbDist (unifFinDist (m - k.val) (by omega)) pBits)

/-- Polynomial-time `pBits`-bit dyadic permutation distribution via Fisher-Yates pushforward. -/
def dyadicPermDist (n pBits : ℕ) : ProbDistribution (Equiv.Perm (Fin (2 * n))) :=
  probMap (fisherYatesEquiv (2 * n)) (dyadicFisherYatesDist (2 * n) pBits)

lemma card_fisherYatesTuple_eq_factorial (m : ℕ) :
    Fintype.card (FisherYatesTuple m) = Fintype.card (Equiv.Perm (Fin m)) :=
  Fintype.card_congr (fisherYatesEquiv m)

lemma fisherYates_map_unif (n : ℕ) :
    probMap (fisherYatesEquiv (2 * n)) (unifFisherYatesDist (2 * n)) = uniformPermDist n := by
  ext π
  rw [probMap_apply]
  have hfilt : Finset.univ.filter (fun t : FisherYatesTuple (2 * n) =>
      fisherYatesEquiv (2 * n) t = π) = {(fisherYatesEquiv (2 * n)).symm π} := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => by rw [← h, Equiv.symm_apply_apply], fun h => by rw [h, Equiv.apply_symm_apply]⟩
  rw [hfilt, Finset.sum_singleton]
  have hprod : (unifFisherYatesDist (2 * n) ((fisherYatesEquiv (2 * n)).symm π) : ℝ) =
      (Fintype.card (FisherYatesTuple (2 * n)) : ℝ)⁻¹ := by
    unfold unifFisherYatesDist
    rw [probProdPi_apply]
    change (∏ k : Fin (2 * n), ((2 * n - k.val : ℕ) : ℝ)⁻¹) = _
    rw [Finset.prod_inv_distrib]
    congr 1
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin, Nat.cast_prod]
  rw [hprod, card_fisherYatesTuple_eq_factorial (2 * n)]
  rfl

private lemma tvDist_map_le' {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (p q : ProbDistribution α) :
    tvDist (probMap f p) (probMap f q) ≤ tvDist p q := by
  unfold tvDist
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc ∑ b : β, |(probMap f p b : ℝ) - (probMap f q b : ℝ)|
      = ∑ b : β, |∑ a ∈ Finset.univ.filter (fun a => f a = b), ((p a : ℝ) - (q a : ℝ))| := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [probMap_apply, probMap_apply, ← Finset.sum_sub_distrib]
    _ ≤ ∑ b : β, ∑ a ∈ Finset.univ.filter (fun a => f a = b), |(p a : ℝ) - (q a : ℝ)| :=
          Finset.sum_le_sum fun b _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : α, |(p a : ℝ) - (q a : ℝ)| :=
          Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _

private lemma tvDist_probProd2_le' {A B : Type} [Fintype A] [Fintype B]
    (p₁ p₂ : ProbDistribution A) (q₁ q₂ : ProbDistribution B) :
    tvDist (probBind p₁ (fun _ => q₁)) (probBind p₂ (fun _ => q₂)) ≤
      tvDist p₁ p₂ + tvDist q₁ q₂ := by
  unfold tvDist
  rw [Fintype.sum_prod_type]
  have hpt : ∀ a : A, ∀ b : B,
      |(probBind p₁ (fun _ => q₁) (a, b) : ℝ) - (probBind p₂ (fun _ => q₂) (a, b) : ℝ)| ≤
        |(p₁ a : ℝ) - (p₂ a : ℝ)| * (q₁ b : ℝ) + (p₂ a : ℝ) * |(q₁ b : ℝ) - (q₂ b : ℝ)| := by
    intro a b
    change |(p₁ a : ℝ) * (q₁ b : ℝ) - (p₂ a : ℝ) * (q₂ b : ℝ)| ≤ _
    have hrew : (p₁ a : ℝ) * (q₁ b : ℝ) - (p₂ a : ℝ) * (q₂ b : ℝ) =
        ((p₁ a : ℝ) - (p₂ a : ℝ)) * (q₁ b : ℝ) + (p₂ a : ℝ) * ((q₁ b : ℝ) - (q₂ b : ℝ)) := by ring
    rw [hrew]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (prob_nonneg q₁ b), abs_of_nonneg (prob_nonneg p₂ a)]
  calc (1 / 2 : ℝ) * ∑ a : A, ∑ b : B,
        |(probBind p₁ (fun _ => q₁) (a, b) : ℝ) - (probBind p₂ (fun _ => q₂) (a, b) : ℝ)|
      ≤ (1 / 2 : ℝ) * ∑ a : A, ∑ b : B,
          (|(p₁ a : ℝ) - (p₂ a : ℝ)| * (q₁ b : ℝ) + (p₂ a : ℝ) * |(q₁ b : ℝ) - (q₂ b : ℝ)|) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpt a b) (by norm_num)
    _ = (1 / 2 : ℝ) * ∑ a : A, |(p₁ a : ℝ) - (p₂ a : ℝ)| +
        (1 / 2 : ℝ) * ∑ b : B, |(q₁ b : ℝ) - (q₂ b : ℝ)| := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, q₁.normalized, mul_one]
        rw [← Finset.sum_mul, p₂.normalized, one_mul, mul_add]

private lemma tvDist_probProdPi_fin_le :
    ∀ {m : ℕ} {α : Fin m → Type} [∀ k, Fintype (α k)]
      (p q : ∀ k : Fin m, ProbDistribution (α k)),
      tvDist (probProdPi p) (probProdPi q) ≤ ∑ k : Fin m, tvDist (p k) (q k)
  | 0, α, _, p, q => by
      unfold tvDist
      have h0 : ∑ x : (k : Fin 0) → α k, |(probProdPi p x : ℝ) - (probProdPi q x : ℝ)| = 0 :=
        Finset.sum_eq_zero fun x _ => by simp [probProdPi_apply]
      rw [h0, mul_zero]; simp
  | m + 1, α, _, p, q => by
      let e : (α 0 × ((k : Fin m) → α k.succ)) ≃ ((k : Fin (m + 1)) → α k) :=
        { toFun := fun ab k => Fin.cases ab.1 ab.2 k
          invFun := fun f => (f 0, fun k => f k.succ)
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun f => funext fun k => by cases k using Fin.cases <;> rfl }
      have htv : tvDist (probProdPi p) (probProdPi q) =
          tvDist (probBind (p 0) fun _ => probProdPi (fun k => p k.succ))
                 (probBind (q 0) fun _ => probProdPi (fun k => q k.succ)) := by
        unfold tvDist; congr 1
        rw [← Equiv.sum_comp e]
        refine Finset.sum_congr rfl fun ab _ => ?_
        have hp : (probProdPi p (e ab) : ℝ) = (p 0 ab.1 : ℝ) * (probProdPi (fun k => p k.succ) ab.2 : ℝ) := by
          rw [probProdPi_apply, Fin.prod_univ_succ, probProdPi_apply]; rfl
        have hq : (probProdPi q (e ab) : ℝ) = (q 0 ab.1 : ℝ) * (probProdPi (fun k => q k.succ) ab.2 : ℝ) := by
          rw [probProdPi_apply, Fin.prod_univ_succ, probProdPi_apply]; rfl
        rw [hp, hq]; rfl
      rw [htv, Fin.sum_univ_succ]
      refine (tvDist_probProd2_le' (p 0) (q 0) _ _).trans ?_
      exact add_le_add le_rfl (tvDist_probProdPi_fin_le (fun k => p k.succ) (fun k => q k.succ))

lemma dyadicFisherYatesDist_tvDist_le (m pBits : ℕ) :
    tvDist (dyadicFisherYatesDist m pBits) (unifFisherYatesDist m) ≤
      (m : ℝ) ^ 2 * (2 : ℝ) ^ (-(pBits : ℝ)) := by
  unfold dyadicFisherYatesDist unifFisherYatesDist
  refine (tvDist_probProdPi_fin_le _ _).trans ?_
  calc ∑ k : Fin m,
        tvDist (WUP.GeneralTomography.roundCumProbDist (unifFinDist (m - k.val) (by omega)) pBits)
               (unifFinDist (m - k.val) (by omega))
      ≤ ∑ k : Fin m, ((m - k.val : ℕ) : ℝ) * (2 : ℝ) ^ (-(pBits : ℝ)) :=
        Finset.sum_le_sum fun k _ => WUP.GeneralTomography.roundCumProbDist_tvDist_le _ pBits
    _ ≤ ∑ _k : Fin m, (m : ℝ) * (2 : ℝ) ^ (-(pBits : ℝ)) := by
        refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast Nat.sub_le m k.val
    _ = (m : ℝ) ^ 2 * (2 : ℝ) ^ (-(pBits : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

lemma dyadicPermDist_tvDist_le (n pBits : ℕ) :
    tvDist (dyadicPermDist n pBits) (uniformPermDist n) ≤
      (2 * (n : ℝ)) ^ 2 * (2 : ℝ) ^ (-(pBits : ℝ)) := by
  unfold dyadicPermDist
  rw [← fisherYates_map_unif n]
  refine (tvDist_map_le' (fisherYatesEquiv (2 * n)) _ _).trans ?_
  simpa [Nat.cast_mul, Nat.cast_ofNat] using dyadicFisherYatesDist_tvDist_le (2 * n) pBits

end DyadicSamplers

/-! ## Section 3: Realized Clifford+Dyadic POVMs, `Table3Schedule` & Compilation Metatheorem -/

section Table3ScheduleCompiler

/-- TV bound on `probBind p K` when replacing the prior `p₁` by `p₂` (same kernel `K`). -/
lemma tvDist_probBind_left {A Y : Type} [Fintype A] [Fintype Y]
    (p₁ p₂ : ProbDistribution A) (K : A → ProbDistribution Y) :
    tvDist (probBind p₁ K) (probBind p₂ K) ≤ tvDist p₁ p₂ := by
  unfold tvDist
  have hsum : ∑ ay : A × Y, |(probBind p₁ K ay : ℝ) - (probBind p₂ K ay : ℝ)| =
      ∑ a : A, |(p₁ a : ℝ) - (p₂ a : ℝ)| := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hpt : ∀ y : Y, |(probBind p₁ K (a, y) : ℝ) - (probBind p₂ K (a, y) : ℝ)| =
        |(p₁ a : ℝ) - (p₂ a : ℝ)| * (K a y : ℝ) := fun y => by
      change |(p₁ a : ℝ) * (K a y : ℝ) - (p₂ a : ℝ) * (K a y : ℝ)| = _
      rw [← sub_mul, abs_mul, abs_of_nonneg (prob_nonneg (K a) y)]
    simp_rw [hpt, ← Finset.mul_sum, (K a).normalized, mul_one]
  rw [hsum]

/-- TV bound for `probBind` of two independent distributions: `TV(p₁ × q₁, p₂ × q₂) ≤ TV(p₁, p₂) + TV(q₁, q₂)`. -/
lemma tvDist_probProd2_le {A B : Type} [Fintype A] [Fintype B]
    (p₁ p₂ : ProbDistribution A) (q₁ q₂ : ProbDistribution B) :
    tvDist (probBind p₁ (fun _ => q₁)) (probBind p₂ (fun _ => q₂)) ≤
      tvDist p₁ p₂ + tvDist q₁ q₂ :=
  tvDist_probProd2_le' p₁ p₂ q₁ q₂

/-- Global phase invariance of `MState.uConj`: `e^{iφ} • U` induces the exact same conjugated state! -/
lemma mstate_uConj_phase_eq {D : Type} [Fintype D] [DecidableEq D]
    (U₁ U₂ : Matrix.unitaryGroup D ℂ) (φ : ℝ)
    (hφ : Complex.exp (Complex.I * (φ : ℂ)) • (U₁ : Matrix D D ℂ) = (U₂ : Matrix D D ℂ))
    (ρ : MState D) :
    ρ.uConj U₁ = ρ.uConj U₂ := by
  apply MState.ext_m
  change (U₁ : Matrix D D ℂ) * ρ.m * (U₁ : Matrix D D ℂ)ᴴ =
    (U₂ : Matrix D D ℂ) * ρ.m * (U₂ : Matrix D D ℂ)ᴴ
  rw [← hφ, Matrix.smul_mul, Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  have hnorm : star (Complex.exp (Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ)) = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.norm_exp_I_mul_ofReal φ]; norm_num
  rw [hnorm, one_smul]

/-- Helper: `directUnitaryPOVM U₂` on `ρ.uConj U₁` equals `directUnitaryPOVM (U₂ * U₁)` on `ρ`. -/
lemma directUnitaryPOVM_uConj_compose {α D : Type} [Fintype α] [Fintype D] [DecidableEq D]
    (U₁ U₂ : Matrix D D ℂ) (hU₁ : U₁ ∈ Matrix.unitaryGroup D ℂ) (hU₂ : U₂ ∈ Matrix.unitaryGroup D ℂ)
    (Λ : POVM α D) (ρ : MState D) (a : α) :
    ((directUnitaryPOVM (U₂ * U₁) (Submonoid.mul_mem _ hU₂ hU₁) Λ).measure ρ a : ℝ) =
      ((directUnitaryPOVM U₂ hU₂ Λ).measure (ρ.uConj ⟨U₁, hU₁⟩) a : ℝ) := by
  rw [directUnitaryPOVM_measure_eq, directUnitaryPOVM_measure_eq]
  congr 3
  change (U₂ * U₁) * ρ.m * (U₂ * U₁)ᴴ = U₂ * (U₁ * ρ.m * U₁ᴴ) * U₂ᴴ
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- Raw ancilla-free `n`-qubit Clifford+T POVM for a single-copy shifted commuting-group shot:
    1. Draws `a ~ dyadicRoundDist (H.indexTermDist i hi) pBits` (exact `pBits`-bit dyadic draw),
    2. Executes `w_diag ++ majoranaShiftWord n (H.supp a) (coeffSign (H.coeff a))` on `n` qubits
       (`≤ 4 * n^2 + 8 * n + 2` gates, `0` ancillas),
    3. Measures `stdBasisPOVM (QubitVec n)` (`n` raw classical bits `x : QubitVec n`). -/
def compiledShiftedGroupRawPOVM {n k : ℕ} (H : FermionicObjective n) (i : Fin (2 * n))
    (hi : 0 < H.commonWeight i) (G : Fin k → Finset (Fin (2 * n)))
    (hcomm : ∀ r s : Fin k, majoranaWord n (G r) * majoranaWord n (G s) =
      majoranaWord n (G s) * majoranaWord n (G r))
    (pBits : ℕ) :
    POVM (Fin (Fintype.card (H.ι × QubitVec n))) (Fin 1 → QubitVec n) :=
  let wDiag := Classical.choose (commutingMajorana_cliffordRealization G hcomm)
  randomizedSinglePOVM (dyadicRoundDist (H.indexTermDist i hi) pBits)
    (fun a =>
      let wTot := wDiag ++ majoranaShiftWord n (H.supp a) (FermionicObjective.coeffSign (H.coeff a))
      ⟨evalCliffordTWord wTot, evalCliffordTWord_mem_unitary wTot⟩)
    (fun _ => stdBasisPOVM (QubitVec n))

/-- Classical parity decoder mapping raw `(a, x : QubitVec n)` outcome to `Fin (card (H.ι × (Fin k → Bool)))`. -/
def compiledShiftedGroupDecode {n k : ℕ} (H : FermionicObjective n)
    (G : Fin k → Finset (Fin (2 * n)))
    (hcomm : ∀ r s : Fin k, majoranaWord n (G r) * majoranaWord n (G s) =
      majoranaWord n (G s) * majoranaWord n (G r))
    (idx : Fin (Fintype.card (H.ι × QubitVec n))) :
    Fin (Fintype.card (H.ι × (Fin k → Bool))) :=
  let readout := Classical.choose (Classical.choose_spec (commutingMajorana_cliffordRealization G hcomm))
  let ax := (Fintype.equivFin (H.ι × QubitVec n)).symm idx
  (Fintype.equivFin (H.ι × (Fin k → Bool))) (ax.1, readout ax.2)

lemma compiledShiftedGroup_tvDist_le {n k : ℕ} (H : FermionicObjective n) (i : Fin (2 * n))
    (hi : 0 < H.commonWeight i) (G : Fin k → Finset (Fin (2 * n)))
    (hcomm : ∀ r s : Fin k, majoranaWord n (G r) * majoranaWord n (G s) =
      majoranaWord n (G s) * majoranaWord n (G r))
    (pBits : ℕ) (ρ : MState (QubitVec n)) :
    tvDist
      (probMap (compiledShiftedGroupDecode H G hcomm)
        ((compiledShiftedGroupRawPOVM H i hi G hcomm pBits).measure (ρ ⊗ᴹ^ 1)))
      ((shiftedGroupPOVM H i hi G hcomm).measure (ρ ⊗ᴹ^ 1)) ≤
      (Fintype.card H.ι : ℝ) * (2 : ℝ) ^ (-(pBits : ℝ)) := by
  let wDiag := Classical.choose (commutingMajorana_cliffordRealization G hcomm)
  let readout := Classical.choose (Classical.choose_spec (commutingMajorana_cliffordRealization G hcomm))
  have hreal := (Classical.choose_spec (Classical.choose_spec (commutingMajorana_cliffordRealization G hcomm))).2
  let eRaw := (Fintype.equivFin (H.ι × QubitVec n)).symm
  let eOut := (Fintype.equivFin (H.ι × (Fin k → Bool))).symm
  let pDyad := dyadicRoundDist (H.indexTermDist i hi) pBits
  let pIdeal := H.indexTermDist i hi
  let σ : H.ι → MState (QubitVec n) := fun a =>
    reversedShiftState (majoranaWordHerm n (H.supp a)) (FermionicObjective.coeffSign (H.coeff a)) ρ
  let ΛG := commutingInvolutionPOVM (fun r => majoranaWordHerm n (G r))
    (fun r => majoranaWord_sq_one n (G r)) hcomm
  -- Show pushforward of raw Clifford POVM = `probBind pDyad (fun a => ΛG.measure (σ a))` identically!
  have hPush : ∀ idx : Fin (Fintype.card (H.ι × (Fin k → Bool))),
      (probMap (compiledShiftedGroupDecode H G hcomm)
        ((compiledShiftedGroupRawPOVM H i hi G hcomm pBits).measure (ρ ⊗ᴹ^ 1)) idx : ℝ) =
      (probBind pDyad (fun a => ΛG.measure (σ a)) (eOut idx) : ℝ) := by
    intro idx
    set a := (eOut idx).1
    set y := (eOut idx).2
    rw [probMap_apply]
    have hEqSum :
        ∑ j ∈ Finset.univ.filter (fun j => compiledShiftedGroupDecode H G hcomm j = idx),
          ((compiledShiftedGroupRawPOVM H i hi G hcomm pBits).measure (ρ ⊗ᴹ^ 1) j : ℝ) =
        (pDyad a : ℝ) *
          ∑ x ∈ Finset.univ.filter (fun x : QubitVec n => readout x = y),
            ((directUnitaryPOVM (evalCliffordTWord wDiag) (evalCliffordTWord_mem_unitary wDiag)
              (stdBasisPOVM (QubitVec n))).measure (σ a) x : ℝ) := by
      have hterm : ∀ j,
          ((compiledShiftedGroupRawPOVM H i hi G hcomm pBits).measure (ρ ⊗ᴹ^ 1) j : ℝ) =
          (pDyad (eRaw j).1 : ℝ) *
            ((directUnitaryPOVM (evalCliffordTWord wDiag) (evalCliffordTWord_mem_unitary wDiag)
              (stdBasisPOVM (QubitVec n))).measure (σ (eRaw j).1) (eRaw j).2 : ℝ) := by
        intro j
        unfold compiledShiftedGroupRawPOVM
        rw [randomizedSinglePOVM_measure_eq]
        change (pDyad (eRaw j).1 : ℝ) *
          ((stdBasisPOVM (QubitVec n)).measure
            (ρ.uConj ⟨evalCliffordTWord (wDiag ++ majoranaShiftWord n (H.supp (eRaw j).1)
              (FermionicObjective.coeffSign (H.coeff (eRaw j).1))), _⟩) (eRaw j).2 : ℝ) = _
        congr 1
        have h1 : ((stdBasisPOVM (QubitVec n)).measure
            (ρ.uConj ⟨evalCliffordTWord (wDiag ++ majoranaShiftWord n (H.supp (eRaw j).1)
              (FermionicObjective.coeffSign (H.coeff (eRaw j).1))), evalCliffordTWord_mem_unitary _⟩) (eRaw j).2 : ℝ) =
            ((directUnitaryPOVM (evalCliffordTWord wDiag *
              evalCliffordTWord (majoranaShiftWord n (H.supp (eRaw j).1)
                (FermionicObjective.coeffSign (H.coeff (eRaw j).1))))
              (Submonoid.mul_mem _ (evalCliffordTWord_mem_unitary wDiag)
                (evalCliffordTWord_mem_unitary _))
              (stdBasisPOVM (QubitVec n))).measure ρ (eRaw j).2 : ℝ) := by
          rw [directUnitaryPOVM_measure_eq, ← evalCliffordTWord_append]
          rfl
        rw [h1, directUnitaryPOVM_uConj_compose _ _
          (evalCliffordTWord_mem_unitary _) (evalCliffordTWord_mem_unitary _)]
        obtain ⟨φ, hφ⟩ := majoranaShiftWord_spec n (H.supp (eRaw j).1)
          (FermionicObjective.coeffSign_cases (H.coeff (eRaw j).1))
        have hst := mstate_uConj_phase_eq
          ⟨evalCliffordTWord (majoranaShiftWord n (H.supp (eRaw j).1)
            (FermionicObjective.coeffSign (H.coeff (eRaw j).1))), evalCliffordTWord_mem_unitary _⟩
          ⟨reversedShiftUnitary (majoranaWordHerm n (H.supp (eRaw j).1))
            (FermionicObjective.coeffSign (H.coeff (eRaw j).1)), unitaryEvol_unitary _ _⟩ φ hφ ρ
        rw [hst]; rfl
      simp_rw [hterm]
      rw [Finset.mul_sum]
      have hdec_pair : ∀ j, compiledShiftedGroupDecode H G hcomm j = idx →
          ((eRaw j).1, readout (eRaw j).2) = (a, y) := fun j hdec => by
        have h0 := congrArg eOut hdec
        dsimp only [compiledShiftedGroupDecode, eOut] at h0
        rw [Equiv.symm_apply_apply] at h0
        exact h0
      refine Finset.sum_bij (fun j _ => (eRaw j).2) ?_ ?_ ?_ ?_
      · intro j hj
        have hpair := hdec_pair j (Finset.mem_filter.mp hj).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Prod.mk.inj hpair).2⟩
      · intro j₁ h1 j₂ h2 heq
        have hp1 := hdec_pair j₁ (Finset.mem_filter.mp h1).2
        have hp2 := hdec_pair j₂ (Finset.mem_filter.mp h2).2
        exact eRaw.injective (Prod.ext ((Prod.mk.inj hp1).1.trans (Prod.mk.inj hp2).1.symm) heq)
      · intro x hx
        refine ⟨eRaw.symm (a, x), ?_, by simp⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hrx : readout x = y := (Finset.mem_filter.mp hx).2
        simp only [compiledShiftedGroupDecode, eRaw, Equiv.apply_symm_apply, readout, hrx]
        exact eOut.symm_apply_apply idx
      · intro j hj
        have hp := hdec_pair j (Finset.mem_filter.mp hj).2
        rw [(Prod.mk.inj hp).1]
    rw [hEqSum]
    have hmap : ∑ x ∈ Finset.univ.filter (fun x : QubitVec n => readout x = y),
        ((directUnitaryPOVM (evalCliffordTWord wDiag) (evalCliffordTWord_mem_unitary wDiag)
          (stdBasisPOVM (QubitVec n))).measure (σ a) x : ℝ) =
        (probMap readout ((directUnitaryPOVM (evalCliffordTWord wDiag) (evalCliffordTWord_mem_unitary wDiag)
          (stdBasisPOVM (QubitVec n))).measure (σ a)) y : ℝ) := (probMap_apply _ _ _).symm
    rw [hmap, hreal (σ a) y]; rfl
  have hIdeal : ∀ idx : Fin (Fintype.card (H.ι × (Fin k → Bool))),
      ((shiftedGroupPOVM H i hi G hcomm).measure (ρ ⊗ᴹ^ 1) idx : ℝ) =
      (probBind pIdeal (fun a => ΛG.measure (σ a)) (eOut idx) : ℝ) := fun idx => by
    unfold shiftedGroupPOVM; rw [randomizedSinglePOVM_measure_eq]; rfl
  have htv_eq :
      tvDist (probMap (compiledShiftedGroupDecode H G hcomm)
        ((compiledShiftedGroupRawPOVM H i hi G hcomm pBits).measure (ρ ⊗ᴹ^ 1)))
        ((shiftedGroupPOVM H i hi G hcomm).measure (ρ ⊗ᴹ^ 1)) =
      tvDist (probBind pDyad (fun a => ΛG.measure (σ a)))
        (probBind pIdeal (fun a => ΛG.measure (σ a))) := by
    unfold tvDist
    congr 1
    simp_rw [hPush, hIdeal]
    exact Equiv.sum_comp eOut (fun ay =>
      |(probBind pDyad (fun a => ΛG.measure (σ a)) ay : ℝ) -
        (probBind pIdeal (fun a => ΛG.measure (σ a)) ay : ℝ)|)
  rw [htv_eq]
  exact (tvDist_probBind_left pDyad pIdeal _).trans (dyadicRoundDist_tvDist_le pIdeal pBits)

/-- Raw ancilla-free `2 * n`-qubit Clifford+T Bell POVM for a two-copy shifted Bell shot:
    1. Draws independent `(a, b) ~ dyadicRoundDist (H.indexTermDist i hi) pBits`,
    2. Executes `bellBasisCliffordT n ++ leftCliffordTWord (shift a) ++ rightCliffordTWord (shift b)`
       on `2 * n` qubits (`≤ 18 * n + 4` gates, `0` ancillas),
    3. Measures `stdBasisPOVM (QubitVec (2 * n))` (`2 * n` raw classical bits `x : QubitVec (2 * n)`). -/
def compiledShiftedBellRawPOVM {n : ℕ} (H : FermionicObjective n) (i : Fin (2 * n))
    (hi : 0 < H.commonWeight i) (pBits : ℕ) :
    POVM (Fin (Fintype.card ((H.ι × H.ι) × QubitVec (2 * n)))) (Fin 2 → QubitVec n) :=
  let eSplit := splitTwoCopiesEquiv n
  let pDyad := dyadicRoundDist (H.indexTermDist i hi) pBits
  let eAAX : Fin (Fintype.card ((H.ι × H.ι) × QubitVec (2 * n))) ≃ (H.ι × H.ι) × QubitVec (2 * n) :=
    (Fintype.equivFin ((H.ι × H.ι) × QubitVec (2 * n))).symm
  let Uof : H.ι × H.ι → Matrix (QubitVec n × QubitVec n) (QubitVec n × QubitVec n) ℂ := fun ab =>
    let wTot := bellBasisCliffordT n ++
      leftCliffordTWord (majoranaShiftWord n (H.supp ab.1) (FermionicObjective.coeffSign (H.coeff ab.1))) ++
      rightCliffordTWord (majoranaShiftWord n (H.supp ab.2) (FermionicObjective.coeffSign (H.coeff ab.2)))
    (evalCliffordTWord wTot).submatrix eSplit.symm eSplit.symm
  have hUof : ∀ ab, Uof ab ∈ Matrix.unitaryGroup (QubitVec n × QubitVec n) ℂ := fun ab => by
    let wTot := bellBasisCliffordT n ++
      leftCliffordTWord (majoranaShiftWord n (H.supp ab.1) (FermionicObjective.coeffSign (H.coeff ab.1))) ++
      rightCliffordTWord (majoranaShiftWord n (H.supp ab.2) (FermionicObjective.coeffSign (H.coeff ab.2)))
    have hU := evalCliffordTWord_mem_unitary wTot
    rw [Matrix.mem_unitaryGroup_iff'] at hU ⊢
    ext pq₁ pq₂
    simp only [Uof, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.submatrix_apply, Matrix.one_apply]
    rw [Equiv.sum_comp eSplit.symm (fun z => star (evalCliffordTWord wTot z (eSplit.symm pq₁)) *
      evalCliffordTWord wTot z (eSplit.symm pq₂))]
    have h := congrFun₂ hU (eSplit.symm pq₁) (eSplit.symm pq₂)
    simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply, eSplit.symm.injective.eq_iff] using h
  let Λstd : POVM (QubitVec (2 * n)) (QubitVec n × QubitVec n) :=
    { mats := fun x => reindexHerm eSplit.symm ((stdBasisPOVM (QubitVec (2 * n))).mats x)
      nonneg := fun x => reindexHerm_nonneg eSplit.symm ((stdBasisPOVM (QubitVec (2 * n))).nonneg x)
      normalized := by
        ext pq₁ pq₂
        rw [HermitianMat.mat_finset_sum, Matrix.sum_apply]
        have hnorm := congrFun₂ (congrArg HermitianMat.mat (stdBasisPOVM (QubitVec (2 * n))).normalized)
          (eSplit.symm pq₁) (eSplit.symm pq₂)
        rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one, Matrix.sum_apply] at hnorm
        change (∑ x : QubitVec (2 * n), ((stdBasisPOVM (QubitVec (2 * n))).mats x).mat (eSplit.symm pq₁) (eSplit.symm pq₂)) = _
        rw [hnorm]
        simp [Matrix.one_apply, eSplit.symm.injective.eq_iff] }
  { mats := fun idx =>
      let ab := (eAAX idx).1
      let x := (eAAX idx).2
      ((pDyad ab.1 : ℝ) * (pDyad ab.2 : ℝ)) •
        reindexHerm (equivFin2 (QubitVec n)) (uConjHerm (Uof ab) (Λstd.mats x) (Λstd.nonneg x))
    nonneg := fun idx =>
      smul_nonneg (mul_nonneg (prob_nonneg pDyad _) (prob_nonneg pDyad _))
        (reindexHerm_nonneg _ (uConjHerm_nonneg _ _ _))
    normalized := by
      ext f g
      let fmat : Fin (Fintype.card ((H.ι × H.ι) × QubitVec (2 * n))) → HermitianMat (Fin 2 → QubitVec n) ℂ :=
        fun idx => ((pDyad (eAAX idx).1.1 : ℝ) * (pDyad (eAAX idx).1.2 : ℝ)) •
          reindexHerm (equivFin2 (QubitVec n))
            (uConjHerm (Uof (eAAX idx).1) (Λstd.mats (eAAX idx).2) (Λstd.nonneg (eAAX idx).2))
      change (∑ idx, fmat idx).mat f g = (1 : Matrix (Fin 2 → QubitVec n) (Fin 2 → QubitVec n) ℂ) f g
      rw [HermitianMat.mat_finset_sum, Matrix.sum_apply]
      have hterm : ∀ idx, (fmat idx).mat f g =
          (((pDyad (eAAX idx).1.1 : ℝ) * (pDyad (eAAX idx).1.2 : ℝ) : ℝ) : ℂ) *
            (((Uof (eAAX idx).1)ᴴ * (Λstd.mats (eAAX idx).2).mat * Uof (eAAX idx).1) (f 0, f 1) (g 0, g 1)) := by
        intro idx; dsimp only [fmat]; rw [HermitianMat.mat_smul, Matrix.smul_apply, Complex.real_smul]; rfl
      simp_rw [hterm]
      rw [Equiv.sum_comp eAAX (fun abx =>
        (((pDyad abx.1.1 : ℝ) * (pDyad abx.1.2 : ℝ) : ℝ) : ℂ) *
          (((Uof abx.1)ᴴ * (Λstd.mats abx.2).mat * Uof abx.1) (f 0, f 1) (g 0, g 1))),
        Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hinner : ∀ a b : H.ι,
          ∑ x : QubitVec (2 * n), (((pDyad a : ℝ) * (pDyad b : ℝ) : ℝ) : ℂ) *
            (((Uof (a, b))ᴴ * (Λstd.mats x).mat * Uof (a, b)) (f 0, f 1) (g 0, g 1)) =
          (((pDyad a : ℝ) * (pDyad b : ℝ) : ℝ) : ℂ) * (1 : Matrix (QubitVec n × QubitVec n) _ ℂ) (f 0, f 1) (g 0, g 1) := by
        intro a b
        rw [← Finset.mul_sum]; congr 1
        have hsum_mat : ∑ x : QubitVec (2 * n), ((Uof (a, b))ᴴ * (Λstd.mats x).mat * Uof (a, b)) = 1 := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, ← HermitianMat.mat_finset_sum,
            Λstd.normalized, HermitianMat.mat_one, Matrix.mul_one]
          exact (Matrix.mem_unitaryGroup_iff').mp (hUof (a, b))
        simpa [Matrix.sum_apply] using congrFun₂ hsum_mat (f 0, f 1) (g 0, g 1)
      simp_rw [hinner]
      have hsum_p : ∑ a : H.ι, ∑ b : H.ι, (((pDyad a : ℝ) * (pDyad b : ℝ) : ℝ) : ℂ) = 1 := by
        push_cast
        simp_rw [← Finset.mul_sum, ← Complex.ofReal_sum, pDyad.normalized, Complex.ofReal_one, mul_one]
        rw [← Complex.ofReal_sum, pDyad.normalized, Complex.ofReal_one]
      simp_rw [← Finset.sum_mul]
      rw [hsum_p, one_mul]
      by_cases hfg : f = g
      · subst hfg; simp
      · have hne : (f 0, f 1) ≠ (g 0, g 1) := fun h => by
          apply hfg; funext j; fin_cases j
          · exact congrArg Prod.fst h
          · exact congrArg Prod.snd h
        simp [hfg, hne] }

/-- Classical Bell-parity decoder mapping raw `((a, b), x : QubitVec (2 * n))` outcome to
    `Fin (card ((H.ι × H.ι) × (Fin m → Bool)))`. -/
def compiledShiftedBellDecode {n m : ℕ} (H : FermionicObjective n)
    (L : Fin m → Finset (Fin (2 * n)))
    (idx : Fin (Fintype.card ((H.ι × H.ι) × QubitVec (2 * n)))) :
    Fin (Fintype.card ((H.ι × H.ι) × (Fin m → Bool))) :=
  let abx := (Fintype.equivFin ((H.ι × H.ι) × QubitVec (2 * n))).symm idx
  (Fintype.equivFin ((H.ι × H.ι) × (Fin m → Bool))) (abx.1, bellMajoranaReadout L abx.2)

lemma compiledShiftedBell_tvDist_le {n m : ℕ} (H : FermionicObjective n) (i : Fin (2 * n))
    (hi : 0 < H.commonWeight i) (L : Fin m → Finset (Fin (2 * n)))
    (pBits : ℕ) (ρ : MState (QubitVec n)) :
    tvDist
      (probMap (compiledShiftedBellDecode H L)
        ((compiledShiftedBellRawPOVM H i hi pBits).measure (ρ ⊗ᴹ^ 2)))
      ((shiftedBellPOVM H i hi L).measure (ρ ⊗ᴹ^ 2)) ≤
      2 * (Fintype.card H.ι : ℝ) * (2 : ℝ) ^ (-(pBits : ℝ)) := by
  let eSplit := splitTwoCopiesEquiv n
  let eRaw := (Fintype.equivFin ((H.ι × H.ι) × QubitVec (2 * n))).symm
  let eOut := (Fintype.equivFin ((H.ι × H.ι) × (Fin m → Bool))).symm
  let pDyad := dyadicRoundDist (H.indexTermDist i hi) pBits
  let pIdeal := H.indexTermDist i hi
  let σ : H.ι → MState (QubitVec n) := fun a =>
    reversedShiftState (majoranaWordHerm n (H.supp a)) (FermionicObjective.coeffSign (H.coeff a)) ρ
  let ΛB := commutingInvolutionPOVM (fun r => bellMajoranaHerm n (L r))
    (fun r => bellMajoranaHerm_sq_one n (L r))
    (fun r s => bellMajoranaHerm_comm n (L r) (L s))
  -- Exact raw Born probability formula
  have hRaw_meas : ∀ j : Fin (Fintype.card ((H.ι × H.ι) × QubitVec (2 * n))),
      ((compiledShiftedBellRawPOVM H i hi pBits).measure (ρ ⊗ᴹ^ 2) j : ℝ) =
      ((pDyad (eRaw j).1.1 : ℝ) * (pDyad (eRaw j).1.2 : ℝ)) *
        ((directUnitaryPOVM (evalCliffordTWord (bellBasisCliffordT n))
          (evalCliffordTWord_mem_unitary _) (stdBasisPOVM (QubitVec (2 * n)))).measure
          ((σ (eRaw j).1.1 ⊗ᴹ σ (eRaw j).1.2).relabel eSplit) (eRaw j).2 : ℝ) := by
    intro j
    set a := (eRaw j).1.1
    set b := (eRaw j).1.2
    set x := (eRaw j).2
    let wA := majoranaShiftWord n (H.supp a) (FermionicObjective.coeffSign (H.coeff a))
    let wB := majoranaShiftWord n (H.supp b) (FermionicObjective.coeffSign (H.coeff b))
    let wShift := leftCliffordTWord wA ++ rightCliffordTWord wB
    let wTot := bellBasisCliffordT n ++ leftCliffordTWord wA ++ rightCliffordTWord wB
    have hwTot_eq : evalCliffordTWord wTot = evalCliffordTWord (bellBasisCliffordT n) * evalCliffordTWord wShift := by
      dsimp only [wTot, wShift]
      rw [List.append_assoc, evalCliffordTWord_append]
    -- Reindex `(ρ ⊗ᴹ^ 2).m` to `((ρ ⊗ᴹ ρ).relabel eSplit).m`
    have h2m : (ρ ⊗ᴹ^ 2).m = (ρ ⊗ᴹ ρ).m.submatrix (equivFin2 (QubitVec n)) (equivFin2 (QubitVec n)) := by
      ext f g; simp [MState.npow, MState.piProd, Matrix.piProd, MState.prod, Fin.prod_univ_two, equivFin2]; rfl
    change RCLike.re (((compiledShiftedBellRawPOVM H i hi pBits).mats j).mat * (ρ ⊗ᴹ^ 2).m).trace = _
    dsimp only [compiledShiftedBellRawPOVM]
    rw [HermitianMat.mat_smul, Matrix.smul_mul, Matrix.trace_smul]
    simp only [Complex.real_smul, RCLike.re_to_complex, Complex.re_ofReal_mul]
    congr 1
    rw [h2m]
    have hsub_mul : ∀ {α β : Type} [Fintype α] [Fintype β] (eqv : α ≃ β) (A B : Matrix β β ℂ),
        (A.submatrix eqv eqv * B.submatrix eqv eqv) = (A * B).submatrix eqv eqv := fun eqv A B => by
      ext i j
      simp only [Matrix.mul_apply, Matrix.submatrix_apply]
      exact Equiv.sum_comp eqv (fun k => A (eqv i) k * B k (eqv j))
    have hsub_tr : ∀ {α β : Type} [Fintype α] [Fintype β] (eqv : α ≃ β) (A : Matrix β β ℂ),
        (A.submatrix eqv eqv).trace = A.trace := fun eqv A => by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
      exact Equiv.sum_comp eqv (fun k => A k k)
    have hsub_conj : ∀ {α β : Type} [Fintype α] [Fintype β] (eqv : α ≃ β) (A : Matrix β β ℂ),
        (A.submatrix eqv eqv)ᴴ = Aᴴ.submatrix eqv eqv := fun _ _ => rfl
    have htr1 :
        (((reindexHerm (equivFin2 (QubitVec n))
            (uConjHerm ((evalCliffordTWord wTot).submatrix eSplit.symm eSplit.symm)
              (reindexHerm eSplit.symm ((stdBasisPOVM (QubitVec (2 * n))).mats x))
              (reindexHerm_nonneg eSplit.symm ((stdBasisPOVM (QubitVec (2 * n))).nonneg x)))).mat) *
          (ρ ⊗ᴹ ρ).m.submatrix (equivFin2 (QubitVec n)) (equivFin2 (QubitVec n))).trace =
        (((evalCliffordTWord wTot)ᴴ * ((stdBasisPOVM (QubitVec (2 * n))).mats x).mat *
          evalCliffordTWord wTot) * ((ρ ⊗ᴹ ρ).relabel eSplit).m).trace := by
      have hmat_eq : (reindexHerm (equivFin2 (QubitVec n))
            (uConjHerm ((evalCliffordTWord wTot).submatrix eSplit.symm eSplit.symm)
              (reindexHerm eSplit.symm ((stdBasisPOVM (QubitVec (2 * n))).mats x))
              (reindexHerm_nonneg eSplit.symm ((stdBasisPOVM (QubitVec (2 * n))).nonneg x)))).mat =
          (((evalCliffordTWord wTot)ᴴ * ((stdBasisPOVM (QubitVec (2 * n))).mats x).mat *
            evalCliffordTWord wTot).submatrix eSplit.symm eSplit.symm).submatrix
            (equivFin2 (QubitVec n)) (equivFin2 (QubitVec n)) := by
        change (((evalCliffordTWord wTot).submatrix eSplit.symm eSplit.symm)ᴴ *
            (((stdBasisPOVM (QubitVec (2 * n))).mats x).mat.submatrix eSplit.symm eSplit.symm) *
            ((evalCliffordTWord wTot).submatrix eSplit.symm eSplit.symm)).submatrix
            (equivFin2 (QubitVec n)) (equivFin2 (QubitVec n)) = _
        rw [hsub_conj, hsub_mul, hsub_mul]
      rw [hmat_eq, hsub_mul, hsub_tr, ← hsub_tr eSplit, ← hsub_mul eSplit]
      congr 1
      ext u v
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, MState.relabel_m, Equiv.symm_apply_apply]
    change Complex.re _ = _
    rw [htr1]
    have hconj_shift : evalCliffordTWord wShift * ((ρ ⊗ᴹ ρ).relabel eSplit).m * (evalCliffordTWord wShift)ᴴ =
        ((σ a ⊗ᴹ σ b).relabel eSplit).m := by
      obtain ⟨φA, hφA⟩ := majoranaShiftWord_spec n (H.supp a) (FermionicObjective.coeffSign_cases (H.coeff a))
      obtain ⟨φB, hφB⟩ := majoranaShiftWord_spec n (H.supp b) (FermionicObjective.coeffSign_cases (H.coeff b))
      have hstA := mstate_uConj_phase_eq
        ⟨evalCliffordTWord wA, evalCliffordTWord_mem_unitary wA⟩
        ⟨reversedShiftUnitary (majoranaWordHerm n (H.supp a)) (FermionicObjective.coeffSign (H.coeff a)),
          unitaryEvol_unitary _ _⟩ φA hφA ρ
      have hstB := mstate_uConj_phase_eq
        ⟨evalCliffordTWord wB, evalCliffordTWord_mem_unitary wB⟩
        ⟨reversedShiftUnitary (majoranaWordHerm n (H.supp b)) (FermionicObjective.coeffSign (H.coeff b)),
          unitaryEvol_unitary _ _⟩ φB hφB ρ
      have hσA : evalCliffordTWord wA * ρ.m * (evalCliffordTWord wA)ᴴ = (σ a).m :=
        congrArg MState.m hstA
      have hσB : evalCliffordTWord wB * ρ.m * (evalCliffordTWord wB)ᴴ = (σ b).m :=
        congrArg MState.m hstB
      have hwShift_eq : evalCliffordTWord wShift =
          (evalCliffordTWord wA ⊗ₖ evalCliffordTWord wB).submatrix eSplit eSplit := by
        ext u v; exact tensorCliffordTWord_apply wA wB u v
      have hkron_conj : (evalCliffordTWord wA ⊗ₖ evalCliffordTWord wB)ᴴ =
          (evalCliffordTWord wA)ᴴ ⊗ₖ (evalCliffordTWord wB)ᴴ := by
        ext ⟨u1, u2⟩ ⟨v1, v2⟩
        simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul']
      rw [hwShift_eq, hsub_conj, hkron_conj]
      change ((evalCliffordTWord wA ⊗ₖ evalCliffordTWord wB).submatrix eSplit eSplit *
          (ρ.m ⊗ₖ ρ.m).submatrix eSplit eSplit) *
          ((evalCliffordTWord wA)ᴴ ⊗ₖ (evalCliffordTWord wB)ᴴ).submatrix eSplit eSplit =
        ((σ a).m ⊗ₖ (σ b).m).submatrix eSplit eSplit
      rw [hsub_mul, hsub_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hσA, hσB]
    rw [directUnitaryPOVM_measure_eq]
    congr 1
    rw [hwTot_eq, Matrix.conjTranspose_mul]
    calc ((evalCliffordTWord wShift)ᴴ * (evalCliffordTWord (bellBasisCliffordT n))ᴴ *
            ((stdBasisPOVM (QubitVec (2 * n))).mats x).mat *
            (evalCliffordTWord (bellBasisCliffordT n) * evalCliffordTWord wShift) *
            ((ρ ⊗ᴹ ρ).relabel eSplit).m).trace
        = (((stdBasisPOVM (QubitVec (2 * n))).mats x).mat *
            (evalCliffordTWord (bellBasisCliffordT n) *
              (evalCliffordTWord wShift * ((ρ ⊗ᴹ ρ).relabel eSplit).m * (evalCliffordTWord wShift)ᴴ) *
              (evalCliffordTWord (bellBasisCliffordT n))ᴴ)).trace := by
          have hcyc1 := Matrix.trace_mul_comm
            ((evalCliffordTWord wShift)ᴴ * (evalCliffordTWord (bellBasisCliffordT n))ᴴ)
            (((stdBasisPOVM (QubitVec (2 * n))).mats x).mat *
              (evalCliffordTWord (bellBasisCliffordT n) * evalCliffordTWord wShift) *
              ((ρ ⊗ᴹ ρ).relabel eSplit).m)
          simpa only [Matrix.mul_assoc] using hcyc1
      _ = (((stdBasisPOVM (QubitVec (2 * n))).mats x).mat *
            (evalCliffordTWord (bellBasisCliffordT n) * ((σ a ⊗ᴹ σ b).relabel eSplit).m *
              (evalCliffordTWord (bellBasisCliffordT n))ᴴ)).trace := by rw [hconj_shift]
  -- Push forward under `bellMajoranaReadout L` to get `probBind (pDyad × pDyad) (ΛB.measure (σ a ⊗ σ b))`!
  have hPush : ∀ idx : Fin (Fintype.card ((H.ι × H.ι) × (Fin m → Bool))),
      (probMap (compiledShiftedBellDecode H L)
        ((compiledShiftedBellRawPOVM H i hi pBits).measure (ρ ⊗ᴹ^ 2)) idx : ℝ) =
      (probBind (probBind pDyad fun _ => pDyad)
        (fun ab => ΛB.measure (σ ab.1 ⊗ᴹ σ ab.2)) (eOut idx) : ℝ) := by
    intro idx
    set ab := (eOut idx).1
    set y := (eOut idx).2
    rw [probMap_apply]
    simp_rw [hRaw_meas]
    have hEqSum :
        ∑ j ∈ Finset.univ.filter (fun j => compiledShiftedBellDecode H L j = idx),
          ((pDyad (eRaw j).1.1 : ℝ) * (pDyad (eRaw j).1.2 : ℝ)) *
            ((directUnitaryPOVM (evalCliffordTWord (bellBasisCliffordT n))
              (evalCliffordTWord_mem_unitary _) (stdBasisPOVM (QubitVec (2 * n)))).measure
              ((σ (eRaw j).1.1 ⊗ᴹ σ (eRaw j).1.2).relabel eSplit) (eRaw j).2 : ℝ) =
        ((pDyad ab.1 : ℝ) * (pDyad ab.2 : ℝ)) *
          ∑ x ∈ Finset.univ.filter (fun x : QubitVec (2 * n) => bellMajoranaReadout L x = y),
            ((directUnitaryPOVM (evalCliffordTWord (bellBasisCliffordT n))
              (evalCliffordTWord_mem_unitary _) (stdBasisPOVM (QubitVec (2 * n)))).measure
              ((σ ab.1 ⊗ᴹ σ ab.2).relabel eSplit) x : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ => (eRaw j).2) ?_ ?_ ?_ ?_
      · intro j hj
        have hp : ((eRaw j).1, bellMajoranaReadout L (eRaw j).2) = (ab, y) := by
          have := congrArg eOut (Finset.mem_filter.mp hj).2
          simpa [compiledShiftedBellDecode, eOut, eRaw, ab, y] using this
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Prod.mk.inj hp).2⟩
      · intro j₁ h1 j₂ h2 heq
        have hp1 : ((eRaw j₁).1, bellMajoranaReadout L (eRaw j₁).2) = (ab, y) := by
          have := congrArg eOut (Finset.mem_filter.mp h1).2
          simpa [compiledShiftedBellDecode, eOut, eRaw, ab, y] using this
        have hp2 : ((eRaw j₂).1, bellMajoranaReadout L (eRaw j₂).2) = (ab, y) := by
          have := congrArg eOut (Finset.mem_filter.mp h2).2
          simpa [compiledShiftedBellDecode, eOut, eRaw, ab, y] using this
        exact eRaw.injective (Prod.ext ((Prod.mk.inj hp1).1.trans (Prod.mk.inj hp2).1.symm) heq)
      · intro x hx
        refine ⟨eRaw.symm (ab, x), ?_, by simp⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hrx : bellMajoranaReadout L x = y := (Finset.mem_filter.mp hx).2
        simp only [compiledShiftedBellDecode, eRaw, Equiv.apply_symm_apply, hrx]
        exact eOut.symm_apply_apply idx
      · intro j hj
        have hp : ((eRaw j).1, bellMajoranaReadout L (eRaw j).2) = (ab, y) := by
          have := congrArg eOut (Finset.mem_filter.mp hj).2
          simpa [compiledShiftedBellDecode, eOut, eRaw, ab, y] using this
        have hab' : (eRaw j).1 = ab := (Prod.mk.inj hp).1
        rw [hab']
    rw [hEqSum]
    have hmap : ∑ x ∈ Finset.univ.filter (fun x : QubitVec (2 * n) => bellMajoranaReadout L x = y),
        ((directUnitaryPOVM (evalCliffordTWord (bellBasisCliffordT n))
          (evalCliffordTWord_mem_unitary _) (stdBasisPOVM (QubitVec (2 * n)))).measure
          ((σ ab.1 ⊗ᴹ σ ab.2).relabel eSplit) x : ℝ) =
        (probMap (bellMajoranaReadout L)
          ((directUnitaryPOVM (evalCliffordTWord (bellBasisCliffordT n))
            (evalCliffordTWord_mem_unitary _) (stdBasisPOVM (QubitVec (2 * n)))).measure
            ((σ ab.1 ⊗ᴹ σ ab.2).relabel eSplit)) y : ℝ) := (probMap_apply _ _ _).symm
    rw [hmap, bellBasisCliffordT_realizes_bellMajoranaPOVM L (σ ab.1 ⊗ᴹ σ ab.2) y]
    rfl
  have hIdeal : ∀ idx : Fin (Fintype.card ((H.ι × H.ι) × (Fin m → Bool))),
      ((shiftedBellPOVM H i hi L).measure (ρ ⊗ᴹ^ 2) idx : ℝ) =
      (probBind (probBind pIdeal fun _ => pIdeal)
        (fun ab => ΛB.measure (σ ab.1 ⊗ᴹ σ ab.2)) (eOut idx) : ℝ) := fun idx => by
    unfold shiftedBellPOVM; rw [randomizedPairPOVM_measure_eq]; rfl
  have htv_eq :
      tvDist (probMap (compiledShiftedBellDecode H L)
        ((compiledShiftedBellRawPOVM H i hi pBits).measure (ρ ⊗ᴹ^ 2)))
        ((shiftedBellPOVM H i hi L).measure (ρ ⊗ᴹ^ 2)) =
      tvDist (probBind (probBind pDyad fun _ => pDyad) (fun ab => ΛB.measure (σ ab.1 ⊗ᴹ σ ab.2)))
        (probBind (probBind pIdeal fun _ => pIdeal) (fun ab => ΛB.measure (σ ab.1 ⊗ᴹ σ ab.2))) := by
    unfold tvDist; congr 1
    simp_rw [hPush, hIdeal]
    exact Equiv.sum_comp eOut (fun aby =>
      |(probBind (probBind pDyad fun _ => pDyad) (fun ab => ΛB.measure (σ ab.1 ⊗ᴹ σ ab.2)) aby : ℝ) -
        (probBind (probBind pIdeal fun _ => pIdeal) (fun ab => ΛB.measure (σ ab.1 ⊗ᴹ σ ab.2)) aby : ℝ)|)
  rw [htv_eq]
  refine (tvDist_probBind_left _ _ _).trans ((tvDist_probProd2_le pDyad pIdeal pDyad pIdeal).trans ?_)
  have h1 := dyadicRoundDist_tvDist_le pIdeal pBits
  linarith

/-- Raw ancilla-free `n`-qubit Clifford+T POVM for a random perfect Majorana matching shot:
    1. Draws Fisher-Yates tuple `fy ~ dyadicFisherYatesDist (2 * n) pBits` (polynomial-time `2 * n`
       dyadic steps, zero `(2n)!` table!), `a ~ dyadicRoundDist (objectiveTermDist H hlam) pBits`,
       and fair coin `b ~ fairBoolDist`,
    2. Sets `π = fisherYatesEquiv (2 * n) fy`, executes `wDiag(π) ++ majoranaShiftWord a sgn`
       on `n` qubits (`≤ 4 * n^2 + 8 * n + 2` gates, `0` ancillas),
    3. Measures `stdBasisPOVM (QubitVec n)` (`n` raw bits `x : QubitVec n`). -/
def compiledRandomMatchingRawPOVM {n : ℕ} (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    (pBits : ℕ) :
    POVM (Fin (Fintype.card ((FisherYatesTuple (2 * n) × (H.ι × Bool)) × QubitVec n)))
      (Fin 1 → QubitVec n) :=
  let pJoint : ProbDistribution (FisherYatesTuple (2 * n) × (H.ι × Bool)) :=
    probBind (dyadicFisherYatesDist (2 * n) pBits) fun _ =>
      probBind (dyadicRoundDist (objectiveTermDist H hlam) pBits) fun _ => fairBoolDist
  randomizedSinglePOVM pJoint
    (fun cfg =>
      let π := fisherYatesEquiv (2 * n) cfg.1
      let wDiag := Classical.choose (commutingMajorana_cliffordRealization (permPair π) (permPair_words_comm π))
      let a := cfg.2.1
      let sgn : ℝ := if cfg.2.2 then FermionicObjective.coeffSign (H.coeff a)
        else -FermionicObjective.coeffSign (H.coeff a)
      let wTot := wDiag ++ majoranaShiftWord n (H.supp a) sgn
      ⟨evalCliffordTWord wTot, evalCliffordTWord_mem_unitary wTot⟩)
    (fun _ => stdBasisPOVM (QubitVec n))

/-- Classical decoder mapping raw Fisher-Yates + `(a, b)` + `QubitVec n` to
    `Fin (card ((Perm (Fin (2 * n)) × (H.ι × Bool)) × (Fin n → Bool)))`. -/
def compiledRandomMatchingDecode {n : ℕ} (H : FermionicObjective n)
    (idx : Fin (Fintype.card ((FisherYatesTuple (2 * n) × (H.ι × Bool)) × QubitVec n))) :
    Fin (Fintype.card ((Equiv.Perm (Fin (2 * n)) × (H.ι × Bool)) × (Fin n → Bool))) :=
  let raw := (Fintype.equivFin ((FisherYatesTuple (2 * n) × (H.ι × Bool)) × QubitVec n)).symm idx
  let π := fisherYatesEquiv (2 * n) raw.1.1
  let readout := Classical.choose (Classical.choose_spec
    (commutingMajorana_cliffordRealization (permPair π) (permPair_words_comm π)))
  (Fintype.equivFin ((Equiv.Perm (Fin (2 * n)) × (H.ι × Bool)) × (Fin n → Bool)))
    ((π, raw.1.2), readout raw.2)

lemma compiledRandomMatching_tvDist_le {n : ℕ} (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    (pBits : ℕ) (ρ : MState (QubitVec n)) :
    tvDist
      (probMap (compiledRandomMatchingDecode H)
        ((compiledRandomMatchingRawPOVM H hlam pBits).measure (ρ ⊗ᴹ^ 1)))
      ((randomMatchingPOVM H hlam).measure (ρ ⊗ᴹ^ 1)) ≤
      ((Fintype.card H.ι : ℝ) + 4 * (n : ℝ) ^ 2) * (2 : ℝ) ^ (-(pBits : ℝ)) := by
  let eRaw := (Fintype.equivFin ((FisherYatesTuple (2 * n) × (H.ι × Bool)) × QubitVec n)).symm
  let eOut := (Fintype.equivFin ((Equiv.Perm (Fin (2 * n)) × (H.ι × Bool)) × (Fin n → Bool))).symm
  let pTermDyad := dyadicRoundDist (objectiveTermDist H hlam) pBits
  let pTermIdeal := objectiveTermDist H hlam
  let pJointDyad : ProbDistribution (Equiv.Perm (Fin (2 * n)) × (H.ι × Bool)) :=
    probBind (dyadicPermDist n pBits) fun _ => probBind pTermDyad fun _ => fairBoolDist
  let pJointIdeal : ProbDistribution (Equiv.Perm (Fin (2 * n)) × (H.ι × Bool)) :=
    probBind (uniformPermDist n) fun _ => probBind pTermIdeal fun _ => fairBoolDist
  let σOf : Equiv.Perm (Fin (2 * n)) × (H.ι × Bool) → MState (QubitVec n) := fun cfg =>
    let a := cfg.2.1
    let sgn : ℝ := if cfg.2.2 then FermionicObjective.coeffSign (H.coeff a)
      else -FermionicObjective.coeffSign (H.coeff a)
    reversedShiftState (majoranaWordHerm n (H.supp a)) sgn ρ
  have hsgn_cases : ∀ (a : H.ι) (b : Bool),
      (if b then FermionicObjective.coeffSign (H.coeff a) else -FermionicObjective.coeffSign (H.coeff a)) = 1 ∨
      (if b then FermionicObjective.coeffSign (H.coeff a) else -FermionicObjective.coeffSign (H.coeff a)) = -1 := by
    intro a b
    cases b <;> rcases FermionicObjective.coeffSign_cases (H.coeff a) with h | h <;> simp [h]
  have hPush : ∀ idx : Fin (Fintype.card ((Equiv.Perm (Fin (2 * n)) × (H.ι × Bool)) × (Fin n → Bool))),
      (probMap (compiledRandomMatchingDecode H)
        ((compiledRandomMatchingRawPOVM H hlam pBits).measure (ρ ⊗ᴹ^ 1)) idx : ℝ) =
      (probBind pJointDyad (fun cfg => (matchingPOVM n cfg.1).measure (σOf cfg)) (eOut idx) : ℝ) := by
    intro idx
    set π := (eOut idx).1.1
    set ab := (eOut idx).1.2
    set y := (eOut idx).2
    set fy₀ := (fisherYatesEquiv (2 * n)).symm π
    let wDiag := Classical.choose (commutingMajorana_cliffordRealization (permPair π) (permPair_words_comm π))
    let readout := Classical.choose (Classical.choose_spec
      (commutingMajorana_cliffordRealization (permPair π) (permPair_words_comm π)))
    have hreal := (Classical.choose_spec (Classical.choose_spec
      (commutingMajorana_cliffordRealization (permPair π) (permPair_words_comm π)))).2
    rw [probMap_apply]
    have hfy_prob : (dyadicPermDist n pBits π : ℝ) = (dyadicFisherYatesDist (2 * n) pBits fy₀ : ℝ) := by
      unfold dyadicPermDist
      rw [probMap_apply]
      have hfilt : Finset.univ.filter (fun t : FisherYatesTuple (2 * n) =>
          fisherYatesEquiv (2 * n) t = π) = {fy₀} := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, fy₀]
        exact ⟨fun h => by rw [← h, Equiv.symm_apply_apply], fun h => by rw [h, Equiv.apply_symm_apply]⟩
      rw [hfilt, Finset.sum_singleton]
    have hterm : ∀ j,
        ((compiledRandomMatchingRawPOVM H hlam pBits).measure (ρ ⊗ᴹ^ 1) j : ℝ) =
        ((dyadicFisherYatesDist (2 * n) pBits (eRaw j).1.1 : ℝ) *
          ((pTermDyad (eRaw j).1.2.1 : ℝ) * (fairBoolDist (eRaw j).1.2.2 : ℝ))) *
          ((directUnitaryPOVM
              (evalCliffordTWord (Classical.choose (commutingMajorana_cliffordRealization
                (permPair (fisherYatesEquiv (2 * n) (eRaw j).1.1))
                (permPair_words_comm (fisherYatesEquiv (2 * n) (eRaw j).1.1)))))
              (evalCliffordTWord_mem_unitary _)
              (stdBasisPOVM (QubitVec n))).measure
            (σOf (fisherYatesEquiv (2 * n) (eRaw j).1.1, (eRaw j).1.2)) (eRaw j).2 : ℝ) := by
      intro j
      unfold compiledRandomMatchingRawPOVM
      rw [randomizedSinglePOVM_measure_eq]
      change ((dyadicFisherYatesDist (2 * n) pBits (eRaw j).1.1 : ℝ) *
          ((pTermDyad (eRaw j).1.2.1 : ℝ) * (fairBoolDist (eRaw j).1.2.2 : ℝ))) * _ = _
      congr 1
      set wD := Classical.choose (commutingMajorana_cliffordRealization
        (permPair (fisherYatesEquiv (2 * n) (eRaw j).1.1))
        (permPair_words_comm (fisherYatesEquiv (2 * n) (eRaw j).1.1)))
      set sgn : ℝ := if (eRaw j).1.2.2 then FermionicObjective.coeffSign (H.coeff (eRaw j).1.2.1)
        else -FermionicObjective.coeffSign (H.coeff (eRaw j).1.2.1)
      have h1 : ((stdBasisPOVM (QubitVec n)).measure
          (ρ.uConj ⟨evalCliffordTWord (wD ++ majoranaShiftWord n (H.supp (eRaw j).1.2.1) sgn),
            evalCliffordTWord_mem_unitary _⟩)
          (eRaw j).2 : ℝ) =
          ((directUnitaryPOVM (evalCliffordTWord wD *
            evalCliffordTWord (majoranaShiftWord n (H.supp (eRaw j).1.2.1) sgn))
            (Submonoid.mul_mem _ (evalCliffordTWord_mem_unitary wD)
              (evalCliffordTWord_mem_unitary _))
            (stdBasisPOVM (QubitVec n))).measure ρ (eRaw j).2 : ℝ) := by
        rw [directUnitaryPOVM_measure_eq, ← evalCliffordTWord_append]; rfl
      rw [h1, directUnitaryPOVM_uConj_compose _ _
        (evalCliffordTWord_mem_unitary _) (evalCliffordTWord_mem_unitary _)]
      obtain ⟨φ, hφ⟩ := majoranaShiftWord_spec n (H.supp (eRaw j).1.2.1)
        (hsgn_cases (eRaw j).1.2.1 (eRaw j).1.2.2)
      have hst := mstate_uConj_phase_eq
        ⟨evalCliffordTWord (majoranaShiftWord n (H.supp (eRaw j).1.2.1) sgn), evalCliffordTWord_mem_unitary _⟩
        ⟨reversedShiftUnitary (majoranaWordHerm n (H.supp (eRaw j).1.2.1)) sgn, unitaryEvol_unitary _ _⟩
        φ hφ ρ
      rw [hst]; rfl
    simp_rw [hterm]
    have hEqSum :
        ∑ j ∈ Finset.univ.filter (fun j => compiledRandomMatchingDecode H j = idx),
          ((dyadicFisherYatesDist (2 * n) pBits (eRaw j).1.1 : ℝ) *
            ((pTermDyad (eRaw j).1.2.1 : ℝ) * (fairBoolDist (eRaw j).1.2.2 : ℝ))) *
          ((directUnitaryPOVM
              (evalCliffordTWord (Classical.choose (commutingMajorana_cliffordRealization
                (permPair (fisherYatesEquiv (2 * n) (eRaw j).1.1))
                (permPair_words_comm (fisherYatesEquiv (2 * n) (eRaw j).1.1)))))
              (evalCliffordTWord_mem_unitary _)
              (stdBasisPOVM (QubitVec n))).measure
            (σOf (fisherYatesEquiv (2 * n) (eRaw j).1.1, (eRaw j).1.2)) (eRaw j).2 : ℝ) =
        ((dyadicFisherYatesDist (2 * n) pBits fy₀ : ℝ) *
          ((pTermDyad ab.1 : ℝ) * (fairBoolDist ab.2 : ℝ))) *
          ∑ x ∈ Finset.univ.filter (fun x : QubitVec n => readout x = y),
            ((directUnitaryPOVM (evalCliffordTWord wDiag) (evalCliffordTWord_mem_unitary wDiag)
              (stdBasisPOVM (QubitVec n))).measure (σOf (π, ab)) x : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ => (eRaw j).2) ?_ ?_ ?_ ?_
      · intro j hj
        have hp := congrArg eOut (Finset.mem_filter.mp hj).2
        simp only [compiledRandomMatchingDecode, eOut, Equiv.symm_apply_apply] at hp
        have hπ : fisherYatesEquiv (2 * n) (eRaw j).1.1 = π :=
          congrArg (fun z => z.1.1) hp
        have hy : Classical.choose (Classical.choose_spec
            (commutingMajorana_cliffordRealization (permPair (fisherYatesEquiv (2 * n) (eRaw j).1.1))
              (permPair_words_comm _))) (eRaw j).2 = y := congrArg Prod.snd hp
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        generalize hπ' : fisherYatesEquiv (2 * n) (eRaw j).1.1 = π' at hπ hy
        subst hπ
        exact hy
      · intro j₁ h1 j₂ h2 heq
        have hp1 := congrArg eOut (Finset.mem_filter.mp h1).2
        have hp2 := congrArg eOut (Finset.mem_filter.mp h2).2
        simp only [compiledRandomMatchingDecode, eOut, Equiv.symm_apply_apply] at hp1 hp2
        have hπ1 : fisherYatesEquiv (2 * n) (eRaw j₁).1.1 = π := congrArg (fun z => z.1.1) hp1
        have hπ2 : fisherYatesEquiv (2 * n) (eRaw j₂).1.1 = π := congrArg (fun z => z.1.1) hp2
        have hab1 : (eRaw j₁).1.2 = ab := congrArg (fun z => z.1.2) hp1
        have hab2 : (eRaw j₂).1.2 = ab := congrArg (fun z => z.1.2) hp2
        exact eRaw.injective (Prod.ext (Prod.ext ((fisherYatesEquiv (2 * n)).injective (hπ1.trans hπ2.symm))
          (hab1.trans hab2.symm)) heq)
      · intro x hx
        refine ⟨eRaw.symm ((fy₀, ab), x), ?_, by simp⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hrx : readout x = y := (Finset.mem_filter.mp hx).2
        let fRaw : (FisherYatesTuple (2 * n) × (H.ι × Bool)) × QubitVec n →
            Fin (Fintype.card ((Equiv.Perm (Fin (2 * n)) × (H.ι × Bool)) × (Fin n → Bool))) :=
          fun raw =>
            let π' := fisherYatesEquiv (2 * n) raw.1.1
            let ro := Classical.choose (Classical.choose_spec
              (commutingMajorana_cliffordRealization (permPair π') (permPair_words_comm π')))
            (Fintype.equivFin _) ((π', raw.1.2), ro raw.2)
        have h1 : compiledRandomMatchingDecode H (eRaw.symm ((fy₀, ab), x)) = fRaw ((fy₀, ab), x) :=
          congrArg fRaw (eRaw.apply_symm_apply ((fy₀, ab), x))
        let gPerm : Equiv.Perm (Fin (2 * n)) →
            Fin (Fintype.card ((Equiv.Perm (Fin (2 * n)) × (H.ι × Bool)) × (Fin n → Bool))) :=
          fun π' =>
            let ro := Classical.choose (Classical.choose_spec
              (commutingMajorana_cliffordRealization (permPair π') (permPair_words_comm π')))
            (Fintype.equivFin _) ((π', ab), ro x)
        have h2 : fRaw ((fy₀, ab), x) = gPerm π :=
          congrArg gPerm (Equiv.apply_symm_apply (fisherYatesEquiv (2 * n)) π)
        rw [h1, h2]
        change (Fintype.equivFin _) ((π, ab), readout x) = idx
        rw [hrx]
        exact eOut.symm_apply_apply idx
      · intro j hj
        have hp := congrArg eOut (Finset.mem_filter.mp hj).2
        simp only [compiledRandomMatchingDecode, eOut, Equiv.symm_apply_apply] at hp
        have hπ : fisherYatesEquiv (2 * n) (eRaw j).1.1 = π := congrArg (fun z => z.1.1) hp
        have hfy : (eRaw j).1.1 = fy₀ := by
          dsimp only [fy₀]; rw [← hπ, Equiv.symm_apply_apply]
        have hab' : (eRaw j).1.2 = ab := congrArg (fun z => z.1.2) hp
        rw [hfy, hab']
        let gProb : Equiv.Perm (Fin (2 * n)) → ℝ := fun π' =>
          (dyadicFisherYatesDist (2 * n) pBits fy₀ : ℝ) * ((pTermDyad ab.1 : ℝ) * (fairBoolDist ab.2 : ℝ)) *
            ((directUnitaryPOVM (evalCliffordTWord (Classical.choose
                (commutingMajorana_cliffordRealization (permPair π') (permPair_words_comm π'))))
              (evalCliffordTWord_mem_unitary _) (stdBasisPOVM (QubitVec n))).measure (σOf (π', ab)) (eRaw j).2 : ℝ)
        exact congrArg gProb (Equiv.apply_symm_apply (fisherYatesEquiv (2 * n)) π)
    rw [hEqSum, ← hfy_prob]
    have hmap : ∑ x ∈ Finset.univ.filter (fun x : QubitVec n => readout x = y),
        ((directUnitaryPOVM (evalCliffordTWord wDiag) (evalCliffordTWord_mem_unitary wDiag)
          (stdBasisPOVM (QubitVec n))).measure (σOf (π, ab)) x : ℝ) =
        (probMap readout ((directUnitaryPOVM (evalCliffordTWord wDiag) (evalCliffordTWord_mem_unitary wDiag)
          (stdBasisPOVM (QubitVec n))).measure (σOf (π, ab))) y : ℝ) := (probMap_apply _ _ _).symm
    rw [hmap, hreal (σOf (π, ab)) y]
    rfl
  have hIdeal : ∀ idx : Fin (Fintype.card ((Equiv.Perm (Fin (2 * n)) × (H.ι × Bool)) × (Fin n → Bool))),
      ((randomMatchingPOVM H hlam).measure (ρ ⊗ᴹ^ 1) idx : ℝ) =
      (probBind pJointIdeal (fun cfg => (matchingPOVM n cfg.1).measure (σOf cfg)) (eOut idx) : ℝ) := fun idx => by
    unfold randomMatchingPOVM; rw [randomizedSinglePOVM_measure_eq]; rfl
  have htv_eq :
      tvDist (probMap (compiledRandomMatchingDecode H)
        ((compiledRandomMatchingRawPOVM H hlam pBits).measure (ρ ⊗ᴹ^ 1)))
        ((randomMatchingPOVM H hlam).measure (ρ ⊗ᴹ^ 1)) =
      tvDist (probBind pJointDyad (fun cfg => (matchingPOVM n cfg.1).measure (σOf cfg)))
        (probBind pJointIdeal (fun cfg => (matchingPOVM n cfg.1).measure (σOf cfg))) := by
    unfold tvDist; congr 1
    simp_rw [hPush, hIdeal]
    exact Equiv.sum_comp eOut (fun z =>
      |(probBind pJointDyad (fun cfg => (matchingPOVM n cfg.1).measure (σOf cfg)) z : ℝ) -
        (probBind pJointIdeal (fun cfg => (matchingPOVM n cfg.1).measure (σOf cfg)) z : ℝ)|)
  rw [htv_eq]
  refine (tvDist_probBind_left pJointDyad pJointIdeal _).trans ?_
  have hprod1 := tvDist_probProd2_le (dyadicPermDist n pBits) (uniformPermDist n)
    (probBind pTermDyad fun _ => fairBoolDist) (probBind pTermIdeal fun _ => fairBoolDist)
  have hprod2 := tvDist_probProd2_le pTermDyad pTermIdeal fairBoolDist fairBoolDist
  have hfair0 : tvDist fairBoolDist fairBoolDist = 0 := by unfold tvDist; simp
  have hp1 := dyadicPermDist_tvDist_le n pBits
  have hp2 := dyadicRoundDist_tvDist_le pTermIdeal pBits
  linarith [show (2 * (n : ℝ)) ^ 2 = 4 * (n : ℝ) ^ 2 by ring]

/-- **Table 3 Clifford+Dyadic Schedule AST (`Table3Schedule`):**
    Explicit adaptive schedule tree built solely from the three Table-3 Row 1 / Row 2 quantum
    primitives (`groupStep`, `bellStep`, `matchStep`) and classical post-processing (`halt`).
    Every `Table3Schedule` erases directly to the exact ideal `AdaptiveBatchProtocol` (`toIdeal`)
    AND compiles directly to a genuine `CostedBatchProtocol` (`toCompiled pBits`) using only
    ancilla-free `≤ 2 * n`-qubit Clifford+T circuits + `stdBasisPOVM` + `pBits`-bit dyadic /
    Fisher-Yates draws! -/
inductive Table3Schedule {n : ℕ} (H : FermionicObjective n) : Type → ℕ → Type 1 where
  | halt {Out : Type} {B : ℕ} (out : Out) (postBitOps : ℕ) : Table3Schedule H Out B
  | groupStep {Out : Type} {B k : ℕ} (h1 : 1 ≤ B) (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
      (G : Fin k → Finset (Fin (2 * n)))
      (hcomm : ∀ r s : Fin k, majoranaWord n (G r) * majoranaWord n (G s) =
        majoranaWord n (G s) * majoranaWord n (G r))
      (next : Fin (Fintype.card (H.ι × (Fin k → Bool))) → Table3Schedule H Out B) :
      Table3Schedule H Out B
  | bellStep {Out : Type} {B m : ℕ} (h2 : 2 ≤ B) (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
      (L : Fin m → Finset (Fin (2 * n)))
      (next : Fin (Fintype.card ((H.ι × H.ι) × (Fin m → Bool))) → Table3Schedule H Out B) :
      Table3Schedule H Out B
  | matchStep {Out : Type} {B : ℕ} (h1 : 1 ≤ B) (hlam : 0 < H.lambdaH)
      (next : Fin (Fintype.card ((Equiv.Perm (Fin (2 * n)) × (H.ι × Bool)) × (Fin n → Bool))) →
        Table3Schedule H Out B) :
      Table3Schedule H Out B

namespace Table3Schedule

/-- Exact ideal `AdaptiveBatchProtocol` semantics of a `Table3Schedule`. -/
def toIdeal {n : ℕ} {H : FermionicObjective n} {Out : Type} {B : ℕ} :
    Table3Schedule H Out B → AdaptiveBatchProtocol (QubitVec n) Out B
  | .halt out _ => .halt out
  | .groupStep h1 i hi G hcomm next =>
      .step 1 h1 (Fintype.card (H.ι × (Fin _ → Bool))) (card_shiftedGroup_pos H i hi)
        (shiftedGroupPOVM H i hi G hcomm) (fun y => (next y).toIdeal)
  | .bellStep h2 i hi L next =>
      .step 2 h2 (Fintype.card ((H.ι × H.ι) × (Fin _ → Bool))) (card_shiftedBell_pos H i hi)
        (shiftedBellPOVM H i hi L) (fun y => (next y).toIdeal)
  | .matchStep h1 hlam next =>
      haveI : Nonempty H.ι := (objectiveTermDist H hlam).nonempty
      .step 1 h1 (Fintype.card ((Equiv.Perm (Fin (2 * n)) × (H.ι × Bool)) × (Fin n → Bool)))
        Fintype.card_pos (randomMatchingPOVM H hlam) (fun y => (next y).toIdeal)

/-- Per-shot Clifford gate budget for single-copy group/matching step (`≤ 4n^2 + 8n + 2`). -/
def singleShotGates (n : ℕ) : ℕ := 4 * n ^ 2 + 8 * n + 2

/-- Per-shot Clifford gate budget for two-copy Bell step (`≤ 18n + 4`). -/
def bellShotGates (n : ℕ) : ℕ := 18 * n + 4

/-- Per-shot classical bit-op budget for dyadic draw + parity readout. -/
def stepBitOps (n numTerms numObs pBits : ℕ) : ℕ :=
  64 * (2 * numTerms + numObs + 4 * n ^ 2 + 1) * (pBits + n + 1)

/-- Genuine compiled `CostedBatchProtocol` executing ONLY ancilla-free `≤ 2n`-qubit Clifford+T
    circuits + `stdBasisPOVM` + `pBits`-bit dyadic / Fisher-Yates draws + classical decoding! -/
def toCompiled {n : ℕ} {H : FermionicObjective n} {Out : Type} {B : ℕ} (pBits : ℕ) :
    Table3Schedule H Out B → CostedBatchProtocol (QubitVec n) Out B
  | .halt out postBitOps => .halt out postBitOps 0
  | .groupStep (k := k) h1 i hi G hcomm next =>
      haveI : Nonempty H.ι := (H.indexTermDist i hi).nonempty
      .step 1 h1 (Fintype.card (H.ι × QubitVec n)) Fintype.card_pos
        (compiledShiftedGroupRawPOVM H i hi G hcomm pBits)
        (singleShotGates n) 0 (stepBitOps n (Fintype.card H.ι) k pBits) n
        (fun raw => (next (compiledShiftedGroupDecode H G hcomm raw)).toCompiled pBits)
  | .bellStep (m := m) h2 i hi L next =>
      haveI : Nonempty H.ι := (H.indexTermDist i hi).nonempty
      .step 2 h2 (Fintype.card ((H.ι × H.ι) × QubitVec (2 * n))) Fintype.card_pos
        (compiledShiftedBellRawPOVM H i hi pBits)
        (bellShotGates n) 0 (stepBitOps n (Fintype.card H.ι) m pBits) (2 * n)
        (fun raw => (next (compiledShiftedBellDecode H L raw)).toCompiled pBits)
  | .matchStep h1 hlam next =>
      haveI : Nonempty H.ι := (objectiveTermDist H hlam).nonempty
      haveI : Nonempty (FisherYatesTuple (2 * n)) := ⟨fun k => ⟨0, by omega⟩⟩
      .step 1 h1 (Fintype.card ((FisherYatesTuple (2 * n) × (H.ι × Bool)) × QubitVec n))
        Fintype.card_pos
        (compiledRandomMatchingRawPOVM H hlam pBits)
        (singleShotGates n) 0 (stepBitOps n (Fintype.card H.ι) n pBits) n
        (fun raw => (next (compiledRandomMatchingDecode H raw)).toCompiled pBits)

/-- Structural predicate bounding copies (`≤ N`), per-step observables (`≤ M_obs`), and
    cumulative classical postprocessing bit-ops (`≤ Post`) along EVERY path of `S`. -/
def Bounded {n : ℕ} {H : FermionicObjective n} {Out : Type} {B : ℕ} :
    Table3Schedule H Out B → ℕ → ℕ → ℕ → Prop
  | .halt _ postBitOps, _, _, Post => postBitOps ≤ Post
  | .groupStep (k := k) _ _ _ _ _ next, N, M_obs, Post =>
      1 ≤ N ∧ k ≤ M_obs ∧ ∀ y, Bounded (next y) (N - 1) M_obs Post
  | .bellStep (m := m) _ _ _ _ next, N, M_obs, Post =>
      2 ≤ N ∧ m ≤ M_obs ∧ ∀ y, Bounded (next y) (N - 2) M_obs Post
  | .matchStep _ _ next, N, M_obs, Post =>
      1 ≤ N ∧ n ≤ M_obs ∧ ∀ y, Bounded (next y) (N - 1) M_obs Post

lemma Bounded.mono {n : ℕ} {H : FermionicObjective n} {Out : Type} {B : ℕ} :
    ∀ {S : Table3Schedule H Out B} {N₁ N₂ M₁ M₂ P₁ P₂ : ℕ},
      S.Bounded N₁ M₁ P₁ → N₁ ≤ N₂ → M₁ ≤ M₂ → P₁ ≤ P₂ → S.Bounded N₂ M₂ P₂
  | .halt _ _, _, _, _, _, _, _, hB, _, _, hP => hB.trans hP
  | .groupStep _ _ _ _ _ _, _, _, _, _, _, _, ⟨h1, hM, hnext⟩, hN, hMm, hP =>
      ⟨h1.trans hN, hM.trans hMm, fun y => (hnext y).mono (Nat.sub_le_sub_right hN 1) hMm hP⟩
  | .bellStep _ _ _ _ _, _, _, _, _, _, _, ⟨h2, hM, hnext⟩, hN, hMm, hP =>
      ⟨h2.trans hN, hM.trans hMm, fun y => (hnext y).mono (Nat.sub_le_sub_right hN 2) hMm hP⟩
  | .matchStep _ _ _, _, _, _, _, _, _, ⟨h1, hM, hnext⟩, hN, hMm, hP =>
      ⟨h1.trans hN, hM.trans hMm, fun y => (hnext y).mono (Nat.sub_le_sub_right hN 1) hMm hP⟩

/-- **Universal Compilation Soundness Metatheorem (`Table3Schedule.compile_sound`):**
    For EVERY `Table3Schedule H Out B` bounded by `(N_max, M_obs, Post_max)` and EVERY dyadic
    precision `pBits : ℕ`, `S.toCompiled pBits` is a genuine `CostedBatchProtocol (QubitVec n) Out B`
    achieving:
    1. Exact copy preservation (`transcriptCopies τ ≤ N_max`),
    2. Peak width `transcriptPeakQubits τ ≤ B * n` (`≤ n` for `B = 1`, `≤ 2n` for `B = 2`),
    3. Zero oracle calls (`transcriptOracleCalls τ = 0`),
    4. Explicit polynomial work bound (`transcriptWork τ ≤ N_max * stepWork + Post_max`),
    5. Uniform event-level TV slack `≤ N_max * (2 * |H.ι| + 4 * n^2) * 2^(-pBits)` against `S.toIdeal`! -/
theorem compile_sound {n : ℕ} {H : FermionicObjective n} {Out : Type} {B : ℕ}
    (S : Table3Schedule H Out B) (pBits : ℕ) :
    ∀ {N_max M_obs Post_max : ℕ}, S.Bounded N_max M_obs Post_max →
      (∀ τ : (S.toCompiled pBits).Transcript, (S.toCompiled pBits).transcriptCopies τ ≤ N_max) ∧
      (∀ τ : (S.toCompiled pBits).Transcript, (S.toCompiled pBits).transcriptPeakQubits τ ≤ B * n) ∧
      (∀ τ : (S.toCompiled pBits).Transcript, (S.toCompiled pBits).transcriptOracleCalls τ = 0) ∧
      (∀ τ : (S.toCompiled pBits).Transcript,
        (S.toCompiled pBits).transcriptWork τ ≤
          N_max * (singleShotGates n + bellShotGates n + stepBitOps n (Fintype.card H.ι) M_obs pBits) + Post_max) ∧
      (∀ (ρ : MState (QubitVec n)) (E : Out → Prop) [DecidablePred E],
        |probEvent ((S.toCompiled pBits).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
            (fun τ => E (CostedBatchProtocol.transcriptOut τ)) -
          probEvent (S.toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
            (fun t => E (AdaptiveBatchProtocol.transcriptOut t))| ≤
          (N_max : ℝ) * (2 * (Fintype.card H.ι : ℝ) + 4 * (n : ℝ) ^ 2) * (2 : ℝ) ^ (-(pBits : ℝ))) := by
  induction S with
  | halt out postBitOps =>
    intro N_max M_obs Post_max hB
    refine ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _, fun _ => rfl, fun _ => ?_, fun ρ E _ => ?_⟩
    · simp only [toCompiled, CostedBatchProtocol.transcriptWork, CostedBatchProtocol.transcriptGates,
        CostedBatchProtocol.transcriptOracleCalls, CostedBatchProtocol.transcriptBitOps]
      have hle : postBitOps ≤ Post_max := hB
      omega
    · have hEq : probEvent ((Table3Schedule.halt out postBitOps (H := H) (B := B)).toCompiled pBits |>.transcriptLaw
            (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ => E (CostedBatchProtocol.transcriptOut τ)) =
          probEvent ((Table3Schedule.halt out postBitOps (H := H) (B := B)).toIdeal.transcriptLaw
            (AdaptiveBatchProtocol.iidSupply ρ)) (fun t => E (AdaptiveBatchProtocol.transcriptOut t)) := rfl
      rw [hEq, sub_self, abs_zero]
      positivity
  | groupStep h1 i hi G hcomm next ih =>
    rename_i k
    intro N_max M_obs Post_max ⟨hN1, hkM, hnext⟩
    have hstepWork :
        singleShotGates n + 0 + stepBitOps n (Fintype.card H.ι) k pBits ≤
          singleShotGates n + bellShotGates n + stepBitOps n (Fintype.card H.ι) M_obs pBits := by
      have hbo : stepBitOps n (Fintype.card H.ι) k pBits ≤
          stepBitOps n (Fintype.card H.ι) M_obs pBits := by
        unfold stepBitOps
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨raw, t⟩
      have hc := (ih (compiledShiftedGroupDecode H G hcomm raw) (hnext _)).1 t
      change 1 + ((next _).toCompiled pBits |>.transcriptCopies t) ≤ N_max
      omega
    · rintro ⟨raw, t⟩
      have hp := (ih (compiledShiftedGroupDecode H G hcomm raw) (hnext _)).2.1 t
      change max n ((next _).toCompiled pBits |>.transcriptPeakQubits t) ≤ _ * n
      exact max_le (by calc n = 1 * n := (one_mul n).symm
        _ ≤ _ * n := Nat.mul_le_mul_right n h1) hp
    · rintro ⟨raw, t⟩
      have ho := (ih (compiledShiftedGroupDecode H G hcomm raw) (hnext _)).2.2.1 t
      change 0 + ((next _).toCompiled pBits |>.transcriptOracleCalls t) = 0
      omega
    · rintro ⟨raw, t⟩
      have hw := (ih (compiledShiftedGroupDecode H G hcomm raw) (hnext _)).2.2.2.1 t
      simp only [toCompiled, CostedBatchProtocol.transcriptWork, CostedBatchProtocol.transcriptGates,
        CostedBatchProtocol.transcriptOracleCalls, CostedBatchProtocol.transcriptBitOps] at hw ⊢
      set SW := singleShotGates n + bellShotGates n + stepBitOps n (Fintype.card H.ι) M_obs pBits
      have hdecomp : 1 * SW + (N_max - 1) * SW = N_max * SW := by
        rw [← Nat.add_mul, Nat.add_sub_of_le hN1]
      omega
    · intro ρ E _
      let dec := compiledShiftedGroupDecode H G hcomm
      let μRaw := (compiledShiftedGroupRawPOVM H i hi G hcomm pBits).measure (ρ ⊗ᴹ^ 1)
      let μIdeal := (shiftedGroupPOVM H i hi G hcomm).measure (ρ ⊗ᴹ^ 1)
      let fC : Fin (Fintype.card (H.ι × (Fin k → Bool))) → ℝ := fun y =>
        probEvent (((next y).toCompiled pBits).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => E (CostedBatchProtocol.transcriptOut τ))
      let fI : Fin (Fintype.card (H.ι × (Fin k → Bool))) → ℝ := fun y =>
        probEvent ((next y).toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => E (AdaptiveBatchProtocol.transcriptOut t))
      have hLHS : probEvent ((Table3Schedule.groupStep h1 i hi G hcomm next |>.toCompiled pBits).transcriptLaw
            (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ => E (CostedBatchProtocol.transcriptOut τ)) =
          probExpect (probMap dec μRaw) fC := by
        rw [probEvent_eq_expect]
        change probExpect (AdaptiveBatchProtocol.transcriptLaw
            (.step 1 h1 _ _ (compiledShiftedGroupRawPOVM H i hi G hcomm pBits)
              (fun raw => ((next (dec raw)).toCompiled pBits).toProtocol))
            (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => (fun out => if E out then (1 : ℝ) else 0) (AdaptiveBatchProtocol.transcriptOut t)) = _
        rw [probExpect_step _ _ _ _ _ _ _ (fun out => if E out then (1 : ℝ) else 0)]
        have h1' : ∀ raw, probExpect (((next (dec raw)).toCompiled pBits).toProtocol.transcriptLaw
            (AdaptiveBatchProtocol.iidSupply ρ))
            (fun t => if E (AdaptiveBatchProtocol.transcriptOut t) then (1 : ℝ) else 0) = fC (dec raw) :=
          fun raw => (probEvent_eq_expect _ _).symm
        simp_rw [h1']
        exact (probExpect_map dec μRaw fC).symm
      have hRHS : probEvent ((Table3Schedule.groupStep h1 i hi G hcomm next |>.toIdeal).transcriptLaw
            (AdaptiveBatchProtocol.iidSupply ρ)) (fun t => E (AdaptiveBatchProtocol.transcriptOut t)) =
          probExpect μIdeal fI := by
        rw [probEvent_eq_expect]
        change probExpect (AdaptiveBatchProtocol.transcriptLaw
            (.step 1 h1 _ _ (shiftedGroupPOVM H i hi G hcomm) (fun y => (next y).toIdeal))
            (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => (fun out => if E out then (1 : ℝ) else 0) (AdaptiveBatchProtocol.transcriptOut t)) = _
        rw [probExpect_step _ _ _ _ _ _ _ (fun out => if E out then (1 : ℝ) else 0)]
        have h1' : ∀ y, probExpect ((next y).toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
            (fun t => if E (AdaptiveBatchProtocol.transcriptOut t) then (1 : ℝ) else 0) = fI y :=
          fun y => (probEvent_eq_expect _ _).symm
        simp_rw [h1']; rfl
      rw [hLHS, hRHS]
      have htri : |probExpect (probMap dec μRaw) fC - probExpect μIdeal fI| ≤
          |probExpect (probMap dec μRaw) fC - probExpect μIdeal fC| +
          |probExpect μIdeal fC - probExpect μIdeal fI| := by
        have := abs_add_le (probExpect (probMap dec μRaw) fC - probExpect μIdeal fC)
          (probExpect μIdeal fC - probExpect μIdeal fI)
        simpa [sub_add_sub_cancel] using this
      have h1_bd : |probExpect (probMap dec μRaw) fC - probExpect μIdeal fC| ≤
          tvDist (probMap dec μRaw) μIdeal := by
        have h01 : ∀ y, 0 ≤ fC y ∧ fC y ≤ 1 := fun y => ⟨probEvent_nonneg _ _, probEvent_le_one _ _⟩
        have hsub : probExpect (probMap dec μRaw) fC - probExpect μIdeal fC =
            ∑ y, ((probMap dec μRaw y : ℝ) - (μIdeal y : ℝ)) * (fC y - 1 / 2) := by
          unfold probExpect
          rw [← Finset.sum_sub_distrib]
          have hzero : ∑ y, ((probMap dec μRaw y : ℝ) - (μIdeal y : ℝ)) * (1 / 2 : ℝ) = 0 := by
            rw [← Finset.sum_mul, Finset.sum_sub_distrib, (probMap dec μRaw).normalized,
              μIdeal.normalized, sub_self, zero_mul]
          have heq : ∑ y, ((probMap dec μRaw y : ℝ) * fC y - (μIdeal y : ℝ) * fC y) =
              ∑ y, ((probMap dec μRaw y : ℝ) - (μIdeal y : ℝ)) * (fC y - 1 / 2) +
              ∑ y, ((probMap dec μRaw y : ℝ) - (μIdeal y : ℝ)) * (1 / 2 : ℝ) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun y _ => by ring
          rw [heq, hzero, add_zero]
        rw [hsub]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ y, |((probMap dec μRaw y : ℝ) - (μIdeal y : ℝ)) * (fC y - 1 / 2)|
            ≤ ∑ y, |(probMap dec μRaw y : ℝ) - (μIdeal y : ℝ)| * (1 / 2 : ℝ) := by
              refine Finset.sum_le_sum fun y _ => ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [(h01 y).1], by linarith [(h01 y).2]⟩)
                (abs_nonneg _)
          _ = tvDist (probMap dec μRaw) μIdeal := by unfold tvDist; rw [← Finset.sum_mul, mul_comm]
      have h2_bd : |probExpect μIdeal fC - probExpect μIdeal fI| ≤
          ((N_max - 1 : ℕ) : ℝ) * (2 * (Fintype.card H.ι : ℝ) + 4 * (n : ℝ) ^ 2) * (2 : ℝ) ^ (-(pBits : ℝ)) := by
        unfold probExpect
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ y, |(μIdeal y : ℝ) * fC y - (μIdeal y : ℝ) * fI y|
            ≤ ∑ y, (μIdeal y : ℝ) * (((N_max - 1 : ℕ) : ℝ) *
                (2 * (Fintype.card H.ι : ℝ) + 4 * (n : ℝ) ^ 2) * (2 : ℝ) ^ (-(pBits : ℝ))) := by
              refine Finset.sum_le_sum fun y _ => ?_
              rw [← mul_sub, abs_mul, abs_of_nonneg (prob_nonneg μIdeal y)]
              exact mul_le_mul_of_nonneg_left
                ((ih y (hnext y)).2.2.2.2 ρ E) (prob_nonneg μIdeal y)
          _ = ((N_max - 1 : ℕ) : ℝ) * (2 * (Fintype.card H.ι : ℝ) + 4 * (n : ℝ) ^ 2) * (2 : ℝ) ^ (-(pBits : ℝ)) := by
              rw [← Finset.sum_mul, μIdeal.normalized, one_mul]
      have htv_step : tvDist (probMap dec μRaw) μIdeal ≤
          (2 * (Fintype.card H.ι : ℝ) + 4 * (n : ℝ) ^ 2) * (2 : ℝ) ^ (-(pBits : ℝ)) := by
        refine (compiledShiftedGroup_tvDist_le H i hi G hcomm pBits ρ).trans ?_
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have : (0 : ℝ) ≤ (Fintype.card H.ι : ℝ) := Nat.cast_nonneg _
        have : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
        linarith
      have hNcast : (1 : ℝ) + ((N_max - 1 : ℕ) : ℝ) = (N_max : ℝ) := by
        have := Nat.add_sub_of_le hN1
        exact_mod_cast this
      calc |probExpect (probMap dec μRaw) fC - probExpect μIdeal fI|
          ≤ tvDist (probMap dec μRaw) μIdeal +
            ((N_max - 1 : ℕ) : ℝ) * (2 * (Fintype.card H.ι : ℝ) + 4 * (n : ℝ) ^ 2) * (2 : ℝ) ^ (-(pBits : ℝ)) := by
            linarith
        _ ≤ (1 : ℝ) * (2 * (Fintype.card H.ι : ℝ) + 4 * (n : ℝ) ^ 2) * (2 : ℝ) ^ (-(pBits : ℝ)) +
            ((N_max - 1 : ℕ) : ℝ) * (2 * (Fintype.card H.ι : ℝ) + 4 * (n : ℝ) ^ 2) * (2 : ℝ) ^ (-(pBits : ℝ)) := by
            linarith
        _ = (N_max : ℝ) * (2 * (Fintype.card H.ι : ℝ) + 4 * (n : ℝ) ^ 2) * (2 : ℝ) ^ (-(pBits : ℝ)) := by
            rw [← hNcast]; ring
  | bellStep h2 i hi L next ih =>
    rename_i m
    intro N_max M_obs Post_max ⟨hN2, hmM, hnext⟩
    have hstepWork :
        bellShotGates n + 0 + stepBitOps n (Fintype.card H.ι) m pBits ≤
          singleShotGates n + bellShotGates n + stepBitOps n (Fintype.card H.ι) M_obs pBits := by
      have hbo : stepBitOps n (Fintype.card H.ι) m pBits ≤
          stepBitOps n (Fintype.card H.ι) M_obs pBits := by
        unfold stepBitOps
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨raw, t⟩
      have hc := (ih (compiledShiftedBellDecode H L raw) (hnext _)).1 t
      change 2 + ((next _).toCompiled pBits |>.transcriptCopies t) ≤ N_max
      omega
    · rintro ⟨raw, t⟩
      have hp := (ih (compiledShiftedBellDecode H L raw) (hnext _)).2.1 t
      change max (2 * n) ((next _).toCompiled pBits |>.transcriptPeakQubits t) ≤ B * n
      exact max_le (Nat.mul_le_mul_right n h2) hp
    · rintro ⟨raw, t⟩
      have ho := (ih (compiledShiftedBellDecode H L raw) (hnext _)).2.2.1 t
      change 0 + ((next _).toCompiled pBits |>.transcriptOracleCalls t) = 0
      omega
    · rintro ⟨raw, t⟩
      have hw := (ih (compiledShiftedBellDecode H L raw) (hnext _)).2.2.2.1 t
      simp only [toCompiled, CostedBatchProtocol.transcriptWork, CostedBatchProtocol.transcriptGates,
        CostedBatchProtocol.transcriptOracleCalls, CostedBatchProtocol.transcriptBitOps] at hw ⊢
      set SW := singleShotGates n + bellShotGates n + stepBitOps n (Fintype.card H.ι) M_obs pBits
      have hdecomp : 2 * SW + (N_max - 2) * SW = N_max * SW := by
        rw [← Nat.add_mul, Nat.add_sub_of_le hN2]
      have h12 : SW ≤ 2 * SW := by omega
      omega
    · intro ρ E _
      let dec := compiledShiftedBellDecode H L
      let μRaw := (compiledShiftedBellRawPOVM H i hi pBits).measure (ρ ⊗ᴹ^ 2)
      let μIdeal := (shiftedBellPOVM H i hi L).measure (ρ ⊗ᴹ^ 2)
      let fC : Fin (Fintype.card ((H.ι × H.ι) × (Fin m → Bool))) → ℝ := fun y =>
        probEvent (((next y).toCompiled pBits).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => E (CostedBatchProtocol.transcriptOut τ))
      let fI : Fin (Fintype.card ((H.ι × H.ι) × (Fin m → Bool))) → ℝ := fun y =>
        probEvent ((next y).toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => E (AdaptiveBatchProtocol.transcriptOut t))
      have hLHS : probEvent ((Table3Schedule.bellStep h2 i hi L next |>.toCompiled pBits).transcriptLaw
            (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ => E (CostedBatchProtocol.transcriptOut τ)) =
          probExpect (probMap dec μRaw) fC := by
        rw [probEvent_eq_expect]
        change probExpect (AdaptiveBatchProtocol.transcriptLaw
            (.step 2 h2 _ _ (compiledShiftedBellRawPOVM H i hi pBits)
              (fun raw => ((next (dec raw)).toCompiled pBits).toProtocol))
            (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => (fun out => if E out then (1 : ℝ) else 0) (AdaptiveBatchProtocol.transcriptOut t)) = _
        rw [probExpect_step _ _ _ _ _ _ _ (fun out => if E out then (1 : ℝ) else 0)]
        have h1' : ∀ raw, probExpect (((next (dec raw)).toCompiled pBits).toProtocol.transcriptLaw
            (AdaptiveBatchProtocol.iidSupply ρ))
            (fun t => if E (AdaptiveBatchProtocol.transcriptOut t) then (1 : ℝ) else 0) = fC (dec raw) :=
          fun raw => (probEvent_eq_expect _ _).symm
        simp_rw [h1']
        exact (probExpect_map dec μRaw fC).symm
      have hRHS : probEvent ((Table3Schedule.bellStep h2 i hi L next |>.toIdeal).transcriptLaw
            (AdaptiveBatchProtocol.iidSupply ρ)) (fun t => E (AdaptiveBatchProtocol.transcriptOut t)) =
          probExpect μIdeal fI := by
        rw [probEvent_eq_expect]
        change probExpect (AdaptiveBatchProtocol.transcriptLaw
            (.step 2 h2 _ _ (shiftedBellPOVM H i hi L) (fun y => (next y).toIdeal))
            (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => (fun out => if E out then (1 : ℝ) else 0) (AdaptiveBatchProtocol.transcriptOut t)) = _
        rw [probExpect_step _ _ _ _ _ _ _ (fun out => if E out then (1 : ℝ) else 0)]
        have h1' : ∀ y, probExpect ((next y).toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
            (fun t => if E (AdaptiveBatchProtocol.transcriptOut t) then (1 : ℝ) else 0) = fI y :=
          fun y => (probEvent_eq_expect _ _).symm
        simp_rw [h1']; rfl
      rw [hLHS, hRHS]
      have htri : |probExpect (probMap dec μRaw) fC - probExpect μIdeal fI| ≤
          |probExpect (probMap dec μRaw) fC - probExpect μIdeal fC| +
          |probExpect μIdeal fC - probExpect μIdeal fI| := by
        have := abs_add_le (probExpect (probMap dec μRaw) fC - probExpect μIdeal fC)
          (probExpect μIdeal fC - probExpect μIdeal fI)
        simpa [sub_add_sub_cancel] using this
      have h1_bd : |probExpect (probMap dec μRaw) fC - probExpect μIdeal fC| ≤
          tvDist (probMap dec μRaw) μIdeal := by
        have h01 : ∀ y, 0 ≤ fC y ∧ fC y ≤ 1 := fun y => ⟨probEvent_nonneg _ _, probEvent_le_one _ _⟩
        have hsub : probExpect (probMap dec μRaw) fC - probExpect μIdeal fC =
            ∑ y, ((probMap dec μRaw y : ℝ) - (μIdeal y : ℝ)) * (fC y - 1 / 2) := by
          unfold probExpect; rw [← Finset.sum_sub_distrib]
          have hzero : ∑ y, ((probMap dec μRaw y : ℝ) - (μIdeal y : ℝ)) * (1 / 2 : ℝ) = 0 := by
            rw [← Finset.sum_mul, Finset.sum_sub_distrib, (probMap dec μRaw).normalized,
              μIdeal.normalized, sub_self, zero_mul]
          have heq : ∑ y, ((probMap dec μRaw y : ℝ) * fC y - (μIdeal y : ℝ) * fC y) =
              ∑ y, ((probMap dec μRaw y : ℝ) - (μIdeal y : ℝ)) * (fC y - 1 / 2) +
              ∑ y, ((probMap dec μRaw y : ℝ) - (μIdeal y : ℝ)) * (1 / 2 : ℝ) := by
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun y _ => by ring
          rw [heq, hzero, add_zero]
        rw [hsub]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ y, |((probMap dec μRaw y : ℝ) - (μIdeal y : ℝ)) * (fC y - 1 / 2)|
            ≤ ∑ y, |(probMap dec μRaw y : ℝ) - (μIdeal y : ℝ)| * (1 / 2 : ℝ) := by
              refine Finset.sum_le_sum fun y _ => ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [(h01 y).1], by linarith [(h01 y).2]⟩)
                (abs_nonneg _)
          _ = tvDist (probMap dec μRaw) μIdeal := by unfold tvDist; rw [← Finset.sum_mul, mul_comm]
      have h2_bd : |probExpect μIdeal fC - probExpect μIdeal fI| ≤
          ((N_max - 2 : ℕ) : ℝ) * (2 * (Fintype.card H.ι : ℝ) + 4 * (n : ℝ) ^ 2) * (2 : ℝ) ^ (-(pBits : ℝ)) := by
        unfold probExpect; rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ y, |(μIdeal y : ℝ) * fC y - (μIdeal y : ℝ) * fI y|
            ≤ ∑ y, (μIdeal y : ℝ) * (((N_max - 2 : ℕ) : ℝ) *
                (2 * (Fintype.card H.ι : ℝ) + 4 * (n : ℝ) ^ 2) * (2 : ℝ) ^ (-(pBits : ℝ))) := by
              refine Finset.sum_le_sum fun y _ => ?_
              rw [← mul_sub, abs_mul, abs_of_nonneg (prob_nonneg μIdeal y)]
              exact mul_le_mul_of_nonneg_left
                ((ih y (hnext y)).2.2.2.2 ρ E) (prob_nonneg μIdeal y)
          _ = ((N_max - 2 : ℕ) : ℝ) * (2 * (Fintype.card H.ι : ℝ) + 4 * (n : ℝ) ^ 2) * (2 : ℝ) ^ (-(pBits : ℝ)) := by
              rw [← Finset.sum_mul, μIdeal.normalized, one_mul]
      have htv_step : tvDist (probMap dec μRaw) μIdeal ≤
          2 * (2 * (Fintype.card H.ι : ℝ) + 4 * (n : ℝ) ^ 2) * (2 : ℝ) ^ (-(pBits : ℝ)) := by
        refine (compiledShiftedBell_tvDist_le H i hi L pBits ρ).trans ?_
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have : (0 : ℝ) ≤ (Fintype.card H.ι : ℝ) := Nat.cast_nonneg _
        have : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
        linarith
      have hNcast : (2 : ℝ) + ((N_max - 2 : ℕ) : ℝ) = (N_max : ℝ) := by
        have := Nat.add_sub_of_le hN2
        exact_mod_cast this
      calc |probExpect (probMap dec μRaw) fC - probExpect μIdeal fI|
          ≤ 2 * (2 * (Fintype.card H.ι : ℝ) + 4 * (n : ℝ) ^ 2) * (2 : ℝ) ^ (-(pBits : ℝ)) +
            ((N_max - 2 : ℕ) : ℝ) * (2 * (Fintype.card H.ι : ℝ) + 4 * (n : ℝ) ^ 2) * (2 : ℝ) ^ (-(pBits : ℝ)) := by
            linarith
        _ = (N_max : ℝ) * (2 * (Fintype.card H.ι : ℝ) + 4 * (n : ℝ) ^ 2) * (2 : ℝ) ^ (-(pBits : ℝ)) := by
            rw [← hNcast]; ring
  | matchStep h1 hlam next ih =>
    intro N_max M_obs Post_max ⟨hN1, hnM, hnext⟩
    have hstepWork :
        singleShotGates n + 0 + stepBitOps n (Fintype.card H.ι) n pBits ≤
          singleShotGates n + bellShotGates n + stepBitOps n (Fintype.card H.ι) M_obs pBits := by
      have hbo : stepBitOps n (Fintype.card H.ι) n pBits ≤
          stepBitOps n (Fintype.card H.ι) M_obs pBits := by
        unfold stepBitOps
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨raw, t⟩
      have hc := (ih (compiledRandomMatchingDecode H raw) (hnext _)).1 t
      change 1 + ((next _).toCompiled pBits |>.transcriptCopies t) ≤ N_max
      omega
    · rintro ⟨raw, t⟩
      have hp := (ih (compiledRandomMatchingDecode H raw) (hnext _)).2.1 t
      change max n ((next _).toCompiled pBits |>.transcriptPeakQubits t) ≤ B * n
      exact max_le (by calc n = 1 * n := (one_mul n).symm
        _ ≤ B * n := Nat.mul_le_mul_right n h1) hp
    · rintro ⟨raw, t⟩
      have ho := (ih (compiledRandomMatchingDecode H raw) (hnext _)).2.2.1 t
      change 0 + ((next _).toCompiled pBits |>.transcriptOracleCalls t) = 0
      omega
    · rintro ⟨raw, t⟩
      have hw := (ih (compiledRandomMatchingDecode H raw) (hnext _)).2.2.2.1 t
      simp only [toCompiled, CostedBatchProtocol.transcriptWork, CostedBatchProtocol.transcriptGates,
        CostedBatchProtocol.transcriptOracleCalls, CostedBatchProtocol.transcriptBitOps] at hw ⊢
      set SW := singleShotGates n + bellShotGates n + stepBitOps n (Fintype.card H.ι) M_obs pBits
      have hdecomp : 1 * SW + (N_max - 1) * SW = N_max * SW := by
        rw [← Nat.add_mul, Nat.add_sub_of_le hN1]
      omega
    · intro ρ E _
      let dec := compiledRandomMatchingDecode H
      let μRaw := (compiledRandomMatchingRawPOVM H hlam pBits).measure (ρ ⊗ᴹ^ 1)
      let μIdeal := (randomMatchingPOVM H hlam).measure (ρ ⊗ᴹ^ 1)
      let fC : Fin (Fintype.card ((Equiv.Perm (Fin (2 * n)) × (H.ι × Bool)) × (Fin n → Bool))) → ℝ := fun y =>
        probEvent (((next y).toCompiled pBits).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => E (CostedBatchProtocol.transcriptOut τ))
      let fI : Fin (Fintype.card ((Equiv.Perm (Fin (2 * n)) × (H.ι × Bool)) × (Fin n → Bool))) → ℝ := fun y =>
        probEvent ((next y).toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => E (AdaptiveBatchProtocol.transcriptOut t))
      have hLHS : probEvent ((Table3Schedule.matchStep h1 hlam next |>.toCompiled pBits).transcriptLaw
            (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ => E (CostedBatchProtocol.transcriptOut τ)) =
          probExpect (probMap dec μRaw) fC := by
        rw [probEvent_eq_expect]
        change probExpect (AdaptiveBatchProtocol.transcriptLaw
            (.step 1 h1 _ _ (compiledRandomMatchingRawPOVM H hlam pBits)
              (fun raw => ((next (dec raw)).toCompiled pBits).toProtocol))
            (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => (fun out => if E out then (1 : ℝ) else 0) (AdaptiveBatchProtocol.transcriptOut t)) = _
        rw [probExpect_step _ _ _ _ _ _ _ (fun out => if E out then (1 : ℝ) else 0)]
        have h1' : ∀ raw, probExpect (((next (dec raw)).toCompiled pBits).toProtocol.transcriptLaw
            (AdaptiveBatchProtocol.iidSupply ρ))
            (fun t => if E (AdaptiveBatchProtocol.transcriptOut t) then (1 : ℝ) else 0) = fC (dec raw) :=
          fun raw => (probEvent_eq_expect _ _).symm
        simp_rw [h1']
        exact (probExpect_map dec μRaw fC).symm
      have hRHS : probEvent ((Table3Schedule.matchStep h1 hlam next |>.toIdeal).transcriptLaw
            (AdaptiveBatchProtocol.iidSupply ρ)) (fun t => E (AdaptiveBatchProtocol.transcriptOut t)) =
          probExpect μIdeal fI := by
        rw [probEvent_eq_expect]
        change probExpect (AdaptiveBatchProtocol.transcriptLaw
            (.step 1 h1 _ _ (randomMatchingPOVM H hlam) (fun y => (next y).toIdeal))
            (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => (fun out => if E out then (1 : ℝ) else 0) (AdaptiveBatchProtocol.transcriptOut t)) = _
        rw [probExpect_step _ _ _ _ _ _ _ (fun out => if E out then (1 : ℝ) else 0)]
        have h1' : ∀ y, probExpect ((next y).toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
            (fun t => if E (AdaptiveBatchProtocol.transcriptOut t) then (1 : ℝ) else 0) = fI y :=
          fun y => (probEvent_eq_expect _ _).symm
        simp_rw [h1']; rfl
      rw [hLHS, hRHS]
      have htri : |probExpect (probMap dec μRaw) fC - probExpect μIdeal fI| ≤
          |probExpect (probMap dec μRaw) fC - probExpect μIdeal fC| +
          |probExpect μIdeal fC - probExpect μIdeal fI| := by
        have := abs_add_le (probExpect (probMap dec μRaw) fC - probExpect μIdeal fC)
          (probExpect μIdeal fC - probExpect μIdeal fI)
        simpa [sub_add_sub_cancel] using this
      have h1_bd : |probExpect (probMap dec μRaw) fC - probExpect μIdeal fC| ≤
          tvDist (probMap dec μRaw) μIdeal := by
        have h01 : ∀ y, 0 ≤ fC y ∧ fC y ≤ 1 := fun y => ⟨probEvent_nonneg _ _, probEvent_le_one _ _⟩
        have hsub : probExpect (probMap dec μRaw) fC - probExpect μIdeal fC =
            ∑ y, ((probMap dec μRaw y : ℝ) - (μIdeal y : ℝ)) * (fC y - 1 / 2) := by
          unfold probExpect; rw [← Finset.sum_sub_distrib]
          have hzero : ∑ y, ((probMap dec μRaw y : ℝ) - (μIdeal y : ℝ)) * (1 / 2 : ℝ) = 0 := by
            rw [← Finset.sum_mul, Finset.sum_sub_distrib, (probMap dec μRaw).normalized,
              μIdeal.normalized, sub_self, zero_mul]
          have heq : ∑ y, ((probMap dec μRaw y : ℝ) * fC y - (μIdeal y : ℝ) * fC y) =
              ∑ y, ((probMap dec μRaw y : ℝ) - (μIdeal y : ℝ)) * (fC y - 1 / 2) +
              ∑ y, ((probMap dec μRaw y : ℝ) - (μIdeal y : ℝ)) * (1 / 2 : ℝ) := by
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun y _ => by ring
          rw [heq, hzero, add_zero]
        rw [hsub]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ y, |((probMap dec μRaw y : ℝ) - (μIdeal y : ℝ)) * (fC y - 1 / 2)|
            ≤ ∑ y, |(probMap dec μRaw y : ℝ) - (μIdeal y : ℝ)| * (1 / 2 : ℝ) := by
              refine Finset.sum_le_sum fun y _ => ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [(h01 y).1], by linarith [(h01 y).2]⟩)
                (abs_nonneg _)
          _ = tvDist (probMap dec μRaw) μIdeal := by unfold tvDist; rw [← Finset.sum_mul, mul_comm]
      have h2_bd : |probExpect μIdeal fC - probExpect μIdeal fI| ≤
          ((N_max - 1 : ℕ) : ℝ) * (2 * (Fintype.card H.ι : ℝ) + 4 * (n : ℝ) ^ 2) * (2 : ℝ) ^ (-(pBits : ℝ)) := by
        unfold probExpect; rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ y, |(μIdeal y : ℝ) * fC y - (μIdeal y : ℝ) * fI y|
            ≤ ∑ y, (μIdeal y : ℝ) * (((N_max - 1 : ℕ) : ℝ) *
                (2 * (Fintype.card H.ι : ℝ) + 4 * (n : ℝ) ^ 2) * (2 : ℝ) ^ (-(pBits : ℝ))) := by
              refine Finset.sum_le_sum fun y _ => ?_
              rw [← mul_sub, abs_mul, abs_of_nonneg (prob_nonneg μIdeal y)]
              exact mul_le_mul_of_nonneg_left
                ((ih y (hnext y)).2.2.2.2 ρ E) (prob_nonneg μIdeal y)
          _ = ((N_max - 1 : ℕ) : ℝ) * (2 * (Fintype.card H.ι : ℝ) + 4 * (n : ℝ) ^ 2) * (2 : ℝ) ^ (-(pBits : ℝ)) := by
              rw [← Finset.sum_mul, μIdeal.normalized, one_mul]
      have htv_step : tvDist (probMap dec μRaw) μIdeal ≤
          (2 * (Fintype.card H.ι : ℝ) + 4 * (n : ℝ) ^ 2) * (2 : ℝ) ^ (-(pBits : ℝ)) := by
        refine (compiledRandomMatching_tvDist_le H hlam pBits ρ).trans ?_
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have : (0 : ℝ) ≤ (Fintype.card H.ι : ℝ) := Nat.cast_nonneg _
        linarith
      have hNcast : (1 : ℝ) + ((N_max - 1 : ℕ) : ℝ) = (N_max : ℝ) := by
        have := Nat.add_sub_of_le hN1
        exact_mod_cast this
      calc |probExpect (probMap dec μRaw) fC - probExpect μIdeal fI|
          ≤ (1 : ℝ) * (2 * (Fintype.card H.ι : ℝ) + 4 * (n : ℝ) ^ 2) * (2 : ℝ) ^ (-(pBits : ℝ)) +
            ((N_max - 1 : ℕ) : ℝ) * (2 * (Fintype.card H.ι : ℝ) + 4 * (n : ℝ) ^ 2) * (2 : ℝ) ^ (-(pBits : ℝ)) := by
            linarith
        _ = (N_max : ℝ) * (2 * (Fintype.card H.ι : ℝ) + 4 * (n : ℝ) ^ 2) * (2 : ℝ) ^ (-(pBits : ℝ)) := by
            rw [← hNcast]; ring

/-- Standard dyadic bit precision ensuring total TV slack `≤ δ / 2`. -/
def dyadicPrecisionBits (n numTerms N_max : ℕ) (δ : ℝ) : ℕ :=
  Nat.clog 2 (Nat.ceil (2 * (max N_max 1 : ℝ) * (2 * (numTerms : ℝ) + 4 * (n : ℝ) ^ 2 + 1) / δ)) + 1

lemma dyadicPrecisionBits_slack_le (n numTerms N_max : ℕ) {δ : ℝ} (hδ0 : 0 < δ) :
    (N_max : ℝ) * (2 * (numTerms : ℝ) + 4 * (n : ℝ) ^ 2) *
      (2 : ℝ) ^ (-(dyadicPrecisionBits n numTerms N_max δ : ℝ)) ≤ δ / 2 := by
  set p := dyadicPrecisionBits n numTerms N_max δ
  have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  have hpow : (2 : ℝ) ^ (-(p : ℝ)) = 1 / (2 : ℝ) ^ p := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, one_div]
  rw [hpow, mul_one_div, div_le_iff₀ h2p_pos]
  set M_arg : ℝ := 2 * (max N_max 1 : ℝ) * (2 * (numTerms : ℝ) + 4 * (n : ℝ) ^ 2 + 1) / δ
  have hge_ceil : M_arg ≤ (Nat.ceil M_arg : ℝ) := Nat.le_ceil _
  have hge_pow : (Nat.ceil M_arg : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 (Nat.ceil M_arg)) := by
    exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) (Nat.ceil M_arg)
  have h2p_ge : 2 * M_arg ≤ (2 : ℝ) ^ p := by
    have hp_def : (2 : ℝ) ^ p = 2 * (2 : ℝ) ^ (Nat.clog 2 (Nat.ceil M_arg)) := by
      dsimp only [p, dyadicPrecisionBits]; rw [pow_succ]; ring
    rw [hp_def]; linarith
  have hmul := mul_le_mul_of_nonneg_left h2p_ge (div_nonneg hδ0.le zero_le_two)
  have hsimp : (δ / 2) * (2 * M_arg) =
      2 * (max N_max 1 : ℝ) * (2 * (numTerms : ℝ) + 4 * (n : ℝ) ^ 2 + 1) := by
    dsimp only [M_arg]; field_simp [hδ0.ne']
  have hN_le : (N_max : ℝ) ≤ (max N_max 1 : ℝ) := by exact_mod_cast Nat.le_max_left N_max 1
  have hA_le : 2 * (numTerms : ℝ) + 4 * (n : ℝ) ^ 2 ≤ 2 * (numTerms : ℝ) + 4 * (n : ℝ) ^ 2 + 1 := by linarith
  have hprod : (N_max : ℝ) * (2 * (numTerms : ℝ) + 4 * (n : ℝ) ^ 2) ≤
      (max N_max 1 : ℝ) * (2 * (numTerms : ℝ) + 4 * (n : ℝ) ^ 2 + 1) :=
    mul_le_mul hN_le hA_le (by positivity) (by positivity)
  nlinarith

/-! ### Composable Combinators on `Table3Schedule` Preserving `.toIdeal` -/

def schedBind {n : ℕ} {H : FermionicObjective n} {Out₁ Out₂ : Type} {B : ℕ} :
    Table3Schedule H Out₁ B → (Out₁ → Table3Schedule H Out₂ B) → Table3Schedule H Out₂ B
  | .halt out p, cont =>
      match cont out with
      | .halt out₂ p₂ => .halt out₂ (p + p₂)
      | S => addFirstPost p S
  | .groupStep h1 i hi G hcomm next, cont => .groupStep h1 i hi G hcomm (fun y => schedBind (next y) cont)
  | .bellStep h2 i hi L next, cont => .bellStep h2 i hi L (fun y => schedBind (next y) cont)
  | .matchStep h1 hlam next, cont => .matchStep h1 hlam (fun y => schedBind (next y) cont)
where
  addFirstPost {Out : Type} {B : ℕ} (extra : ℕ) : Table3Schedule H Out B → Table3Schedule H Out B
    | .halt out p => .halt out (extra + p)
    | .groupStep h1 i hi G hcomm next => .groupStep h1 i hi G hcomm (fun y => addFirstPost extra (next y))
    | .bellStep h2 i hi L next => .bellStep h2 i hi L (fun y => addFirstPost extra (next y))
    | .matchStep h1 hlam next => .matchStep h1 hlam (fun y => addFirstPost extra (next y))

lemma addFirstPost_toIdeal {n : ℕ} {H : FermionicObjective n} {Out : Type} {B : ℕ} (extra : ℕ) :
    ∀ (S : Table3Schedule H Out B), (schedBind.addFirstPost extra S).toIdeal = S.toIdeal
  | .halt _ _ => rfl
  | .groupStep _ _ _ _ _ next => by
      simp only [schedBind.addFirstPost, toIdeal]
      congr 1; funext y; exact addFirstPost_toIdeal extra (next y)
  | .bellStep _ _ _ _ next => by
      simp only [schedBind.addFirstPost, toIdeal]
      congr 1; funext y; exact addFirstPost_toIdeal extra (next y)
  | .matchStep _ _ next => by
      simp only [schedBind.addFirstPost, toIdeal]
      congr 1; funext y; exact addFirstPost_toIdeal extra (next y)

lemma addFirstPost_bounded {n : ℕ} {H : FermionicObjective n} {Out : Type} {B : ℕ} (extra : ℕ) :
    ∀ {S : Table3Schedule H Out B} {N M P : ℕ},
      S.Bounded N M P → (schedBind.addFirstPost extra S).Bounded N M (extra + P)
  | .halt _ _, _, _, _, hB => Nat.add_le_add_left hB extra
  | .groupStep _ _ _ _ _ _, _, _, _, ⟨h1, hM, hnext⟩ =>
      ⟨h1, hM, fun y => addFirstPost_bounded extra (hnext y)⟩
  | .bellStep _ _ _ _ _, _, _, _, ⟨h2, hM, hnext⟩ =>
      ⟨h2, hM, fun y => addFirstPost_bounded extra (hnext y)⟩
  | .matchStep _ _ _, _, _, _, ⟨h1, hM, hnext⟩ =>
      ⟨h1, hM, fun y => addFirstPost_bounded extra (hnext y)⟩

lemma schedBind_toIdeal {n : ℕ} {H : FermionicObjective n} {Out₁ Out₂ : Type} {B : ℕ} :
    ∀ (S : Table3Schedule H Out₁ B) (cont : Out₁ → Table3Schedule H Out₂ B),
      (schedBind S cont).toIdeal = protocolBind S.toIdeal (fun x => (cont x).toIdeal)
  | .halt out p, cont => by
      dsimp only [schedBind, toIdeal, protocolBind]
      cases h : cont out with
      | halt _ _ => rfl
      | groupStep h1 i hi G hcomm next => exact addFirstPost_toIdeal p (.groupStep h1 i hi G hcomm next)
      | bellStep h2 i hi L next => exact addFirstPost_toIdeal p (.bellStep h2 i hi L next)
      | matchStep h1 hlam next => exact addFirstPost_toIdeal p (.matchStep h1 hlam next)
  | .groupStep _ _ _ _ _ next, cont => by
      simp only [schedBind, toIdeal, protocolBind]
      congr 1; funext y; exact schedBind_toIdeal (next y) cont
  | .bellStep _ _ _ _ next, cont => by
      simp only [schedBind, toIdeal, protocolBind]
      congr 1; funext y; exact schedBind_toIdeal (next y) cont
  | .matchStep _ _ next, cont => by
      simp only [schedBind, toIdeal, protocolBind]
      congr 1; funext y; exact schedBind_toIdeal (next y) cont

lemma schedBind_bounded {n : ℕ} {H : FermionicObjective n} {Out₁ Out₂ : Type} {B : ℕ} :
    ∀ {S : Table3Schedule H Out₁ B} {cont : Out₁ → Table3Schedule H Out₂ B}
      {N₁ N₂ M₁ M₂ P₁ P₂ : ℕ},
      S.Bounded N₁ M₁ P₁ → (∀ x, (cont x).Bounded N₂ M₂ P₂) →
      (schedBind S cont).Bounded (N₁ + N₂) (max M₁ M₂) (P₁ + P₂)
  | .halt out p, cont, N₁, N₂, M₁, M₂, P₁, P₂, hB₁, hB₂ => by
      dsimp only [schedBind]
      have h2 := (hB₂ out).mono (Nat.le_add_left N₂ N₁) (Nat.le_max_right M₁ M₂) le_rfl
      cases hc : cont out with
      | halt out₂ p₂ =>
          rw [hc] at h2
          exact Nat.add_le_add hB₁ h2
      | groupStep h1 i hi G hcomm next =>
          rw [hc] at h2
          exact (addFirstPost_bounded p h2).mono le_rfl le_rfl (Nat.add_le_add_right hB₁ P₂)
      | bellStep h2' i hi L next =>
          rw [hc] at h2
          exact (addFirstPost_bounded p h2).mono le_rfl le_rfl (Nat.add_le_add_right hB₁ P₂)
      | matchStep h1 hlam next =>
          rw [hc] at h2
          exact (addFirstPost_bounded p h2).mono le_rfl le_rfl (Nat.add_le_add_right hB₁ P₂)
  | .groupStep _ _ _ _ _ next, cont, N₁, N₂, M₁, M₂, P₁, P₂, ⟨h1, hM, hnext⟩, hB₂ =>
      ⟨by omega, hM.trans (Nat.le_max_left _ _), fun y => by
        have hsub : N₁ - 1 + N₂ = N₁ + N₂ - 1 := by omega
        rw [← hsub]
        exact schedBind_bounded (hnext y) hB₂⟩
  | .bellStep _ _ _ _ next, cont, N₁, N₂, M₁, M₂, P₁, P₂, ⟨h2, hM, hnext⟩, hB₂ =>
      ⟨by omega, hM.trans (Nat.le_max_left _ _), fun y => by
        have hsub : N₁ - 2 + N₂ = N₁ + N₂ - 2 := by omega
        rw [← hsub]
        exact schedBind_bounded (hnext y) hB₂⟩
  | .matchStep _ _ next, cont, N₁, N₂, M₁, M₂, P₁, P₂, ⟨h1, hM, hnext⟩, hB₂ =>
      ⟨by omega, hM.trans (Nat.le_max_left _ _), fun y => by
        have hsub : N₁ - 1 + N₂ = N₁ + N₂ - 1 := by omega
        rw [← hsub]
        exact schedBind_bounded (hnext y) hB₂⟩

/-- Map classical output of a `Table3Schedule`, charging `postCost` classical bit-operations. -/
def schedMap {n : ℕ} {H : FermionicObjective n} {Out₁ Out₂ : Type} {B : ℕ}
    (f : Out₁ → Out₂) (postCost : ℕ) (S : Table3Schedule H Out₁ B) :
    Table3Schedule H Out₂ B :=
  schedBind S (fun x => .halt (f x) postCost)

lemma schedMap_toIdeal {n : ℕ} {H : FermionicObjective n} {Out₁ Out₂ : Type} {B : ℕ}
    (f : Out₁ → Out₂) (postCost : ℕ) (S : Table3Schedule H Out₁ B) :
    (schedMap f postCost S).toIdeal = protocolMap f S.toIdeal :=
  schedBind_toIdeal S (fun x => .halt (f x) postCost)

lemma schedMap_bounded {n : ℕ} {H : FermionicObjective n} {Out₁ Out₂ : Type} {B : ℕ}
    (f : Out₁ → Out₂) (postCost : ℕ) {S : Table3Schedule H Out₁ B} {N M P : ℕ}
    (hB : S.Bounded N M P) :
    (schedMap f postCost S).Bounded N M (P + postCost) := by
  have h := schedBind_bounded (S := S) (cont := fun x => .halt (f x) postCost)
    (N₂ := 0) (M₂ := M) (P₂ := postCost) hB (fun _ => le_rfl)
  unfold schedMap
  simpa using h

/-- Lift a `Table3Schedule` from batch bound `B₁` to `B₂ ≥ B₁`. -/
def schedLiftBatch {n : ℕ} {H : FermionicObjective n} {Out : Type} {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂) :
    Table3Schedule H Out B₁ → Table3Schedule H Out B₂
  | .halt out p => .halt out p
  | .groupStep h1 i hi G hcomm next => .groupStep (h1.trans hB) i hi G hcomm (fun y => schedLiftBatch hB (next y))
  | .bellStep h2 i hi L next => .bellStep (h2.trans hB) i hi L (fun y => schedLiftBatch hB (next y))
  | .matchStep h1 hlam next => .matchStep (h1.trans hB) hlam (fun y => schedLiftBatch hB (next y))

lemma schedLiftBatch_toIdeal {n : ℕ} {H : FermionicObjective n} {Out : Type} {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂) :
    ∀ (S : Table3Schedule H Out B₁), (schedLiftBatch hB S).toIdeal = protocolLiftBatch hB S.toIdeal
  | .halt _ _ => rfl
  | .groupStep _ _ _ _ _ next => by
      simp only [schedLiftBatch, toIdeal, protocolLiftBatch]
      congr 1; funext y; exact schedLiftBatch_toIdeal hB (next y)
  | .bellStep _ _ _ _ next => by
      simp only [schedLiftBatch, toIdeal, protocolLiftBatch]
      congr 1; funext y; exact schedLiftBatch_toIdeal hB (next y)
  | .matchStep _ _ next => by
      simp only [schedLiftBatch, toIdeal, protocolLiftBatch]
      congr 1; funext y; exact schedLiftBatch_toIdeal hB (next y)

lemma schedLiftBatch_bounded {n : ℕ} {H : FermionicObjective n} {Out : Type} {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂) :
    ∀ {S : Table3Schedule H Out B₁} {N M P : ℕ},
      S.Bounded N M P → (schedLiftBatch hB S).Bounded N M P
  | .halt _ _, _, _, _, h => h
  | .groupStep _ _ _ _ _ _, _, _, _, ⟨h1, hM, hnext⟩ => ⟨h1, hM, fun y => schedLiftBatch_bounded hB (hnext y)⟩
  | .bellStep _ _ _ _ _, _, _, _, ⟨h2, hM, hnext⟩ => ⟨h2, hM, fun y => schedLiftBatch_bounded hB (hnext y)⟩
  | .matchStep _ _ _, _, _, _, ⟨h1, hM, hnext⟩ => ⟨h1, hM, fun y => schedLiftBatch_bounded hB (hnext y)⟩

/-- Sequential execution of `r` independent `Table3Schedule`s indexed by `Fin r`. -/
def schedSeqFin {n : ℕ} {H : FermionicObjective n} {Out : Type} {B : ℕ} :
    {r : ℕ} → (Fin r → Table3Schedule H Out B) → Table3Schedule H (Fin r → Out) B
  | 0, _ => .halt Fin.elim0 0
  | _ + 1, S =>
      schedBind (S 0) fun x₀ =>
        schedMap (Fin.cons (α := fun _ => Out) x₀) 0 (schedSeqFin (fun j => S j.succ))

lemma schedSeqFin_toIdeal {n : ℕ} {H : FermionicObjective n} {Out : Type} {B : ℕ} :
    ∀ {r : ℕ} (S : Fin r → Table3Schedule H Out B),
      (schedSeqFin S).toIdeal = protocolSeqFin (fun j => (S j).toIdeal)
  | 0, _ => rfl
  | _ + 1, S => by
      simp only [schedSeqFin, protocolSeqFin, schedBind_toIdeal, schedMap_toIdeal,
        schedSeqFin_toIdeal]

lemma schedSeqFin_bounded {n : ℕ} {H : FermionicObjective n} {Out : Type} {B : ℕ} :
    ∀ {r : ℕ} (S : Fin r → Table3Schedule H Out B) (Ncap : Fin r → ℕ) (M : ℕ) (Pcap : Fin r → ℕ),
      (∀ j, (S j).Bounded (Ncap j) M (Pcap j)) →
      (schedSeqFin S).Bounded (∑ j : Fin r, Ncap j) M (∑ j : Fin r, Pcap j)
  | 0, _, _, _, _, _ => by simp [schedSeqFin, Bounded]
  | _ + 1, S, Ncap, M, Pcap, hB => by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      unfold schedSeqFin
      have hih := schedSeqFin_bounded (fun j => S j.succ) (fun j => Ncap j.succ) M (fun j => Pcap j.succ)
        (fun j => hB j.succ)
      have h := schedBind_bounded (hB 0) (fun x₀ => by
        simpa using schedMap_bounded (Fin.cons (α := fun _ => Out) x₀) 0 hih)
      simpa using h

/-- Non-adaptive sequence of `T` shifted commuting-group steps (`B = 1`). -/
def schedSeqGroupSteps {n : ℕ} (H : FermionicObjective n) (i : Fin (2 * n)) (hi : 0 < H.commonWeight i) :
    {T : ℕ} → (k : Fin T → ℕ) → (G : ∀ t : Fin T, Fin (k t) → Finset (Fin (2 * n))) →
    (hcomm : ∀ t r s, majoranaWord n (G t r) * majoranaWord n (G t s) =
      majoranaWord n (G t s) * majoranaWord n (G t r)) →
    Table3Schedule H (∀ t : Fin T, Fin (Fintype.card (H.ι × (Fin (k t) → Bool)))) 1
  | 0, _, _, _ => .halt (fun t => t.elim0) 0
  | _ + 1, k, G, hcomm =>
      .groupStep le_rfl i hi (G 0) (hcomm 0) fun y =>
        schedMap (fun rest => Fin.cons (α := fun t => Fin (Fintype.card (H.ι × (Fin (k t) → Bool)))) y rest) 0
          (schedSeqGroupSteps H i hi (fun t => k t.succ) (fun t => G t.succ) (fun t => hcomm t.succ))

lemma schedSeqGroupSteps_toIdeal {n : ℕ} (H : FermionicObjective n) (i : Fin (2 * n))
    (hi : 0 < H.commonWeight i) :
    ∀ {T : ℕ} (k : Fin T → ℕ) (G : ∀ t : Fin T, Fin (k t) → Finset (Fin (2 * n)))
      (hcomm : ∀ t r s, majoranaWord n (G t r) * majoranaWord n (G t s) =
        majoranaWord n (G t s) * majoranaWord n (G t r)),
      (schedSeqGroupSteps H i hi k G hcomm).toIdeal =
        protocolSeqSteps (B := 1) 1 le_rfl (T := T)
          (fun t => Fintype.card (H.ι × (Fin (k t) → Bool)))
          (fun _ => card_shiftedGroup_pos H i hi)
          (fun t => shiftedGroupPOVM H i hi (G t) (hcomm t))
  | 0, _, _, _ => rfl
  | _ + 1, k, G, hcomm => by
      simp only [schedSeqGroupSteps, toIdeal, protocolSeqSteps]
      congr 1; funext y
      rw [schedMap_toIdeal, schedSeqGroupSteps_toIdeal]

lemma schedSeqGroupSteps_bounded {n : ℕ} (H : FermionicObjective n) (i : Fin (2 * n))
    (hi : 0 < H.commonWeight i) :
    ∀ {T : ℕ} (k : Fin T → ℕ) (G : ∀ t : Fin T, Fin (k t) → Finset (Fin (2 * n)))
      (hcomm : ∀ t r s, majoranaWord n (G t r) * majoranaWord n (G t s) =
        majoranaWord n (G t s) * majoranaWord n (G t r))
      {M : ℕ}, (∀ t, k t ≤ M) →
      (schedSeqGroupSteps H i hi k G hcomm).Bounded T M 0
  | 0, _, _, _, _, _ => le_rfl
  | T + 1, k, G, hcomm, M, hkM =>
      ⟨by omega, hkM 0, fun y => by
        have hih := schedSeqGroupSteps_bounded H i hi (fun t => k t.succ) (fun t => G t.succ)
          (fun t => hcomm t.succ) (fun t => hkM t.succ)
        simpa using schedMap_bounded _ 0 hih⟩

/-- Non-adaptive sequence of `T` identical shifted Bell steps (`B = 2`). -/
def schedSeqBellSteps {n m : ℕ} (H : FermionicObjective n) (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    (L : Fin m → Finset (Fin (2 * n))) :
    (T : ℕ) → Table3Schedule H (Fin T → Fin (Fintype.card ((H.ι × H.ι) × (Fin m → Bool)))) 2
  | 0 => .halt (fun t => t.elim0) 0
  | T + 1 =>
      .bellStep le_rfl i hi L fun y =>
        schedMap (fun rest => Fin.cons (α := fun _ => Fin (Fintype.card ((H.ι × H.ι) × (Fin m → Bool)))) y rest) 0
          (schedSeqBellSteps H i hi L T)

lemma schedSeqBellSteps_toIdeal {n m : ℕ} (H : FermionicObjective n) (i : Fin (2 * n))
    (hi : 0 < H.commonWeight i) (L : Fin m → Finset (Fin (2 * n))) :
    ∀ T : ℕ,
      (schedSeqBellSteps H i hi L T).toIdeal =
        protocolSeqSteps (B := 2) 2 le_rfl (T := T)
          (fun _ => Fintype.card ((H.ι × H.ι) × (Fin m → Bool)))
          (fun _ => card_shiftedBell_pos H i hi)
          (fun _ => shiftedBellPOVM H i hi L)
  | 0 => rfl
  | T + 1 => by
      simp only [schedSeqBellSteps, toIdeal, protocolSeqSteps]
      congr 1; funext y
      rw [schedMap_toIdeal, schedSeqBellSteps_toIdeal]

lemma schedSeqBellSteps_bounded {n m : ℕ} (H : FermionicObjective n) (i : Fin (2 * n))
    (hi : 0 < H.commonWeight i) (L : Fin m → Finset (Fin (2 * n))) :
    ∀ T : ℕ, (schedSeqBellSteps H i hi L T).Bounded (2 * T) m 0
  | 0 => le_rfl
  | T + 1 =>
      ⟨by omega, le_rfl, fun y => by
        have hsub : 2 * (T + 1) - 2 = 2 * T := by omega
        rw [hsub]
        simpa using schedMap_bounded _ 0 (schedSeqBellSteps_bounded H i hi L T)⟩

/-- Non-adaptive sequence of `N` random-matching steps (`B = 1`). -/
def schedSeqMatchSteps {n : ℕ} (H : FermionicObjective n) (hlam : 0 < H.lambdaH) :
    (N : ℕ) → Table3Schedule H (Fin N → Fin (Fintype.card ((Equiv.Perm (Fin (2 * n)) × (H.ι × Bool)) × (Fin n → Bool)))) 1
  | 0 => .halt (fun t => t.elim0) 0
  | N + 1 =>
      .matchStep le_rfl hlam fun y =>
        schedMap (fun rest => Fin.cons y rest) 0 (schedSeqMatchSteps H hlam N)

lemma schedSeqMatchSteps_toIdeal {n : ℕ} (H : FermionicObjective n) (hlam : 0 < H.lambdaH) :
    ∀ N : ℕ,
      (schedSeqMatchSteps H hlam N).toIdeal =
        haveI : Nonempty H.ι := (objectiveTermDist H hlam).nonempty
        protocolSeqSteps (B := 1) 1 le_rfl (T := N)
          (fun _ => Fintype.card ((Equiv.Perm (Fin (2 * n)) × (H.ι × Bool)) × (Fin n → Bool)))
          (fun _ => Fintype.card_pos)
          (fun _ => randomMatchingPOVM H hlam)
  | 0 => rfl
  | N + 1 => by
      simp only [schedSeqMatchSteps, toIdeal, protocolSeqSteps]
      congr 1; funext y
      rw [schedMap_toIdeal, schedSeqMatchSteps_toIdeal]

lemma schedSeqMatchSteps_bounded {n : ℕ} (H : FermionicObjective n) (hlam : 0 < H.lambdaH) :
    ∀ N : ℕ, (schedSeqMatchSteps H hlam N).Bounded N n 0
  | 0 => le_rfl
  | N + 1 =>
      ⟨by omega, le_rfl, fun y => by
        simpa using schedMap_bounded _ 0 (schedSeqMatchSteps_bounded H hlam N)⟩

end Table3Schedule

end Table3ScheduleCompiler

/-! ## Section 4: Exact `Table3Schedule` Lifts of All 8 Public Building-Block Protocols -/

section PublicScheduleLifts

/-- Lift of `randomMatchingProtocol H hlam N` (`UpperFullList.lean:575`). -/
def randomMatchingSched {n : ℕ} (H : FermionicObjective n) (hlam : 0 < H.lambdaH) (N : ℕ) :
    Table3Schedule H (Finset (Fin (2 * n)) → ℝ) 1 :=
  let m := Fintype.card ((Equiv.Perm (Fin (2 * n)) × (H.ι × Bool)) × (Fin n → Bool))
  let eOut : Fin m ≃ (Equiv.Perm (Fin (2 * n)) × (H.ι × Bool)) × (Fin n → Bool) :=
    (Fintype.equivFin _).symm
  Table3Schedule.schedMap
    (fun outcomes T =>
      let hits := Finset.univ.filter (fun t : Fin N => permCovers (eOut (outcomes t)).1.1 T)
      if hits.card = 0 then 0
      else H.lambdaH * (hits.card : ℝ)⁻¹ *
        ∑ t ∈ hits,
          (if (eOut (outcomes t)).1.2.2 then (1 : ℝ) else -1) *
          matchingReadout (eOut (outcomes t)).1.1 T (eOut (outcomes t)).2)
    (16 * (2 * n) ^ 4 * (N + 1))
    (Table3Schedule.schedSeqMatchSteps H hlam N)

lemma randomMatchingSched_toIdeal {n : ℕ} (H : FermionicObjective n) (hlam : 0 < H.lambdaH) (N : ℕ) :
    (randomMatchingSched H hlam N).toIdeal = randomMatchingProtocol H hlam N := by
  unfold randomMatchingSched randomMatchingProtocol
  rw [Table3Schedule.schedMap_toIdeal, Table3Schedule.schedSeqMatchSteps_toIdeal]

lemma randomMatchingSched_bounded {n : ℕ} (H : FermionicObjective n) (hlam : 0 < H.lambdaH) (N : ℕ) :
    (randomMatchingSched H hlam N).Bounded N n (16 * (2 * n) ^ 4 * (N + 1)) := by
  unfold randomMatchingSched
  simpa using Table3Schedule.schedMap_bounded _ (16 * (2 * n) ^ 4 * (N + 1))
    (Table3Schedule.schedSeqMatchSteps_bounded H hlam N)

/-- Lift of `poolPairsStage2Pos` (`UpperFullList.lean:1176`). -/
def poolPairsStage2PosSched {n : ℕ} (hn1 : 1 ≤ n) (H : FermionicObjective n) (i : Fin (2 * n))
    (hi : 0 < H.commonWeight i)
    (Ssing Strip : Finset (Finset (Fin (2 * n)))) (hStrip : Strip ⊆ triplesAt n i)
    (sShots Tcap : ℕ) :
    Table3Schedule H (Finset (Fin (2 * n)) → ℝ) 2 :=
  let pick := pickHeavyMatching hn1 Strip
  let eSing : Fin Ssing.card ≃ Ssing := (Fintype.equivFinOfCardEq (Fintype.card_coe Ssing)).symm
  let Psing : Table3Schedule H (Fin Ssing.card → ℝ) 2 :=
    Table3Schedule.schedLiftBatch (by omega : 1 ≤ 2)
      (Table3Schedule.schedSeqFin fun idx : Fin Ssing.card =>
        let T := (eSing idx).1
        let G1 : Fin 1 → Finset (Fin (2 * n)) := fun _ => T
        Table3Schedule.schedMap
          (fun outs => (sShots : ℝ)⁻¹ * ∑ t : Fin sShots, shiftedGroupSample H i G1 0 (outs t))
          (8 * (sShots + 1))
          (Table3Schedule.schedSeqGroupSteps H i hi (fun _ => 1) (fun _ => G1) (fun _ _ _ => rfl)))
  let grpFn (step : Fin Tcap) : Fin (halvingGroup pick step.val).card → Finset (Fin (2 * n)) :=
    fun r => insert i (((Fintype.equivFinOfCardEq
      (Fintype.card_coe (halvingGroup pick step.val))).symm r).1)
  let Ptrip : Table3Schedule H (Finset (Fin (2 * n)) → ℝ) 2 :=
    Table3Schedule.schedLiftBatch (by omega : 1 ≤ 2)
      (Table3Schedule.schedMap
        (fun outcomes e =>
          if e ∈ Strip then
            let hits := Finset.univ.filter (fun s : Fin Tcap => e ∈ halvingGroup pick s.val)
            (hits.card : ℝ)⁻¹ * ∑ s ∈ hits,
              if hm : e ∈ halvingGroup pick s.val then
                let eG := (Fintype.equivFinOfCardEq
                  (Fintype.card_coe (halvingGroup pick s.val))).symm
                shiftedGroupSample H i (grpFn s) (eG.symm ⟨e, hm⟩) (outcomes s)
              else 0
          else 0)
        (8 * (2 * n) ^ 3 * (Tcap + 1))
        (Table3Schedule.schedSeqGroupSteps H i hi
          (fun s => (halvingGroup pick s.val).card) grpFn
          (fun s => halvingGroup_pickHeavy_comm hn1 i Strip hStrip s.val)))
  Table3Schedule.schedBind Psing fun singEst =>
    Table3Schedule.schedMap
      (fun tripEst T =>
        if hS : T ∈ Ssing then singEst (eSing.symm ⟨T, hS⟩)
        else if (T.erase i) ∈ Strip ∧ T = insert i (T.erase i) then tripEst (T.erase i)
        else 0)
      (8 * (2 * n) ^ 3) Ptrip

lemma poolPairsStage2PosSched_toIdeal {n : ℕ} (hn1 : 1 ≤ n) (H : FermionicObjective n)
    (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    (Ssing Strip : Finset (Finset (Fin (2 * n)))) (hStrip : Strip ⊆ triplesAt n i)
    (sShots Tcap : ℕ) :
    (poolPairsStage2PosSched hn1 H i hi Ssing Strip hStrip sShots Tcap).toIdeal =
      poolPairsStage2Pos hn1 H i hi Ssing Strip hStrip sShots Tcap := by
  unfold poolPairsStage2PosSched poolPairsStage2Pos
  dsimp only
  rw [Table3Schedule.schedBind_toIdeal]
  congr 1
  · rw [Table3Schedule.schedLiftBatch_toIdeal, Table3Schedule.schedSeqFin_toIdeal]
    congr 2; funext idx
    rw [Table3Schedule.schedMap_toIdeal, Table3Schedule.schedSeqGroupSteps_toIdeal]
  · funext singEst
    rw [Table3Schedule.schedMap_toIdeal, Table3Schedule.schedLiftBatch_toIdeal,
      Table3Schedule.schedMap_toIdeal, Table3Schedule.schedSeqGroupSteps_toIdeal]

lemma poolPairsStage2PosSched_bounded {n : ℕ} (hn1 : 1 ≤ n) (H : FermionicObjective n)
    (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    (Ssing Strip : Finset (Finset (Fin (2 * n)))) (hStrip : Strip ⊆ triplesAt n i)
    (sShots Tcap : ℕ) :
    (poolPairsStage2PosSched hn1 H i hi Ssing Strip hStrip sShots Tcap).Bounded
      (Ssing.card * sShots + Tcap) ((2 * n) ^ 3 + 1)
      (Ssing.card * (8 * (sShots + 1)) + (8 * (2 * n) ^ 3 * (Tcap + 1) + 8 * (2 * n) ^ 3)) := by
  unfold poolPairsStage2PosSched
  dsimp only
  have hTrip1 : ∀ s : Fin Tcap, (halvingGroup (pickHeavyMatching hn1 Strip) s.val).card ≤ (2 * n) ^ 3 + 1 := fun s => by
    have hsub : halvingGroup (pickHeavyMatching hn1 Strip) s.val ⊆ triplesAt n i :=
      (pickHeavyMatching_subset hn1 Strip _).trans hStrip
    exact ((Finset.card_le_card hsub).trans (card_triplesAt_le n i)).trans (Nat.le_succ _)
  refine (Table3Schedule.schedBind_bounded
    (N₁ := Ssing.card * sShots) (N₂ := Tcap)
    (M₁ := (2 * n) ^ 3 + 1) (M₂ := (2 * n) ^ 3 + 1)
    (P₁ := Ssing.card * (8 * (sShots + 1))) (P₂ := 8 * (2 * n) ^ 3 * (Tcap + 1) + 8 * (2 * n) ^ 3)
    ?_ ?_).mono le_rfl (by simp) le_rfl
  · refine Table3Schedule.schedLiftBatch_bounded (by omega : 1 ≤ 2) ?_
    have hsum1 : ∑ _idx : Fin Ssing.card, sShots = Ssing.card * sShots := by
      simp [Finset.sum_const, smul_eq_mul]
    have hsum2 : ∑ _idx : Fin Ssing.card, (8 * (sShots + 1)) = Ssing.card * (8 * (sShots + 1)) := by
      simp [Finset.sum_const, smul_eq_mul]
    rw [← hsum1, ← hsum2]
    refine Table3Schedule.schedSeqFin_bounded _ (fun _ => sShots) ((2 * n) ^ 3 + 1)
      (fun _ => 8 * (sShots + 1)) fun idx => ?_
    simpa using Table3Schedule.schedMap_bounded _ (8 * (sShots + 1))
      (Table3Schedule.schedSeqGroupSteps_bounded H i hi (fun _ => 1) _ _ (M := (2 * n) ^ 3 + 1) (fun _ => by omega))
  · intro _
    refine Table3Schedule.schedMap_bounded _ (8 * (2 * n) ^ 3) ?_
    refine Table3Schedule.schedLiftBatch_bounded (by omega : 1 ≤ 2) ?_
    simpa using Table3Schedule.schedMap_bounded _ (8 * (2 * n) ^ 3 * (Tcap + 1))
      (Table3Schedule.schedSeqGroupSteps_bounded H i hi _ _ _ hTrip1)

/-- Lift of `measurePartitionProtocol` (`UpperFullList.lean:3048`). -/
def measurePartitionSched {n : ℕ} (H : FermionicObjective n) (i : Fin (2 * n))
    (hi : 0 < H.commonWeight i) {S : Finset (Finset (Fin (2 * n)))} (hS : S ⊆ triplesAt n i)
    (P : TriplePartition n S) (shots : ℕ) (_hshots : 0 < shots) :
    Table3Schedule H (Finset (Fin (2 * n)) → ℝ) 1 :=
  Table3Schedule.schedMap
    (fun (grpEst : Fin P.numGroups → Finset (Fin (2 * n)) → ℝ) e =>
      if h : ∃ g : Fin P.numGroups, e ∈ P.group g then
        grpEst (Classical.choose h) e
      else 0)
    (8 * (2 * n) ^ 3)
    (Table3Schedule.schedSeqFin fun g : Fin P.numGroups =>
      let G := P.group g
      let eG : Fin G.card ≃ G := (Fintype.equivFinOfCardEq (Fintype.card_coe G)).symm
      let L : Fin G.card → Finset (Fin (2 * n)) := fun r => insert i (eG r).1
      Table3Schedule.schedMap
        (fun outcomes e =>
          if hm : e ∈ G then
            (shots : ℝ)⁻¹ * ∑ t : Fin shots, shiftedGroupSample H i L (eG.symm ⟨e, hm⟩) (outcomes t)
          else 0)
        (8 * (2 * n) ^ 3 * (shots + 1))
        (Table3Schedule.schedSeqGroupSteps H i hi (fun _ => G.card) (fun _ => L)
          (fun _ => P.group_comm hS g)))

lemma measurePartitionSched_toIdeal {n : ℕ} (H : FermionicObjective n) (i : Fin (2 * n))
    (hi : 0 < H.commonWeight i) {S : Finset (Finset (Fin (2 * n)))} (hS : S ⊆ triplesAt n i)
    (P : TriplePartition n S) (shots : ℕ) (hshots : 0 < shots) :
    (measurePartitionSched H i hi hS P shots hshots).toIdeal =
      measurePartitionProtocol H i hi hS P shots hshots := by
  unfold measurePartitionSched measurePartitionProtocol
  rw [Table3Schedule.schedMap_toIdeal, Table3Schedule.schedSeqFin_toIdeal]
  congr 2; funext g
  rw [Table3Schedule.schedMap_toIdeal, Table3Schedule.schedSeqGroupSteps_toIdeal]

lemma measurePartitionSched_bounded {n : ℕ} (H : FermionicObjective n) (i : Fin (2 * n))
    (hi : 0 < H.commonWeight i) {S : Finset (Finset (Fin (2 * n)))} (hS : S ⊆ triplesAt n i)
    (P : TriplePartition n S) (shots : ℕ) (hshots : 0 < shots) :
    (measurePartitionSched H i hi hS P shots hshots).Bounded
      (P.numGroups * shots) ((2 * n) ^ 3 + 1)
      (P.numGroups * (8 * (2 * n) ^ 3 * (shots + 1)) + 8 * (2 * n) ^ 3) := by
  unfold measurePartitionSched
  have hG : ∀ g : Fin P.numGroups, (P.group g).card ≤ (2 * n) ^ 3 + 1 := fun g =>
    ((Finset.card_le_card ((P.group_sub g).trans hS)).trans (card_triplesAt_le n i)).trans (Nat.le_succ _)
  refine Table3Schedule.schedMap_bounded _ (8 * (2 * n) ^ 3) ?_
  have hsum1 : ∑ _g : Fin P.numGroups, shots = P.numGroups * shots := by
    simp [Finset.sum_const, smul_eq_mul]
  have hsum2 : ∑ _g : Fin P.numGroups, (8 * (2 * n) ^ 3 * (shots + 1)) =
      P.numGroups * (8 * (2 * n) ^ 3 * (shots + 1)) := by
    simp [Finset.sum_const, smul_eq_mul]
  rw [← hsum1, ← hsum2]
  refine Table3Schedule.schedSeqFin_bounded _ (fun _ => shots) ((2 * n) ^ 3 + 1)
    (fun _ => 8 * (2 * n) ^ 3 * (shots + 1)) fun g => ?_
  simpa using Table3Schedule.schedMap_bounded _ (8 * (2 * n) ^ 3 * (shots + 1))
    (Table3Schedule.schedSeqGroupSteps_bounded H i hi (fun _ => (P.group g).card) _ _
      (M := (2 * n) ^ 3 + 1) (fun _ => hG g))

/-- Lift of `pruneStepProtocol` (`UpperFullList.lean:3219`). -/
def pruneStepSched {n : ℕ} (H : FermionicObjective n) (i : Fin (2 * n))
    (hi : 0 < H.commonWeight i) (S : Finset (Finset (Fin (2 * n))))
    (Δ shots : ℕ) (hshots : 0 < shots) (η : ℝ) :
    Table3Schedule H (Finset (Finset (Fin (2 * n))) × Bool) 1 :=
  if h : S ⊆ triplesAt n i ∧ pairCapOk S Δ then
    let P := (pairCapPartition S (fun _e he => (triplesAt_mem_iff.mp (h.1 he)).1) Δ h.2).1
    Table3Schedule.schedMap (fun est => (S.filter (fun e => η / 2 < |est e|), false))
      (8 * (2 * n) ^ 3)
      (measurePartitionSched H i hi h.1 P shots hshots)
  else
    .halt (∅, true) 0

lemma pruneStepSched_toIdeal {n : ℕ} (H : FermionicObjective n) (i : Fin (2 * n))
    (hi : 0 < H.commonWeight i) (S : Finset (Finset (Fin (2 * n))))
    (Δ shots : ℕ) (hshots : 0 < shots) (η : ℝ) :
    (pruneStepSched H i hi S Δ shots hshots η).toIdeal =
      pruneStepProtocol H i hi S Δ shots hshots η := by
  unfold pruneStepSched pruneStepProtocol
  split_ifs with h
  · rw [Table3Schedule.schedMap_toIdeal, measurePartitionSched_toIdeal]
  · rfl

lemma pruneStepSched_bounded {n : ℕ} (H : FermionicObjective n) (i : Fin (2 * n))
    (hi : 0 < H.commonWeight i) (S : Finset (Finset (Fin (2 * n))))
    (Δ shots : ℕ) (hshots : 0 < shots) (η : ℝ) :
    (pruneStepSched H i hi S Δ shots hshots η).Bounded
      (4 * n * Δ * shots) ((2 * n) ^ 3 + 1)
      (4 * n * Δ * (8 * (2 * n) ^ 3 * (shots + 1)) + 16 * (2 * n) ^ 3) := by
  unfold pruneStepSched
  split_ifs with h
  · set P := (pairCapPartition S (fun _e he => (triplesAt_mem_iff.mp (h.1 he)).1) Δ h.2).1
    have hP_le : P.numGroups ≤ 4 * n * Δ :=
      (pairCapPartition S (fun _e he => (triplesAt_mem_iff.mp (h.1 he)).1) Δ h.2).2.le
    have hm := Table3Schedule.schedMap_bounded (fun est => (S.filter (fun e => η / 2 < |est e|), false))
      (8 * (2 * n) ^ 3) (measurePartitionSched_bounded H i hi h.1 P shots hshots)
    refine hm.mono (Nat.mul_le_mul_right shots hP_le) le_rfl ?_
    have h1 := Nat.mul_le_mul_right (8 * (2 * n) ^ 3 * (shots + 1)) hP_le
    omega
  · exact Nat.zero_le _

/-- Lift of `pruneRoundsProtocol` (`UpperFullList.lean:3360`). -/
def pruneRoundsSched {n : ℕ} (H : FermionicObjective n) (i : Fin (2 * n))
    (hi : 0 < H.commonWeight i) (Δ shots : ℕ → ℕ) (hshots : ∀ s, 0 < shots s) (η : ℝ) :
    ℕ → Table3Schedule H (Finset (Finset (Fin (2 * n))) × Bool) 1
  | 0 => .halt (triplesAt n i, false) 0
  | r + 1 =>
      Table3Schedule.schedBind (pruneRoundsSched H i hi Δ shots hshots η r) fun state =>
        if state.2 then .halt (∅, true) 0
        else pruneStepSched H i hi state.1 (Δ r) (shots r) (hshots r) η

lemma pruneRoundsSched_toIdeal {n : ℕ} (H : FermionicObjective n) (i : Fin (2 * n))
    (hi : 0 < H.commonWeight i) (Δ shots : ℕ → ℕ) (hshots : ∀ s, 0 < shots s) (η : ℝ) :
    ∀ r : ℕ, (pruneRoundsSched H i hi Δ shots hshots η r).toIdeal =
      pruneRoundsProtocol H i hi Δ shots hshots η r
  | 0 => rfl
  | r + 1 => by
      simp only [pruneRoundsSched, pruneRoundsProtocol, Table3Schedule.schedBind_toIdeal,
        pruneRoundsSched_toIdeal]
      congr 1; funext st
      split_ifs
      · rfl
      · exact pruneStepSched_toIdeal H i hi st.1 (Δ r) (shots r) (hshots r) η

lemma pruneRoundsSched_bounded {n : ℕ} (H : FermionicObjective n) (i : Fin (2 * n))
    (hi : 0 < H.commonWeight i) (Δ shots : ℕ → ℕ) (hshots : ∀ s, 0 < shots s) (η : ℝ) :
    ∀ r : ℕ, (pruneRoundsSched H i hi Δ shots hshots η r).Bounded
      (∑ s ∈ Finset.range r, 4 * n * Δ s * shots s) ((2 * n) ^ 3 + 1)
      (∑ s ∈ Finset.range r, (4 * n * Δ s * (8 * (2 * n) ^ 3 * (shots s + 1)) + 16 * (2 * n) ^ 3))
  | 0 => by simp [pruneRoundsSched, Table3Schedule.Bounded]
  | r + 1 => by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      dsimp only [pruneRoundsSched]
      have hih := pruneRoundsSched_bounded H i hi Δ shots hshots η r
      refine (Table3Schedule.schedBind_bounded hih
        (N₂ := 4 * n * Δ r * shots r) (M₂ := (2 * n) ^ 3 + 1)
        (P₂ := 4 * n * Δ r * (8 * (2 * n) ^ 3 * (shots r + 1)) + 16 * (2 * n) ^ 3)
        (fun st => ?_)).mono le_rfl (by simp) le_rfl
      split_ifs
      · exact Nat.zero_le _
      · exact pruneStepSched_bounded H i hi st.1 (Δ r) (shots r) (hshots r) η

/-- Lift of `measureSingletonsProtocol` (`UpperFullList.lean:3632`). -/
def measureSingletonsSched {n : ℕ} (H : FermionicObjective n) (i : Fin (2 * n))
    (hi : 0 < H.commonWeight i) (shots : ℕ) (_hshots : 0 < shots) :
    Table3Schedule H (Finset (Fin (2 * n)) → ℝ) 1 :=
  let Ssing := singletonsAt n i
  let eSing : Fin Ssing.card ≃ Ssing := (Fintype.equivFinOfCardEq (Fintype.card_coe Ssing)).symm
  Table3Schedule.schedMap
    (fun (v : Fin Ssing.card → ℝ) T =>
      if h : T ∈ Ssing then v (eSing.symm ⟨T, h⟩) else 0)
    (8 * (2 * n))
    (Table3Schedule.schedSeqFin fun idx : Fin Ssing.card =>
      Table3Schedule.schedMap
        (fun outs => (shots : ℝ)⁻¹ * ∑ t : Fin shots,
          shiftedGroupSample H i (fun _ : Fin 1 => (eSing idx).1) 0 (outs t))
        (8 * (shots + 1))
        (Table3Schedule.schedSeqGroupSteps H i hi (fun _ => 1)
          (fun _ => fun _ : Fin 1 => (eSing idx).1) (fun _ _ _ => rfl)))

lemma measureSingletonsSched_toIdeal {n : ℕ} (H : FermionicObjective n) (i : Fin (2 * n))
    (hi : 0 < H.commonWeight i) (shots : ℕ) (hshots : 0 < shots) :
    (measureSingletonsSched H i hi shots hshots).toIdeal =
      measureSingletonsProtocol H i hi shots hshots := by
  unfold measureSingletonsSched measureSingletonsProtocol
  rw [Table3Schedule.schedMap_toIdeal, Table3Schedule.schedSeqFin_toIdeal]
  congr 2; funext idx
  rw [Table3Schedule.schedMap_toIdeal, Table3Schedule.schedSeqGroupSteps_toIdeal]

lemma measureSingletonsSched_bounded {n : ℕ} (H : FermionicObjective n) (i : Fin (2 * n))
    (hi : 0 < H.commonWeight i) (shots : ℕ) (hshots : 0 < shots) :
    (measureSingletonsSched H i hi shots hshots).Bounded
      (2 * n * shots) ((2 * n) ^ 3 + 1)
      (2 * n * (8 * (shots + 1)) + 8 * (2 * n)) := by
  unfold measureSingletonsSched
  have hcard := card_singletonsAt_le n i
  refine (Table3Schedule.schedMap_bounded _ (8 * (2 * n)) ?_).mono
    (Nat.mul_le_mul_right shots hcard) le_rfl
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hcard) _)
  have hsum1 : ∑ _idx : Fin (singletonsAt n i).card, shots = (singletonsAt n i).card * shots := by
    simp [Finset.sum_const, smul_eq_mul]
  have hsum2 : ∑ _idx : Fin (singletonsAt n i).card, (8 * (shots + 1)) =
      (singletonsAt n i).card * (8 * (shots + 1)) := by
    simp [Finset.sum_const, smul_eq_mul]
  rw [← hsum1, ← hsum2]
  refine Table3Schedule.schedSeqFin_bounded _ (fun _ => shots) ((2 * n) ^ 3 + 1)
    (fun _ => 8 * (shots + 1)) fun idx => ?_
  simpa using Table3Schedule.schedMap_bounded _ (8 * (shots + 1))
    (Table3Schedule.schedSeqGroupSteps_bounded H i hi (fun _ => 1) _ _ (M := (2 * n) ^ 3 + 1) (fun _ => by omega))

/-- Lift of `recoveryTriplesProtocol` (`UpperFullList.lean:3720`). -/
def recoveryTriplesSched {n : ℕ} (H : FermionicObjective n) (i : Fin (2 * n))
    (hi : 0 < H.commonWeight i) (S : Finset (Finset (Fin (2 * n)))) (m sRec : ℕ) (hsRec : 0 < sRec) :
    Table3Schedule H (Finset (Fin (2 * n)) → ℝ) 1 :=
  let M : Finset (Fin (2 * n)) :=
    Finset.univ.filter (fun v : Fin (2 * n) => 3 * m ^ 2 < (S.filter (fun e => v ∈ e)).card)
  if h : S ⊆ triplesAt n i ∧ pairCapOk S m ∧ M.card ≤ 3 * m then
    let P1 := (pairCapPartition S (fun _e he => (triplesAt_mem_iff.mp (h.1 he)).1) m h.2.1).1
    let Sm := (triplesAt n i).filter (fun e => (e ∩ M).Nonempty)
    have hSm_sub : Sm ⊆ triplesAt n i := Finset.filter_subset _ _
    let P2 := (markedVertexPartition M Sm (fun _e he => (triplesAt_mem_iff.mp (hSm_sub he)).1)
      (fun _e he => (Finset.mem_filter.mp he).2)).1
    Table3Schedule.schedBind (measurePartitionSched H i hi h.1 P1 sRec hsRec) fun est1 =>
      Table3Schedule.schedMap
        (fun est2 T =>
          let e := T.erase i
          if T = insert i e then
            if e ∈ S then est1 e
            else if e ∈ Sm then est2 e
            else 0
          else 0)
        (8 * (2 * n) ^ 3)
        (measurePartitionSched H i hi hSm_sub P2 sRec hsRec)
  else
    .halt (fun _ => 0) 0

lemma recoveryTriplesSched_toIdeal {n : ℕ} (H : FermionicObjective n) (i : Fin (2 * n))
    (hi : 0 < H.commonWeight i) (S : Finset (Finset (Fin (2 * n)))) (m sRec : ℕ) (hsRec : 0 < sRec) :
    (recoveryTriplesSched H i hi S m sRec hsRec).toIdeal =
      recoveryTriplesProtocol H i hi S m sRec hsRec := by
  unfold recoveryTriplesSched recoveryTriplesProtocol
  dsimp only
  split_ifs with h
  · rw [Table3Schedule.schedBind_toIdeal, measurePartitionSched_toIdeal]
    congr 1; funext est1
    rw [Table3Schedule.schedMap_toIdeal, measurePartitionSched_toIdeal]
  · rfl

lemma recoveryTriplesSched_bounded {n : ℕ} (H : FermionicObjective n) (i : Fin (2 * n))
    (hi : 0 < H.commonWeight i) (S : Finset (Finset (Fin (2 * n)))) (m sRec : ℕ) (hsRec : 0 < sRec) :
    (recoveryTriplesSched H i hi S m sRec hsRec).Bounded
      (16 * n * m * sRec) ((2 * n) ^ 3 + 1)
      (16 * n * m * (8 * (2 * n) ^ 3 * (sRec + 1)) + 24 * (2 * n) ^ 3) := by
  unfold recoveryTriplesSched
  dsimp only
  split_ifs with h
  · let M : Finset (Fin (2 * n)) :=
      Finset.univ.filter (fun v : Fin (2 * n) => 3 * m ^ 2 < (S.filter (fun e => v ∈ e)).card)
    let P1 := (pairCapPartition S (fun _e he => (triplesAt_mem_iff.mp (h.1 he)).1) m h.2.1).1
    let Sm := (triplesAt n i).filter (fun e => (e ∩ M).Nonempty)
    have hSm_sub : Sm ⊆ triplesAt n i := Finset.filter_subset _ _
    let P2 := (markedVertexPartition M Sm (fun _e he => (triplesAt_mem_iff.mp (hSm_sub he)).1)
      (fun _e he => (Finset.mem_filter.mp he).2)).1
    have hP1 : P1.numGroups ≤ 4 * n * m :=
      (pairCapPartition S (fun _e he => (triplesAt_mem_iff.mp (h.1 he)).1) m h.2.1).2.le
    have hP2_raw : P2.numGroups ≤ 4 * n * M.card :=
      (markedVertexPartition M Sm (fun _e he => (triplesAt_mem_iff.mp (hSm_sub he)).1)
        (fun _e he => (Finset.mem_filter.mp he).2)).2.le
    have hP2 : P2.numGroups ≤ 12 * n * m := by
      have hm_le : M.card ≤ 3 * m := h.2.2
      calc P2.numGroups ≤ 4 * n * M.card := hP2_raw
        _ ≤ 4 * n * (3 * m) := Nat.mul_le_mul_left _ hm_le
        _ = 12 * n * m := by ring
    have h1 := measurePartitionSched_bounded H i hi h.1 P1 sRec hsRec
    have h2 := fun (est1 : Finset (Fin (2 * n)) → ℝ) => Table3Schedule.schedMap_bounded
      (fun est2 T =>
        let e := T.erase i
        if T = insert i e then
          if e ∈ S then est1 e
          else if e ∈ Sm then est2 e
          else 0
        else 0)
      (8 * (2 * n) ^ 3)
      (measurePartitionSched_bounded H i hi hSm_sub P2 sRec hsRec)
    have hB := Table3Schedule.schedBind_bounded h1 h2
    refine hB.mono ?_ (by simp) ?_
    · have ha := Nat.mul_le_mul_right sRec hP1
      have hb := Nat.mul_le_mul_right sRec hP2
      have : 4 * n * m * sRec + 12 * n * m * sRec = 16 * n * m * sRec := by ring
      omega
    · have ha := Nat.mul_le_mul_right (8 * (2 * n) ^ 3 * (sRec + 1)) hP1
      have hb := Nat.mul_le_mul_right (8 * (2 * n) ^ 3 * (sRec + 1)) hP2
      have : 4 * n * m * (8 * (2 * n) ^ 3 * (sRec + 1)) + 12 * n * m * (8 * (2 * n) ^ 3 * (sRec + 1)) =
          16 * n * m * (8 * (2 * n) ^ 3 * (sRec + 1)) := by ring
      omega
  · exact Nat.zero_le _

/-- Lift of `measureSubSingletonsProtocol` (`UpperSelection.lean:1167`). -/
def measureSubSingletonsSched {n : ℕ} (H : FermionicObjective n) (i : Fin (2 * n))
    (hi : 0 < H.commonWeight i) (S : Finset (Finset (Fin (2 * n)))) (shots : ℕ) :
    Table3Schedule H (Finset (Fin (2 * n)) → ℝ) 1 :=
  let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let Pone : Fin S.card → Table3Schedule H ℝ 1 := fun idx =>
    let T := (eS idx).1
    let G1 : Fin 1 → Finset (Fin (2 * n)) := fun _ => T
    Table3Schedule.schedMap
      (fun outcomes => (shots : ℝ)⁻¹ * ∑ t : Fin shots, shiftedGroupSample H i G1 0 (outcomes t))
      (8 * (shots + 1))
      (Table3Schedule.schedSeqGroupSteps H i hi (fun _ => 1) (fun _ => G1) (fun _ _ _ => rfl))
  Table3Schedule.schedMap
    (fun v T => if hT : T ∈ S then v (eS.symm ⟨T, hT⟩) else 0)
    (8 * (S.card + 1))
    (Table3Schedule.schedSeqFin Pone)

lemma measureSubSingletonsSched_toIdeal {n : ℕ} (H : FermionicObjective n) (i : Fin (2 * n))
    (hi : 0 < H.commonWeight i) (S : Finset (Finset (Fin (2 * n)))) (shots : ℕ) :
    (measureSubSingletonsSched H i hi S shots).toIdeal =
      measureSubSingletonsProtocol H i hi S shots := by
  unfold measureSubSingletonsSched measureSubSingletonsProtocol
  rw [Table3Schedule.schedMap_toIdeal, Table3Schedule.schedSeqFin_toIdeal]
  congr 2; funext idx
  rw [Table3Schedule.schedMap_toIdeal, Table3Schedule.schedSeqGroupSteps_toIdeal]

lemma measureSubSingletonsSched_bounded {n : ℕ} (H : FermionicObjective n) (i : Fin (2 * n))
    (hi : 0 < H.commonWeight i) (S : Finset (Finset (Fin (2 * n)))) (shots : ℕ) :
    (measureSubSingletonsSched H i hi S shots).Bounded
      (S.card * shots) ((2 * n) ^ 3 + 1)
      (S.card * (8 * (shots + 1)) + 8 * (S.card + 1)) := by
  unfold measureSubSingletonsSched
  dsimp only
  refine Table3Schedule.schedMap_bounded _ (8 * (S.card + 1)) ?_
  have hsum1 : ∑ _idx : Fin S.card, shots = S.card * shots := by
    simp [Finset.sum_const, smul_eq_mul]
  have hsum2 : ∑ _idx : Fin S.card, (8 * (shots + 1)) = S.card * (8 * (shots + 1)) := by
    simp [Finset.sum_const, smul_eq_mul]
  rw [← hsum1, ← hsum2]
  refine Table3Schedule.schedSeqFin_bounded _ (fun _ => shots) ((2 * n) ^ 3 + 1)
    (fun _ => 8 * (shots + 1)) fun idx => ?_
  simpa using Table3Schedule.schedMap_bounded _ (8 * (shots + 1))
    (Table3Schedule.schedSeqGroupSteps_bounded H i hi (fun _ => 1) _ _ (M := (2 * n) ^ 3 + 1) (fun _ => by omega))

end PublicScheduleLifts

/-! ## Section 5: Row-Norm-2 Signed Gradient Postprocessing, Deterministic `argmaxList`, & Regression Check -/

section SignedGradientsAndArgmax

/-- Row-norm-2 signed excitation gradient estimator reconstructed from Majorana word estimates
    `wordEst : Finset (Fin (2 * n)) → ℝ`: `est(c) = ∑_j β_j wordEst(T_j)` where `∑ |β_j| = 2`. -/
def signedExcGradOfWords {n : ℕ} {isOcc : Fin n → Bool}
    (wordEst : Finset (Fin (2 * n)) → ℝ) (c : ExcitationCandidate n isOcc) : ℝ :=
  ∑ j : Fin c.numWords, c.wordCoeff j * wordEst (c.wordSupp j)

/-- **Row-norm-2 error propagation (`app_selection.tex:148–149`):**
    If every quadratic and quartic Majorana word gradient `g(Q_T)` is estimated within `τ ≥ 0`,
    then EVERY single and double excitation signed gradient `c.grad H ρ` is estimated within `2 * τ`! -/
theorem signedExcGradOfWords_err_le {n : ℕ} {isOcc : Fin n → Bool}
    (H : FermionicObjective n) (ρ : MState (QubitVec n))
    (wordEst : Finset (Fin (2 * n)) → ℝ) {τ : ℝ} (_hτ : 0 ≤ τ)
    (hwords : ∀ T : Finset (Fin (2 * n)), (T.card = 2 ∨ T.card = 4) →
      |wordEst T - gradVal H.mat ρ (majoranaWordHerm n T)| ≤ τ)
    (c : ExcitationCandidate n isOcc) :
    |signedExcGradOfWords wordEst c - c.grad H ρ| ≤ 2 * τ := by
  rw [signedExcGradOfWords, c.grad_eq_sum_words H ρ, ← Finset.sum_sub_distrib]
  calc |∑ j : Fin c.numWords, (c.wordCoeff j * wordEst (c.wordSupp j) -
          c.wordCoeff j * gradVal H.mat ρ (majoranaWordHerm n (c.wordSupp j)))|
      ≤ ∑ j : Fin c.numWords, |c.wordCoeff j * wordEst (c.wordSupp j) -
          c.wordCoeff j * gradVal H.mat ρ (majoranaWordHerm n (c.wordSupp j))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin c.numWords, |c.wordCoeff j| * τ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_left (hwords (c.wordSupp j) (c.wordSupp_card_two_or_four j))
          (abs_nonneg _)
    _ = (∑ j : Fin c.numWords, |c.wordCoeff j|) * τ := (Finset.sum_mul _ _ _).symm
    _ = 2 * τ := by rw [c.wordExpansion_spec.2.2.1]

/-- Deterministic leftmost-maximum selector on ANY nonempty list (handles repeated labels,
    exact equal/opposite-sign ties, and near-ties). -/
def argmaxList {α : Type} (score : α → ℝ) : (xs : List α) → xs ≠ [] → α
  | [a], _ => a
  | a :: b :: rest, _ =>
      let best := argmaxList score (b :: rest) (List.cons_ne_nil _ _)
      if score best ≤ score a then a else best

lemma argmaxList_mem {α : Type} (score : α → ℝ) :
    ∀ (xs : List α) (hne : xs ≠ []), argmaxList score xs hne ∈ xs
  | [a], _ => List.mem_singleton_self a
  | a :: b :: rest, _ => by
      dsimp only [argmaxList]
      split_ifs
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (argmaxList_mem score (b :: rest) (List.cons_ne_nil _ _))

lemma argmaxList_max {α : Type} (score : α → ℝ) :
    ∀ (xs : List α) (hne : xs ≠ []) (x : α), x ∈ xs → score x ≤ score (argmaxList score xs hne)
  | [a], _, x, hx => by
      rw [List.mem_singleton.mp hx]; exact le_rfl
  | a :: b :: rest, _, x, hx => by
      dsimp only [argmaxList]
      set best := argmaxList score (b :: rest) (List.cons_ne_nil _ _)
      have ih := argmaxList_max score (b :: rest) (List.cons_ne_nil _ _)
      rcases List.mem_cons.mp hx with rfl | hrest
      · split_ifs with h
        · exact le_rfl
        · exact le_of_not_ge h
      · have hxb := ih x hrest
        split_ifs with h
        · exact hxb.trans h
        · exact hxb

/-- **Half-tolerance `ε`-optimality of `argmaxList` (`app_selection.tex:149`):**
    If `|est x - trueVal x| ≤ ε / 2` for every `x ∈ xs`, then `c* := argmaxList (|est ·|) xs hne`
    belongs to `xs` and satisfies `|trueVal x| ≤ |trueVal c*| + ε` for every `x ∈ xs`
    (even under repeated labels, exact ties, opposite-sign ties, or near-tie winner swaps). -/
theorem argmaxList_eps_optimal {α : Type} (est trueVal : α → ℝ) {ε : ℝ}
    (xs : List α) (hne : xs ≠ [])
    (herr : ∀ x ∈ xs, |est x - trueVal x| ≤ ε / 2) :
    let cstar := argmaxList (fun x => |est x|) xs hne
    cstar ∈ xs ∧ ∀ x ∈ xs, |trueVal x| ≤ |trueVal cstar| + ε := by
  intro cstar
  have hmem : cstar ∈ xs := argmaxList_mem (fun x => |est x|) xs hne
  refine ⟨hmem, fun x hx => ?_⟩
  have hmax : |est x| ≤ |est cstar| := argmaxList_max (fun x => |est x|) xs hne x hx
  have hx_err : |trueVal x| - |est x| ≤ ε / 2 := by
    have h1 := abs_sub_abs_le_abs_sub (trueVal x) (est x)
    rw [abs_sub_comm] at h1
    exact h1.trans (herr x hx)
  have hc_err : |est cstar| - |trueVal cstar| ≤ ε / 2 :=
    (abs_sub_abs_le_abs_sub (est cstar) (trueVal cstar)).trans (herr cstar hmem)
  linarith

/-- Canonical deterministic enumeration list of any finite type `α`. -/
def canonEnumList (α : Type) [Fintype α] : List α :=
  (List.finRange (Fintype.card α)).map (Fintype.equivFin α).symm

lemma canonEnumList_mem {α : Type} [Fintype α] (x : α) : x ∈ canonEnumList α := by
  unfold canonEnumList
  rw [List.mem_map]
  exact ⟨Fintype.equivFin α x, List.mem_finRange _, Equiv.symm_apply_apply _ x⟩

lemma canonEnumList_ne_nil {α : Type} [Fintype α] (hne : (Finset.univ : Finset α).Nonempty) :
    canonEnumList α ≠ [] := by
  intro h
  rcases hne with ⟨x, _⟩
  have hm := canonEnumList_mem x
  rw [h] at hm
  simp at hm

/-- Canonical deterministic argmax selector on `ExcitationCandidate n isOcc`. -/
def argmaxCandidate {n : ℕ} {isOcc : Fin n → Bool}
    (hne : (Finset.univ : Finset (ExcitationCandidate n isOcc)).Nonempty)
    (est : ExcitationCandidate n isOcc → ℝ) : ExcitationCandidate n isOcc :=
  argmaxList (fun c => |est c|) (canonEnumList (ExcitationCandidate n isOcc))
    (canonEnumList_ne_nil hne)

theorem argmaxCandidate_eps_optimal {n : ℕ} {isOcc : Fin n → Bool}
    (hne : (Finset.univ : Finset (ExcitationCandidate n isOcc)).Nonempty)
    (est trueVal : ExcitationCandidate n isOcc → ℝ) {ε : ℝ}
    (herr : ∀ c : ExcitationCandidate n isOcc, |est c - trueVal c| ≤ ε / 2) :
    ∀ c : ExcitationCandidate n isOcc,
      |trueVal c| ≤ |trueVal (argmaxCandidate hne est)| + ε := by
  intro c
  exact (argmaxList_eps_optimal est trueVal (canonEnumList (ExcitationCandidate n isOcc))
    (canonEnumList_ne_nil hne) (fun x _ => herr x)).2 c (canonEnumList_mem c)

/-- **Item 13 Concrete Regression Check (the implementation review):**
    Explicitly verifies `argmaxList` and row-norm-2 signed gradient propagation on:
    1. **Repeated label:** `[0, 1, 0, 2]` (label `0` repeated) and `[0, 0, 1]` (maximizer repeated),
    2. **Exact tied maximum (both equal values and opposite signs `+1` vs `-1`):**
       deterministic leftmost tie-break with exact optimality,
    3. **Near-tie (winner swap within `ε = 1/5`):** true max `1` at label `0`, near-tie `9/10` at
       label `1`, half-tolerance estimates `91/100` vs `99/100` (each error `≤ 9/100 ≤ ε/2`)
       literally swap the selected winner to label `1` while proving `|trueVal x| ≤ |trueVal 1| + ε`,
    4. **Row-norm-2 signed gradient propagation:** 2-word (`|β_j| = 1`, sum `2`) and 8-word
       (`|β_j| = 1/4`, sum `2`) word errors `≤ ε/4` yield signed gradient error `≤ ε/2` and
       `ε`-optimal selection! -/
theorem item13_regression_repeated_tie_neartie :
    -- (1) Repeated label `[0, 1, 0, 2]` and repeated maximizer `[0, 0, 1]`
    (let labels1 : List (Fin 3) := [0, 1, 0, 2]
     let vals1 : Fin 3 → ℝ := ![1 / 2, 1, 1 / 4]
     argmaxList (fun i => |vals1 i|) labels1 (by simp [labels1]) = 1 ∧
     let labels1b : List (Fin 2) := [0, 0, 1]
     let vals1b : Fin 2 → ℝ := ![1, 1 / 2]
     argmaxList (fun i => |vals1b i|) labels1b (by simp [labels1b]) = 0) ∧
    -- (2) Exact tied maximum with opposite signs `+1` vs `-1` (`|1| = |-1| = 1`)
    (let labels2 : List (Fin 3) := [0, 1, 2]
     let vals2 : Fin 3 → ℝ := ![1, -1, 1 / 2]
     argmaxList (fun i => |vals2 i|) labels2 (by simp [labels2]) = 0 ∧
     ∀ x ∈ labels2, |vals2 x| ≤ |vals2 (argmaxList (fun i => |vals2 i|) labels2 (by simp [labels2]))|) ∧
    -- (3) Near-tie (`ε = 1/5`): estimates within `ε/2 = 1/10` swap winner from `0` to `1`, still `ε`-optimal
    (let ε : ℝ := 1 / 5
     let labels3 : List (Fin 3) := [0, 1, 2]
     let trueVal3 : Fin 3 → ℝ := ![1, 9 / 10, 0]
     let est3 : Fin 3 → ℝ := ![91 / 100, 99 / 100, 0]
     (∀ x ∈ labels3, |est3 x - trueVal3 x| ≤ ε / 2) ∧
     argmaxList (fun i => |est3 i|) labels3 (by simp [labels3]) = 1 ∧
     ∀ x ∈ labels3, |trueVal3 x| ≤ |trueVal3 (argmaxList (fun i => |est3 i|) labels3 (by simp [labels3]))| + ε) ∧
    -- (4) Concrete row-norm-2 signed gradient propagation (single: 2 words, double: 8 words)
    (∀ (ε : ℝ), 0 < ε →
      (∀ (wEst wTrue : Fin 2 → ℝ), (∀ j, |wEst j - wTrue j| ≤ ε / 4) →
        |(∑ j : Fin 2, (if j = 0 then (1 : ℝ) else -1) * wEst j) -
         (∑ j : Fin 2, (if j = 0 then (1 : ℝ) else -1) * wTrue j)| ≤ ε / 2) ∧
      (∀ (wEst wTrue : Fin 8 → ℝ), (∀ j, |wEst j - wTrue j| ≤ ε / 4) →
        |(∑ j : Fin 8, (1 / 4 : ℝ) * wEst j) - (∑ j : Fin 8, (1 / 4 : ℝ) * wTrue j)| ≤ ε / 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · simp only [argmaxList, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    · simp only [argmaxList, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
  · constructor
    · simp only [argmaxList, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    · intro x hx
      exact argmaxList_max (fun i : Fin 3 => |((![(1 : ℝ), -1, 1 / 2] : Fin 3 → ℝ) i)|) [0, 1, 2] (by simp) x hx
  · have herr3 : ∀ x ∈ ([0, 1, 2] : List (Fin 3)),
        |(![(91 / 100 : ℝ), 99 / 100, 0] : Fin 3 → ℝ) x - (![(1 : ℝ), 9 / 10, 0] : Fin 3 → ℝ) x| ≤
          (1 / 5 : ℝ) / 2 := by
      intro x _
      fin_cases x <;> norm_num
    have hwin : argmaxList (fun i : Fin 3 => |((![(91 / 100 : ℝ), 99 / 100, 0] : Fin 3 → ℝ) i)|)
        [0, 1, 2] (by simp) = 1 := by
      simp only [argmaxList, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    exact ⟨herr3, hwin, (argmaxList_eps_optimal _ _ _ (by simp) herr3).2⟩
  · intro ε hε
    constructor
    · intro wEst wTrue hw
      rw [← Finset.sum_sub_distrib]
      calc |∑ j : Fin 2, ((if j = 0 then (1 : ℝ) else -1) * wEst j -
              (if j = 0 then (1 : ℝ) else -1) * wTrue j)|
          ≤ ∑ j : Fin 2, |(if j = 0 then (1 : ℝ) else -1) * wEst j -
              (if j = 0 then (1 : ℝ) else -1) * wTrue j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin 2, (ε / 4) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [← mul_sub, abs_mul]
            have h1 : |(if j = 0 then (1 : ℝ) else -1)| = 1 := by split_ifs <;> norm_num
            rw [h1, one_mul]; exact hw j
        _ = ε / 2 := by simp; ring
    · intro wEst wTrue hw
      rw [← Finset.sum_sub_distrib]
      calc |∑ j : Fin 8, ((1 / 4 : ℝ) * wEst j - (1 / 4 : ℝ) * wTrue j)|
          ≤ ∑ j : Fin 8, |(1 / 4 : ℝ) * wEst j - (1 / 4 : ℝ) * wTrue j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin 8, ((1 / 4 : ℝ) * (ε / 4)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
            exact mul_le_mul_of_nonneg_left (hw j) (by norm_num)
        _ = ε / 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end SignedGradientsAndArgmax

end WUP.FermionicPool
