import WUP.PauliTomography.StructuralMain1AndE4Core

/-!
# Structural Main Theorem 1 — Exact-Rational Deterministic Pulses, Physical Reset-Slot Circuits,
  & Zero-`.choose` Protocol Bridge (`WUP.PauliTomography.StructuralMain1Bridge`)

Eliminates EVERY `.choose` and EVERY runtime real-valued schedule/readout/table/angle oracle
from Main Theorem 1 (`thm:main-pauli`, `app_pauli_gates.tex:37–78`), bridging `pauliRunProto`
(`MainCore.lean`) to a 100% deterministic finite exact-rational protocol parameterized by any
`UniformFiniteSynth1` (`StructuralMain1AndE4Core.lean`):

1. **Section 1 (Pure-Integer Schedule Exponents & Exact Power-of-2 Offset Grid):**
   - `pauliScheduleStrengthExp`, `pauliScheduleStrength_eq_pow_neg_exp`,
   - `pauliOffsetCellCount_eq_pow2`, `pairOffsetCellCount_eq_pow2`, `pauliLamRat`.
2. **Section 2 (Zero-`.choose` Deterministic Slot & Left-Replay Compilers + Physical Reset-Slot Circuits):**
   - `detSlotWord` + `detSlotWord_spec` (exact rational `c_F`, `lam`, uniform `(R_trot, p_sk)`),
   - `detMultiSlotPOVM` (using `detSlotWord` + `D6`-certified `psiCoinCumTableNat`) + `detMultiSlotPOVM_tvDist_le`,
   - `detPhysicalSlotWord` (data on `0 .. n-1`, reset ancillas on `n .. n+4*k-1`, `H^{⊗ 4k}` prep +
     reindexed `detSlotWord` + exact Clifford `Y`/`X` basis rotation `countSketchBinMeasWord`) with
     exact Kraus equality `detPhysicalSlotKraus_eq_generalSlotKraus` (0 TV error for `RealizedResetProtocol`!),
   - `detBranchWord` + `detBranchWord_spec` + `detLeftSlotReplayProto` + `detLeftSlotReplayProto_tv`.
3. **Section 3 (Exact-Rational `DetPauliSavedCircuit`, Transition, Retry Tree, Voting Loop & Main Protocol):**
   - Exact rational controllers (`pilotRatioRat`, `readoutStepRat`, `pathPredRat`, `fieldCoeffRat`,
     `pauliStartStrengthExp`, `pauliSlotCountExp`, `pauliPosCountInt`, `wPiCumTableNat`,
     `psiCoinCumTableNat`, `unifCumTableNat`) with uniform `(R_trot, p_sk, p_bits)` bounds,
   - `detPauliRunProto` + `detPauliMainProto` + `detPauliMainProto_spec`.
-/

namespace WUP.PauliTomography

open BigOperators Set WUP.Foundations WUP.WeakMeasurement WUP.InfoGain
open WUP.FeedbackInfo WUP.GeneralTomography
open scoped Matrix ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator

/-! ## Section 1: Pure-Integer Schedule Exponents & Exact Power-of-2 Offset Grid -/

section ExactScheduleExponents

/-- Pure-integer exponent of `pauliScheduleStrength H m₀ (2^(-aExp)) j`:
    equals `pauliStartStrengthExp H m₀ aExp - j` for `j < H`, and `16 + aExp` for `j ≥ H`. -/
def pauliScheduleStrengthExp (H m₀ aExp j : ℕ) : ℕ :=
  if j < H then pauliStartStrengthExp H m₀ aExp - j else 16 + aExp

lemma pauliStartStrengthExp_ge_base (H m₀ aExp : ℕ) :
    16 + aExp + H ≤ pauliStartStrengthExp H m₀ aExp :=
  le_max_left _ _

lemma pauliScheduleStrengthExp_ge_final (H m₀ aExp j : ℕ) :
    16 + aExp ≤ pauliScheduleStrengthExp H m₀ aExp j := by
  unfold pauliScheduleStrengthExp
  split_ifs with hj
  · have h := pauliStartStrengthExp_ge_base H m₀ aExp; omega
  · exact le_rfl

lemma pauliScheduleStrength_eq_pow_neg_exp {H m₀ aExp : ℕ} (hm₀ : 1 ≤ m₀) (j : ℕ) :
    pauliScheduleStrength H m₀ ((2 : ℝ) ^ (-(aExp : ℤ))) j =
      (2 : ℝ) ^ (-(pauliScheduleStrengthExp H m₀ aExp j : ℤ)) := by
  unfold pauliScheduleStrength pauliScheduleStrengthExp
  split_ifs with hj
  · rw [pauliStartStrength_eq_pow_neg_exp hm₀]
    have hge : j ≤ pauliStartStrengthExp H m₀ aExp := by
      have := pauliStartStrengthExp_ge_base H m₀ aExp; omega
    have h2 : (2 : ℝ) ^ j = (2 : ℝ) ^ (j : ℤ) := (zpow_natCast (2 : ℝ) j).symm
    rw [h2, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1; omega
  · unfold pauliC1
    have h16 : (1 / 65536 : ℝ) = (2 : ℝ) ^ (-16 : ℤ) := by norm_num
    rw [h16, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1; omega

/-- Exact rational CountSketch coupling parameter `lam = u / √L = 2^(-(uExp + slotExp))`
    when `u = 2^(-uExp)` and `L = 4^slotExp`. -/
def pauliLamRat (uExp slotExp : ℕ) : RatPair :=
  RatPair.ofPow2Neg (uExp + slotExp)

lemma pauliLamRat_toReal (uExp slotExp : ℕ) :
    (pauliLamRat uExp slotExp).toReal =
      (2 : ℝ) ^ (-(uExp : ℤ)) / Real.sqrt ((4 ^ slotExp : ℕ) : ℝ) := by
  rw [pauliLamRat, RatPair.toReal_ofPow2Neg]
  have hsqrt : Real.sqrt ((4 ^ slotExp : ℕ) : ℝ) = (2 : ℝ) ^ slotExp := by
    have h4 : ((4 ^ slotExp : ℕ) : ℝ) = ((2 : ℝ) ^ slotExp) ^ 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num,
        ← pow_mul, ← pow_mul, mul_comm 2 slotExp]
    rw [h4, Real.sqrt_sq (by positivity)]
  rw [hsqrt, _root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast, pow_add]
  have h1 : (2 : ℝ) ^ uExp ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ slotExp ≠ 0 := by positivity
  field_simp [h1, h2]

/-- Exact integer identity for Main 1 offset cell count:
    `max 1 ⌈√(4^slotExp) / 2^(-uExp)⌉ = 2^(slotExp + uExp)`. -/
lemma pauliOffsetCellCount_eq_pow2 (slotExp uExp : ℕ) :
    max 1 (Nat.ceil (Real.sqrt ((4 ^ slotExp : ℕ) : ℝ) / (2 : ℝ) ^ (-(uExp : ℤ)))) =
      2 ^ (slotExp + uExp) := by
  have hsqrt : Real.sqrt ((4 ^ slotExp : ℕ) : ℝ) = (2 : ℝ) ^ slotExp := by
    have h4 : ((4 ^ slotExp : ℕ) : ℝ) = ((2 : ℝ) ^ slotExp) ^ 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num,
        ← pow_mul, ← pow_mul, mul_comm 2 slotExp]
    rw [h4, Real.sqrt_sq (by positivity)]
  have hval : Real.sqrt ((4 ^ slotExp : ℕ) : ℝ) / (2 : ℝ) ^ (-(uExp : ℤ)) =
      ((2 ^ (slotExp + uExp) : ℕ) : ℝ) := by
    rw [hsqrt, _root_.zpow_neg, zpow_natCast, div_inv_eq_mul, ← pow_add]
    push_cast; rfl
  rw [hval, Nat.ceil_natCast, max_eq_right (Nat.one_le_pow _ 2 (by norm_num))]

/-- Exact integer identity for E.4 offset cell count: `max 1 ⌈1 / 2^(-uExp)⌉ = 2^uExp`. -/
lemma pairOffsetCellCount_eq_pow2 (uExp : ℕ) :
    max 1 (Nat.ceil ((1 : ℝ) / (2 : ℝ) ^ (-(uExp : ℤ)))) = 2 ^ uExp := by
  have h := pauliOffsetCellCount_eq_pow2 0 uExp
  simpa using h

/-- Exact rational midpoint `((q : ℝ) + 1/2) / 2^p_bits = (2q + 1) / 2^(p_bits + 1)`. -/
def midpointRat (p_bits : ℕ) (q : Fin (2 ^ p_bits)) : RatPair :=
  ⟨2 * (q.val : ℤ) + 1, 2 ^ (p_bits + 1), pow_pos (by norm_num) _⟩

lemma midpointRat_toReal (p_bits : ℕ) (q : Fin (2 ^ p_bits)) :
    (midpointRat p_bits q).toReal =
      ((q.val : ℝ) + 1 / 2) / ((2 ^ p_bits : ℕ) : ℝ) := by
  unfold midpointRat RatPair.toReal
  have h2p : ((2 ^ p_bits : ℕ) : ℝ) ≠ 0 := by positivity
  have hpow : ((2 ^ (p_bits + 1) : ℕ) : ℝ) = 2 * ((2 ^ p_bits : ℕ) : ℝ) := by
    rw [pow_succ]; push_cast; ring
  rw [hpow]; push_cast; field_simp [h2p]

end ExactScheduleExponents

/-! ## Section 2: Zero-`.choose` Deterministic Slot & Left-Replay Compilers + Physical Reset-Slot Circuits -/

section DeterministicMain1Pulses

/-- Pauli strings for one CountSketch slot pulse on `4 * k + n` qubits. -/
def detSlotPauli {n m k s_F : ℕ} (Q_F : Fin s_F → PauliString n)
    (P_pos : Fin m → PauliString n) (b : Fin m → Fin (4 * k)) :
    Fin (s_F + m) → PauliString (4 * k + n) :=
  Fin.append (fun r => pauliAppend (fun _ => .I) (Q_F r))
    (fun i => pauliAppend (singleZ (b i)) (P_pos i))

/-- Exact rational coefficients for one CountSketch slot pulse (`s_F + m` terms). -/
def detSlotCoeffRat {m s_F : ℕ} (c_F : Fin s_F → RatPair) (lam : RatPair)
    (g : QubitVec m) : Fin (s_F + m) → RatPair :=
  Fin.append c_F (fun i =>
    lam.mul ⟨if g i = 0 then 1 else -1, 2, by norm_num⟩)

lemma detSlotCoeffRat_toReal {m s_F : ℕ} (c_F : Fin s_F → RatPair) (lam : RatPair)
    (g : QubitVec m) (j : Fin (s_F + m)) :
    (detSlotCoeffRat c_F lam g j).toReal =
      Fin.append (fun r => (c_F r).toReal)
        (fun i => lam.toReal * WUP.WeakMeasurement.qubitSign (g i) / 2) j := by
  unfold detSlotCoeffRat
  refine Fin.addCases (fun r => ?_) (fun i => ?_) j
  · simp [Fin.append_left]
  · simp only [Fin.append_right, RatPair.toReal_mul]
    unfold RatPair.toReal WUP.WeakMeasurement.qubitSign
    by_cases h0 : g i = 0
    · simp only [h0, ↓reduceIte]; push_cast; ring
    · simp only [h0, ↓reduceIte]; push_cast; ring

lemma detSlotCoeffRat_l1 {m s_F : ℕ} (c_F : Fin s_F → RatPair) (lam : RatPair)
    (g : QubitVec m) :
    ∑ j : Fin (s_F + m), |(detSlotCoeffRat c_F lam g j).toReal| =
      (∑ r : Fin s_F, |(c_F r).toReal|) + |lam.toReal| * (m : ℝ) / 2 := by
  simp_rw [detSlotCoeffRat_toReal]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  congr 1
  have hterm : ∀ i : Fin m, |lam.toReal * WUP.WeakMeasurement.qubitSign (g i) / 2| = |lam.toReal| / 2 := by
    intro i
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hs : |WUP.WeakMeasurement.qubitSign (g i)| = 1 := by
      unfold WUP.WeakMeasurement.qubitSign; split_ifs <;> norm_num
    rw [hs, mul_one]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **100% Deterministic CountSketch Slot Clifford+T Word (`detSlotWord`, ZERO `.choose`!):**
    Compiles the `4 * k + n`-qubit CountSketch slot pulse directly from exact rational
    coefficients `(c_F, lam)` using `detPauliPulseWord synth`. -/
def detSlotWord (synth : UniformFiniteSynth1) {n m k s_F : ℕ}
    (Q_F : Fin s_F → PauliString n) (c_F : Fin s_F → RatPair)
    (P_pos : Fin m → PauliString n) (lam : RatPair) (R_trot p_sk : ℕ)
    (b : Fin m → Fin (4 * k)) (g : QubitVec m) : List (CliffordTGate (4 * k + n)) :=
  detPauliPulseWord synth (detSlotPauli Q_F P_pos b) (detSlotCoeffRat c_F lam g) R_trot p_sk

/-- Gate-length and Born-rule TV specification for `detSlotWord` (`BITS` + `PAULI`). -/
theorem detSlotWord_spec (synth : UniformFiniteSynth1) {n m k s_F : ℕ}
    (Q_F : Fin s_F → PauliString n) (c_F : Fin s_F → RatPair)
    (P_pos : Fin m → PauliString n) (lam : RatPair) (R_trot p_sk : ℕ)
    (hR : 1 ≤ R_trot) (hp : 1 ≤ p_sk) {α_slot : ℝ}
    (hD2 : ((∑ r : Fin s_F, |(c_F r).toReal|) + |lam.toReal| * (m : ℝ) / 2) ^ 2 / (2 * (R_trot : ℝ)) ≤ α_slot / 2)
    (hsyn : (R_trot : ℝ) * ((s_F + m : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_sk : ℝ)) ≤ α_slot / 2)
    (b : Fin m → Fin (4 * k)) (g : QubitVec m) :
    let F : HermitianMat (QubitVec n) ℂ := ∑ r : Fin s_F, (c_F r).toReal • pauliHerm (Q_F r)
    let w := detSlotWord synth Q_F c_F P_pos lam R_trot p_sk b g
    w.length ≤ R_trot * (s_F + m) * (8 * (4 * k + n) + synth.gateCount p_sk) ∧
    ∀ (Y : Type) [Fintype Y] (M_out : POVM Y (QubitVec (4 * k) × QubitVec n))
      (ρ : MState (QubitVec (4 * k) × QubitVec n)),
      tvDist
        (M_out.measure (mstateConj (unsplitUnitary (evalCliffordTWord w))
          (unsplitUnitary_mem_unitary (evalCliffordTWord_mem_unitary w)) ρ))
        (M_out.measure (mstateConj (unitaryEvol (hashedSlotHam F (fun i => singleTestOp (P_pos i)) lam.toReal b g) 1)
          (unitaryEvol_unitary _ 1) ρ)) ≤ α_slot := by
  intro F w
  have hD2' : (∑ j : Fin (s_F + m), |(detSlotCoeffRat c_F lam g j).toReal|) ^ 2 / (2 * (R_trot : ℝ)) ≤ α_slot / 2 := by
    rwa [detSlotCoeffRat_l1]
  have hlen := detPauliPulseWord_length_le synth (detSlotPauli Q_F P_pos b)
    (detSlotCoeffRat c_F lam g) R_trot p_sk hR hp
  refine ⟨hlen, fun Y _ M_out ρ => ?_⟩
  let H_cs : HermitianMat (QubitVec (4 * k + n)) ℂ :=
    ∑ j : Fin (s_F + m), (detSlotCoeffRat c_F lam g j).toReal • pauliHerm (detSlotPauli Q_F P_pos b j)
  have hhash := hashedPauliPulse_eq_pauliSum Q_F (fun r => (c_F r).toReal) P_pos lam.toReal b g
  have hH_eq : H_cs = ∑ j : Fin (s_F + m),
      (Fin.append (fun r => (c_F r).toReal) (fun i => lam.toReal * WUP.WeakMeasurement.qubitSign (g i) / 2) j) •
      pauliHerm (detSlotPauli Q_F P_pos b j) := by
    dsimp only [H_cs]; refine Finset.sum_congr rfl fun j _ => ?_; rw [detSlotCoeffRat_toReal]
  let e := splitQubitEquiv (4 * k) n
  let M_flat : POVM Y (QubitVec (4 * k + n)) := pullbackPOVM_equiv e M_out
  let ρ_flat : MState (QubitVec (4 * k + n)) := ρ.relabel e
  have hU_eq : unsplitUnitary (unitaryEvol H_cs 1) =
      unitaryEvol (hashedSlotHam F (fun i => singleTestOp (P_pos i)) lam.toReal b g) 1 := by
    have hH_sub : H_cs.mat = (hashedSlotHam F (fun i => singleTestOp (P_pos i)) lam.toReal b g).mat.submatrix e e := by
      rw [hH_eq]; exact hhash.1.symm
    refine unitaryEvol_unique_of_hasDerivAt (hashedSlotHam F (fun i => singleTestOp (P_pos i)) lam.toReal b g)
      (g := fun t => unsplitUnitary (unitaryEvol H_cs t))
      (by ext p q; simp [unsplitUnitary, unitaryEvol_zero, Matrix.one_apply]) ?_ 1
    intro s
    let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := QubitVec (4 * k) × QubitVec n)
    let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := QubitVec (4 * k) × QubitVec n)
    let _ : NormedAlgebra ℝ (Matrix (QubitVec (4 * k) × QubitVec n) (QubitVec (4 * k) × QubitVec n) ℂ) :=
      NormedAlgebra.restrictScalars ℝ ℂ _
    refine hasDerivAt_pi.mpr fun p => hasDerivAt_pi.mpr fun q => ?_
    have hd := hasDerivAt_unitaryEvol H_cs s
    have hpt := (hasDerivAt_pi.mp ((hasDerivAt_pi.mp hd) (e.symm p))) (e.symm q)
    refine hpt.congr_deriv ?_
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hH_sub, unsplitUnitary, Matrix.submatrix_apply]
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun r _ => by simp [e]
  have hmeas_relabel : ∀ (U_f : Matrix (QubitVec (4 * k + n)) (QubitVec (4 * k + n)) ℂ)
      (hUf : U_f ∈ Matrix.unitaryGroup (QubitVec (4 * k + n)) ℂ),
      M_out.measure (mstateConj (unsplitUnitary U_f) (unsplitUnitary_mem_unitary hUf) ρ) =
      M_flat.measure (mstateConj U_f hUf ρ_flat) := fun U_f hUf => by
    ext y
    change Complex.re ((M_out.mats y).mat * (unsplitUnitary U_f * ρ.m * (unsplitUnitary U_f)ᴴ)).trace =
      Complex.re (((M_out.mats y).mat.submatrix e e) * (U_f * ρ.m.submatrix e e * U_fᴴ)).trace
    congr 1
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      unsplitUnitary, Matrix.submatrix_apply]
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Equiv.apply_symm_apply]; congr 1
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun r _ => ?_; congr 1
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun t _ => by simp [e]
  have hst_eq : mstateConj (unitaryEvol (hashedSlotHam F (fun i => singleTestOp (P_pos i)) lam.toReal b g) 1)
      (unitaryEvol_unitary _ 1) ρ =
      mstateConj (unsplitUnitary (unitaryEvol H_cs 1))
        (unsplitUnitary_mem_unitary (unitaryEvol_unitary H_cs 1)) ρ := by
    apply MState.ext_m
    change unitaryEvol (hashedSlotHam F (fun i => singleTestOp (P_pos i)) lam.toReal b g) 1 * ρ.m *
        (unitaryEvol (hashedSlotHam F (fun i => singleTestOp (P_pos i)) lam.toReal b g) 1)ᴴ =
      unsplitUnitary (unitaryEvol H_cs 1) * ρ.m * (unsplitUnitary (unitaryEvol H_cs 1))ᴴ
    rw [hU_eq]
  rw [hmeas_relabel (evalCliffordTWord w) (evalCliffordTWord_mem_unitary w), hst_eq,
    hmeas_relabel (unitaryEvol H_cs 1) (unitaryEvol_unitary H_cs 1)]
  exact detPauliPulseWord_tvDist synth (detSlotPauli Q_F P_pos b) (detSlotCoeffRat c_F lam g)
    R_trot p_sk hR hp hD2' hsyn M_flat ρ_flat

/-- Helper: evaluating `ProbDistribution.mk'` at a point. -/
private lemma probMk'_val {α : Type} [Fintype α] (f : α → ℝ) (h0 : ∀ a, 0 ≤ f a)
    (h1 : ∑ a, f a = 1) (a : α) : (ProbDistribution.mk' f h0 h1 a : ℝ) = f a := rfl

/-- Single-position `ψ`-coin probability derived strictly from our exact integer table
    `psiCoinCumTableNat` (`D6`), matching `compiledExtraCoinProb1` identically. -/
noncomputable def detExtraCoinProb1 (k : ℕ) (bin : Fin (4 * k)) (J' p_bits : ℕ) (c : Qubit) : ℝ :=
  if bin.val < 3 * k then
    let T := psiCoinCumTableNat k J' p_bits
    (((T c.succ - T c.castSucc : ℕ) : ℝ) / ((2 ^ p_bits : ℕ) : ℝ))
  else 1 / 2

lemma detExtraCoinProb1_eq_compiled (k : ℕ) (bin : Fin (4 * k)) (J' p_bits : ℕ) (c : Qubit) :
    detExtraCoinProb1 k bin J' p_bits c = compiledExtraCoinProb1 k bin J' p_bits c := by
  unfold detExtraCoinProb1 compiledExtraCoinProb1
  split_ifs with hbin
  · have hT0 := psiCoinCumTableNat_eq_roundCumProbTable k J' p_bits c.castSucc
    have hT1 := psiCoinCumTableNat_eq_roundCumProbTable k J' p_bits c.succ
    have hnn : 0 ≤ ((roundCumProbDist (psiCoinDist k J') p_bits) c : ℝ) := prob_nonneg _ c
    dsimp only [roundCumProbDist, distOfCumTable] at hnn ⊢
    rw [probMk'_val] at hnn ⊢
    rw [← hT1, ← hT0] at hnn ⊢
    have hmonoN : psiCoinCumTableNat k J' p_bits c.castSucc ≤ psiCoinCumTableNat k J' p_bits c.succ := by
      have h2p : (0 : ℝ) < (2 : ℝ) ^ p_bits := by positivity
      have hle : ((psiCoinCumTableNat k J' p_bits c.castSucc : ℕ) : ℝ) / (2 : ℝ) ^ p_bits ≤
          ((psiCoinCumTableNat k J' p_bits c.succ : ℕ) : ℝ) / (2 : ℝ) ^ p_bits := by linarith
      have hle' : ((psiCoinCumTableNat k J' p_bits c.castSucc : ℕ) : ℝ) ≤
          ((psiCoinCumTableNat k J' p_bits c.succ : ℕ) : ℝ) :=
        (div_le_div_iff_of_pos_right h2p).mp hle
      exact_mod_cast hle'
    rw [Nat.cast_sub hmonoN, Nat.cast_pow, Nat.cast_ofNat, sub_div]
  · rfl

/-- Generic `L`-slot trajectory Kraus operator for ANY deterministic slot-word family `slotWord`. -/
noncomputable def wordTrajKraus {n m k : ℕ}
    (slotWord : (Fin m → Fin (4 * k)) → QubitVec m → List (CliffordTGate (4 * k + n))) :
    (L : ℕ) → (Fin L → SlotOutcome m k) → Matrix (QubitVec n) (QubitVec n) ℂ
  | 0, _ => 1
  | L + 1, traj =>
      let s := traj (Fin.last L)
      generalSlotKraus (unsplitUnitary (evalCliffordTWord (slotWord s.1 s.2.1))) s.2.2.1 *
        wordTrajKraus slotWord L (Fin.init traj)

lemma wordTrajKraus_cons {n m k : ℕ}
    (slotWord : (Fin m → Fin (4 * k)) → QubitVec m → List (CliffordTGate (4 * k + n))) :
    ∀ (L : ℕ) (s₀ : SlotOutcome m k) (tail : Fin L → SlotOutcome m k),
      wordTrajKraus slotWord (L + 1) (Fin.cons s₀ tail) =
        wordTrajKraus slotWord L tail *
          generalSlotKraus (unsplitUnitary (evalCliffordTWord (slotWord s₀.1 s₀.2.1))) s₀.2.2.1
  | 0, s₀, tail => by simp [wordTrajKraus, Fin.last]
  | L + 1, s₀, tail => by
      unfold wordTrajKraus; dsimp only
      have hlast : (Fin.cons s₀ tail : Fin (L + 2) → SlotOutcome m k) (Fin.last (L + 1)) = tail (Fin.last L) := by simp
      have hinit : Fin.init (Fin.cons (α := fun _ => SlotOutcome m k) s₀ tail) =
          Fin.cons (α := fun _ => SlotOutcome m k) s₀ (Fin.init tail) := by
        funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.init]
      rw [hlast, hinit, wordTrajKraus_cons slotWord L s₀ (Fin.init tail), ← Matrix.mul_assoc]

/-- Generic `L`-slot CountSketch `POVM` built from ANY deterministic slot-word family `slotWord`
    and `D6`-exact `psiCoinCumTableNat` coin probabilities (`detExtraCoinProb1 = compiledExtraCoinProb1`). -/
noncomputable def wordMultiSlotPOVM {n m k : ℕ} (hk : 1 ≤ k)
    (slotWord : (Fin m → Fin (4 * k)) → QubitVec m → List (CliffordTGate (4 * k + n)))
    (p_bits L : ℕ) : POVM (Fin L → SlotOutcome m k) (QubitVec n) where
  mats traj :=
    ⟨(compiledTrajWeight p_bits traj : ℂ) •
        ((wordTrajKraus slotWord L traj)ᴴ * wordTrajKraus slotWord L traj), by
      rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
        Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]⟩
  nonneg traj := by
    refine HermitianMat.zero_le_iff.mpr ?_
    have hw : 0 ≤ compiledTrajWeight p_bits traj := by
      unfold compiledTrajWeight
      exact Finset.prod_nonneg fun t _ => by
        have := compiledExtraCoinProb_nonneg k (traj t).1 (traj t).2.2.1 p_bits (traj t).2.2.2
        positivity
    change ((compiledTrajWeight p_bits traj : ℂ) •
        ((wordTrajKraus slotWord L traj)ᴴ * wordTrajKraus slotWord L traj)).PosSemidef
    have hsmul : (compiledTrajWeight p_bits traj : ℂ) •
        ((wordTrajKraus slotWord L traj)ᴴ * wordTrajKraus slotWord L traj) =
        (compiledTrajWeight p_bits traj) •
        ((wordTrajKraus slotWord L traj)ᴴ * wordTrajKraus slotWord L traj) := by
      ext i j; simp [Complex.real_smul]
    rw [hsmul]
    exact (Matrix.posSemidef_conjTranspose_mul_self (wordTrajKraus slotWord L traj)).smul hw
  normalized := by
    let matsFn : (Fin L → SlotOutcome m k) → HermitianMat (QubitVec n) ℂ := fun traj =>
      ⟨(compiledTrajWeight p_bits traj : ℂ) •
          ((wordTrajKraus slotWord L traj)ᴴ * wordTrajKraus slotWord L traj), by
        rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
          Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose]⟩
    apply Subtype.ext
    change (∑ traj : Fin L → SlotOutcome m k, matsFn traj).mat = (1 : HermitianMat (QubitVec n) ℂ).mat
    rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
    change (∑ traj : Fin L → SlotOutcome m k, (compiledTrajWeight p_bits traj : ℂ) •
      ((wordTrajKraus slotWord L traj)ᴴ * wordTrajKraus slotWord L traj)) = 1
    clear matsFn
    induction L with
    | zero =>
        have huniq : Unique (Fin 0 → SlotOutcome m k) := inferInstance
        rw [Fintype.sum_unique]; simp [compiledTrajWeight, wordTrajKraus]
    | succ L ih =>
        let eCons : (SlotOutcome m k × (Fin L → SlotOutcome m k)) ≃ (Fin (L + 1) → SlotOutcome m k) :=
          { toFun := fun p => Fin.cons p.1 p.2
            invFun := fun f => (f 0, Fin.tail f)
            left_inv := fun ⟨a, b⟩ => by simp
            right_inv := fun f => Fin.cons_self_tail f }
        rw [← Equiv.sum_comp eCons, Fintype.sum_prod_type]
        have hinner : ∀ s₀ : SlotOutcome m k,
            ∑ tail : Fin L → SlotOutcome m k,
              (compiledTrajWeight p_bits (Fin.cons s₀ tail) : ℂ) •
                ((wordTrajKraus slotWord (L + 1) (Fin.cons s₀ tail))ᴴ *
                 wordTrajKraus slotWord (L + 1) (Fin.cons s₀ tail)) =
              ((((4 * k : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹ *
                compiledExtraCoinProb k s₀.1 s₀.2.2.1 p_bits s₀.2.2.2 : ℝ) : ℂ) •
                ((generalSlotKraus (unsplitUnitary (evalCliffordTWord (slotWord s₀.1 s₀.2.1))) s₀.2.2.1)ᴴ *
                 generalSlotKraus (unsplitUnitary (evalCliffordTWord (slotWord s₀.1 s₀.2.1))) s₀.2.2.1) := by
          intro s₀
          let K₀ := generalSlotKraus (unsplitUnitary (evalCliffordTWord (slotWord s₀.1 s₀.2.1))) s₀.2.2.1
          let w₀ : ℝ := ((4 * k : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹ * compiledExtraCoinProb k s₀.1 s₀.2.2.1 p_bits s₀.2.2.2
          have hterm : ∀ tail : Fin L → SlotOutcome m k,
              (compiledTrajWeight p_bits (Fin.cons s₀ tail) : ℂ) •
                ((wordTrajKraus slotWord (L + 1) (Fin.cons s₀ tail))ᴴ *
                 wordTrajKraus slotWord (L + 1) (Fin.cons s₀ tail)) =
              (w₀ : ℂ) • (K₀ᴴ *
                ((compiledTrajWeight p_bits tail : ℂ) •
                  ((wordTrajKraus slotWord L tail)ᴴ * wordTrajKraus slotWord L tail)) * K₀) := fun tail => by
            have hw_eq : compiledTrajWeight p_bits (Fin.cons s₀ tail) = w₀ * compiledTrajWeight p_bits tail := by
              unfold compiledTrajWeight; rw [Fin.prod_univ_succ]; rfl
            rw [hw_eq, wordTrajKraus_cons, Matrix.conjTranspose_mul, Complex.ofReal_mul]
            simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]; rfl
          simp_rw [hterm, ← Finset.smul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, ih, Matrix.mul_one]
          rfl
        dsimp only [eCons, Equiv.coe_fn_mk]
        simp_rw [hinner]
        let eSlot : ((Fin m → Fin (4 * k)) × QubitVec m × QubitVec (4 * k) × QubitVec m) ≃ SlotOutcome m k :=
          Equiv.refl _
        rw [← Equiv.sum_comp eSlot]
        simp_rw [Fintype.sum_prod_type]
        dsimp only [eSlot, Equiv.refl_apply]
        have hsum_ξ : ∀ (b : Fin m → Fin (4 * k)) (g : QubitVec m) (o : QubitVec (4 * k)),
            ∑ ξ : QubitVec m,
              ((((4 * k : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹ * compiledExtraCoinProb k b o p_bits ξ : ℝ) : ℂ) •
                ((generalSlotKraus (unsplitUnitary (evalCliffordTWord (slotWord b g))) o)ᴴ *
                 generalSlotKraus (unsplitUnitary (evalCliffordTWord (slotWord b g))) o) =
              ((((4 * k : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹ : ℝ) : ℂ) •
                ((generalSlotKraus (unsplitUnitary (evalCliffordTWord (slotWord b g))) o)ᴴ *
                 generalSlotKraus (unsplitUnitary (evalCliffordTWord (slotWord b g))) o) := fun b g o => by
          rw [← Finset.sum_smul]; congr 1
          rw [← Complex.ofReal_sum, ← Finset.mul_sum, compiledExtraCoinProb_sum, mul_one]
        simp_rw [hsum_ξ, ← Finset.smul_sum,
          sum_generalSlotKraus_complete _ (unsplitUnitary_mem_unitary (evalCliffordTWord_mem_unitary _))]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℂ]
        rw [smul_smul, smul_smul]
        have hscalar : ((((4 * k : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹ : ℝ) : ℂ) *
            (((4 * k) ^ m : ℕ) : ℂ) * (((2 ^ m : ℕ) : ℂ)) = 1 := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
          have h4k_r : (4 * (k : ℝ)) ^ m ≠ 0 := by positivity
          have h2_r : (2 : ℝ) ^ m ≠ 0 := by positivity
          have hrew : ((4 * (k : ℝ)) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹ * (((4 * k) ^ m : ℕ) : ℝ) * (((2 ^ m : ℕ) : ℝ)) = 1 := by
            push_cast
            calc ((4 * (k : ℝ)) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹ * (4 * (k : ℝ)) ^ m * (2 : ℝ) ^ m
                = (((4 * (k : ℝ)) ^ m)⁻¹ * (4 * (k : ℝ)) ^ m) * (((2 : ℝ) ^ m)⁻¹ * (2 : ℝ) ^ m) := by ring
              _ = 1 * 1 := by rw [inv_mul_cancel₀ h4k_r, inv_mul_cancel₀ h2_r]
              _ = 1 := mul_one 1
          rw [hrew, Complex.ofReal_one]
        rw [hscalar, one_smul]

/-- Helper for the inductive step of `wordMultiSlotPOVM_tvDist_le`: propagates tail TV error
    across one ideal slot channel `slotKraus`. -/
private lemma wordMultiSlotPOVM_step2 {n m k L : ℕ}
    (F : HermitianMat (QubitVec n) ℂ) (R_pos : Fin m → HermitianMat (QubitVec n) ℂ)
    (lam : ℝ) (b : Fin m → Fin (4 * k)) (g : QubitVec m)
    (M_comp M_ideal : POVM (Fin L → SlotOutcome m k) (QubitVec n))
    {ε_tail : ℝ} (ih : ∀ σ : MState (QubitVec n), tvDist (M_comp.measure σ) (M_ideal.measure σ) ≤ ε_tail)
    (ρ : MState (QubitVec n)) :
    let U_i := unitaryEvol (hashedSlotHam F R_pos lam b g) 1
    tvDist
      ((jointSlotPOVM M_comp).measure (mstateConj U_i (unitaryEvol_unitary _ 1)
        (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ρ)))
      ((jointSlotPOVM M_ideal).measure (mstateConj U_i (unitaryEvol_unitary _ 1)
        (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ρ))) ≤ ε_tail := by
  intro U_i
  let P_ic := (jointSlotPOVM M_comp).measure (mstateConj U_i (unitaryEvol_unitary _ 1)
    (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ρ))
  let P_ii := (jointSlotPOVM M_ideal).measure (mstateConj U_i (unitaryEvol_unitary _ 1)
    (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ρ))
  change tvDist P_ic P_ii ≤ ε_tail
  unfold tvDist
  rw [Fintype.sum_prod_type]
  have hper_o : ∀ o : QubitVec (4 * k),
      (1 / 2 : ℝ) * ∑ tail : Fin L → SlotOutcome m k, |(P_ic (o, tail) : ℝ) - (P_ii (o, tail) : ℝ)| ≤
        Complex.re ((slotKraus F R_pos lam b g o * ρ.m * (slotKraus F R_pos lam b g o)ᴴ).trace) * ε_tail := by
    intro o
    let K := slotKraus F R_pos lam b g o
    let σ_mat := K * ρ.m * Kᴴ
    have hσ_psd : σ_mat.PosSemidef := (HermitianMat.zero_le_iff.mp ρ.nonneg).mul_mul_conjTranspose_same K
    have hσ_tr_nn : 0 ≤ Complex.re σ_mat.trace := by
      have := hσ_psd.trace_nonneg; rw [Complex.nonneg_iff] at this; exact this.1
    by_cases htr0 : Complex.re σ_mat.trace = 0
    · have hσ_zero : σ_mat = 0 := by
        have htrC : σ_mat.trace = 0 := Complex.ext htr0 (by
          have := hσ_psd.trace_nonneg; rw [Complex.nonneg_iff] at this; exact this.2.symm)
        exact (Matrix.PosSemidef.trace_eq_zero_iff hσ_psd).mp htrC
      have h0 : ∀ tail, (P_ic (o, tail) : ℝ) = 0 ∧ (P_ii (o, tail) : ℝ) = 0 := fun tail => by
        dsimp only [P_ic, P_ii]
        rw [jointSlotPOVM_measure_eq, jointSlotPOVM_measure_eq, generalSlotKraus_eq_slotKraus]
        change Complex.re ((M_comp.mats tail).mat * σ_mat).trace = 0 ∧
          Complex.re ((M_ideal.mats tail).mat * σ_mat).trace = 0
        rw [hσ_zero]
        simp only [Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re, and_self]
      simp only [h0, sub_self, abs_zero, Finset.sum_const_zero, mul_zero]
      change 0 ≤ Complex.re σ_mat.trace * ε_tail
      rw [htr0, zero_mul]
    · have htr_pos : 0 < Complex.re σ_mat.trace := lt_of_le_of_ne hσ_tr_nn (Ne.symm htr0)
      let p_o : ℝ := Complex.re σ_mat.trace
      have hp_ne : p_o ≠ 0 := htr_pos.ne'
      let ρ_o : MState (QubitVec n) :=
        { M := (⟨(p_o⁻¹ : ℝ) • σ_mat, by
            rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
              star_trivial, hσ_psd.isHermitian.eq]⟩ : HermitianMat (QubitVec n) ℂ)
          nonneg := by
            refine HermitianMat.zero_le_iff.mpr ?_
            exact hσ_psd.smul (inv_nonneg.mpr htr_pos.le)
          tr := by
            change Complex.re ((p_o⁻¹ : ℝ) • σ_mat).trace = 1
            rw [Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero]
            exact inv_mul_cancel₀ hp_ne }
      have hscale : ∀ (M_t : POVM (Fin L → SlotOutcome m k) (QubitVec n)) (tail : Fin L → SlotOutcome m k),
          (((jointSlotPOVM M_t).measure (mstateConj U_i (unitaryEvol_unitary _ 1)
            (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ρ))) (o, tail) : ℝ) =
          p_o * ((M_t.measure ρ_o) tail : ℝ) := fun M_t tail => by
        rw [jointSlotPOVM_measure_eq, generalSlotKraus_eq_slotKraus]
        change Complex.re ((M_t.mats tail).mat * σ_mat).trace =
          p_o * Complex.re ((M_t.mats tail).mat * ((p_o⁻¹ : ℝ) • σ_mat)).trace
        rw [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← mul_assoc p_o,
          mul_inv_cancel₀ hp_ne, one_mul]
      have hdiff : ∀ tail, |(P_ic (o, tail) : ℝ) - (P_ii (o, tail) : ℝ)| =
          p_o * |((M_comp.measure ρ_o) tail : ℝ) - ((M_ideal.measure ρ_o) tail : ℝ)| := fun tail => by
        dsimp only [P_ic, P_ii]
        rw [hscale M_comp tail, hscale M_ideal tail, ← mul_sub, abs_mul, abs_of_pos htr_pos]
      simp_rw [hdiff, ← Finset.mul_sum]
      have hrew : (1 / 2 : ℝ) * (p_o * ∑ tail, |((M_comp.measure ρ_o) tail : ℝ) - ((M_ideal.measure ρ_o) tail : ℝ)|) =
          p_o * tvDist (M_comp.measure ρ_o) (M_ideal.measure ρ_o) := by unfold tvDist; ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left (ih ρ_o) htr_pos.le
  have hsum_tr : ∑ o : QubitVec (4 * k),
      Complex.re ((slotKraus F R_pos lam b g o * ρ.m * (slotKraus F R_pos lam b g o)ᴴ).trace) = 1 := by
    have hcyc : ∀ o : QubitVec (4 * k),
        (slotKraus F R_pos lam b g o * ρ.m * (slotKraus F R_pos lam b g o)ᴴ).trace =
        ((slotKraus F R_pos lam b g o)ᴴ * slotKraus F R_pos lam b g o * ρ.m).trace := fun o => by
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    simp_rw [hcyc, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul]
    have hcomp : ∑ o : QubitVec (4 * k), (slotKraus F R_pos lam b g o)ᴴ * slotKraus F R_pos lam b g o = 1 := by
      simp_rw [← generalSlotKraus_eq_slotKraus]
      exact sum_generalSlotKraus_complete _ (unitaryEvol_unitary _ 1)
    rw [hcomp, Matrix.one_mul]; exact ρ.tr
  calc (1 / 2 : ℝ) * ∑ o : QubitVec (4 * k), ∑ tail : Fin L → SlotOutcome m k, |(P_ic (o, tail) : ℝ) - (P_ii (o, tail) : ℝ)|
      = ∑ o : QubitVec (4 * k), (1 / 2 : ℝ) * ∑ tail : Fin L → SlotOutcome m k, |(P_ic (o, tail) : ℝ) - (P_ii (o, tail) : ℝ)| := by
        rw [Finset.mul_sum]
    _ ≤ ∑ o : QubitVec (4 * k), Complex.re ((slotKraus F R_pos lam b g o * ρ.m * (slotKraus F R_pos lam b g o)ᴴ).trace) * ε_tail :=
        Finset.sum_le_sum fun o _ => hper_o o
    _ = ε_tail := by rw [← Finset.sum_mul, hsum_tr, one_mul]

/-- Cyclicity helper for one-step Kraus trace factorization. -/
private lemma trace_kraus_step_eq {d : Type} [Fintype d] [DecidableEq d]
    (w₀ wt : ℂ) (K₀ Kt R : Matrix d d ℂ) :
    ((w₀ * wt) • (K₀ᴴ * Ktᴴ * (Kt * K₀)) * R).trace =
      w₀ * ((wt • (Ktᴴ * Kt)) * (K₀ * R * K₀ᴴ)).trace := by
  have hcyc : (K₀ᴴ * Ktᴴ * (Kt * K₀) * R).trace = (Ktᴴ * Kt * (K₀ * R * K₀ᴴ)).trace := by
    have h1 : K₀ᴴ * Ktᴴ * (Kt * K₀) * R = K₀ᴴ * (Ktᴴ * Kt * K₀ * R) := by simp only [Matrix.mul_assoc]
    have h2 : Ktᴴ * Kt * K₀ * R * K₀ᴴ = Ktᴴ * Kt * (K₀ * R * K₀ᴴ) := by simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm, h2]
  rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
    hcyc, mul_assoc]

/-- **Generic Inductive TV Bound for `wordMultiSlotPOVM` (`L` slots):**
    Works for ANY deterministic `slotWord` family whose single-slot Born-rule TV error is `≤ α_slot`. -/
theorem wordMultiSlotPOVM_tvDist_le {n m k : ℕ} (hk : 1 ≤ k)
    (F : HermitianMat (QubitVec n) ℂ) (P_pos : Fin m → PauliString n) (lam : ℝ)
    (slotWord : (Fin m → Fin (4 * k)) → QubitVec m → List (CliffordTGate (4 * k + n)))
    {α_slot : ℝ}
    (hslot : ∀ (b : Fin m → Fin (4 * k)) (g : QubitVec m)
      (Y : Type) [Fintype Y] (M_out : POVM Y (QubitVec (4 * k) × QubitVec n))
      (ρ : MState (QubitVec (4 * k) × QubitVec n)),
      tvDist
        (M_out.measure (mstateConj (unsplitUnitary (evalCliffordTWord (slotWord b g)))
          (unsplitUnitary_mem_unitary (evalCliffordTWord_mem_unitary _)) ρ))
        (M_out.measure (mstateConj (unitaryEvol (hashedSlotHam F (fun i => singleTestOp (P_pos i)) lam b g) 1)
          (unitaryEvol_unitary _ 1) ρ)) ≤ α_slot)
    (p_bits : ℕ) :
    ∀ (L : ℕ) (ρ : MState (QubitVec n)),
      tvDist ((wordMultiSlotPOVM hk slotWord p_bits L).measure ρ)
             ((multiSlotPOVM F (fun i => singleTestOp (P_pos i)) lam hk L).measure ρ) ≤
        (L : ℝ) * (α_slot + 2 * (m : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ))) := by
  intro L
  induction L with
  | zero =>
      intro ρ
      unfold tvDist
      have h1 : ∀ traj : Fin 0 → SlotOutcome m k,
          (((wordMultiSlotPOVM hk slotWord p_bits 0).measure ρ) traj : ℝ) -
          (((multiSlotPOVM F (fun i => singleTestOp (P_pos i)) lam hk 0).measure ρ) traj : ℝ) = 0 := fun traj => by
        have huniq : Unique (Fin 0 → SlotOutcome m k) := inferInstance
        have hA : (((wordMultiSlotPOVM hk slotWord p_bits 0).measure ρ) traj : ℝ) = 1 := by
          have hn := ((wordMultiSlotPOVM hk slotWord p_bits 0).measure ρ).normalized
          rw [Fintype.sum_unique] at hn; rwa [Subsingleton.elim traj default]
        have hB : (((multiSlotPOVM F (fun i => singleTestOp (P_pos i)) lam hk 0).measure ρ) traj : ℝ) = 1 := by
          have hn := ((multiSlotPOVM F (fun i => singleTestOp (P_pos i)) lam hk 0).measure ρ).normalized
          rw [Fintype.sum_unique] at hn; rwa [Subsingleton.elim traj default]
        linarith
      simp [h1]
  | succ L ih =>
      intro ρ
      let M_comp := wordMultiSlotPOVM hk slotWord p_bits L
      let M_ideal := multiSlotPOVM F (fun i => singleTestOp (P_pos i)) lam hk L
      let R_pos : Fin m → HermitianMat (QubitVec n) ℂ := fun i => singleTestOp (P_pos i)
      let eCons : (SlotOutcome m k × (Fin L → SlotOutcome m k)) ≃ (Fin (L + 1) → SlotOutcome m k) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun f => (f 0, Fin.tail f)
          left_inv := fun ⟨_, _⟩ => Prod.ext rfl (funext fun _ => rfl)
          right_inv := fun f => Fin.cons_self_tail f }
      let U_c : (Fin m → Fin (4 * k)) → QubitVec m → Matrix (QubitVec (4 * k) × QubitVec n) (QubitVec (4 * k) × QubitVec n) ℂ :=
        fun b g => unsplitUnitary (evalCliffordTWord (slotWord b g))
      let U_i : (Fin m → Fin (4 * k)) → QubitVec m → Matrix (QubitVec (4 * k) × QubitVec n) (QubitVec (4 * k) × QubitVec n) ℂ :=
        fun b g => unitaryEvol (hashedSlotHam F R_pos lam b g) 1
      have hmeas_c : ∀ (s₀ : SlotOutcome m k) (tail : Fin L → SlotOutcome m k),
          (((wordMultiSlotPOVM hk slotWord p_bits (L + 1)).measure ρ) (Fin.cons s₀ tail) : ℝ) =
            ((4 * k : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹ * compiledExtraCoinProb k s₀.1 s₀.2.2.1 p_bits s₀.2.2.2 *
              (((jointSlotPOVM M_comp).measure (mstateConj (U_c s₀.1 s₀.2.1)
                (unsplitUnitary_mem_unitary (evalCliffordTWord_mem_unitary _))
                (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ρ))) (s₀.2.2.1, tail) : ℝ) := fun s₀ tail => by
        rw [jointSlotPOVM_measure_eq]
        change Complex.re (((compiledTrajWeight p_bits (Fin.cons s₀ tail) : ℂ) •
          ((wordTrajKraus slotWord (L + 1) (Fin.cons s₀ tail))ᴴ *
           wordTrajKraus slotWord (L + 1) (Fin.cons s₀ tail))) * ρ.m).trace = _
        have hw_eq : compiledTrajWeight p_bits (Fin.cons s₀ tail) =
            (((4 * k : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹ * compiledExtraCoinProb k s₀.1 s₀.2.2.1 p_bits s₀.2.2.2) *
              compiledTrajWeight p_bits tail := by
          unfold compiledTrajWeight; rw [Fin.prod_univ_succ]; rfl
        rw [hw_eq, wordTrajKraus_cons, Matrix.conjTranspose_mul, Complex.ofReal_mul, trace_kraus_step_eq]
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; rfl
      have hmeas_i : ∀ (s₀ : SlotOutcome m k) (tail : Fin L → SlotOutcome m k),
          (((multiSlotPOVM F R_pos lam hk (L + 1)).measure ρ) (Fin.cons s₀ tail) : ℝ) =
            ((4 * k : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹ * extraCoinProb k s₀.1 s₀.2.2.1 s₀.2.2.2 *
              (((jointSlotPOVM M_ideal).measure (mstateConj (U_i s₀.1 s₀.2.1)
                (unitaryEvol_unitary _ 1)
                (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ρ))) (s₀.2.2.1, tail) : ℝ) := fun s₀ tail => by
        rw [jointSlotPOVM_measure_eq, generalSlotKraus_eq_slotKraus]
        change Complex.re (((trajWeight (Fin.cons s₀ tail) : ℂ) •
          ((trajKraus F R_pos lam (L + 1) (Fin.cons s₀ tail))ᴴ *
           trajKraus F R_pos lam (L + 1) (Fin.cons s₀ tail))) * ρ.m).trace = _
        have hw_eq : trajWeight (Fin.cons s₀ tail) =
            (((4 * k : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹ * extraCoinProb k s₀.1 s₀.2.2.1 s₀.2.2.2) *
              trajWeight tail := by
          unfold trajWeight; rw [Fin.prod_univ_succ]; rfl
        rw [hw_eq, trajKraus_cons, Matrix.conjTranspose_mul, Complex.ofReal_mul, trace_kraus_step_eq]
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; rfl
      have hper_bg : ∀ (b : Fin m → Fin (4 * k)) (g : QubitVec m),
          (1 / 2 : ℝ) * ∑ o : QubitVec (4 * k), ∑ ξ : QubitVec m, ∑ tail : Fin L → SlotOutcome m k,
            |compiledExtraCoinProb k b o p_bits ξ *
                (((jointSlotPOVM M_comp).measure (mstateConj (U_c b g)
                  (unsplitUnitary_mem_unitary (evalCliffordTWord_mem_unitary _))
                  (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ρ))) (o, tail) : ℝ) -
             extraCoinProb k b o ξ *
                (((jointSlotPOVM M_ideal).measure (mstateConj (U_i b g)
                  (unitaryEvol_unitary _ 1)
                  (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ρ))) (o, tail) : ℝ)| ≤
            ((L + 1 : ℕ) : ℝ) * (α_slot + 2 * (m : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ))) := by
        intro b g
        let P_cc := (jointSlotPOVM M_comp).measure (mstateConj (U_c b g)
          (unsplitUnitary_mem_unitary (evalCliffordTWord_mem_unitary _))
          (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ρ))
        let P_ic := (jointSlotPOVM M_comp).measure (mstateConj (U_i b g)
          (unitaryEvol_unitary _ 1)
          (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ρ))
        let P_ii := (jointSlotPOVM M_ideal).measure (mstateConj (U_i b g)
          (unitaryEvol_unitary _ 1)
          (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ρ))
        have hstep1 : tvDist P_cc P_ic ≤ α_slot :=
          hslot b g _ (jointSlotPOVM M_comp) (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ρ)
        have hstep2 : tvDist P_ic P_ii ≤ (L : ℝ) * (α_slot + 2 * (m : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ))) :=
          wordMultiSlotPOVM_step2 F R_pos lam b g M_comp M_ideal ih ρ
        have hjoint : tvDist P_cc P_ii ≤ α_slot + (L : ℝ) * (α_slot + 2 * (m : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ))) :=
          (tvDist_triangle P_cc P_ic P_ii).trans (add_le_add hstep1 hstep2)
        have htri_term : ∀ (o : QubitVec (4 * k)) (ξ : QubitVec m) (tail : Fin L → SlotOutcome m k),
            |compiledExtraCoinProb k b o p_bits ξ * (P_cc (o, tail) : ℝ) -
             extraCoinProb k b o ξ * (P_ii (o, tail) : ℝ)| ≤
            |compiledExtraCoinProb k b o p_bits ξ - extraCoinProb k b o ξ| * (P_cc (o, tail) : ℝ) +
            extraCoinProb k b o ξ * |(P_cc (o, tail) : ℝ) - (P_ii (o, tail) : ℝ)| := fun o ξ tail => by
          have hsp : compiledExtraCoinProb k b o p_bits ξ * (P_cc (o, tail) : ℝ) -
              extraCoinProb k b o ξ * (P_ii (o, tail) : ℝ) =
              (compiledExtraCoinProb k b o p_bits ξ - extraCoinProb k b o ξ) * (P_cc (o, tail) : ℝ) +
              extraCoinProb k b o ξ * ((P_cc (o, tail) : ℝ) - (P_ii (o, tail) : ℝ)) := by ring
          rw [hsp]
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_mul, abs_of_nonneg (prob_nonneg P_cc (o, tail)),
            abs_of_nonneg (extraCoinProb_nonneg k b o ξ)]
        have hpartA : (1 / 2 : ℝ) * ∑ o : QubitVec (4 * k), ∑ ξ : QubitVec m, ∑ tail : Fin L → SlotOutcome m k,
            |compiledExtraCoinProb k b o p_bits ξ - extraCoinProb k b o ξ| * (P_cc (o, tail) : ℝ) ≤
            2 * (m : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)) := by
          have hinnerA : ∀ o : QubitVec (4 * k),
              (1 / 2 : ℝ) * ∑ ξ : QubitVec m, ∑ tail : Fin L → SlotOutcome m k,
                |compiledExtraCoinProb k b o p_bits ξ - extraCoinProb k b o ξ| * (P_cc (o, tail) : ℝ) ≤
              (2 * (m : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ))) * ∑ tail : Fin L → SlotOutcome m k, (P_cc (o, tail) : ℝ) := fun o => by
            have hfact : ∑ ξ : QubitVec m, ∑ tail : Fin L → SlotOutcome m k,
                |compiledExtraCoinProb k b o p_bits ξ - extraCoinProb k b o ξ| * (P_cc (o, tail) : ℝ) =
              (∑ ξ : QubitVec m, |compiledExtraCoinProb k b o p_bits ξ - extraCoinProb k b o ξ|) *
                (∑ tail : Fin L → SlotOutcome m k, (P_cc (o, tail) : ℝ)) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ξ _ => by rw [Finset.mul_sum]
            rw [hfact, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right (compiledExtraCoinProb_l1_le k b o p_bits)
              (Finset.sum_nonneg fun tail _ => prob_nonneg P_cc (o, tail))
          calc (1 / 2 : ℝ) * ∑ o : QubitVec (4 * k), ∑ ξ : QubitVec m, ∑ tail : Fin L → SlotOutcome m k,
                |compiledExtraCoinProb k b o p_bits ξ - extraCoinProb k b o ξ| * (P_cc (o, tail) : ℝ)
              = ∑ o : QubitVec (4 * k), (1 / 2 : ℝ) * ∑ ξ : QubitVec m, ∑ tail : Fin L → SlotOutcome m k,
                  |compiledExtraCoinProb k b o p_bits ξ - extraCoinProb k b o ξ| * (P_cc (o, tail) : ℝ) := by
                rw [Finset.mul_sum]
            _ ≤ ∑ o : QubitVec (4 * k), (2 * (m : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ))) *
                  ∑ tail : Fin L → SlotOutcome m k, (P_cc (o, tail) : ℝ) :=
                Finset.sum_le_sum fun o _ => hinnerA o
            _ = (2 * (m : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ))) * ∑ p : QubitVec (4 * k) × (Fin L → SlotOutcome m k), (P_cc p : ℝ) := by
                rw [← Finset.mul_sum, Fintype.sum_prod_type]
            _ = 2 * (m : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)) := by rw [P_cc.normalized, mul_one]
        have hpartB : (1 / 2 : ℝ) * ∑ o : QubitVec (4 * k), ∑ ξ : QubitVec m, ∑ tail : Fin L → SlotOutcome m k,
            extraCoinProb k b o ξ * |(P_cc (o, tail) : ℝ) - (P_ii (o, tail) : ℝ)| = tvDist P_cc P_ii := by
          unfold tvDist; rw [Fintype.sum_prod_type]; congr 1
          refine Finset.sum_congr rfl fun o _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun tail _ => ?_
          rw [← Finset.sum_mul, extraCoinProb_sum, one_mul]
        calc (1 / 2 : ℝ) * ∑ o : QubitVec (4 * k), ∑ ξ : QubitVec m, ∑ tail : Fin L → SlotOutcome m k,
              |compiledExtraCoinProb k b o p_bits ξ * (P_cc (o, tail) : ℝ) -
               extraCoinProb k b o ξ * (P_ii (o, tail) : ℝ)|
            ≤ (1 / 2 : ℝ) * ∑ o : QubitVec (4 * k), ∑ ξ : QubitVec m, ∑ tail : Fin L → SlotOutcome m k,
                (|compiledExtraCoinProb k b o p_bits ξ - extraCoinProb k b o ξ| * (P_cc (o, tail) : ℝ) +
                 extraCoinProb k b o ξ * |(P_cc (o, tail) : ℝ) - (P_ii (o, tail) : ℝ)|) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun o _ => Finset.sum_le_sum fun ξ _ =>
                Finset.sum_le_sum fun tail _ => htri_term o ξ tail) (by norm_num)
          _ = ((1 / 2 : ℝ) * ∑ o : QubitVec (4 * k), ∑ ξ : QubitVec m, ∑ tail : Fin L → SlotOutcome m k,
                  |compiledExtraCoinProb k b o p_bits ξ - extraCoinProb k b o ξ| * (P_cc (o, tail) : ℝ)) +
              ((1 / 2 : ℝ) * ∑ o : QubitVec (4 * k), ∑ ξ : QubitVec m, ∑ tail : Fin L → SlotOutcome m k,
                  extraCoinProb k b o ξ * |(P_cc (o, tail) : ℝ) - (P_ii (o, tail) : ℝ)|) := by
              simp_rw [Finset.sum_add_distrib]; ring
          _ ≤ 2 * (m : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)) +
                (α_slot + (L : ℝ) * (α_slot + 2 * (m : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)))) := by
              rw [hpartB]; exact add_le_add hpartA hjoint
          _ = ((L + 1 : ℕ) : ℝ) * (α_slot + 2 * (m : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ))) := by push_cast; ring
      unfold tvDist
      rw [← Equiv.sum_comp eCons, Fintype.sum_prod_type]
      let eSlot : ((Fin m → Fin (4 * k)) × QubitVec m × QubitVec (4 * k) × QubitVec m) ≃ SlotOutcome m k := Equiv.refl _
      have hreidx : ∑ s₀ : SlotOutcome m k, ∑ tail : Fin L → SlotOutcome m k,
            |(((wordMultiSlotPOVM hk slotWord p_bits (L + 1)).measure ρ) (Fin.cons s₀ tail) : ℝ) -
             (((multiSlotPOVM F R_pos lam hk (L + 1)).measure ρ) (Fin.cons s₀ tail) : ℝ)| =
          ∑ b : Fin m → Fin (4 * k), ∑ g : QubitVec m, ∑ o : QubitVec (4 * k), ∑ ξ : QubitVec m,
            ∑ tail : Fin L → SlotOutcome m k,
            (((4 * k : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹) *
              |compiledExtraCoinProb k b o p_bits ξ *
                  (((jointSlotPOVM M_comp).measure (mstateConj (U_c b g)
                    (unsplitUnitary_mem_unitary (evalCliffordTWord_mem_unitary _))
                    (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ρ))) (o, tail) : ℝ) -
               extraCoinProb k b o ξ *
                  (((jointSlotPOVM M_ideal).measure (mstateConj (U_i b g)
                    (unitaryEvol_unitary _ 1)
                    (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ρ))) (o, tail) : ℝ)| := by
        rw [← Equiv.sum_comp eSlot]
        simp_rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun g _ =>
          Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun tail _ => ?_
        dsimp only [eSlot, Equiv.refl_apply]
        rw [hmeas_c (b, g, o, ξ) tail, hmeas_i (b, g, o, ξ) tail]
        have hsub : ((4 * k : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹ * compiledExtraCoinProb k b o p_bits ξ *
              (((jointSlotPOVM M_comp).measure (mstateConj (U_c b g)
                (unsplitUnitary_mem_unitary (evalCliffordTWord_mem_unitary _))
                (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ρ))) (o, tail) : ℝ) -
            ((4 * k : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹ * extraCoinProb k b o ξ *
              (((jointSlotPOVM M_ideal).measure (mstateConj (U_i b g)
                (unitaryEvol_unitary _ 1)
                (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ρ))) (o, tail) : ℝ) =
            (((4 * k : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹) *
              (compiledExtraCoinProb k b o p_bits ξ *
                (((jointSlotPOVM M_comp).measure (mstateConj (U_c b g)
                  (unsplitUnitary_mem_unitary (evalCliffordTWord_mem_unitary _))
                  (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ρ))) (o, tail) : ℝ) -
               extraCoinProb k b o ξ *
                (((jointSlotPOVM M_ideal).measure (mstateConj (U_i b g)
                  (unitaryEvol_unitary _ 1)
                  (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ρ))) (o, tail) : ℝ)) := by ring
        rw [hsub, abs_mul, abs_of_nonneg (by positivity)]
      dsimp only [eCons, Equiv.coe_fn_mk]
      change (1 / 2 : ℝ) * ∑ s₀, ∑ tail,
        |(((wordMultiSlotPOVM hk slotWord p_bits (L + 1)).measure ρ) (Fin.cons s₀ tail) : ℝ) -
         (((multiSlotPOVM F R_pos lam hk (L + 1)).measure ρ) (Fin.cons s₀ tail) : ℝ)| ≤ _
      rw [hreidx, Finset.mul_sum]
      calc ∑ b : Fin m → Fin (4 * k), (1 / 2 : ℝ) * ∑ g : QubitVec m, ∑ o : QubitVec (4 * k), ∑ ξ : QubitVec m,
              ∑ tail : Fin L → SlotOutcome m k, (((4 * k : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹) * _
          = ∑ b : Fin m → Fin (4 * k), ∑ g : QubitVec m, (((4 * k : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹) *
              ((1 / 2 : ℝ) * ∑ o : QubitVec (4 * k), ∑ ξ : QubitVec m, ∑ tail : Fin L → SlotOutcome m k, _) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ => ?_
            simp_rw [← Finset.mul_sum]; ring
        _ ≤ ∑ _b : Fin m → Fin (4 * k), ∑ _g : QubitVec m, (((4 * k : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹) *
              (((L + 1 : ℕ) : ℝ) * (α_slot + 2 * (m : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)))) :=
            Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun g _ =>
              mul_le_mul_of_nonneg_left (hper_bg b g) (by positivity)
        _ = ((L + 1 : ℕ) : ℝ) * (α_slot + 2 * (m : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ))) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
            have h4k_r : (4 * (k : ℝ)) ^ m ≠ 0 := by positivity
            have h2_r : (2 : ℝ) ^ m ≠ 0 := by positivity
            have hcard : (((4 * k) ^ m : ℕ) : ℝ) * (((2 ^ m : ℕ) : ℝ) * (((4 * k : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹)) = 1 := by
              push_cast; field_simp [h4k_r, h2_r]
            calc (((4 * k) ^ m : ℕ) : ℝ) * ((((2 ^ m : ℕ) : ℝ)) * ((((4 * k : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹) *
                    (((L + 1 : ℕ) : ℝ) * (α_slot + 2 * (m : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ))))))
                = ((((4 * k) ^ m : ℕ) : ℝ) * (((2 ^ m : ℕ) : ℝ) * (((4 * k : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹))) *
                    (((L + 1 : ℕ) : ℝ) * (α_slot + 2 * (m : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)))) := by ring
              _ = _ := by rw [hcard, one_mul]

/-- **100% Deterministic `L`-slot CountSketch `POVM` (`detMultiSlotPOVM`, ZERO `.choose`!):**
    Instantiates `wordMultiSlotPOVM` with `detSlotWord synth`. -/
noncomputable def detMultiSlotPOVM (synth : UniformFiniteSynth1) {n m k s_F : ℕ} (hk : 1 ≤ k)
    (Q_F : Fin s_F → PauliString n) (c_F : Fin s_F → RatPair)
    (P_pos : Fin m → PauliString n) (lam : RatPair) (R_trot p_sk p_bits L : ℕ) :
    POVM (Fin L → SlotOutcome m k) (QubitVec n) :=
  wordMultiSlotPOVM hk (detSlotWord synth Q_F c_F P_pos lam R_trot p_sk) p_bits L

theorem detMultiSlotPOVM_tvDist_le (synth : UniformFiniteSynth1) {n m k s_F : ℕ} (hk : 1 ≤ k)
    (Q_F : Fin s_F → PauliString n) (c_F : Fin s_F → RatPair)
    (P_pos : Fin m → PauliString n) (lam : RatPair) (R_trot p_sk p_bits L : ℕ)
    (hR : 1 ≤ R_trot) (hp : 1 ≤ p_sk) {α_slot : ℝ}
    (hD2 : ((∑ r : Fin s_F, |(c_F r).toReal|) + |lam.toReal| * (m : ℝ) / 2) ^ 2 / (2 * (R_trot : ℝ)) ≤ α_slot / 2)
    (hsyn : (R_trot : ℝ) * ((s_F + m : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_sk : ℝ)) ≤ α_slot / 2)
    (ρ : MState (QubitVec n)) :
    tvDist ((detMultiSlotPOVM synth hk Q_F c_F P_pos lam R_trot p_sk p_bits L).measure ρ)
           ((multiSlotPOVM (∑ r : Fin s_F, (c_F r).toReal • pauliHerm (Q_F r))
             (fun i => singleTestOp (P_pos i)) lam.toReal hk L).measure ρ) ≤
      (L : ℝ) * (α_slot + 2 * (m : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ))) :=
  wordMultiSlotPOVM_tvDist_le hk _ P_pos lam.toReal _
    (fun b g Y _ M_out ρ' => (detSlotWord_spec synth Q_F c_F P_pos lam R_trot p_sk hR hp hD2 hsyn b g).2 Y M_out ρ')
    p_bits L ρ

/-! ### 2B. Physical Data-First Reset-Slot Clifford+T Circuit & Exact Kraus Equivalence -/

/-- Wire permutation placing `n` data qubits at `0 .. n-1` and `4*k` reset ancillas at `n .. n+4*k-1`
    (matching `batchAncEquiv 1 n (4 * k)` in `StructuralCostModel.lean`). -/
def dataFirstSlotPerm (n k : ℕ) : Fin (4 * k + n) ≃ Fin (n + 4 * k) where
  toFun j := if h : j.val < 4 * k then ⟨n + j.val, by omega⟩ else ⟨j.val - 4 * k, by omega⟩
  invFun j := if h : j.val < n then ⟨4 * k + j.val, by omega⟩ else ⟨j.val - n, by omega⟩
  left_inv j := by
    apply Fin.ext
    by_cases h : j.val < 4 * k
    · simp only [dite_eq_left h]; have h2 : ¬ (n + j.val < n) := by omega
      simp only [dite_eq_right h2]; omega
    · simp only [dite_eq_right h]; have h2 : j.val - 4 * k < n := by omega
      simp only [dite_eq_left h2]; omega
  right_inv j := by
    apply Fin.ext
    by_cases h : j.val < n
    · simp only [dite_eq_left h]; have h2 : ¬ (4 * k + j.val < 4 * k) := by omega
      simp only [dite_eq_right h2]; omega
    · simp only [dite_eq_right h]; have h2 : j.val - n < 4 * k := by omega
      simp only [dite_eq_left h2]; omega

/-- Reindex a single `CliffordTGate q₁` along a wire bijection `π : Fin q₁ ≃ Fin q₂`. -/
def reindexCliffordTGate {q₁ q₂ : ℕ} (π : Fin q₁ ≃ Fin q₂) : CliffordTGate q₁ → CliffordTGate q₂
  | .H i => .H (π i)
  | .T i => .T (π i)
  | .Tdag i => .Tdag (π i)
  | .CNOT c t hne => .CNOT (π c) (π t) (fun h => hne (π.injective h))

/-- Reindex a `List (CliffordTGate q₁)` along a wire bijection `π : Fin q₁ ≃ Fin q₂`. -/
def reindexCliffordTWord {q₁ q₂ : ℕ} (π : Fin q₁ ≃ Fin q₂) (w : List (CliffordTGate q₁)) :
    List (CliffordTGate q₂) :=
  w.map (reindexCliffordTGate π)

lemma reindexCliffordTWord_length {q₁ q₂ : ℕ} (π : Fin q₁ ≃ Fin q₂) (w : List (CliffordTGate q₁)) :
    (reindexCliffordTWord π w).length = w.length :=
  List.length_map _

/-- Induced basis-state equivalence `QubitVec q₁ ≃ QubitVec q₂` for wire permutation `π`. -/
def qubitVecPermEquiv {q₁ q₂ : ℕ} (π : Fin q₁ ≃ Fin q₂) : QubitVec q₁ ≃ QubitVec q₂ where
  toFun x j := x (π.symm j)
  invFun y i := y (π i)
  left_inv x := funext fun i => by simp
  right_inv y := funext fun j => by simp

lemma evalCliffordTGate_reindex {q₁ q₂ : ℕ} (π : Fin q₁ ≃ Fin q₂) (g : CliffordTGate q₁)
    (x y : QubitVec q₁) :
    evalCliffordTGate (reindexCliffordTGate π g) (qubitVecPermEquiv π x) (qubitVecPermEquiv π y) =
      evalCliffordTGate g x y := by
  have hsingle_iff : ∀ i : Fin q₁,
      (∀ j : Fin q₂, j ≠ π i → x (π.symm j) = y (π.symm j)) ↔ (∀ j : Fin q₁, j ≠ i → x j = y j) := fun i => by
    constructor
    · intro h j hj; simpa using h (π j) (fun heq => hj (π.injective heq))
    · intro h j hj; exact h (π.symm j) (fun heq => hj (by rw [← heq, Equiv.apply_symm_apply]))
  cases g with
  | H i =>
      simp only [reindexCliffordTGate, evalCliffordTGate, liftSingleQubitGate,
        qubitVecPermEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply, hsingle_iff i]
  | T i =>
      simp only [reindexCliffordTGate, evalCliffordTGate, liftSingleQubitGate,
        qubitVecPermEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply, hsingle_iff i]
  | Tdag i =>
      simp only [reindexCliffordTGate, evalCliffordTGate, liftSingleQubitGate,
        qubitVecPermEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply, hsingle_iff i]
  | CNOT c t hne =>
      simp only [reindexCliffordTGate, evalCliffordTGate, cnotQubitGate,
        qubitVecPermEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply, hsingle_iff t]

lemma evalCliffordTWord_reindex {q₁ q₂ : ℕ} (π : Fin q₁ ≃ Fin q₂) (w : List (CliffordTGate q₁)) :
    ∀ (x y : QubitVec q₁),
      evalCliffordTWord (reindexCliffordTWord π w) (qubitVecPermEquiv π x) (qubitVecPermEquiv π y) =
        evalCliffordTWord w x y := by
  induction w with
  | nil =>
      intro x y
      simp only [reindexCliffordTWord, List.map_nil, evalCliffordTWord, Matrix.one_apply]
      have hiff : qubitVecPermEquiv π x = qubitVecPermEquiv π y ↔ x = y :=
        ⟨fun h => (qubitVecPermEquiv π).injective h, fun h => congrArg _ h⟩
      simp only [hiff]
  | cons g gs ih =>
      intro x y
      have hcons : reindexCliffordTWord π (g :: gs) = reindexCliffordTGate π g :: reindexCliffordTWord π gs := rfl
      rw [hcons, evalCliffordTWord, evalCliffordTWord, Matrix.mul_apply, Matrix.mul_apply]
      rw [← Equiv.sum_comp (qubitVecPermEquiv π)]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [evalCliffordTGate_reindex, ih]

/-- Ancilla `H^{⊗ q_anc}` preparation word acting on wires `n .. n + q_anc - 1` (`q_anc` gates). -/
def ancillaHWord (n : ℕ) : (q_anc : ℕ) → (m : ℕ) → m ≤ q_anc → List (CliffordTGate (n + q_anc))
  | _, 0, _ => []
  | q_anc, m + 1, hm =>
      CliffordTGate.H ⟨n + m, by omega⟩ :: ancillaHWord n q_anc m (Nat.le_of_succ_le hm)

lemma ancillaHWord_length (n q_anc : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ q_anc), (ancillaHWord n q_anc m hm).length = m
  | 0, _ => rfl
  | m + 1, hm => by simp [ancillaHWord, ancillaHWord_length n q_anc m (Nat.le_of_succ_le hm)]

/-- Ancilla `Y`-basis (`H · T† · T† = H · S†`) or `X`-basis (`H`) rotation word on wires
    `n .. n + 4*k - 1` mapping `binMeasKet k o` directly to `|o⟩` (`≤ 12 * k` gates). -/
def detSlotBinMeasWordAux (n k : ℕ) : (m : ℕ) → m ≤ 4 * k → List (CliffordTGate (n + 4 * k))
  | 0, _ => []
  | m + 1, hm =>
      let wire : Fin (n + 4 * k) := ⟨n + m, by omega⟩
      let gates : List (CliffordTGate (n + 4 * k)) :=
        if m < 3 * k then [.H wire, .Tdag wire, .Tdag wire] else [.H wire]
      gates ++ detSlotBinMeasWordAux n k m (Nat.le_of_succ_le hm)

def detSlotBinMeasWord (n k : ℕ) : List (CliffordTGate (n + 4 * k)) :=
  detSlotBinMeasWordAux n k (4 * k) le_rfl

lemma detSlotBinMeasWordAux_length_le (n k : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ 4 * k), (detSlotBinMeasWordAux n k m hm).length ≤ 3 * m
  | 0, _ => by simp [detSlotBinMeasWordAux]
  | m + 1, hm => by
      simp only [detSlotBinMeasWordAux, List.length_append]
      have ih := detSlotBinMeasWordAux_length_le n k m (Nat.le_of_succ_le hm)
      split_ifs <;> simp <;> omega

lemma detSlotBinMeasWord_length_le (n k : ℕ) :
    (detSlotBinMeasWord n k).length ≤ 12 * k := by
  have h := detSlotBinMeasWordAux_length_le n k (4 * k) le_rfl
  unfold detSlotBinMeasWord; omega

/-- Helper: `liftSingleQubitGate` preserves single-qubit matrix multiplication. -/
private lemma liftSingleQubitGate_mul' {q : ℕ} (i : Fin q) (A B : Matrix Qubit Qubit ℂ) :
    liftSingleQubitGate i A * liftSingleQubitGate i B = liftSingleQubitGate i (A * B) := by
  ext x y
  simp only [Matrix.mul_apply, liftSingleQubitGate]
  by_cases hxy : ∀ j : Fin q, j ≠ i → x j = y j
  · rw [ite_eq_left hxy]
    let f : Qubit → QubitVec q := fun a => Function.update x i a
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.image f Finset.univ))]
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun a _ => ?_
        have h1 : ∀ j : Fin q, j ≠ i → x j = f a j := fun j hj => by simp [f, hj]
        have h2 : ∀ j : Fin q, j ≠ i → f a j = y j := fun j hj => by simp [f, hj, hxy j hj]
        rw [ite_eq_left h1, ite_eq_left h2]; simp [f]
      · intro a _ b _ hab
        have h0 := congrFun hab i; simpa [f] using h0
    · intro z _ hz
      by_cases h1 : ∀ j : Fin q, j ≠ i → x j = z j
      · exfalso; apply hz; refine Finset.mem_image.mpr ⟨z i, Finset.mem_univ _, ?_⟩
        funext j; by_cases hj : j = i
        · subst hj; simp [f]
        · simp [f, hj, (h1 j hj).symm]
      · rw [ite_eq_right h1, zero_mul]
  · rw [ite_eq_right hxy]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : ∀ j : Fin q, j ≠ i → x j = z j
    · have h2 : ¬ ∀ j : Fin q, j ≠ i → z j = y j := fun h => hxy fun j hj => (h1 j hj).trans (h j hj)
      rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

/-- Helper: single-qubit `H` on `|0⟩` gives `1 / √2` on both basis states. -/
private lemma hadamard1Mat_apply_zero (a : Qubit) :
    hadamard1Mat a 0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
  fin_cases a <;> simp [hadamard1Mat, one_div]

/-- Helper: `(T† * T†) = diag(1, -i)` so `(H * T† * T†) b a = star (ketY1 b a)` (exact `Y`-basis readout). -/
private lemma hTdagTdag_apply_eq_star_ketY1 (b a : Qubit) :
    (hadamard1Mat * tDagGate1Mat * tDagGate1Mat) b a = star (ketY1 b a) := by
  have hexp : Complex.exp (-(Complex.I * Real.pi) / 4) * Complex.exp (-(Complex.I * Real.pi) / 4) = -Complex.I := by
    rw [← Complex.exp_add]
    have harg : -(Complex.I * ↑Real.pi) / 4 + -(Complex.I * ↑Real.pi) / 4 = -(↑Real.pi / 2 * Complex.I) := by ring
    rw [harg, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  have hTT : tDagGate1Mat * tDagGate1Mat = Matrix.diagonal ![1, -Complex.I] := by
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [tDagGate1Mat, Matrix.mul_apply, Fin.sum_univ_two]
    exact hexp
  rw [Matrix.mul_assoc, hTT]
  fin_cases b <;> fin_cases a <;>
    simp [hadamard1Mat, ketY1, Matrix.mul_apply, Fin.sum_univ_two, one_div] <;> ring

/-- Helper: single-qubit `H b a = star (ketX1 b a)` (exact `X`-basis readout). -/
private lemma hadamard1Mat_apply_eq_star_ketX1 (b a : Qubit) :
    hadamard1Mat b a = star (ketX1 b a) := by
  fin_cases b <;> fin_cases a <;>
    simp [hadamard1Mat, ketX1, one_div]

/-- Matrix entry of `ancillaHWord n q_anc m hm` on any basis states `(x, y)` agrees with the
    product of `hadamard1Mat (x (n + i)) (y (n + i))` for `i < m` and identity elsewhere. -/
private lemma evalCliffordTWord_ancillaHWord (n q_anc : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ q_anc) (x y : QubitVec (n + q_anc)),
      evalCliffordTWord (ancillaHWord n q_anc m hm) x y =
        if ∀ j : Fin (n + q_anc), (j.val < n ∨ n + m ≤ j.val) → x j = y j then
          ∏ i : Fin m, hadamard1Mat (x ⟨n + i.val, by omega⟩) (y ⟨n + i.val, by omega⟩)
        else 0 := by
  intro m
  induction m with
  | zero =>
      intro hm x y
      simp only [ancillaHWord, evalCliffordTWord, Matrix.one_apply, Finset.univ_eq_empty,
        Finset.prod_empty]
      have hiff : (∀ j : Fin (n + q_anc), (j.val < n ∨ n + 0 ≤ j.val) → x j = y j) ↔ x = y := by
        constructor
        · intro h; funext j; exact h j (by omega)
        · intro h j _; rw [h]
      simp only [hiff]
  | succ m ih =>
      intro hm x y
      simp only [ancillaHWord, evalCliffordTWord, evalCliffordTGate, Matrix.mul_apply]
      let idx : Fin (n + q_anc) := ⟨n + m, by omega⟩
      let z₀ : QubitVec (n + q_anc) := Function.update x idx (y idx)
      have hsingle : ∀ z : Fin (n + q_anc) → Qubit,
          liftSingleQubitGate idx hadamard1Mat x z * evalCliffordTWord (ancillaHWord n q_anc m (Nat.le_of_succ_le hm)) z y =
            if z = z₀ then
              liftSingleQubitGate idx hadamard1Mat x z₀ *
                evalCliffordTWord (ancillaHWord n q_anc m (Nat.le_of_succ_le hm)) z₀ y
            else 0 := fun z => by
        by_cases hz : z = z₀
        · subst hz; simp
        · simp only [hz, ↓reduceIte]
          by_cases h1 : ∀ j : Fin (n + q_anc), j ≠ idx → x j = z j
          · have h2 : z idx ≠ y idx := by
              intro heq; apply hz; funext j
              by_cases hj : j = idx
              · subst hj; simp [z₀, heq]
              · simp [z₀, hj, (h1 j hj).symm]
            have h3 : ¬ ∀ j : Fin (n + q_anc), (j.val < n ∨ n + m ≤ j.val) → z j = y j := fun h =>
              h2 (h idx (Or.inr (by dsimp only [idx]; omega)))
            rw [ih (Nat.le_of_succ_le hm) z y]; simp [h3]
          · simp [liftSingleQubitGate, h1]
      rw [Finset.sum_congr rfl fun z _ => hsingle z, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      have hleft : liftSingleQubitGate idx hadamard1Mat x z₀ = hadamard1Mat (x idx) (y idx) := by
        have hupd : ∀ j : Fin (n + q_anc), j ≠ idx → x j = z₀ j := fun j hj => by simp [z₀, hj]
        simp only [liftSingleQubitGate]
        rw [ite_eq_left hupd]; simp [z₀]
      rw [hleft, ih (Nat.le_of_succ_le hm) z₀ y]
      have hiff : (∀ j : Fin (n + q_anc), (j.val < n ∨ n + m ≤ j.val) → z₀ j = y j) ↔
          (∀ j : Fin (n + q_anc), (j.val < n ∨ n + (m + 1) ≤ j.val) → x j = y j) := by
        constructor
        · intro h j hj
          have hne : j ≠ idx := fun heq => by rw [heq] at hj; dsimp only [idx] at hj; omega
          have hzj := h j (by omega)
          simpa [z₀, hne] using hzj
        · intro h j hj
          by_cases hji : j = idx
          · subst hji; simp [z₀]
          · have hlt : j.val < n ∨ n + (m + 1) ≤ j.val := by
              have hval : j.val ≠ n + m := fun hv => hji (Fin.ext hv)
              omega
            simpa [z₀, hji] using h j hlt
      by_cases hc : ∀ j : Fin (n + q_anc), (j.val < n ∨ n + (m + 1) ≤ j.val) → x j = y j
      · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc, Fin.prod_univ_castSucc, mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        have hne : (⟨n + i.val, by omega⟩ : Fin (n + q_anc)) ≠ idx := fun h => by
          have := congrArg Fin.val h; dsimp only [idx] at this; omega
        simp [z₀, hne]
      · rw [ite_eq_right (fun h => hc (hiff.mp h)), ite_eq_right hc, mul_zero]

/-- Matrix entry of `detSlotBinMeasWordAux n k m hm` matches the exact tensor product of
    `star (ketY1)` on wires `n .. n + 3*k - 1` and `star (ketX1)` on `n + 3*k .. n + 4*k - 1`. -/
private lemma evalCliffordTWord_detSlotBinMeasWordAux (n k : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ 4 * k) (x y : QubitVec (n + 4 * k)),
      evalCliffordTWord (detSlotBinMeasWordAux n k m hm) x y =
        if ∀ j : Fin (n + 4 * k), (j.val < n ∨ n + m ≤ j.val) → x j = y j then
          ∏ i : Fin m,
            if i.val < 3 * k then star (ketY1 (x ⟨n + i.val, by omega⟩) (y ⟨n + i.val, by omega⟩))
            else star (ketX1 (x ⟨n + i.val, by omega⟩) (y ⟨n + i.val, by omega⟩))
        else 0 := by
  intro m
  induction m with
  | zero =>
      intro hm x y
      simp only [detSlotBinMeasWordAux, evalCliffordTWord, Matrix.one_apply, Finset.univ_eq_empty,
        Finset.prod_empty]
      have hiff : (∀ j : Fin (n + 4 * k), (j.val < n ∨ n + 0 ≤ j.val) → x j = y j) ↔ x = y := by
        constructor
        · intro h; funext j; exact h j (by omega)
        · intro h j _; rw [h]
      simp only [hiff]
  | succ m ih =>
      intro hm x y
      simp only [detSlotBinMeasWordAux, evalCliffordTWord_append, Matrix.mul_apply]
      let idx : Fin (n + 4 * k) := ⟨n + m, by omega⟩
      let G1 : Matrix Qubit Qubit ℂ := if m < 3 * k then hadamard1Mat * tDagGate1Mat * tDagGate1Mat else hadamard1Mat
      have hG_eval : evalCliffordTWord (if m < 3 * k then [.H idx, .Tdag idx, .Tdag idx] else [.H idx]) =
          liftSingleQubitGate idx G1 := by
        dsimp only [G1]
        split_ifs
        · simp only [evalCliffordTWord, evalCliffordTGate, Matrix.mul_one, ← Matrix.mul_assoc,
            liftSingleQubitGate_mul']
        · simp only [evalCliffordTWord, evalCliffordTGate, Matrix.mul_one]
      rw [hG_eval]
      let z₀ : QubitVec (n + 4 * k) := Function.update x idx (y idx)
      have hsingle : ∀ z : Fin (n + 4 * k) → Qubit,
          liftSingleQubitGate idx G1 x z * evalCliffordTWord (detSlotBinMeasWordAux n k m (Nat.le_of_succ_le hm)) z y =
            if z = z₀ then
              liftSingleQubitGate idx G1 x z₀ *
                evalCliffordTWord (detSlotBinMeasWordAux n k m (Nat.le_of_succ_le hm)) z₀ y
            else 0 := fun z => by
        by_cases hz : z = z₀
        · subst hz; simp
        · simp only [hz, ↓reduceIte]
          by_cases h1 : ∀ j : Fin (n + 4 * k), j ≠ idx → x j = z j
          · have h2 : z idx ≠ y idx := by
              intro heq; apply hz; funext j
              by_cases hj : j = idx
              · subst hj; simp [z₀, heq]
              · simp [z₀, hj, (h1 j hj).symm]
            have h3 : ¬ ∀ j : Fin (n + 4 * k), (j.val < n ∨ n + m ≤ j.val) → z j = y j := fun h =>
              h2 (h idx (Or.inr (by dsimp only [idx]; omega)))
            rw [ih (Nat.le_of_succ_le hm) z y]; simp [h3]
          · simp [liftSingleQubitGate, h1]
      rw [Finset.sum_congr rfl fun z _ => hsingle z, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      have hleft : liftSingleQubitGate idx G1 x z₀ =
          if m < 3 * k then star (ketY1 (x idx) (y idx)) else star (ketX1 (x idx) (y idx)) := by
        have hupd : ∀ j : Fin (n + 4 * k), j ≠ idx → x j = z₀ j := fun j hj => by simp [z₀, hj]
        simp only [liftSingleQubitGate]
        rw [ite_eq_left hupd]
        simp only [z₀, Function.update_self, G1]
        split_ifs
        · exact hTdagTdag_apply_eq_star_ketY1 _ _
        · exact hadamard1Mat_apply_eq_star_ketX1 _ _
      rw [hleft, ih (Nat.le_of_succ_le hm) z₀ y]
      have hiff : (∀ j : Fin (n + 4 * k), (j.val < n ∨ n + m ≤ j.val) → z₀ j = y j) ↔
          (∀ j : Fin (n + 4 * k), (j.val < n ∨ n + (m + 1) ≤ j.val) → x j = y j) := by
        constructor
        · intro h j hj
          have hne : j ≠ idx := fun heq => by rw [heq] at hj; dsimp only [idx] at hj; omega
          simpa [z₀, hne] using h j (by omega)
        · intro h j hj
          by_cases hji : j = idx
          · subst hji; simp [z₀]
          · have hlt : j.val < n ∨ n + (m + 1) ≤ j.val := by
              have hval : j.val ≠ n + m := fun hv => hji (Fin.ext hv)
              omega
            simpa [z₀, hji] using h j hlt
      by_cases hc : ∀ j : Fin (n + 4 * k), (j.val < n ∨ n + (m + 1) ≤ j.val) → x j = y j
      · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc, Fin.prod_univ_castSucc, mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        have hne : (⟨n + i.val, by omega⟩ : Fin (n + 4 * k)) ≠ idx := fun h => by
          have := congrArg Fin.val h; dsimp only [idx] at this; omega
        simp [z₀, hne]
      · rw [ite_eq_right (fun h => hc (hiff.mp h)), ite_eq_right hc, mul_zero]

/-- **Complete Physical Reset-Slot Clifford+T Circuit on `n + 4*k ≤ 2*n` Live Qubits:**
    Prepares `|0^{4k}⟩ ↦ |+^{4k}⟩` on ancillas `n .. n + 4*k - 1`, applies the reindexed
    `detSlotWord`, and rotates ancillas from the `Y`/`X` CountSketch basis to the computational
    basis so a pure computational-basis ancilla measurement + reset implements the **exact**
    Kraus operator `generalSlotKraus (unsplitUnitary (evalCliffordTWord (detSlotWord ...))) o`! -/
def detPhysicalSlotWord (synth : UniformFiniteSynth1) {n m k s_F : ℕ}
    (Q_F : Fin s_F → PauliString n) (c_F : Fin s_F → RatPair)
    (P_pos : Fin m → PauliString n) (lam : RatPair) (R_trot p_sk : ℕ)
    (b : Fin m → Fin (4 * k)) (g : QubitVec m) : List (CliffordTGate (n + 4 * k)) :=
  detSlotBinMeasWord n k ++
    reindexCliffordTWord (dataFirstSlotPerm n k) (detSlotWord synth Q_F c_F P_pos lam R_trot p_sk b g) ++
    ancillaHWord n (4 * k) (4 * k) le_rfl

lemma detPhysicalSlotWord_length_le (synth : UniformFiniteSynth1) {n m k s_F : ℕ}
    (Q_F : Fin s_F → PauliString n) (c_F : Fin s_F → RatPair)
    (P_pos : Fin m → PauliString n) (lam : RatPair) (R_trot p_sk : ℕ)
    (hR : 1 ≤ R_trot) (hp : 1 ≤ p_sk)
    (b : Fin m → Fin (4 * k)) (g : QubitVec m) :
    (detPhysicalSlotWord synth Q_F c_F P_pos lam R_trot p_sk b g).length ≤
      16 * k + R_trot * (s_F + m) * (8 * (4 * k + n) + synth.gateCount p_sk) := by
  unfold detPhysicalSlotWord detSlotWord
  rw [List.length_append, List.length_append, reindexCliffordTWord_length,
    ancillaHWord_length]
  have h1 := detSlotBinMeasWord_length_le n k
  have h2 := detPauliPulseWord_length_le synth (detSlotPauli Q_F P_pos b)
    (detSlotCoeffRat c_F lam g) R_trot p_sk hR hp
  omega

/-- Physical computational-basis ancilla-measurement Kraus operator on `QubitVec n` when
    preparing `|0^{q_anc}⟩` on wires `n .. n + q_anc - 1`, applying `U`, and reading `o : QubitVec q_anc`. -/
def compResetAncillaKraus (n q_anc : ℕ)
    (U : Matrix (QubitVec (n + q_anc)) (QubitVec (n + q_anc)) ℂ)
    (o : QubitVec q_anc) : Matrix (QubitVec n) (QubitVec n) ℂ :=
  Matrix.of fun x y =>
    U (Fin.append x o) (Fin.append y (fun _ => 0))

/-- **Exact Reset-Slot Kraus Equality (`detPhysicalSlotKraus_eq_generalSlotKraus`):**
    Measuring the `4*k` ancillas of `detPhysicalSlotWord` in the computational basis after
    preparing `|0^{4k}⟩` produces the **EXACT** Kraus operator `generalSlotKraus` of `detSlotWord`! -/
theorem detPhysicalSlotKraus_eq_generalSlotKraus (synth : UniformFiniteSynth1) {n m k s_F : ℕ}
    (Q_F : Fin s_F → PauliString n) (c_F : Fin s_F → RatPair)
    (P_pos : Fin m → PauliString n) (lam : RatPair) (R_trot p_sk : ℕ)
    (b : Fin m → Fin (4 * k)) (g : QubitVec m) (o : QubitVec (4 * k)) :
    compResetAncillaKraus n (4 * k)
      (evalCliffordTWord (detPhysicalSlotWord synth Q_F c_F P_pos lam R_trot p_sk b g)) o =
    generalSlotKraus (unsplitUnitary (evalCliffordTWord (detSlotWord synth Q_F c_F P_pos lam R_trot p_sk b g))) o := by
  set w := detSlotWord synth Q_F c_F P_pos lam R_trot p_sk b g
  set π := dataFirstSlotPerm n k
  ext x y
  simp only [compResetAncillaKraus, detPhysicalSlotWord, evalCliffordTWord_append, Matrix.of_apply,
    Matrix.mul_apply, generalSlotKraus, unsplitUnitary, Matrix.submatrix_apply]
  have hperm_app : ∀ (d : QubitVec n) (a : QubitVec (4 * k)),
      qubitVecPermEquiv π ((splitQubitEquiv (4 * k) n).symm (a, d)) = Fin.append d a := fun d a => by
    funext j
    by_cases hj : j.val < n
    · have hj' : j = Fin.castAdd (4 * k) ⟨j.val, hj⟩ := Fin.ext rfl
      have hpinv : π.symm j = ⟨4 * k + j.val, by omega⟩ := by
        dsimp only [π, dataFirstSlotPerm]; exact dite_eq_left hj
      change (splitQubitEquiv (4 * k) n).symm (a, d) (π.symm j) = Fin.append d a j
      rw [hpinv]; conv_rhs => rw [hj', Fin.append_left]
      have hsub : (⟨4 * k + j.val, by omega⟩ : Fin (4 * k + n)) = Fin.natAdd (4 * k) ⟨j.val, hj⟩ := Fin.ext rfl
      simp only [splitQubitEquiv, Equiv.coe_fn_symm_mk]
      rw [hsub, Fin.append_right]
    · have hj' : j = Fin.natAdd n ⟨j.val - n, by omega⟩ := Fin.ext (by dsimp; omega)
      have hpinv : π.symm j = ⟨j.val - n, by omega⟩ := by
        dsimp only [π, dataFirstSlotPerm]; exact dite_eq_right hj
      change (splitQubitEquiv (4 * k) n).symm (a, d) (π.symm j) = Fin.append d a j
      rw [hpinv]; conv_rhs => rw [hj', Fin.append_right]
      have hsub : (⟨j.val - n, by omega⟩ : Fin (4 * k + n)) = Fin.castAdd n ⟨j.val - n, by omega⟩ := Fin.ext rfl
      simp only [splitQubitEquiv, Equiv.coe_fn_symm_mk]
      rw [hsub, Fin.append_left]
  -- Rewrite sum over `QubitVec (n + 4*k)` using `Fin.append` equivalence `(QubitVec n × QubitVec (4*k))`
  let eApp : (QubitVec n × QubitVec (4 * k)) ≃ QubitVec (n + 4 * k) :=
    { toFun := fun p => Fin.append p.1 p.2
      invFun := fun z => (fun j => z (Fin.castAdd (4 * k) j), fun i => z (Fin.natAdd n i))
      left_inv := fun ⟨d, a⟩ => Prod.ext (funext fun j => by simp) (funext fun i => by simp)
      right_inv := fun z => funext fun j => by
        by_cases hj : j.val < n
        · have hj' : j = Fin.castAdd (4 * k) ⟨j.val, hj⟩ := Fin.ext rfl
          change Fin.append (fun j => z (Fin.castAdd (4 * k) j)) (fun i => z (Fin.natAdd n i)) j = z j
          rw [hj', Fin.append_left]
        · have hj' : j = Fin.natAdd n ⟨j.val - n, by omega⟩ := Fin.ext (by dsimp; omega)
          change Fin.append (fun j => z (Fin.castAdd (4 * k) j)) (fun i => z (Fin.natAdd n i)) j = z j
          rw [hj', Fin.append_right] }
  rw [← Equiv.sum_comp eApp, Fintype.sum_prod_type]
  have hright : ∀ (d₂ : QubitVec n) (a₂ : QubitVec (4 * k)),
      evalCliffordTWord (ancillaHWord n (4 * k) (4 * k) le_rfl) (Fin.append d₂ a₂) (Fin.append y (fun _ => 0)) =
        if d₂ = y then (ketPlusAll (4 * k)).vec a₂ else 0 := fun d₂ a₂ => by
    rw [evalCliffordTWord_ancillaHWord]
    have hiff : (∀ j : Fin (n + 4 * k), (j.val < n ∨ n + 4 * k ≤ j.val) → Fin.append d₂ a₂ j = Fin.append y (fun _ => 0) j) ↔
        d₂ = y := by
      constructor
      · intro h; funext j
        have h1 := h (Fin.castAdd (4 * k) j) (Or.inl j.isLt)
        simpa [Fin.append_left] using h1
      · intro h j hj; subst h
        have hjn : j.val < n := by omega
        have hj' : j = Fin.castAdd (4 * k) ⟨j.val, hjn⟩ := Fin.ext rfl
        rw [hj', Fin.append_left, Fin.append_left]
    by_cases hdy : d₂ = y
    · rw [ite_eq_left (hiff.mpr hdy), ite_eq_left hdy]
      have hket : (ketPlusAll (4 * k)).vec a₂ = ∏ i : Fin (4 * k), ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
        simp [ketPlusAll, one_div]
      rw [hket]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hi : (⟨n + i.val, by omega⟩ : Fin (n + 4 * k)) = Fin.natAdd n i := Fin.ext rfl
      rw [hi, Fin.append_right, Fin.append_right, hadamard1Mat_apply_zero]
    · rw [ite_eq_right (fun h => hdy (hiff.mp h)), ite_eq_right hdy]
  have hcol_d₂ : ∀ a₂ : QubitVec (4 * k),
      (∑ d₂ : QubitVec n,
        (∑ z₁ : Fin (n + 4 * k) → Qubit,
          evalCliffordTWord (detSlotBinMeasWord n k) (Fin.append x o) z₁ *
            evalCliffordTWord (reindexCliffordTWord π w) z₁ (Fin.append d₂ a₂)) *
        evalCliffordTWord (ancillaHWord n (4 * k) (4 * k) le_rfl) (Fin.append d₂ a₂) (Fin.append y (fun _ => 0))) =
      (∑ z₁ : Fin (n + 4 * k) → Qubit,
        evalCliffordTWord (detSlotBinMeasWord n k) (Fin.append x o) z₁ *
          evalCliffordTWord (reindexCliffordTWord π w) z₁ (Fin.append y a₂)) * (ketPlusAll (4 * k)).vec a₂ := fun a₂ => by
    have hterm : ∀ d₂ : QubitVec n,
        (∑ z₁ : Fin (n + 4 * k) → Qubit,
          evalCliffordTWord (detSlotBinMeasWord n k) (Fin.append x o) z₁ *
            evalCliffordTWord (reindexCliffordTWord π w) z₁ (Fin.append d₂ a₂)) *
        evalCliffordTWord (ancillaHWord n (4 * k) (4 * k) le_rfl) (Fin.append d₂ a₂) (Fin.append y (fun _ => 0)) =
        if d₂ = y then
          (∑ z₁ : Fin (n + 4 * k) → Qubit,
            evalCliffordTWord (detSlotBinMeasWord n k) (Fin.append x o) z₁ *
              evalCliffordTWord (reindexCliffordTWord π w) z₁ (Fin.append d₂ a₂)) * (ketPlusAll (4 * k)).vec a₂
        else 0 := fun d₂ => by rw [hright d₂ a₂, mul_ite, mul_zero]
    rw [Finset.sum_congr rfl fun d₂ _ => hterm d₂, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_comm]
  dsimp only [eApp, Equiv.coe_fn_mk]
  rw [Finset.sum_congr rfl fun a₂ _ => hcol_d₂ a₂]
  -- Now expand the left `detSlotBinMeasWord` product over `z₁ = Fin.append d₁ a₁`
  have hleft : ∀ a₂ : QubitVec (4 * k),
      (∑ z₁ : Fin (n + 4 * k) → Qubit,
        evalCliffordTWord (detSlotBinMeasWord n k) (Fin.append x o) z₁ *
          evalCliffordTWord (reindexCliffordTWord π w) z₁ (Fin.append y a₂)) =
      ∑ a₁ : QubitVec (4 * k),
        star (binMeasKet k o a₁) *
          evalCliffordTWord w ((splitQubitEquiv (4 * k) n).symm (a₁, x)) ((splitQubitEquiv (4 * k) n).symm (a₂, y)) := by
    intro a₂
    rw [← Equiv.sum_comp eApp, Fintype.sum_prod_type]
    have hbin : ∀ (d₁ : QubitVec n) (a₁ : QubitVec (4 * k)),
        evalCliffordTWord (detSlotBinMeasWord n k) (Fin.append x o) (Fin.append d₁ a₁) =
          if d₁ = x then star (binMeasKet k o a₁) else 0 := fun d₁ a₁ => by
      unfold detSlotBinMeasWord
      rw [evalCliffordTWord_detSlotBinMeasWordAux]
      have hiff : (∀ j : Fin (n + 4 * k), (j.val < n ∨ n + 4 * k ≤ j.val) → Fin.append x o j = Fin.append d₁ a₁ j) ↔
          d₁ = x := by
        constructor
        · intro h; funext j
          have h1 := h (Fin.castAdd (4 * k) j) (Or.inl j.isLt)
          simpa [Fin.append_left] using h1.symm
        · intro h j hj; subst h
          have hjn : j.val < n := by omega
          have hj' : j = Fin.castAdd (4 * k) ⟨j.val, hjn⟩ := Fin.ext rfl
          rw [hj', Fin.append_left, Fin.append_left]
      by_cases hdx : d₁ = x
      · rw [ite_eq_left (hiff.mpr hdx), ite_eq_left hdx]
        simp only [binMeasKet, star_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hi : (⟨n + i.val, by omega⟩ : Fin (n + 4 * k)) = Fin.natAdd n i := Fin.ext rfl
        rw [hi, Fin.append_right, Fin.append_right]
        split_ifs <;> rfl
      · rw [ite_eq_right (fun h => hdx (hiff.mp h)), ite_eq_right hdx]
    rw [Finset.sum_comm]
    dsimp only [eApp, Equiv.coe_fn_mk]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    have hterm1 : ∀ d₁ : QubitVec n,
        evalCliffordTWord (detSlotBinMeasWord n k) (Fin.append x o) (Fin.append d₁ a₁) *
          evalCliffordTWord (reindexCliffordTWord π w) (Fin.append d₁ a₁) (Fin.append y a₂) =
        if d₁ = x then
          star (binMeasKet k o a₁) *
            evalCliffordTWord (reindexCliffordTWord π w) (Fin.append d₁ a₁) (Fin.append y a₂)
        else 0 := fun d₁ => by rw [hbin d₁ a₁, ite_mul, zero_mul]
    rw [Finset.sum_congr rfl fun d₁ _ => hterm1 d₁, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    congr 1
    rw [← hperm_app x a₁, ← hperm_app y a₂, evalCliffordTWord_reindex]
  simp_rw [hleft, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a₂ _ => by ring

/-! ### 2C. Deterministic Exact-Rational Left-Slot Replay Compiler (`detBranchWord`, `detLeftSlotReplayProto`) -/

/-- Exact rational coefficients for a single branch pulse `τ * (c_F i + lam * sign(z i) / 2)`. -/
def detBranchCoeffRat {m : ℕ} (c_F : Fin m → RatPair) (lam : RatPair)
    (z : QubitVec m) (τ : RatPair) : Fin m → RatPair := fun i =>
  τ.mul ((c_F i).add (lam.mul ⟨if z i = 0 then 1 else -1, 2, by norm_num⟩))

lemma detBranchCoeffRat_toReal {m : ℕ} (c_F : Fin m → RatPair) (lam : RatPair)
    (z : QubitVec m) (τ : RatPair) (i : Fin m) :
    (detBranchCoeffRat c_F lam z τ i).toReal =
      τ.toReal * ((c_F i).toReal + lam.toReal * WUP.WeakMeasurement.qubitSign (z i) / 2) := by
  unfold detBranchCoeffRat
  rw [RatPair.toReal_mul, RatPair.toReal_add, RatPair.toReal_mul]
  unfold RatPair.toReal WUP.WeakMeasurement.qubitSign
  by_cases h0 : z i = 0
  · simp only [h0, ↓reduceIte]; push_cast; ring
  · simp only [h0, ↓reduceIte]; push_cast; ring

lemma detBranchCoeffRat_l1_le {m : ℕ} (c_F : Fin m → RatPair) (lam : RatPair)
    (z : QubitVec m) (τ : RatPair) (hτ0 : 0 ≤ τ.toReal) (hτ1 : τ.toReal ≤ 1) :
    ∑ i : Fin m, |(detBranchCoeffRat c_F lam z τ i).toReal| ≤
      (∑ i : Fin m, |(c_F i).toReal|) + |lam.toReal| * (m : ℝ) / 2 := by
  calc ∑ i : Fin m, |(detBranchCoeffRat c_F lam z τ i).toReal|
      ≤ ∑ i : Fin m, (|(c_F i).toReal| + |lam.toReal| / 2) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [detBranchCoeffRat_toReal, abs_mul, abs_of_nonneg hτ0]
        have hs : |WUP.WeakMeasurement.qubitSign (z i)| = 1 := by
          unfold WUP.WeakMeasurement.qubitSign; split_ifs <;> norm_num
        have h1 : |(c_F i).toReal + lam.toReal * WUP.WeakMeasurement.qubitSign (z i) / 2| ≤
            |(c_F i).toReal| + |lam.toReal| / 2 := by
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_div, abs_mul, hs, mul_one, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hnn : 0 ≤ |(c_F i).toReal| + |lam.toReal| / 2 := by positivity
        nlinarith
    _ = (∑ i : Fin m, |(c_F i).toReal|) + |lam.toReal| * (m : ℝ) / 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **100% Deterministic Branch Replay Clifford+T Word (`detBranchWord`, ZERO `.choose`!):** -/
def detBranchWord (synth : UniformFiniteSynth1) {n m : ℕ}
    (P_pos : Fin m → PauliString n) (c_F : Fin m → RatPair) (lam : RatPair)
    (z : QubitVec m) (τ : RatPair) (R_trot p_sk : ℕ) : List (CliffordTGate n) :=
  detPauliPulseWord synth P_pos (detBranchCoeffRat c_F lam z τ) R_trot p_sk

lemma detBranchWord_spec (synth : UniformFiniteSynth1) {n m : ℕ}
    (P_pos : Fin m → PauliString n) (c_F : Fin m → RatPair) (lam : RatPair)
    (z : QubitVec m) (τ : RatPair) (hτ0 : 0 ≤ τ.toReal) (hτ1 : τ.toReal ≤ 1)
    (R_trot p_sk : ℕ) (hR : 1 ≤ R_trot) (hp : 1 ≤ p_sk) {α_pulse : ℝ}
    (hD2 : ((∑ i : Fin m, |(c_F i).toReal|) + |lam.toReal| * (m : ℝ) / 2) ^ 2 / (2 * (R_trot : ℝ)) ≤ α_pulse / 2)
    (hsyn : (R_trot : ℝ) * (m : ℝ) * (2 : ℝ) ^ (-(p_sk : ℝ)) ≤ α_pulse / 2) :
    let F : HermitianMat (QubitVec n) ℂ := ∑ i : Fin m, (c_F i).toReal • pauliHerm (P_pos i)
    let w := detBranchWord synth P_pos c_F lam z τ R_trot p_sk
    w.length ≤ R_trot * m * (8 * n + synth.gateCount p_sk) ∧
    ∃ φ : ℝ, ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w -
      unitaryEvol (branchH F (fun i => singleTestOp (P_pos i)) lam.toReal z) τ.toReal‖ ≤ α_pulse := by
  intro F w
  have hD_le := detBranchCoeffRat_l1_le c_F lam z τ hτ0 hτ1
  have hD2' : (∑ i : Fin m, |(detBranchCoeffRat c_F lam z τ i).toReal|) ^ 2 / (2 * (R_trot : ℝ)) ≤ α_pulse / 2 := by
    refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) hD2
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => abs_nonneg _) hD_le 2
  obtain ⟨hlen, φ, herr⟩ := detPauliPulseWord_spec synth P_pos (detBranchCoeffRat c_F lam z τ)
    R_trot p_sk hR hp hD2' hsyn
  have hU_eq : unitaryEvol (∑ i : Fin m, (detBranchCoeffRat c_F lam z τ i).toReal • pauliHerm (P_pos i)) 1 =
      unitaryEvol (branchH F (fun i => singleTestOp (P_pos i)) lam.toReal z) τ.toReal := by
    unfold unitaryEvol; congr 1
    ext a b
    have hbr : (branchH F (fun i => singleTestOp (P_pos i)) lam.toReal z).mat =
        (∑ i : Fin m, ((c_F i).toReal + lam.toReal * WUP.WeakMeasurement.qubitSign (z i) / 2) • pauliHerm (P_pos i)).mat := by
      dsimp only [F]
      simp only [branchH, singleTestOp, HermitianMat.mat_add, HermitianMat.mat_finset_sum,
        HermitianMat.mat_smul, pauliHerm_mat]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ext r c
      simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, Complex.ofReal_one,
        Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
      ring
    rw [hbr, HermitianMat.mat_finset_sum, HermitianMat.mat_finset_sum]
    simp only [Matrix.smul_apply, Matrix.sum_apply, HermitianMat.mat_smul, pauliHerm_mat,
      detBranchCoeffRat_toReal, Complex.real_smul, Complex.ofReal_one, Complex.ofReal_mul,
      Finset.mul_sum, mul_one, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hU_eq] at herr
  exact ⟨hlen, φ, herr⟩

/-- **100% Deterministic Left-Slot Replay Protocol (`detLeftSlotReplayProto`, ZERO `.choose`!):**
    Applies `t` full-duration `detBranchWord` slices plus one midpoint `midpointRat p_bits q` slice
    on copy 1, then runs the exact Clifford Bell measurement `bellPOVM n` (`bellMeasWord n`). -/
noncomputable def detLeftSlotReplayProto (synth : UniformFiniteSynth1) {n m : ℕ}
    (P_pos : Fin m → PauliString n) (c_F : Fin m → RatPair) (lam : RatPair)
    (R_trot p_sk p_bits : ℕ) :
    (t : ℕ) → List (CliffordTGate n) → AdaptiveBatchProtocol (QubitVec n) (Fin n → Qubit × Qubit) 2
  | 0, w_acc =>
      let eZ : Fin (Fintype.card (QubitVec m)) ≃ QubitVec m := (Fintype.equivFin (QubitVec m)).symm
      have hcardZ : 0 < Fintype.card (QubitVec m) := Fintype.card_pos
      have hNq : 0 < 2 ^ p_bits := pow_pos (by norm_num) p_bits
      have : Nonempty (Fin (Fintype.card (QubitVec m))) := ⟨⟨0, hcardZ⟩⟩
      have : Nonempty (Fin (2 ^ p_bits)) := ⟨⟨0, hNq⟩⟩
      protoBind (protoConstRand hcardZ (unifProb (α := Fin (Fintype.card (QubitVec m))))) fun iz =>
        let z := eZ iz
        protoBind (protoConstRand hNq (unifProb (α := Fin (2 ^ p_bits)))) fun q =>
          let w_tot := detBranchWord synth P_pos c_F lam z (midpointRat p_bits q) R_trot p_sk ++ w_acc
          twoCopyStep (unitaryPullbackPOVM (evalCliffordTWord w_tot ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))
            (kronecker_mem_unitary (evalCliffordTWord_mem_unitary w_tot) (Submonoid.one_mem _))
            (bellPOVM n))
  | t + 1, w_acc =>
      let eZ : Fin (Fintype.card (QubitVec m)) ≃ QubitVec m := (Fintype.equivFin (QubitVec m)).symm
      have hcardZ : 0 < Fintype.card (QubitVec m) := Fintype.card_pos
      have : Nonempty (Fin (Fintype.card (QubitVec m))) := ⟨⟨0, hcardZ⟩⟩
      protoBind (protoConstRand hcardZ (unifProb (α := Fin (Fintype.card (QubitVec m))))) fun iz =>
        let z := eZ iz
        let w_step := detBranchWord synth P_pos c_F lam z (RatPair.ofNat 1) R_trot p_sk
        detLeftSlotReplayProto synth P_pos c_F lam R_trot p_sk p_bits t (w_step ++ w_acc)

lemma detLeftSlotReplayProto_copies (synth : UniformFiniteSynth1) {n m : ℕ}
    (P_pos : Fin m → PauliString n) (c_F : Fin m → RatPair) (lam : RatPair)
    (R_trot p_sk p_bits : ℕ) :
    ∀ (t : ℕ) (w_acc : List (CliffordTGate n))
      (τ : AdaptiveBatchProtocol.Transcript (detLeftSlotReplayProto synth P_pos c_F lam R_trot p_sk p_bits t w_acc)),
      AdaptiveBatchProtocol.transcriptCopies τ ≤ 2
  | 0, w_acc, τ => by
      dsimp only [detLeftSlotReplayProto] at τ
      refine (protoBind_transcriptCopies_le (C₁ := 0) (C₂ := 2) _ _
        (fun τ₁ => (protoConstRand_copies _ _ τ₁).le)
        (fun _ τ₂ => (protoBind_transcriptCopies_le (C₁ := 0) (C₂ := 2) _ _
          (fun τa => (protoConstRand_copies _ _ τa).le)
          (fun _ τb => (twoCopyStep_copies _ τb).le) τ₂).trans_eq (by omega)) τ).trans_eq (by omega)
  | t + 1, w_acc, τ => by
      dsimp only [detLeftSlotReplayProto] at τ
      refine (protoBind_transcriptCopies_le (C₁ := 0) (C₂ := 2) _ _
        (fun τ₁ => (protoConstRand_copies _ _ τ₁).le)
        (fun iz τ₂ => detLeftSlotReplayProto_copies synth P_pos c_F lam R_trot p_sk p_bits t _ τ₂)
        τ).trans_eq (by omega)

/-- Helper: product of two phase-accurate unitary approximations. -/
private lemma mul_unitary_phase_approx {n : ℕ} {W₁ W₂ U₁ U₂ : Matrix (QubitVec n) (QubitVec n) ℂ}
    (hW₂ : W₂ ∈ Matrix.unitaryGroup (QubitVec n) ℂ) (hU₁ : U₁ ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    {φ₁ φ₂ e₁ e₂ : ℝ}
    (h1 : ‖Complex.exp (Complex.I * (φ₁ : ℂ)) • W₁ - U₁‖ ≤ e₁)
    (h2 : ‖Complex.exp (Complex.I * (φ₂ : ℂ)) • W₂ - U₂‖ ≤ e₂) :
    ‖Complex.exp (Complex.I * ((φ₁ + φ₂ : ℝ) : ℂ)) • (W₁ * W₂) - U₁ * U₂‖ ≤ e₁ + e₂ := by
  have hph : Complex.exp (Complex.I * ((φ₁ + φ₂ : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (φ₁ : ℂ)) * Complex.exp (Complex.I * (φ₂ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hsp : Complex.exp (Complex.I * ((φ₁ + φ₂ : ℝ) : ℂ)) • (W₁ * W₂) - U₁ * U₂ =
      (Complex.exp (Complex.I * (φ₁ : ℂ)) • W₁ - U₁) * (Complex.exp (Complex.I * (φ₂ : ℂ)) • W₂) +
      U₁ * (Complex.exp (Complex.I * (φ₂ : ℂ)) • W₂ - U₂) := by
    rw [hph, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; abel
  rw [hsp]
  have hnW₂ : ‖Complex.exp (Complex.I * (φ₂ : ℂ)) • W₂‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_exp_I_mul_ofReal, one_mul]
    exact unitary_l2_opNorm_le_one hW₂
  have hnU₁ : ‖U₁‖ ≤ 1 := unitary_l2_opNorm_le_one hU₁
  calc ‖_ + _‖ ≤ ‖(Complex.exp (Complex.I * (φ₁ : ℂ)) • W₁ - U₁) * (Complex.exp (Complex.I * (φ₂ : ℂ)) • W₂)‖ +
        ‖U₁ * (Complex.exp (Complex.I * (φ₂ : ℂ)) • W₂ - U₂)‖ := norm_add_le _ _
    _ ≤ ‖Complex.exp (Complex.I * (φ₁ : ℂ)) • W₁ - U₁‖ * ‖Complex.exp (Complex.I * (φ₂ : ℂ)) • W₂‖ +
        ‖U₁‖ * ‖Complex.exp (Complex.I * (φ₂ : ℂ)) • W₂ - U₂‖ :=
        add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
    _ ≤ e₁ * 1 + 1 * e₂ := add_le_add
        (mul_le_mul h1 hnW₂ (norm_nonneg _) (le_trans (norm_nonneg _) h1))
        (mul_le_mul hnU₁ h2 (norm_nonneg _) zero_le_one)
    _ = e₁ + e₂ := by ring

/-- Base case (`t = 0`) of `detLeftSlotReplayProto_tv`. -/
private lemma detLeftSlotReplayProto_tv_zero (synth : UniformFiniteSynth1) {n m : ℕ}
    (P_pos : Fin m → PauliString n) (c_F : Fin m → RatPair) (lam : RatPair)
    (R_trot p_sk p_bits : ℕ) (hR : 1 ≤ R_trot) (hp : 1 ≤ p_sk) {α_pulse : ℝ}
    (hD2 : ((∑ i : Fin m, |(c_F i).toReal|) + |lam.toReal| * (m : ℝ) / 2) ^ 2 / (2 * (R_trot : ℝ)) ≤ α_pulse / 2)
    (hsyn : (R_trot : ℝ) * (m : ℝ) * (2 : ℝ) ^ (-(p_sk : ℝ)) ≤ α_pulse / 2)
    (w_acc : List (CliffordTGate n)) (U_acc : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU_acc : U_acc ∈ Matrix.unitaryGroup (QubitVec n) ℂ) (φ_acc err_acc : ℝ)
    (herr_acc : ‖Complex.exp (Complex.I * (φ_acc : ℂ)) • evalCliffordTWord w_acc - U_acc‖ ≤ err_acc)
    (ρ : MState (QubitVec n)) :
    let F : HermitianMat (QubitVec n) ℂ := ∑ i : Fin m, (c_F i).toReal • pauliHerm (P_pos i)
    let D_br : ℝ := (∑ i : Fin m, |(c_F i).toReal|) + |lam.toReal| * (m : ℝ) / 2
    ProtoOutTVLe id
      (detLeftSlotReplayProto synth P_pos c_F lam R_trot p_sk p_bits 0 w_acc)
      (twoCopyStep (unitaryPullbackPOVM (U_acc ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))
        (kronecker_mem_unitary hU_acc (Submonoid.one_mem _))
        (leftSlotReplayPOVM F (fun i => singleTestOp (P_pos i)) lam.toReal (bellPOVM n) 0)))
      (AdaptiveBatchProtocol.iidSupply ρ)
      (D_br * (2 : ℝ) ^ (-(p_bits : ℝ)) + ((0 + 1 : ℕ) : ℝ) * α_pulse + err_acc) := by
  intro F D_br
  have hD_branch_le : ∀ z : QubitVec m,
      ∑ i : Fin m, |(c_F i).toReal + lam.toReal * WUP.WeakMeasurement.qubitSign (z i) / 2| ≤ D_br := fun z => by
    calc ∑ i : Fin m, |(c_F i).toReal + lam.toReal * WUP.WeakMeasurement.qubitSign (z i) / 2|
        ≤ ∑ i : Fin m, (|(c_F i).toReal| + |lam.toReal| / 2) := by
          refine Finset.sum_le_sum fun i _ => (abs_add_le _ _).trans (le_of_eq ?_)
          have hs : |WUP.WeakMeasurement.qubitSign (z i)| = 1 := by
            unfold WUP.WeakMeasurement.qubitSign; split_ifs <;> norm_num
          rw [abs_div, abs_mul, hs, mul_one, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ = D_br := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; dsimp only [D_br]; ring
  refine ProtoOutTVLe.of_tvDist ?_
  let eZ : Fin (Fintype.card (QubitVec m)) ≃ QubitVec m := (Fintype.equivFin (QubitVec m)).symm
  have hcardZ : 0 < Fintype.card (QubitVec m) := Fintype.card_pos
  have hNq : 0 < 2 ^ p_bits := pow_pos (by norm_num) p_bits
  have : Nonempty (Fin (Fintype.card (QubitVec m))) := ⟨⟨0, hcardZ⟩⟩
  have : Nonempty (Fin (2 ^ p_bits)) := ⟨⟨0, hNq⟩⟩
  let Nq : ℕ := 2 ^ p_bits
  let τ_mid : Fin Nq → ℝ := fun q => ((q.val : ℝ) + 1 / 2) / (Nq : ℝ)
  let P_comp : QubitVec m → Fin Nq → ProbDistribution (Fin n → Qubit × Qubit) := fun z q =>
    let w_tot := detBranchWord synth P_pos c_F lam z (midpointRat p_bits q) R_trot p_sk ++ w_acc
    (bellPOVM n).measure (mstateConj (evalCliffordTWord w_tot ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))
      (kronecker_mem_unitary (evalCliffordTWord_mem_unitary w_tot) (Submonoid.one_mem _)) (ρ ⊗ᴹ ρ))
  let P_mid : QubitVec m → ProbDistribution (Fin n → Qubit × Qubit) := fun z =>
    ProbDistribution.mk'
      (fun y => (Nq : ℝ)⁻¹ * ∑ q : Fin Nq,
        ((bellPOVM n).measure ((mstateConj (unitaryEvol (branchH F (fun i => singleTestOp (P_pos i)) lam.toReal z) (τ_mid q))
          (unitaryEvol_unitary _ _) (mstateConj U_acc hU_acc ρ)) ⊗ᴹ ρ) y : ℝ))
      (fun y => mul_nonneg (by positivity) (Finset.sum_nonneg fun q _ => prob_nonneg _ y))
      (by
        rw [← Finset.mul_sum, Finset.sum_comm]
        have h1 : ∀ q : Fin Nq, ∑ y, ((bellPOVM n).measure
            ((mstateConj (unitaryEvol (branchH F (fun i => singleTestOp (P_pos i)) lam.toReal z) (τ_mid q))
              (unitaryEvol_unitary _ _) (mstateConj U_acc hU_acc ρ)) ⊗ᴹ ρ) y : ℝ) = 1 :=
          fun q => ((bellPOVM n).measure _).normalized
        simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        exact inv_mul_cancel₀ (by positivity))
  let P_ideal : QubitVec m → ProbDistribution (Fin n → Qubit × Qubit) := fun z =>
    (leftUnitaryIntegralPOVM (branchH F (fun i => singleTestOp (P_pos i)) lam.toReal z) (bellPOVM n)).measure
      ((mstateConj U_acc hU_acc ρ) ⊗ᴹ ρ)
  have hout_c : ∀ y : Fin n → Qubit × Qubit,
      (AdaptiveBatchProtocol.outputLaw (detLeftSlotReplayProto synth P_pos c_F lam R_trot p_sk p_bits 0 w_acc)
        (AdaptiveBatchProtocol.iidSupply ρ) y : ℝ) =
      (Fintype.card (QubitVec m) : ℝ)⁻¹ * ∑ z : QubitVec m, (Nq : ℝ)⁻¹ * ∑ q : Fin Nq, (P_comp z q y : ℝ) := by
    intro y
    classical
    rw [AdaptiveBatchProtocol.outputLaw, probMap_apply]
    dsimp only [detLeftSlotReplayProto]
    change probEvent (AdaptiveBatchProtocol.transcriptLaw _ _)
      (fun τ => AdaptiveBatchProtocol.transcriptOut τ = y) = _
    rw [protoBind_probEvent_out (E := (· = y))]
    have hinner1 : ∀ iz : Fin (Fintype.card (QubitVec m)),
        probEvent (AdaptiveBatchProtocol.transcriptLaw
            (protoBind (protoConstRand hNq (unifProb (α := Fin (2 ^ p_bits)))) fun q =>
              twoCopyStep (unitaryPullbackPOVM
                (evalCliffordTWord (detBranchWord synth P_pos c_F lam (eZ iz) (midpointRat p_bits q) R_trot p_sk ++ w_acc) ⊗ₖ 1)
                (kronecker_mem_unitary (evalCliffordTWord_mem_unitary _) (Submonoid.one_mem _)) (bellPOVM n)))
            (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => AdaptiveBatchProtocol.transcriptOut τ = y) =
        (Nq : ℝ)⁻¹ * ∑ q : Fin Nq, (P_comp (eZ iz) q y : ℝ) := fun iz => by
      rw [protoBind_probEvent_out (E := (· = y))]
      have hinner2 : ∀ q : Fin Nq,
          probEvent (AdaptiveBatchProtocol.transcriptLaw
              (twoCopyStep (unitaryPullbackPOVM
                (evalCliffordTWord (detBranchWord synth P_pos c_F lam (eZ iz) (midpointRat p_bits q) R_trot p_sk ++ w_acc) ⊗ₖ 1)
                (kronecker_mem_unitary (evalCliffordTWord_mem_unitary _) (Submonoid.one_mem _)) (bellPOVM n)))
              (AdaptiveBatchProtocol.iidSupply ρ))
            (fun τ => AdaptiveBatchProtocol.transcriptOut τ = y) =
          (P_comp (eZ iz) q y : ℝ) := fun q => by
        have h1 := congrArg (fun p => (p y : ℝ)) (twoCopyStep_outputLaw
          (unitaryPullbackPOVM
            (evalCliffordTWord (detBranchWord synth P_pos c_F lam (eZ iz) (midpointRat p_bits q) R_trot p_sk ++ w_acc) ⊗ₖ 1)
            (kronecker_mem_unitary (evalCliffordTWord_mem_unitary _) (Submonoid.one_mem _)) (bellPOVM n)) ρ)
        rw [unitaryPullbackPOVM_measure] at h1
        simpa [AdaptiveBatchProtocol.outputLaw, probMap_apply, probEvent, P_comp] using h1
      refine Eq.trans (congrArg (probExpect _) (funext fun τ₁ => hinner2 (AdaptiveBatchProtocol.transcriptOut τ₁))) ?_
      rw [probExpect_transcript_eq_output (f := fun q : Fin Nq => (P_comp (eZ iz) q y : ℝ)),
        protoConstRand_outputLaw]
      unfold probExpect unifProb
      simp only [probMk'_val, Fintype.card_fin, ← Finset.mul_sum]; rfl
    refine Eq.trans (congrArg (probExpect _) (funext fun τ₁ => hinner1 (AdaptiveBatchProtocol.transcriptOut τ₁))) ?_
    rw [probExpect_transcript_eq_output (f := fun iz : Fin (Fintype.card (QubitVec m)) =>
        (Nq : ℝ)⁻¹ * ∑ q : Fin Nq, (P_comp (eZ iz) q y : ℝ)),
      protoConstRand_outputLaw]
    unfold probExpect unifProb
    simp only [probMk'_val, Fintype.card_fin, ← Finset.mul_sum]
    exact congrArg (fun x => (Fintype.card (QubitVec m) : ℝ)⁻¹ * ((Nq : ℝ)⁻¹ * x))
      (Equiv.sum_comp eZ (fun z => ∑ q : Fin Nq, (P_comp z q y : ℝ)))
  have hout_i : ∀ y : Fin n → Qubit × Qubit,
      (AdaptiveBatchProtocol.outputLaw (twoCopyStep (unitaryPullbackPOVM (U_acc ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))
        (kronecker_mem_unitary hU_acc (Submonoid.one_mem _))
        (leftSlotReplayPOVM F (fun i => singleTestOp (P_pos i)) lam.toReal (bellPOVM n) 0)))
        (AdaptiveBatchProtocol.iidSupply ρ) y : ℝ) =
      (Fintype.card (QubitVec m) : ℝ)⁻¹ * ∑ z : QubitVec m, (P_ideal z y : ℝ) := fun y => by
    rw [twoCopyStep_outputLaw, unitaryPullbackPOVM_measure]
    have hst : mstateConj (U_acc ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))
        (kronecker_mem_unitary hU_acc (Submonoid.one_mem _)) (ρ ⊗ᴹ ρ) =
        (mstateConj U_acc hU_acc ρ) ⊗ᴹ ρ := by
      apply MState.ext_m
      change (U_acc ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ)) * (ρ.m ⊗ₖ ρ.m) *
        (U_acc ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))ᴴ = (U_acc * ρ.m * U_accᴴ) ⊗ₖ ρ.m
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    rw [hst]
    simp only [leftSlotReplayPOVM, leftReplayPOVM, convexMixPOVM_measure, unifProb,
      probMk'_val, P_ideal]
    rw [← Finset.mul_sum]
  have hper_z : ∀ z : QubitVec m,
      (1 / 2 : ℝ) * ∑ y, |(Nq : ℝ)⁻¹ * ∑ q : Fin Nq, (P_comp z q y : ℝ) - (P_ideal z y : ℝ)| ≤
        D_br * (2 : ℝ) ^ (-(p_bits : ℝ)) + α_pulse + err_acc := by
    intro z
    let P_comp_avg : ProbDistribution (Fin n → Qubit × Qubit) :=
      ProbDistribution.mk' (fun y => (Nq : ℝ)⁻¹ * ∑ q : Fin Nq, (P_comp z q y : ℝ))
        (fun y => mul_nonneg (by positivity) (Finset.sum_nonneg fun q _ => prob_nonneg _ y))
        (by
          rw [← Finset.mul_sum, Finset.sum_comm]
          simp_rw [(P_comp z _).normalized, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          exact inv_mul_cancel₀ (by positivity))
    have htri := tvDist_triangle P_comp_avg (P_mid z) (P_ideal z)
    have h1 : tvDist P_comp_avg (P_mid z) ≤ α_pulse + err_acc := by
      unfold tvDist
      have hsub : ∀ y, (P_comp_avg y : ℝ) - (P_mid z y : ℝ) =
          (Nq : ℝ)⁻¹ * ∑ q : Fin Nq, ((P_comp z q y : ℝ) -
            ((bellPOVM n).measure ((mstateConj (unitaryEvol (branchH F (fun i => singleTestOp (P_pos i)) lam.toReal z) (τ_mid q))
              (unitaryEvol_unitary _ _) (mstateConj U_acc hU_acc ρ)) ⊗ᴹ ρ) y : ℝ)) := fun y => by
        dsimp only [P_comp_avg, P_mid]; rw [probMk'_val, probMk'_val, ← mul_sub, ← Finset.sum_sub_distrib]
      simp_rw [hsub]
      have hq_bd : ∀ q : Fin Nq,
          (1 / 2 : ℝ) * ∑ y, |(P_comp z q y : ℝ) -
            ((bellPOVM n).measure ((mstateConj (unitaryEvol (branchH F (fun i => singleTestOp (P_pos i)) lam.toReal z) (τ_mid q))
              (unitaryEvol_unitary _ _) (mstateConj U_acc hU_acc ρ)) ⊗ᴹ ρ) y : ℝ)| ≤ α_pulse + err_acc := by
        intro q
        have hτ_eq : (midpointRat p_bits q).toReal = τ_mid q := midpointRat_toReal p_bits q
        have hτ0 : 0 ≤ (midpointRat p_bits q).toReal := by rw [hτ_eq]; dsimp only [τ_mid]; positivity
        have hτ1 : (midpointRat p_bits q).toReal ≤ 1 := by
          rw [hτ_eq]; dsimp only [τ_mid]
          rw [div_le_one (by positivity : (0 : ℝ) < (Nq : ℝ))]
          have hqlt : q.val + 1 ≤ Nq := q.isLt
          have hqr : ((q.val + 1 : ℕ) : ℝ) ≤ (Nq : ℝ) := by exact_mod_cast hqlt
          push_cast at hqr; linarith
        obtain ⟨_, φ_q, herr_q⟩ := detBranchWord_spec synth P_pos c_F lam z (midpointRat p_bits q)
          hτ0 hτ1 R_trot p_sk hR hp hD2 hsyn
        rw [hτ_eq] at herr_q
        have hcomp_err : ‖Complex.exp (Complex.I * ((φ_q + φ_acc : ℝ) : ℂ)) •
            evalCliffordTWord (detBranchWord synth P_pos c_F lam z (midpointRat p_bits q) R_trot p_sk ++ w_acc) -
            unitaryEvol (branchH F (fun i => singleTestOp (P_pos i)) lam.toReal z) (τ_mid q) * U_acc‖ ≤
            α_pulse + err_acc := by
          rw [evalCliffordTWord_append]
          exact mul_unitary_phase_approx (evalCliffordTWord_mem_unitary w_acc) (unitaryEvol_unitary _ _) herr_q herr_acc
        have htv_u := leftUnitary_tvDist_le_opNorm (bellPOVM n)
          (evalCliffordTWord_mem_unitary (detBranchWord synth P_pos c_F lam z (midpointRat p_bits q) R_trot p_sk ++ w_acc))
          (Submonoid.mul_mem _ (unitaryEvol_unitary (branchH F (fun i => singleTestOp (P_pos i)) lam.toReal z) (τ_mid q)) hU_acc)
          (φ_q + φ_acc) ρ ρ
        have hst_eq : mstateConj ((unitaryEvol (branchH F (fun i => singleTestOp (P_pos i)) lam.toReal z) (τ_mid q) * U_acc) ⊗ₖ
            (1 : Matrix (QubitVec n) (QubitVec n) ℂ))
            (kronecker_mem_unitary (Submonoid.mul_mem _ (unitaryEvol_unitary (branchH F (fun i => singleTestOp (P_pos i)) lam.toReal z) (τ_mid q)) hU_acc) (Submonoid.one_mem _)) (ρ ⊗ᴹ ρ) =
            (mstateConj (unitaryEvol (branchH F (fun i => singleTestOp (P_pos i)) lam.toReal z) (τ_mid q))
              (unitaryEvol_unitary (branchH F (fun i => singleTestOp (P_pos i)) lam.toReal z) (τ_mid q)) (mstateConj U_acc hU_acc ρ)) ⊗ᴹ ρ := by
          apply MState.ext_m
          change ((unitaryEvol (branchH F (fun i => singleTestOp (P_pos i)) lam.toReal z) (τ_mid q) * U_acc) ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ)) *
            (ρ.m ⊗ₖ ρ.m) *
            ((unitaryEvol (branchH F (fun i => singleTestOp (P_pos i)) lam.toReal z) (τ_mid q) * U_acc) ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))ᴴ =
            (unitaryEvol (branchH F (fun i => singleTestOp (P_pos i)) lam.toReal z) (τ_mid q) * (U_acc * ρ.m * U_accᴴ) *
              (unitaryEvol (branchH F (fun i => singleTestOp (P_pos i)) lam.toReal z) (τ_mid q))ᴴ) ⊗ₖ ρ.m
          rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
            ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
          congr 1; simp only [Matrix.mul_assoc]
        rw [hst_eq] at htv_u
        exact htv_u.trans hcomp_err
      calc (1 / 2 : ℝ) * ∑ y, |(Nq : ℝ)⁻¹ * ∑ q : Fin Nq, _|
          ≤ (1 / 2 : ℝ) * ∑ y, (Nq : ℝ)⁻¹ * ∑ q : Fin Nq, |_ - _| := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (by norm_num)
            rw [abs_mul, abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ = (Nq : ℝ)⁻¹ * ∑ q : Fin Nq, (1 / 2 : ℝ) * ∑ y, |_ - _| := by
            rw [← Finset.mul_sum, Finset.sum_comm]; simp_rw [← Finset.mul_sum]; ring
        _ ≤ (Nq : ℝ)⁻¹ * ∑ _q : Fin Nq, (α_pulse + err_acc) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => hq_bd q) (by positivity)
        _ = α_pulse + err_acc := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    have h2 : tvDist (P_mid z) (P_ideal z) ≤ D_br * (2 : ℝ) ^ (-(p_bits : ℝ)) := by
      have hbr_eq : branchH F (fun i => singleTestOp (P_pos i)) lam.toReal z =
          ∑ i : Fin m, ((c_F i).toReal + lam.toReal * WUP.WeakMeasurement.qubitSign (z i) / 2) • pauliHerm (P_pos i) := by
        apply Subtype.ext
        change (branchH F (fun i => singleTestOp (P_pos i)) lam.toReal z).mat =
          (∑ i : Fin m, ((c_F i).toReal + lam.toReal * WUP.WeakMeasurement.qubitSign (z i) / 2) • pauliHerm (P_pos i)).mat
        dsimp only [F]
        simp only [branchH, singleTestOp, HermitianMat.mat_add, HermitianMat.mat_finset_sum,
          HermitianMat.mat_smul, pauliHerm_mat]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ext r c
        simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, Complex.ofReal_one,
          Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
        ring
      have hmid := leftStopping_midpoint_tvDist_le P_pos
        (fun i => (c_F i).toReal + lam.toReal * WUP.WeakMeasurement.qubitSign (z i) / 2)
        p_bits (bellPOVM n) (mstateConj U_acc hU_acc ρ) ρ
      rw [← hbr_eq] at hmid
      exact hmid.trans (mul_le_mul_of_nonneg_right (hD_branch_le z) (by positivity))
    have htot := htri.trans (add_le_add h1 h2)
    have hrew : (1 / 2 : ℝ) * ∑ y, |(Nq : ℝ)⁻¹ * ∑ q : Fin Nq, (P_comp z q y : ℝ) - (P_ideal z y : ℝ)| =
        tvDist P_comp_avg (P_ideal z) := rfl
    rw [hrew]; linarith
  unfold tvDist
  have hsub_y : ∀ y,
      (AdaptiveBatchProtocol.outputLaw (detLeftSlotReplayProto synth P_pos c_F lam R_trot p_sk p_bits 0 w_acc)
        (AdaptiveBatchProtocol.iidSupply ρ) y : ℝ) -
      (AdaptiveBatchProtocol.outputLaw (twoCopyStep (unitaryPullbackPOVM (U_acc ⊗ₖ 1)
        (kronecker_mem_unitary hU_acc (Submonoid.one_mem _))
        (leftSlotReplayPOVM F (fun i => singleTestOp (P_pos i)) lam.toReal (bellPOVM n) 0)))
        (AdaptiveBatchProtocol.iidSupply ρ) y : ℝ) =
      (Fintype.card (QubitVec m) : ℝ)⁻¹ * ∑ z : QubitVec m,
        ((Nq : ℝ)⁻¹ * ∑ q : Fin Nq, (P_comp z q y : ℝ) - (P_ideal z y : ℝ)) := fun y => by
    rw [hout_c y, hout_i y, ← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [hsub_y]
  calc (1 / 2 : ℝ) * ∑ y, |(Fintype.card (QubitVec m) : ℝ)⁻¹ * ∑ z : QubitVec m, _|
      ≤ (1 / 2 : ℝ) * ∑ y, (Fintype.card (QubitVec m) : ℝ)⁻¹ * ∑ z : QubitVec m, |_ - _| := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (by norm_num)
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ = (Fintype.card (QubitVec m) : ℝ)⁻¹ * ∑ z : QubitVec m, (1 / 2 : ℝ) * ∑ y, |_ - _| := by
        rw [← Finset.mul_sum, Finset.sum_comm]; simp_rw [← Finset.mul_sum]; ring
    _ ≤ (Fintype.card (QubitVec m) : ℝ)⁻¹ * ∑ _z : QubitVec m, (D_br * (2 : ℝ) ^ (-(p_bits : ℝ)) + α_pulse + err_acc) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => hper_z z) (by positivity)
    _ = D_br * (2 : ℝ) ^ (-(p_bits : ℝ)) + ((0 + 1 : ℕ) : ℝ) * α_pulse + err_acc := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hcpos : (Fintype.card (QubitVec m) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        rw [← mul_assoc, inv_mul_cancel₀ hcpos, one_mul]; push_cast; ring

theorem detLeftSlotReplayProto_tv (synth : UniformFiniteSynth1) {n m : ℕ}
    (P_pos : Fin m → PauliString n) (c_F : Fin m → RatPair) (lam : RatPair)
    (R_trot p_sk p_bits : ℕ) (hR : 1 ≤ R_trot) (hp : 1 ≤ p_sk) {α_pulse : ℝ}
    (hD2 : ((∑ i : Fin m, |(c_F i).toReal|) + |lam.toReal| * (m : ℝ) / 2) ^ 2 / (2 * (R_trot : ℝ)) ≤ α_pulse / 2)
    (hsyn : (R_trot : ℝ) * (m : ℝ) * (2 : ℝ) ^ (-(p_sk : ℝ)) ≤ α_pulse / 2) :
    let F : HermitianMat (QubitVec n) ℂ := ∑ i : Fin m, (c_F i).toReal • pauliHerm (P_pos i)
    let D_br : ℝ := (∑ i : Fin m, |(c_F i).toReal|) + |lam.toReal| * (m : ℝ) / 2
    ∀ (t : ℕ) (w_acc : List (CliffordTGate n)) (U_acc : Matrix (QubitVec n) (QubitVec n) ℂ)
      (hU_acc : U_acc ∈ Matrix.unitaryGroup (QubitVec n) ℂ) (φ_acc err_acc : ℝ),
      ‖Complex.exp (Complex.I * (φ_acc : ℂ)) • evalCliffordTWord w_acc - U_acc‖ ≤ err_acc →
      ∀ (ρ : MState (QubitVec n)),
      ProtoOutTVLe id
        (detLeftSlotReplayProto synth P_pos c_F lam R_trot p_sk p_bits t w_acc)
        (twoCopyStep (unitaryPullbackPOVM (U_acc ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))
          (kronecker_mem_unitary hU_acc (Submonoid.one_mem _))
          (leftSlotReplayPOVM F (fun i => singleTestOp (P_pos i)) lam.toReal (bellPOVM n) t)))
        (AdaptiveBatchProtocol.iidSupply ρ)
        (D_br * (2 : ℝ) ^ (-(p_bits : ℝ)) + ((t + 1 : ℕ) : ℝ) * α_pulse + err_acc) := by
  intro F D_br t
  induction t with
  | zero =>
      intro w_acc U_acc hU_acc φ_acc err_acc herr_acc ρ
      exact detLeftSlotReplayProto_tv_zero synth P_pos c_F lam R_trot p_sk p_bits hR hp hD2 hsyn
        w_acc U_acc hU_acc φ_acc err_acc herr_acc ρ
  | succ t ih =>
      intro w_acc U_acc hU_acc φ_acc err_acc herr_acc ρ
      let eZ : Fin (Fintype.card (QubitVec m)) ≃ QubitVec m := (Fintype.equivFin (QubitVec m)).symm
      have hcardZ : 0 < Fintype.card (QubitVec m) := Fintype.card_pos
      have : Nonempty (Fin (Fintype.card (QubitVec m))) := ⟨⟨0, hcardZ⟩⟩
      let R_pos : Fin m → HermitianMat (QubitVec n) ℂ := fun i => singleTestOp (P_pos i)
      let P_mid := protoBind (protoConstRand (d := QubitVec n) (B := 2) hcardZ (unifProb (α := Fin (Fintype.card (QubitVec m))))) fun iz =>
        let z := eZ iz
        let U_z := unitaryEvol (branchH F R_pos lam.toReal z) 1 * U_acc
        twoCopyStep (unitaryPullbackPOVM (U_z ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))
          (kronecker_mem_unitary (Submonoid.mul_mem _ (unitaryEvol_unitary _ 1) hU_acc) (Submonoid.one_mem _))
          (leftSlotReplayPOVM F R_pos lam.toReal (bellPOVM n) t))
      have htv_mid : ProtoOutTVLe id
          (detLeftSlotReplayProto synth P_pos c_F lam R_trot p_sk p_bits (t + 1) w_acc) P_mid
          (AdaptiveBatchProtocol.iidSupply ρ)
          (D_br * (2 : ℝ) ^ (-(p_bits : ℝ)) + ((t + 1 + 1 : ℕ) : ℝ) * α_pulse + err_acc) := by
        dsimp only [detLeftSlotReplayProto, P_mid]
        refine (ProtoOutTVLe.protoBindVal (ε₁ := 0)
            (ε₂ := D_br * (2 : ℝ) ^ (-(p_bits : ℝ)) + ((t + 1 : ℕ) : ℝ) * α_pulse + (α_pulse + err_acc))
            (ProtoOutTVLe.refl _ _) fun iz => ?_).mono (by push_cast; ring_nf; exact le_rfl)
        let z := eZ iz
        have h1_r : (RatPair.ofNat 1).toReal = 1 := by simp [RatPair.toReal_ofNat]
        obtain ⟨_, φ_z, herr_z⟩ := detBranchWord_spec synth P_pos c_F lam z (RatPair.ofNat 1)
          (by rw [h1_r]; exact zero_le_one) (by rw [h1_r]) R_trot p_sk hR hp hD2 hsyn
        rw [h1_r] at herr_z
        have hstep_err : ‖Complex.exp (Complex.I * ((φ_z + φ_acc : ℝ) : ℂ)) •
            evalCliffordTWord (detBranchWord synth P_pos c_F lam z (RatPair.ofNat 1) R_trot p_sk ++ w_acc) -
            unitaryEvol (branchH F R_pos lam.toReal z) 1 * U_acc‖ ≤ α_pulse + err_acc := by
          rw [evalCliffordTWord_append]
          exact mul_unitary_phase_approx (evalCliffordTWord_mem_unitary w_acc) (unitaryEvol_unitary _ 1) herr_z herr_acc
        exact ih (detBranchWord synth P_pos c_F lam z (RatPair.ofNat 1) R_trot p_sk ++ w_acc)
          (unitaryEvol (branchH F R_pos lam.toReal z) 1 * U_acc)
          (Submonoid.mul_mem _ (unitaryEvol_unitary _ 1) hU_acc) (φ_z + φ_acc) (α_pulse + err_acc) hstep_err ρ
      have hmid_eq : AdaptiveBatchProtocol.outputLaw P_mid (AdaptiveBatchProtocol.iidSupply ρ) =
          AdaptiveBatchProtocol.outputLaw
            (twoCopyStep (unitaryPullbackPOVM (U_acc ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))
              (kronecker_mem_unitary hU_acc (Submonoid.one_mem _))
              (leftSlotReplayPOVM F R_pos lam.toReal (bellPOVM n) (t + 1))))
            (AdaptiveBatchProtocol.iidSupply ρ) := by
        ext y
        classical
        let g_z : QubitVec m → ℝ := fun z =>
          ((leftSlotReplayPOVM F R_pos lam.toReal (bellPOVM n) t).measure
            ((mstateConj (unitaryEvol (branchH F R_pos lam.toReal z) 1) (unitaryEvol_unitary _ 1)
              (mstateConj U_acc hU_acc ρ)) ⊗ᴹ ρ) y : ℝ)
        have hL : (AdaptiveBatchProtocol.outputLaw P_mid (AdaptiveBatchProtocol.iidSupply ρ) y : ℝ) =
            (Fintype.card (QubitVec m) : ℝ)⁻¹ * ∑ z : QubitVec m, g_z z := by
          rw [AdaptiveBatchProtocol.outputLaw, probMap_apply]
          dsimp only [P_mid]
          change probEvent (AdaptiveBatchProtocol.transcriptLaw _ _)
            (fun τ => AdaptiveBatchProtocol.transcriptOut τ = y) = _
          rw [protoBind_probEvent_out (E := (· = y))]
          have hin : ∀ iz : Fin (Fintype.card (QubitVec m)),
              probEvent (AdaptiveBatchProtocol.transcriptLaw
                  (twoCopyStep (unitaryPullbackPOVM ((unitaryEvol (branchH F R_pos lam.toReal (eZ iz)) 1 * U_acc) ⊗ₖ 1)
                    (kronecker_mem_unitary (Submonoid.mul_mem _ (unitaryEvol_unitary _ 1) hU_acc) (Submonoid.one_mem _))
                    (leftSlotReplayPOVM F R_pos lam.toReal (bellPOVM n) t)))
                  (AdaptiveBatchProtocol.iidSupply ρ))
                (fun τ => AdaptiveBatchProtocol.transcriptOut τ = y) =
              g_z (eZ iz) := fun iz => by
            have h1 := congrArg (fun p => (p y : ℝ)) (twoCopyStep_outputLaw
              (unitaryPullbackPOVM ((unitaryEvol (branchH F R_pos lam.toReal (eZ iz)) 1 * U_acc) ⊗ₖ 1)
                (kronecker_mem_unitary (Submonoid.mul_mem _ (unitaryEvol_unitary _ 1) hU_acc) (Submonoid.one_mem _))
                (leftSlotReplayPOVM F R_pos lam.toReal (bellPOVM n) t)) ρ)
            rw [unitaryPullbackPOVM_measure] at h1
            have hst : mstateConj ((unitaryEvol (branchH F R_pos lam.toReal (eZ iz)) 1 * U_acc) ⊗ₖ 1)
                (kronecker_mem_unitary (Submonoid.mul_mem _ (unitaryEvol_unitary _ 1) hU_acc) (Submonoid.one_mem _)) (ρ ⊗ᴹ ρ) =
                (mstateConj (unitaryEvol (branchH F R_pos lam.toReal (eZ iz)) 1) (unitaryEvol_unitary _ 1)
                  (mstateConj U_acc hU_acc ρ)) ⊗ᴹ ρ := by
              apply MState.ext_m
              change ((unitaryEvol (branchH F R_pos lam.toReal (eZ iz)) 1 * U_acc) ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ)) *
                (ρ.m ⊗ₖ ρ.m) * ((unitaryEvol (branchH F R_pos lam.toReal (eZ iz)) 1 * U_acc) ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))ᴴ =
                (unitaryEvol (branchH F R_pos lam.toReal (eZ iz)) 1 * (U_acc * ρ.m * U_accᴴ) *
                  (unitaryEvol (branchH F R_pos lam.toReal (eZ iz)) 1)ᴴ) ⊗ₖ ρ.m
              rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
                ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
              congr 1; simp only [Matrix.mul_assoc]
            rw [hst] at h1
            simpa [AdaptiveBatchProtocol.outputLaw, probMap_apply, probEvent, g_z] using h1
          refine Eq.trans (congrArg (probExpect _) (funext fun τ₁ => hin (AdaptiveBatchProtocol.transcriptOut τ₁))) ?_
          rw [probExpect_transcript_eq_output (f := fun iz : Fin (Fintype.card (QubitVec m)) => g_z (eZ iz)),
            protoConstRand_outputLaw]
          unfold probExpect unifProb
          simp only [probMk'_val, Fintype.card_fin, ← Finset.mul_sum]
          exact congrArg ((Fintype.card (QubitVec m) : ℝ)⁻¹ * ·) (Equiv.sum_comp eZ g_z)
        have hR : (AdaptiveBatchProtocol.outputLaw
            (twoCopyStep (unitaryPullbackPOVM (U_acc ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))
              (kronecker_mem_unitary hU_acc (Submonoid.one_mem _))
              (leftSlotReplayPOVM F R_pos lam.toReal (bellPOVM n) (t + 1))))
            (AdaptiveBatchProtocol.iidSupply ρ) y : ℝ) =
            (Fintype.card (QubitVec m) : ℝ)⁻¹ * ∑ z : QubitVec m, g_z z := by
          rw [twoCopyStep_outputLaw, unitaryPullbackPOVM_measure]
          have hst : mstateConj (U_acc ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))
              (kronecker_mem_unitary hU_acc (Submonoid.one_mem _)) (ρ ⊗ᴹ ρ) =
              (mstateConj U_acc hU_acc ρ) ⊗ᴹ ρ := by
            apply MState.ext_m
            change (U_acc ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ)) * (ρ.m ⊗ₖ ρ.m) *
              (U_acc ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))ᴴ = (U_acc * ρ.m * U_accᴴ) ⊗ₖ ρ.m
            rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
              ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
          rw [hst]
          simp only [leftSlotReplayPOVM, leftReducedStepPOVM, convexMixPOVM_measure, unifProb,
            probMk'_val, unitaryPullbackPOVM_measure]
          rw [← Finset.mul_sum]
          refine congrArg ((Fintype.card (QubitVec m) : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun z _ => ?_)
          have hst2 : ∀ hU2, mstateConj (unitaryEvol (branchH F R_pos lam.toReal z) 1 ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))
              hU2 ((mstateConj U_acc hU_acc ρ) ⊗ᴹ ρ) =
              (mstateConj (unitaryEvol (branchH F R_pos lam.toReal z) 1) (unitaryEvol_unitary _ 1)
                (mstateConj U_acc hU_acc ρ)) ⊗ᴹ ρ := fun hU2 => by
            apply MState.ext_m
            change (unitaryEvol (branchH F R_pos lam.toReal z) 1 ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ)) *
              ((U_acc * ρ.m * U_accᴴ) ⊗ₖ ρ.m) *
              (unitaryEvol (branchH F R_pos lam.toReal z) 1 ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))ᴴ =
              (unitaryEvol (branchH F R_pos lam.toReal z) 1 * (U_acc * ρ.m * U_accᴴ) *
                (unitaryEvol (branchH F R_pos lam.toReal z) 1)ᴴ) ⊗ₖ ρ.m
            rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
              ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
          rw [hst2]
        exact hL.trans hR.symm
      intro f hf0 hf1
      have hpeq : probExpect (AdaptiveBatchProtocol.transcriptLaw P_mid (AdaptiveBatchProtocol.iidSupply ρ))
            (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ)) =
          probExpect (AdaptiveBatchProtocol.transcriptLaw
            (twoCopyStep (unitaryPullbackPOVM (U_acc ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))
              (kronecker_mem_unitary hU_acc (Submonoid.one_mem _))
              (leftSlotReplayPOVM F R_pos lam.toReal (bellPOVM n) (t + 1))))
            (AdaptiveBatchProtocol.iidSupply ρ))
            (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ)) := by
        rw [probExpect_transcript_eq_output, probExpect_transcript_eq_output, hmid_eq]
      rw [← hpeq]
      exact htv_mid f hf0 hf1

end DeterministicMain1Pulses

/-! ## Section 3: Exact-Rational Saved Circuits, Transitions, Retry Tree, & Main-1 Protocol -/

section DeterministicMain1Protocol

/-! ### 3A. Exact Rational & Integer Bridge Helpers (`D2`, `D3`, `D6`) -/

/-- Unconditional `.toReal` identity for `RatPair.divSafe` (including `y.num = 0`, matching `x / 0 = 0` in `ℝ`). -/
lemma RatPair.toReal_divSafe_all (x y : RatPair) :
    (x.divSafe y).toReal = x.toReal / y.toReal := by
  by_cases hy : y.num = 0
  · unfold RatPair.divSafe RatPair.toReal RatPair.ofNat
    simp [hy]
  · exact RatPair.toReal_divSafe x y hy

/-- Exact rational CountSketch coupling parameter `lam = 2 * u / √L` for `u = 2^(-uExp)` and `L = 4^slotExp`. -/
def pauliTwoLamRat (uExp slotExp : ℕ) : RatPair :=
  (RatPair.ofNat 2).mul (pauliLamRat uExp slotExp)

lemma pauliTwoLamRat_toReal (uExp slotExp : ℕ) :
    (pauliTwoLamRat uExp slotExp).toReal =
      2 * (2 : ℝ) ^ (-(uExp : ℤ)) / Real.sqrt ((4 ^ slotExp : ℕ) : ℝ) := by
  unfold pauliTwoLamRat
  rw [RatPair.toReal_mul, RatPair.toReal_ofNat, Nat.cast_ofNat, pauliLamRat_toReal, mul_div_assoc]

/-- 100% computable integer single-qubit Bell-Pauli eigenvalue matching `bellPauli1Sign`. -/
def bellPauli1SignInt : Pauli1 → (Qubit × Qubit) → ℤ
  | .I, _ => 1
  | .Z, o => if o.2 = 0 then 1 else -1
  | .X, o => if o.1 = 0 then 1 else -1
  | .Y, o => -((if o.1 = 0 then 1 else -1) * (if o.2 = 0 then 1 else -1))

lemma bellPauli1SignInt_cast (p : Pauli1) (o : Qubit × Qubit) :
    (bellPauli1SignInt p o : ℝ) = bellPauli1Sign p o := by
  cases p <;> rcases o with ⟨a, b⟩ <;> fin_cases a <;> fin_cases b <;>
    simp [bellPauli1SignInt, bellPauli1Sign]

/-- 100% computable integer `n`-qubit Bell-Pauli eigenvalue matching `bellPauliSign`. -/
def bellPauliSignInt {n : ℕ} (P : PauliString n) (x : Fin n → Qubit × Qubit) : ℤ :=
  ∏ k : Fin n, bellPauli1SignInt (P k) (x k)

lemma bellPauliSignInt_cast {n : ℕ} (P : PauliString n) (x : Fin n → Qubit × Qubit) :
    (bellPauliSignInt P x : ℝ) = bellPauliSign P x := by
  unfold bellPauliSignInt bellPauliSign
  rw [Int.cast_prod]
  exact Finset.prod_congr rfl fun k _ => bellPauli1SignInt_cast (P k) (x k)

/-- 100% computable exact integer Bell-Pauli sign tally `∑ s', (±1)` across `V` Bell outcomes. -/
def bellTallyInt {n V : ℕ} (P : PauliString n) (outs : Fin V → (Fin n → Qubit × Qubit)) : ℤ :=
  ∑ s' : Fin V, bellPauliSignInt P (outs s')

/-- 100% computable exact rational Bell estimate `S / (4 * V)` matching
    `(V : ℝ)⁻¹ * ∑ s', bellPauliSign P (outs s') / 4`. -/
def bellTallyRat {n V : ℕ} (hV : 0 < V) (P : PauliString n)
    (outs : Fin V → (Fin n → Qubit × Qubit)) : RatPair :=
  ⟨bellTallyInt P outs, 4 * V, Nat.mul_pos (by norm_num) hV⟩

lemma bellTallyRat_toReal {n V : ℕ} (hV : 0 < V) (P : PauliString n)
    (outs : Fin V → (Fin n → Qubit × Qubit)) :
    (bellTallyRat hV P outs).toReal =
      (V : ℝ)⁻¹ * ∑ s' : Fin V, bellPauliSign P (outs s') / 4 := by
  unfold bellTallyRat bellTallyInt RatPair.toReal
  rw [Int.cast_sum]
  simp_rw [bellPauliSignInt_cast, ← Finset.sum_div]
  have hV_ne : (V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hV.ne'
  push_cast; field_simp [hV_ne]

/-- Exact integer pilot magnitude `Nat.sqrt ((4^aExp * S_pilot.toNat) / V_J)` equal to
    `Int.floor (2 * √(S_pilot / (4 V_J)) / 2^(-aExp))` — ZERO runtime `Real.sqrt`! -/
def pilotMagNat (aExp V_J : ℕ) (S_pilot : ℤ) : ℕ :=
  Nat.sqrt ((4 ^ aExp * S_pilot.toNat) / V_J)

lemma pilotMagNat_eq_floor {aExp V_J : ℕ} (hVJ : 0 < V_J) {S_pilot : ℤ} (hS : 0 ≤ S_pilot) :
    ((pilotMagNat aExp V_J S_pilot : ℕ) : ℤ) =
      Int.floor (2 * Real.sqrt ((S_pilot : ℝ) / ((4 * V_J : ℕ) : ℝ)) / (2 : ℝ) ^ (-(aExp : ℤ))) := by
  have hVJ_r : (0 : ℝ) < (V_J : ℝ) := Nat.cast_pos.mpr hVJ
  have hS_eq : ((S_pilot.toNat : ℕ) : ℝ) = (S_pilot : ℝ) := by
    have := Int.toNat_of_nonneg hS
    exact_mod_cast this
  have hS_nn : (0 : ℝ) ≤ (S_pilot : ℝ) := by exact_mod_cast hS
  have hval : 2 * Real.sqrt ((S_pilot : ℝ) / ((4 * V_J : ℕ) : ℝ)) / (2 : ℝ) ^ (-(aExp : ℤ)) =
      Real.sqrt ((((4 ^ aExp * S_pilot.toNat : ℕ) : ℝ)) / (V_J : ℝ)) := by
    have h4a : (2 : ℝ) ^ aExp = Real.sqrt (((4 ^ aExp : ℕ) : ℝ)) := by
      have hsq : ((4 ^ aExp : ℕ) : ℝ) = ((2 : ℝ) ^ aExp) ^ 2 := by
        rw [Nat.cast_pow, Nat.cast_ofNat, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
      rw [hsq, Real.sqrt_sq (by positivity)]
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [_root_.zpow_neg, zpow_natCast, div_inv_eq_mul, h4a, h4, ← Real.sqrt_mul (by norm_num),
      ← Real.sqrt_mul (by positivity)]
    congr 1
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, hS_eq]
    field_simp [hVJ_r.ne']
  rw [hval]
  symm
  refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
  · rw [Int.cast_natCast, Real.le_sqrt (Nat.cast_nonneg _) (by positivity)]
    have hsqN : pilotMagNat aExp V_J S_pilot * pilotMagNat aExp V_J S_pilot ≤ (4 ^ aExp * S_pilot.toNat) / V_J :=
      Nat.sqrt_le _
    have hmul : pilotMagNat aExp V_J S_pilot * pilotMagNat aExp V_J S_pilot * V_J ≤ 4 ^ aExp * S_pilot.toNat :=
      le_trans (Nat.mul_le_mul_right V_J hsqN) (Nat.div_mul_le_self _ _)
    rw [le_div_iff₀ hVJ_r, sq]
    exact_mod_cast hmul
  · rw [Int.cast_natCast, Real.sqrt_lt' (by positivity)]
    have hltN : (4 ^ aExp * S_pilot.toNat) / V_J <
        (pilotMagNat aExp V_J S_pilot + 1) * (pilotMagNat aExp V_J S_pilot + 1) :=
      Nat.lt_succ_sqrt _
    have hmul : 4 ^ aExp * S_pilot.toNat <
        (pilotMagNat aExp V_J S_pilot + 1) * (pilotMagNat aExp V_J S_pilot + 1) * V_J :=
      (Nat.div_lt_iff_lt_mul hVJ).mp hltN
    rw [div_lt_iff₀ hVJ_r, sq]
    have hmulR : ((4 ^ aExp * S_pilot.toNat : ℕ) : ℝ) <
        ((((pilotMagNat aExp V_J S_pilot + 1) * (pilotMagNat aExp V_J S_pilot + 1) * V_J : ℕ) : ℝ)) := by
      exact_mod_cast hmul
    push_cast at hmulR ⊢
    exact hmulR

/-- Exact pure-integer vote-sign test matching `decide (0 ≤ z.toReal * ∑ s', hashedYOut L (reads s') q)`. -/
def detVoteSignBool {m k V L : ℕ} (z : RatPair)
    (reads : Fin V → (Fin L → SlotOutcome m k)) (q : Fin m) : Bool :=
  let sumSign : ℤ := ∑ s' : Fin V, ∑ t : Fin L, if slotSignBit (reads s' t) q = 0 then (1 : ℤ) else -1
  decide (0 ≤ z.num * sumSign)

lemma detVoteSignBool_eq_decide {m k V L : ℕ} (hL : 1 ≤ L) (z : RatPair)
    (reads : Fin V → (Fin L → SlotOutcome m k)) (q : Fin m) :
    detVoteSignBool z reads q =
      decide (0 ≤ z.toReal * ∑ s' : Fin V, hashedYOut L (reads s') q) := by
  unfold detVoteSignBool hashedYOut
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hden_pos : (0 : ℝ) < (z.den : ℝ) := z.den_pos_real
  have hterm : ∀ s' : Fin V,
      (Real.sqrt (L : ℝ))⁻¹ * ∑ t : Fin L, slotSignOut (reads s' t) q =
      (((∑ t : Fin L, if slotSignBit (reads s' t) q = 0 then (1 : ℤ) else -1 : ℤ) : ℝ)) / Real.sqrt (L : ℝ) := by
    intro s'
    rw [Int.cast_sum, inv_mul_eq_div]
    congr 1; refine Finset.sum_congr rfl fun t _ => ?_
    rw [← qubitSign_slotSignBit]
    unfold WUP.WeakMeasurement.qubitSign; split_ifs <;> norm_num
  have hsum : (∑ s' : Fin V, (Real.sqrt (L : ℝ))⁻¹ * ∑ t : Fin L, slotSignOut (reads s' t) q) =
      (((∑ s' : Fin V, ∑ t : Fin L, if slotSignBit (reads s' t) q = 0 then (1 : ℤ) else -1 : ℤ) : ℝ)) /
        Real.sqrt (L : ℝ) := by
    simp_rw [hterm, ← Finset.sum_div, Int.cast_sum]
  dsimp only
  rw [hsum, RatPair.toReal]
  have hprod : (z.num : ℝ) / (z.den : ℝ) *
      (((∑ s' : Fin V, ∑ t : Fin L, if slotSignBit (reads s' t) q = 0 then (1 : ℤ) else -1 : ℤ) : ℝ) /
        Real.sqrt (L : ℝ)) =
      (((z.num * ∑ s' : Fin V, ∑ t : Fin L, if slotSignBit (reads s' t) q = 0 then (1 : ℤ) else -1 : ℤ) : ℝ)) /
        ((z.den : ℝ) * Real.sqrt (L : ℝ)) := by
    rw [Int.cast_mul]; ring
  rw [hprod]
  have hiff : (0 : ℤ) ≤ z.num * ∑ s' : Fin V, ∑ t : Fin L, (if slotSignBit (reads s' t) q = 0 then (1 : ℤ) else -1) ↔
      0 ≤ (((z.num * ∑ s' : Fin V, ∑ t : Fin L, if slotSignBit (reads s' t) q = 0 then (1 : ℤ) else -1 : ℤ) : ℝ)) /
        ((z.den : ℝ) * Real.sqrt (L : ℝ)) := by
    rw [div_nonneg_iff]
    have hpos : (0 : ℝ) < (z.den : ℝ) * Real.sqrt (L : ℝ) := mul_pos hden_pos hsqrt_pos
    constructor
    · intro h; left; exact ⟨by exact_mod_cast h, hpos.le⟩
    · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
      · exact_mod_cast h1
      · linarith
  exact decide_eq_decide.mpr hiff

/-- Ideal `wPi` mixture distribution on `Fin (256 * r)` matching `oneTransitionBuildCircuit` (`r ≥ 1`). -/
noncomputable def wPiIdealDist (r : ℕ) (hr : 1 ≤ r) : ProbDistribution (Fin (256 * r)) :=
  let hpi := piWeight_nonneg_and_sum (r := r) (g := 1) (γ := 1) le_rfl hr zero_lt_one le_rfl
  ProbDistribution.mk'
    (fun j : Fin (256 * r) =>
      rotp r 1 1 ⟨j.val + 1, by have := j.isLt; have := rotStep_one_eq r; omega⟩ ⟨1, by omega⟩ /
      rotP r 1 1 ⟨1 * rotStep r 1, Nat.lt_succ_self _⟩ ⟨1, by omega⟩)
    (fun j => hpi.2.1 ⟨j.val, by have := j.isLt; have := rotStep_one_eq r; omega⟩)
    (by
      refine (Finset.sum_bij (fun j _ => (⟨j.val, by have := j.isLt; have := rotStep_one_eq r; omega⟩ : Fin (1 * rotStep r 1)))
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.val, by have := j.isLt; have := rotStep_one_eq r; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ => rfl)).trans hpi.2.2)

/-- Exact `p_bits`-rounded `wPi` distribution derived from our computable table `wPiCumTableNat` (`D6`). -/
noncomputable def detWPiDist (r : ℕ) (hr : 1 ≤ r) (p_bits : ℕ) : ProbDistribution (Fin (256 * r)) :=
  roundCumProbDist (wPiIdealDist r hr) p_bits

lemma detWPiDist_eq_ramSample (r : ℕ) (hr : 1 ≤ r) (p_bits : ℕ) :
    probMap (fun u : BitWord p_bits =>
        (ramSampleCDF_RAM (256 * r) p_bits (by omega)
          (cumTableNatToWords (wPiCumTableNat r hr p_bits) p_bits) u).val)
      (ramUnifBitWordDist p_bits) =
    detWPiDist r hr p_bits :=
  ramSampleCDF_RAM_wPiCumTable_eq_roundCumProbDist hr p_bits

lemma detWPiDist_tv_le (r : ℕ) (hr : 1 ≤ r) (p_bits : ℕ) :
    tvDist (detWPiDist r hr p_bits) (wPiIdealDist r hr) ≤
      ((256 * r : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)) :=
  roundCumProbDist_tvDist_le (wPiIdealDist r hr) p_bits

/-- Exact uniform dyadic offset-cell protocol for `S` shots where shot `q` has exact power-of-2
    cell count `2 ^ cellExp q` (`D2`), cast cleanly into `∀ q, Fin (M_shot q)`. ZERO TV error! -/
noncomputable def detOffsetCellsProto {d : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    (S : ℕ) → (cellExp : Fin S → ℕ) → (M_shot : Fin S → ℕ) →
    (hM : ∀ q : Fin S, M_shot q = 2 ^ (cellExp q)) →
    AdaptiveBatchProtocol d (∀ q : Fin S, Fin (M_shot q)) B
  | 0, _, _, _ => .halt (fun q => Fin.elim0 q)
  | S + 1, cellExp, M_shot, hM =>
      have hpos : 0 < 2 ^ (cellExp (Fin.last S)) := pow_pos (by norm_num) _
      have : Nonempty (Fin (2 ^ (cellExp (Fin.last S)))) := ⟨⟨0, hpos⟩⟩
      protoBind (detOffsetCellsProto S (fun q => cellExp q.castSucc) (fun q => M_shot q.castSucc)
          (fun q => hM q.castSucc)) fun pref =>
        protoMap (fun c : Fin (2 ^ (cellExp (Fin.last S))) =>
            Fin.snoc (α := fun q => Fin (M_shot q)) pref (Fin.cast (hM (Fin.last S)).symm c))
          (protoConstRand hpos (unifProb (α := Fin (2 ^ (cellExp (Fin.last S))))))

lemma detOffsetCellsProto_copies {d : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    ∀ (S : ℕ) (cellExp : Fin S → ℕ) (M_shot : Fin S → ℕ)
      (hM : ∀ q : Fin S, M_shot q = 2 ^ (cellExp q))
      (τ : AdaptiveBatchProtocol.Transcript (detOffsetCellsProto (d := d) (B := B) S cellExp M_shot hM)),
      AdaptiveBatchProtocol.transcriptCopies τ = 0
  | 0, _, _, _, τ => by simp [detOffsetCellsProto, AdaptiveBatchProtocol.transcriptCopies]
  | S + 1, cellExp, M_shot, hM, τ => by
      dsimp only [detOffsetCellsProto] at τ
      have h := protoBind_transcriptCopies_le (C₁ := 0) (C₂ := 0) _ _
        (fun τ₁ => (detOffsetCellsProto_copies S _ _ _ τ₁).le)
        (fun _ τ₂ => by
          rw [protoMap_transcriptCopies]
          exact (protoConstRand_copies _ _ τ₂).le) τ
      exact Nat.eq_zero_of_le_zero h

lemma detOffsetCellsProto_tv_zero {d : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    ∀ (S : ℕ) (cellExp : Fin S → ℕ) (M_shot : Fin S → ℕ)
      (hM : ∀ q : Fin S, M_shot q = 2 ^ (cellExp q))
      (hM_pos : ∀ q : Fin S, 0 < M_shot q) (sup : AdaptiveBatchProtocol.BatchSupply d B),
      ProtoOutTVLe id
        (detOffsetCellsProto (d := d) (B := B) S cellExp M_shot hM)
        (offsetCellsProto (d := d) (B := B) S M_shot hM_pos) sup 0
  | 0, _, _, _, _, sup => by
      dsimp only [detOffsetCellsProto, offsetCellsProto]
      exact ProtoOutTVLe.refl _ _
  | S + 1, cellExp, M_shot, hM, hM_pos, sup => by
      dsimp only [detOffsetCellsProto, offsetCellsProto]
      refine (ProtoOutTVLe.protoBindVal (ε₁ := 0) (ε₂ := 0)
        (detOffsetCellsProto_tv_zero S _ _ _ _ sup) fun pref => ?_).mono (by norm_num)
      refine ProtoOutTVLe.of_tvDist ?_
      have : Nonempty (Fin (2 ^ (cellExp (Fin.last S)))) := ⟨⟨0, pow_pos (by norm_num) _⟩⟩
      have : Nonempty (Fin (M_shot (Fin.last S))) := ⟨⟨0, hM_pos (Fin.last S)⟩⟩
      have hcast_eq :
          AdaptiveBatchProtocol.outputLaw
            (protoMap (fun c : Fin (2 ^ (cellExp (Fin.last S))) =>
              Fin.snoc (α := fun q => Fin (M_shot q)) pref (Fin.cast (hM (Fin.last S)).symm c))
              (protoConstRand (pow_pos (by norm_num) _) (unifProb (α := Fin (2 ^ (cellExp (Fin.last S))))))) sup =
          AdaptiveBatchProtocol.outputLaw
            (protoMap (fun c : Fin (M_shot (Fin.last S)) =>
              Fin.snoc (α := fun q => Fin (M_shot q)) pref c)
              (protoConstRand (hM_pos (Fin.last S)) (unifProb (α := Fin (M_shot (Fin.last S)))))) sup := by
        have hmapLaw : ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
            (f : α → β) (P : AdaptiveBatchProtocol d α B),
            AdaptiveBatchProtocol.outputLaw (protoMap f P) sup =
              probMap f (AdaptiveBatchProtocol.outputLaw P sup) := fun f P => by
          ext y; classical
          have h1 : (AdaptiveBatchProtocol.outputLaw (protoMap f P) sup y : ℝ) =
              probEvent (AdaptiveBatchProtocol.transcriptLaw (protoMap f P) sup)
                (fun τ => AdaptiveBatchProtocol.transcriptOut τ = y) := by
            simp [AdaptiveBatchProtocol.outputLaw, probMap_apply, probEvent]
          rw [h1, protoMap_probEvent_out (E := fun z => z = y)]
          rw [probMap_apply, AdaptiveBatchProtocol.outputLaw]
          simp_rw [probMap_apply]
          unfold probEvent
          rw [← Finset.sum_fiberwise_of_maps_to (g := AdaptiveBatchProtocol.transcriptOut)
            (s := Finset.univ.filter fun τ => f (AdaptiveBatchProtocol.transcriptOut τ) = y)
            (t := Finset.univ.filter fun x => f x = y)
            (fun τ hτ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hτ).2⟩)]
          refine Finset.sum_congr rfl fun x hx => ?_
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext τ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h; exact h.2
          · intro h; exact ⟨h ▸ (Finset.mem_filter.mp hx).2, h⟩
        rw [hmapLaw, hmapLaw, protoConstRand_outputLaw, protoConstRand_outputLaw]
        ext z
        rw [probMap_apply, probMap_apply]
        refine Finset.sum_bij (fun c _ => Fin.cast (hM (Fin.last S)).symm c)
          (fun c hc => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩)
          (fun c₁ _ c₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun c hc => ⟨Fin.cast (hM (Fin.last S)) c,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have hcc : Fin.cast (hM (Fin.last S)).symm (Fin.cast (hM (Fin.last S)) c) = c := Fin.ext rfl
              rw [hcc]; exact (Finset.mem_filter.mp hc).2⟩,
            Fin.ext rfl⟩)
          (fun c _ => by
            unfold unifProb
            rw [probMk'_val, probMk'_val, Fintype.card_fin, Fintype.card_fin, hM (Fin.last S)])
      rw [hcast_eq]; simp [tvDist]

/-- Clean per-copy TV error rate for `DetPauliSavedCircuit` / `detOneTransitionProto` under
    uniform `(R_trot, p_sk, p_bits)` (NO `M_max` term because `D2` offset cells are exact!). -/
noncomputable def detCopyTVErr (s m_max L_max : ℕ) (D_max α_step : ℝ) (p_bits : ℕ) : ℝ :=
  (L_max : ℝ) * α_step + ((s : ℝ) + D_max + 2 * (L_max : ℝ) * (m_max : ℝ)) * (2 : ℝ) ^ (-(p_bits : ℝ))

/-! ### 3B. Exact-Rational `DetPauliSavedCircuit` & `DetSavedGroupBundle` -/

/-- **100% Computable Exact-Rational Main-1 Saved Circuit (`DetPauliSavedCircuit`):**
    ZERO real-valued fields! Stores pure exact integer exponents `(uExp, slotExp, k, isCold, rRot)`
    and exact `RatPair` field coefficients `fieldCoeffsRat`. -/
structure DetPauliSavedCircuit (n m : ℕ) where
  P_pos : Fin m → PauliString n
  uExp : ℕ
  slotExp : ℕ
  k : ℕ
  hk : 1 ≤ k
  isCold : Bool
  rRot : ℕ
  hrRot : 1 ≤ rRot
  fieldCoeffsRat : Fin (if isCold then 1 else 256 * rRot) → Fin m → RatPair

namespace DetPauliSavedCircuit

def nMix {n m : ℕ} (C : DetPauliSavedCircuit n m) : ℕ :=
  if C.isCold then 1 else 256 * C.rRot

lemma hnMix {n m : ℕ} (C : DetPauliSavedCircuit n m) : 0 < C.nMix := by
  unfold nMix; split_ifs
  · exact Nat.zero_lt_one
  · have := C.hrRot; omega

def L {n m : ℕ} (C : DetPauliSavedCircuit n m) : ℕ := 4 ^ C.slotExp

lemma hL {n m : ℕ} (C : DetPauliSavedCircuit n m) : 1 ≤ C.L :=
  Nat.one_le_pow _ 4 (by norm_num)

/-- Ideal weights distribution corresponding to `C`: point mass on `Fin 1` if cold-start,
    exact `wPiIdealDist C.rRot C.hrRot` on `Fin (256 * C.rRot)` otherwise. -/
noncomputable def idealWeights {n m : ℕ} (C : DetPauliSavedCircuit n m) :
    ProbDistribution (Fin C.nMix) :=
  if h : C.isCold then
    have h1 : C.nMix = 1 := by simp [nMix, h]
    probMap (Fin.cast h1.symm) (ProbDistribution.constant (0 : Fin 1))
  else
    have h2 : C.nMix = 256 * C.rRot := by simp [nMix, h]
    probMap (Fin.cast h2.symm) (wPiIdealDist C.rRot C.hrRot)

/-- Rounded `D6` weights distribution derived from `wPiCumTableNat` (`constant` if cold-start). -/
noncomputable def detWeights {n m : ℕ} (C : DetPauliSavedCircuit n m) (p_bits : ℕ) :
    ProbDistribution (Fin C.nMix) :=
  if h : C.isCold then
    have h1 : C.nMix = 1 := by simp [nMix, h]
    probMap (Fin.cast h1.symm) (ProbDistribution.constant (0 : Fin 1))
  else
    have h2 : C.nMix = 256 * C.rRot := by simp [nMix, h]
    probMap (Fin.cast h2.symm) (detWPiDist C.rRot C.hrRot p_bits)

lemma detWeights_tv_le {n m : ℕ} (C : DetPauliSavedCircuit n m) (p_bits : ℕ) :
    tvDist (C.detWeights p_bits) C.idealWeights ≤ (C.nMix : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)) := by
  unfold detWeights idealWeights
  split_ifs with h
  · simp only [tvDist, sub_self, abs_zero, Finset.sum_const_zero, mul_zero]; positivity
  · have h2 : C.nMix = 256 * C.rRot := by simp [nMix, h]
    refine (tvDist_probMap_le (Fin.cast h2.symm) _ _).trans ?_
    rw [h2]; exact detWPiDist_tv_le C.rRot C.hrRot p_bits

/-- Forgetful map to the ideal `PauliSavedCircuit n m` of `MainCore.lean`. -/
noncomputable def toIdeal {n m : ℕ} (C : DetPauliSavedCircuit n m) : PauliSavedCircuit n m where
  P_pos := C.P_pos
  u := (2 : ℝ) ^ (-(C.uExp : ℤ))
  hu := by positivity
  k := C.k
  hk := C.hk
  L := C.L
  hL := C.hL
  nMix := C.nMix
  hnMix := C.hnMix
  weights := C.idealWeights
  fields := fun j => ∑ i : Fin m, (C.fieldCoeffsRat j i).toReal • pauliHerm (C.P_pos i)

/-- **100% Deterministic Readout Protocol (`detReadoutProto`, ZERO `.choose`!):**
    Draws mixture index `j` from `wPiCumTableNat` (`D6`), then runs `detMultiSlotPOVM synth`
    with uniform `(R_trot, p_sk, p_bits)`! -/
noncomputable def detReadoutProto (synth : UniformFiniteSynth1) {n m : ℕ}
    (C : DetPauliSavedCircuit n m) (R_trot p_sk p_bits : ℕ) :
    AdaptiveBatchProtocol (QubitVec n) (Fin C.L → SlotOutcome m C.k) 2 :=
  let : Nonempty (Fin (4 * C.k)) := ⟨⟨0, by have := C.hk; omega⟩⟩
  protoBind (protoConstRand C.hnMix (C.detWeights p_bits)) fun j =>
    singleCopyStep (detMultiSlotPOVM synth C.hk C.P_pos (C.fieldCoeffsRat j) C.P_pos
      (pauliTwoLamRat C.uExp C.slotExp) R_trot p_sk p_bits C.L)

lemma detReadoutProto_copies (synth : UniformFiniteSynth1) {n m : ℕ}
    (C : DetPauliSavedCircuit n m) (R_trot p_sk p_bits : ℕ)
    (τ : AdaptiveBatchProtocol.Transcript (C.detReadoutProto synth R_trot p_sk p_bits)) :
    AdaptiveBatchProtocol.transcriptCopies τ ≤ 1 := by
  let : Nonempty (Fin (4 * C.k)) := ⟨⟨0, by have := C.hk; omega⟩⟩
  dsimp only [detReadoutProto] at τ
  exact (protoBind_transcriptCopies_le (C₁ := 0) (C₂ := 1) _ _
    (fun τ₁ => (protoConstRand_copies _ _ τ₁).le)
    (fun _ τ₂ => (singleCopyStep_copies _ τ₂).le) τ).trans_eq (Nat.zero_add 1)

theorem detReadoutProto_tv (synth : UniformFiniteSynth1) {n m : ℕ}
    (C : DetPauliSavedCircuit n m) (R_trot p_sk p_bits : ℕ) (hR : 1 ≤ R_trot) (hp : 1 ≤ p_sk)
    {D_max α_step : ℝ}
    (hD_le : ∀ j : Fin C.nMix,
      (∑ i : Fin m, |(C.fieldCoeffsRat j i).toReal|) +
        |(pauliTwoLamRat C.uExp C.slotExp).toReal| * (m : ℝ) / 2 ≤ D_max)
    (hD2 : D_max ^ 2 / (2 * (R_trot : ℝ)) ≤ α_step / 2)
    (hsyn : (R_trot : ℝ) * ((m + m : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_sk : ℝ)) ≤ α_step / 2)
    (ρ : MState (QubitVec n)) :
    ProtoOutTVLe id (C.detReadoutProto synth R_trot p_sk p_bits) C.toIdeal.readoutProto
      (AdaptiveBatchProtocol.iidSupply ρ)
      ((C.nMix : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)) +
        (C.L : ℝ) * (α_step + 2 * (m : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)))) := by
  classical
  let : Nonempty (Fin (4 * C.k)) := ⟨⟨0, by have := C.hk; omega⟩⟩
  unfold detReadoutProto PauliSavedCircuit.readoutProto
  refine ProtoOutTVLe.protoBindVal (πα := id) (πβ := id)
    (ε₁ := (C.nMix : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)))
    (ε₂ := (C.L : ℝ) * (α_step + 2 * (m : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)))) ?_ ?_
  · refine ProtoOutTVLe.of_tvDist ?_
    have h1 := protoConstRand_outputLaw (B := 2) C.hnMix (C.detWeights p_bits) (AdaptiveBatchProtocol.iidSupply ρ)
    have h2 := protoConstRand_outputLaw (B := 2) C.toIdeal.hnMix C.toIdeal.weights (AdaptiveBatchProtocol.iidSupply ρ)
    rw [h1]
    exact (le_of_eq (congrArg (fun p => tvDist (C.detWeights p_bits) p) h2)).trans (C.detWeights_tv_le p_bits)
  · intro j
    refine ProtoOutTVLe.of_tvDist ?_
    let : Nonempty (Fin (4 * C.toIdeal.k)) := ⟨⟨0, by have := C.toIdeal.hk; omega⟩⟩
    have h1 := singleCopyStep_outputLaw (detMultiSlotPOVM synth C.hk C.P_pos (C.fieldCoeffsRat j) C.P_pos
      (pauliTwoLamRat C.uExp C.slotExp) R_trot p_sk p_bits C.L) ρ
    have h2 := singleCopyStep_outputLaw (multiSlotPOVM (C.toIdeal.fields (id j)) C.toIdeal.tests C.toIdeal.lam
      C.toIdeal.hk C.toIdeal.L) ρ
    rw [h1]
    refine (le_of_eq (congrArg (fun p => tvDist ((detMultiSlotPOVM synth C.hk C.P_pos (C.fieldCoeffsRat j) C.P_pos
      (pauliTwoLamRat C.uExp C.slotExp) R_trot p_sk p_bits C.L).measure ρ) p) h2)).trans ?_
    have hD2j : ((∑ i : Fin m, |(C.fieldCoeffsRat j i).toReal|) +
        |(pauliTwoLamRat C.uExp C.slotExp).toReal| * (m : ℝ) / 2) ^ 2 / (2 * (R_trot : ℝ)) ≤ α_step / 2 := by
      refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) hD2
      exact pow_le_pow_left₀ (by positivity) (hD_le j) 2
    have htv := detMultiSlotPOVM_tvDist_le synth C.hk C.P_pos (C.fieldCoeffsRat j) C.P_pos
      (pauliTwoLamRat C.uExp C.slotExp) R_trot p_sk p_bits C.L hR hp hD2j hsyn ρ
    have hlam : (pauliTwoLamRat C.uExp C.slotExp).toReal = C.toIdeal.lam := by
      unfold PauliSavedCircuit.lam toIdeal
      exact pauliTwoLamRat_toReal C.uExp C.slotExp
    rw [hlam] at htv
    exact htv

/-- **100% Deterministic Bell-Comparison Replay Protocol (`detBellCompareProto`, ZERO `.choose`!):**
    Draws `j` from `wPiCumTableNat` (`D6`), draws `t : Fin (4^slotExp)` uniformly (`2 * slotExp`
    fair bits = ZERO TV error!), and runs `detLeftSlotReplayProto synth`! -/
noncomputable def detBellCompareProto (synth : UniformFiniteSynth1) {n m : ℕ}
    (C : DetPauliSavedCircuit n m) (R_trot p_sk p_bits : ℕ) :
    AdaptiveBatchProtocol (QubitVec n) (Fin n → Qubit × Qubit) 2 :=
  let : Nonempty (Fin C.L) := ⟨⟨0, C.hL⟩⟩
  protoBind (protoConstRand C.hnMix (C.detWeights p_bits)) fun j =>
    protoBind (protoConstRand C.hL (unifProb (α := Fin C.L))) fun t =>
      detLeftSlotReplayProto synth C.P_pos (C.fieldCoeffsRat j)
        (pauliTwoLamRat C.uExp C.slotExp) R_trot p_sk p_bits t.val []

lemma detBellCompareProto_copies (synth : UniformFiniteSynth1) {n m : ℕ}
    (C : DetPauliSavedCircuit n m) (R_trot p_sk p_bits : ℕ)
    (τ : AdaptiveBatchProtocol.Transcript (C.detBellCompareProto synth R_trot p_sk p_bits)) :
    AdaptiveBatchProtocol.transcriptCopies τ ≤ 2 := by
  let : Nonempty (Fin C.L) := ⟨⟨0, C.hL⟩⟩
  dsimp only [detBellCompareProto] at τ
  exact (protoBind_transcriptCopies_le (C₁ := 0) (C₂ := 2) _ _
    (fun τ₁ => (protoConstRand_copies _ _ τ₁).le)
    (fun j τ₂ => (protoBind_transcriptCopies_le (C₁ := 0) (C₂ := 2) _ _
      (fun τa => (protoConstRand_copies _ _ τa).le)
      (fun t τb => detLeftSlotReplayProto_copies synth _ _ _ _ _ _ t.val [] τb) τ₂).trans_eq (Nat.zero_add 2))
    τ).trans_eq (Nat.zero_add 2)

/-- Helper equating uniform-slot mixture of `twoCopyStep (unitaryPullbackPOVM (I⊗I) (leftSlotReplayPOVM ...))`
    with `twoCopyStep (leftMultiSlotReplayPOVM ...)` — parameterized by abstract `F, tests, lam`
    to keep elaboration instantaneous. -/
private lemma detBellCompareProto_mid_eq {n m : ℕ}
    (F : HermitianMat (QubitVec n) ℂ) (tests : Fin m → HermitianMat (QubitVec n) ℂ)
    (lam : ℝ) (L : ℕ) (hL : 1 ≤ L) (ρ : MState (QubitVec n)) :
    let : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
    AdaptiveBatchProtocol.outputLaw
      (protoBind (protoConstRand (d := QubitVec n) (B := 2) hL (unifProb (α := Fin L))) fun t =>
        twoCopyStep (unitaryPullbackPOVM
          ((1 : Matrix (QubitVec n) (QubitVec n) ℂ) ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))
          (kronecker_mem_unitary (Submonoid.one_mem _) (Submonoid.one_mem _))
          (leftSlotReplayPOVM F tests lam (bellPOVM n) t.val)))
      (AdaptiveBatchProtocol.iidSupply ρ) =
    AdaptiveBatchProtocol.outputLaw
      (twoCopyStep (leftMultiSlotReplayPOVM F tests lam L hL (bellPOVM n)))
      (AdaptiveBatchProtocol.iidSupply ρ) := by
  let : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  ext y
  classical
  rw [AdaptiveBatchProtocol.outputLaw, probMap_apply, twoCopyStep_outputLaw]
  change probEvent (AdaptiveBatchProtocol.transcriptLaw _ _)
    (fun τ => AdaptiveBatchProtocol.transcriptOut τ = y) = _
  rw [protoBind_probEvent_out (E := (· = y))]
  have hst : mstateConj ((1 : Matrix (QubitVec n) (QubitVec n) ℂ) ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))
      (kronecker_mem_unitary (Submonoid.one_mem _) (Submonoid.one_mem _)) (ρ ⊗ᴹ ρ) = ρ ⊗ᴹ ρ := by
    apply MState.ext_m
    change ((1 : Matrix (QubitVec n) (QubitVec n) ℂ) ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ)) * (ρ.m ⊗ₖ ρ.m) *
      ((1 : Matrix (QubitVec n) (QubitVec n) ℂ) ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))ᴴ = ρ.m ⊗ₖ ρ.m
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hin : ∀ t : Fin L,
      probEvent (AdaptiveBatchProtocol.transcriptLaw
        (twoCopyStep (unitaryPullbackPOVM ((1 : Matrix (QubitVec n) (QubitVec n) ℂ) ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))
          (kronecker_mem_unitary (Submonoid.one_mem _) (Submonoid.one_mem _))
          (leftSlotReplayPOVM F tests lam (bellPOVM n) t.val)))
        (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ => AdaptiveBatchProtocol.transcriptOut τ = y) =
      ((leftSlotReplayPOVM F tests lam (bellPOVM n) t.val).measure (ρ ⊗ᴹ ρ) y : ℝ) := fun t => by
    have h1 := congrArg (fun p => (p y : ℝ)) (twoCopyStep_outputLaw
      (unitaryPullbackPOVM ((1 : Matrix (QubitVec n) (QubitVec n) ℂ) ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))
        (kronecker_mem_unitary (Submonoid.one_mem _) (Submonoid.one_mem _))
        (leftSlotReplayPOVM F tests lam (bellPOVM n) t.val)) ρ)
    rw [unitaryPullbackPOVM_measure, hst] at h1
    simpa [AdaptiveBatchProtocol.outputLaw, probMap_apply, probEvent] using h1
  refine Eq.trans (congrArg (probExpect _) (funext fun τ₁ => hin (AdaptiveBatchProtocol.transcriptOut τ₁))) ?_
  rw [probExpect_transcript_eq_output (f := fun t : Fin L =>
      ((leftSlotReplayPOVM F tests lam (bellPOVM n) t.val).measure (ρ ⊗ᴹ ρ) y : ℝ)),
    protoConstRand_outputLaw]
  unfold probExpect leftMultiSlotReplayPOVM
  rw [convexMixPOVM_measure]

/-- Helper equating `protoBind (protoConstRand C.weights) (fun j => twoCopyStep (leftMultiSlotReplayPOVM ...))`
    with `C.bellCompareProto = twoCopyStep (convexMixPOVM C.weights ...)`. -/
private lemma bellCompareProto_eq_mix {n m : ℕ} (C : PauliSavedCircuit n m) (ρ : MState (QubitVec n)) :
    AdaptiveBatchProtocol.outputLaw
      (protoBind (protoConstRand (d := QubitVec n) (B := 2) C.hnMix C.weights) fun j =>
        twoCopyStep (leftMultiSlotReplayPOVM (C.fields j) C.tests C.lam C.L C.hL (bellPOVM n)))
      (AdaptiveBatchProtocol.iidSupply ρ) =
    AdaptiveBatchProtocol.outputLaw C.bellCompareProto (AdaptiveBatchProtocol.iidSupply ρ) := by
  ext y
  classical
  rw [AdaptiveBatchProtocol.outputLaw, probMap_apply, PauliSavedCircuit.bellCompareProto, twoCopyStep_outputLaw]
  change probEvent (AdaptiveBatchProtocol.transcriptLaw _ _)
    (fun τ => AdaptiveBatchProtocol.transcriptOut τ = y) = _
  rw [protoBind_probEvent_out (E := (· = y))]
  have hin : ∀ j : Fin C.nMix,
      probEvent (AdaptiveBatchProtocol.transcriptLaw
        (twoCopyStep (leftMultiSlotReplayPOVM (C.fields j) C.tests C.lam C.L C.hL (bellPOVM n)))
        (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ => AdaptiveBatchProtocol.transcriptOut τ = y) =
      ((leftMultiSlotReplayPOVM (C.fields j) C.tests C.lam C.L C.hL (bellPOVM n)).measure (ρ ⊗ᴹ ρ) y : ℝ) := fun j => by
    have h1 := congrArg (fun p => (p y : ℝ))
      (twoCopyStep_outputLaw (leftMultiSlotReplayPOVM (C.fields j) C.tests C.lam C.L C.hL (bellPOVM n)) ρ)
    simpa [AdaptiveBatchProtocol.outputLaw, probMap_apply, probEvent] using h1
  refine Eq.trans (congrArg (probExpect _) (funext fun τ₁ => hin (AdaptiveBatchProtocol.transcriptOut τ₁))) ?_
  rw [probExpect_transcript_eq_output (f := fun j : Fin C.nMix =>
      ((leftMultiSlotReplayPOVM (C.fields j) C.tests C.lam C.L C.hL (bellPOVM n)).measure (ρ ⊗ᴹ ρ) y : ℝ)),
    protoConstRand_outputLaw]
  unfold probExpect PauliSavedCircuit.bellComparePOVM
  rw [convexMixPOVM_measure]

theorem detBellCompareProto_tv (synth : UniformFiniteSynth1) {n m : ℕ}
    (C : DetPauliSavedCircuit n m) (R_trot p_sk p_bits : ℕ) (hR : 1 ≤ R_trot) (hp : 1 ≤ p_sk)
    {D_max α_step : ℝ}
    (hD_le : ∀ j : Fin C.nMix,
      (∑ i : Fin m, |(C.fieldCoeffsRat j i).toReal|) +
        |(pauliTwoLamRat C.uExp C.slotExp).toReal| * (m : ℝ) / 2 ≤ D_max)
    (hD2 : D_max ^ 2 / (2 * (R_trot : ℝ)) ≤ α_step / 2)
    (hsyn : (R_trot : ℝ) * (m : ℝ) * (2 : ℝ) ^ (-(p_sk : ℝ)) ≤ α_step / 2)
    (ρ : MState (QubitVec n)) :
    ProtoOutTVLe id (C.detBellCompareProto synth R_trot p_sk p_bits) C.toIdeal.bellCompareProto
      (AdaptiveBatchProtocol.iidSupply ρ)
      (((C.nMix : ℝ) + D_max) * (2 : ℝ) ^ (-(p_bits : ℝ)) + (C.L : ℝ) * α_step) := by
  have hα_nn : 0 ≤ α_step := by
    have h0 : (0 : ℝ) ≤ (R_trot : ℝ) * (m : ℝ) * (2 : ℝ) ^ (-(p_sk : ℝ)) := by positivity
    linarith
  let : Nonempty (Fin C.L) := ⟨⟨0, C.hL⟩⟩
  let P_mix := protoBind (protoConstRand (d := QubitVec n) (B := 2) C.toIdeal.hnMix C.toIdeal.weights) fun j =>
    twoCopyStep (leftMultiSlotReplayPOVM (C.toIdeal.fields j) C.toIdeal.tests C.toIdeal.lam
      C.toIdeal.L C.toIdeal.hL (bellPOVM n))
  have htv_mix : ProtoOutTVLe id (C.detBellCompareProto synth R_trot p_sk p_bits) P_mix
      (AdaptiveBatchProtocol.iidSupply ρ)
      (((C.nMix : ℝ) + D_max) * (2 : ℝ) ^ (-(p_bits : ℝ)) + (C.L : ℝ) * α_step) := by
    unfold detBellCompareProto
    refine (ProtoOutTVLe.protoBindVal (πα := id) (πβ := id)
      (ε₁ := (C.nMix : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)))
      (ε₂ := D_max * (2 : ℝ) ^ (-(p_bits : ℝ)) + (C.L : ℝ) * α_step) ?_ ?_).mono (by ring_nf; exact le_rfl)
    · refine ProtoOutTVLe.of_tvDist ?_
      have h1 := protoConstRand_outputLaw (B := 2) C.hnMix (C.detWeights p_bits) (AdaptiveBatchProtocol.iidSupply ρ)
      have h2 := protoConstRand_outputLaw (B := 2) C.toIdeal.hnMix C.toIdeal.weights (AdaptiveBatchProtocol.iidSupply ρ)
      rw [h1]
      exact (le_of_eq (congrArg (fun p => tvDist (C.detWeights p_bits) p) h2)).trans (C.detWeights_tv_le p_bits)
    · intro j
      have hlam : (pauliTwoLamRat C.uExp C.slotExp).toReal = C.toIdeal.lam := by
        unfold PauliSavedCircuit.lam toIdeal
        exact pauliTwoLamRat_toReal C.uExp C.slotExp
      let P_mid := protoBind (protoConstRand (d := QubitVec n) (B := 2) C.hL (unifProb (α := Fin C.L))) fun t =>
        twoCopyStep (unitaryPullbackPOVM ((1 : Matrix (QubitVec n) (QubitVec n) ℂ) ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))
          (kronecker_mem_unitary (Submonoid.one_mem _) (Submonoid.one_mem _))
          (leftSlotReplayPOVM (C.toIdeal.fields j) C.toIdeal.tests C.toIdeal.lam (bellPOVM n) t.val))
      have htv_mid : ProtoOutTVLe id
          (protoBind (protoConstRand C.hL (unifProb (α := Fin C.L))) fun t =>
            detLeftSlotReplayProto synth C.P_pos (C.fieldCoeffsRat j)
              (pauliTwoLamRat C.uExp C.slotExp) R_trot p_sk p_bits t.val [])
          P_mid (AdaptiveBatchProtocol.iidSupply ρ)
          (D_max * (2 : ℝ) ^ (-(p_bits : ℝ)) + (C.L : ℝ) * α_step) := by
        refine (ProtoOutTVLe.protoBindVal (πα := id) (πβ := id) (ε₁ := 0)
          (ε₂ := D_max * (2 : ℝ) ^ (-(p_bits : ℝ)) + (C.L : ℝ) * α_step)
          (ProtoOutTVLe.refl _ _) fun t => ?_).mono (by ring_nf; exact le_rfl)
        have hD2j : ((∑ i : Fin m, |(C.fieldCoeffsRat j i).toReal|) +
            |(pauliTwoLamRat C.uExp C.slotExp).toReal| * (m : ℝ) / 2) ^ 2 / (2 * (R_trot : ℝ)) ≤ α_step / 2 := by
          refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) hD2
          exact pow_le_pow_left₀ (by positivity) (hD_le j) 2
        have h1 : ‖Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) • evalCliffordTWord ([] : List (CliffordTGate n)) -
            (1 : Matrix (QubitVec n) (QubitVec n) ℂ)‖ ≤ 0 := by
          simp [evalCliffordTWord]
        have hstep := detLeftSlotReplayProto_tv synth C.P_pos (C.fieldCoeffsRat j)
          (pauliTwoLamRat C.uExp C.slotExp) R_trot p_sk p_bits hR hp hD2j hsyn
          t.val [] 1 (Submonoid.one_mem _) 0 0 h1 ρ
        have ht_le : ((t.val + 1 : ℕ) : ℝ) ≤ (C.L : ℝ) := by exact_mod_cast t.isLt
        have hbd : ((∑ i : Fin m, |(C.fieldCoeffsRat j i).toReal|) +
              |(pauliTwoLamRat C.uExp C.slotExp).toReal| * (m : ℝ) / 2) * (2 : ℝ) ^ (-(p_bits : ℝ)) +
            ((t.val + 1 : ℕ) : ℝ) * α_step + 0 ≤
            D_max * (2 : ℝ) ^ (-(p_bits : ℝ)) + (C.L : ℝ) * α_step := by
          have h1' := mul_le_mul_of_nonneg_right (hD_le j) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(p_bits : ℝ)))
          have h2' := mul_le_mul_of_nonneg_right ht_le hα_nn
          linarith
        have hstep' := hstep.mono hbd
        rw [hlam] at hstep'
        exact hstep'
      have hmid_eq := detBellCompareProto_mid_eq (C.toIdeal.fields j) C.toIdeal.tests C.toIdeal.lam C.L C.hL ρ
      intro f hf0 hf1
      dsimp only [id_eq]
      have hpeq : probExpect (AdaptiveBatchProtocol.transcriptLaw P_mid (AdaptiveBatchProtocol.iidSupply ρ))
            (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ)) =
          probExpect (AdaptiveBatchProtocol.transcriptLaw
            (twoCopyStep (leftMultiSlotReplayPOVM (C.toIdeal.fields j) C.toIdeal.tests C.toIdeal.lam
              C.toIdeal.L C.toIdeal.hL (bellPOVM n))) (AdaptiveBatchProtocol.iidSupply ρ))
            (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ)) := by
        rw [probExpect_transcript_eq_output, probExpect_transcript_eq_output]
        exact congrArg (fun p => probExpect p f) hmid_eq
      rw [← hpeq]
      exact htv_mid f hf0 hf1
  have hmix_eq := bellCompareProto_eq_mix C.toIdeal ρ
  intro f hf0 hf1
  dsimp only [id_eq]
  have hpeq : probExpect (AdaptiveBatchProtocol.transcriptLaw P_mix (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ)) =
      probExpect (AdaptiveBatchProtocol.transcriptLaw C.toIdeal.bellCompareProto (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ)) := by
    rw [probExpect_transcript_eq_output, probExpect_transcript_eq_output]
    exact congrArg (fun p => probExpect p f) hmix_eq
  rw [← hpeq]
  exact htv_mix f hf0 hf1

end DetPauliSavedCircuit

/-- Exact-rational cold-start circuit at depth 0 (`u = 2^(-pauliStartStrengthExp H m₀ aExp)`). -/
def detColdStartCircuit {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n)
    (H aExp k : ℕ) (hk : 1 ≤ k) : DetPauliSavedCircuit n m₀ where
  P_pos := P_pos
  uExp := pauliStartStrengthExp H m₀ aExp
  slotExp := pauliSlotCountExp m₀ k (pauliStartStrengthExp H m₀ aExp)
  k := k
  hk := hk
  isCold := true
  rRot := 1
  hrRot := le_rfl
  fieldCoeffsRat := fun _ _ => RatPair.ofNat 0

lemma detColdStartCircuit_toIdeal {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n)
    (H aExp k : ℕ) (hH : 1 ≤ H) (hm₀ : 1 ≤ m₀) (hk : 1 ≤ k) :
    (detColdStartCircuit P_pos H aExp k hk).toIdeal =
      coldStartCircuit P_pos H ((2 : ℝ) ^ (-(aExp : ℤ))) hH hm₀ (by positivity) k hk := by
  have hu_eq : (2 : ℝ) ^ (-(pauliStartStrengthExp H m₀ aExp : ℤ)) =
      pauliStartStrength H m₀ ((2 : ℝ) ^ (-(aExp : ℤ))) :=
    (pauliStartStrength_eq_pow_neg_exp hm₀).symm
  have hL_eq : 4 ^ (pauliSlotCountExp m₀ k (pauliStartStrengthExp H m₀ aExp)) =
      pauliSlotCount m₀ k (pauliStartStrength H m₀ ((2 : ℝ) ^ (-(aExp : ℤ)))) := by
    rw [← hu_eq]; exact (pauliSlotCount_eq_pow_four_exp hk).symm
  have haux : ∀ (u₁ u₂ : ℝ) (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (L₁ L₂ : ℕ) (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂)
      (w₁ w₂ : ProbDistribution (Fin 1)) (f₁ f₂ : Fin 1 → HermitianMat (QubitVec n) ℂ),
      u₁ = u₂ → L₁ = L₂ → w₁ = w₂ → f₁ = f₂ →
      ({ P_pos := P_pos, u := u₁, hu := hu₁, k := k, hk := hk, L := L₁, hL := hL₁,
         nMix := 1, hnMix := Nat.zero_lt_one, weights := w₁, fields := f₁ } : PauliSavedCircuit n m₀) =
      ({ P_pos := P_pos, u := u₂, hu := hu₂, k := k, hk := hk, L := L₂, hL := hL₂,
         nMix := 1, hnMix := Nat.zero_lt_one, weights := w₂, fields := f₂ } : PauliSavedCircuit n m₀) := by
    rintro u₁ _ hu₁ _ L₁ _ hL₁ _ w₁ _ f₁ _ rfl rfl rfl rfl; rfl
  refine haux _ _ _ _ _ _ _ _ _ _ _ _ hu_eq hL_eq ?_ ?_
  · ext j; fin_cases j
    change ((probMap (Fin.cast rfl) (ProbDistribution.constant (0 : Fin 1))) 0 : ℝ) =
      (ProbDistribution.constant (0 : Fin 1) 0 : ℝ)
    rw [probMap_apply]
    refine Finset.sum_eq_single (0 : Fin 1)
      (fun b _ hb => absurd (Subsingleton.elim b 0) hb)
      (fun h0 => False.elim (h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ (0 : Fin 1), rfl⟩)))
  · funext j; simp [detColdStartCircuit, RatPair.toReal_ofNat]

/-- Exact-rational bundle of `G` saved input groups at strength `2^(-tExp)`. -/
structure DetSavedGroupBundle (n m G : ℕ) where
  P_pos : Fin m → PauliString n
  tExp : ℕ
  k : ℕ
  hk : 1 ≤ k
  mGrp : Fin G → ℕ
  hmGrp : ∀ g : Fin G, 1 ≤ mGrp g
  circ : ∀ g : Fin G, DetPauliSavedCircuit n (mGrp g)
  hcirc_uExp : ∀ g : Fin G, (circ g).uExp = tExp
  hcirc_k : ∀ g : Fin G, (circ g).k = k
  grp : Fin m → Fin G
  posInGrp : ∀ i : Fin m, Fin (mGrp (grp i))
  hpos_P : ∀ i : Fin m, (circ (grp i)).P_pos (posInGrp i) = P_pos i
  hpos_inj : ∀ {i₁ i₂ : Fin m} (hg : grp i₁ = grp i₂), hg ▸ posInGrp i₁ = posInGrp i₂ → i₁ = i₂

noncomputable def DetSavedGroupBundle.toIdeal {n m G : ℕ} (dbun : DetSavedGroupBundle n m G) :
    SavedGroupBundle n m G where
  P_pos := dbun.P_pos
  t := (2 : ℝ) ^ (-(dbun.tExp : ℤ))
  ht := by positivity
  k := dbun.k
  hk := dbun.hk
  mGrp := dbun.mGrp
  circ := fun g => (dbun.circ g).toIdeal
  hcirc_u := fun g => by simp [DetPauliSavedCircuit.toIdeal, dbun.hcirc_uExp g]
  hcirc_k := fun g => dbun.hcirc_k g
  grp := dbun.grp
  posInGrp := dbun.posInGrp
  hpos_P := dbun.hpos_P
  hpos_inj := dbun.hpos_inj

/-- Output of one exact-rational transition attempt (ZERO real fields!). -/
structure DetTransitionAttemptOut (n m : ℕ) where
  outCircuit : DetPauliSavedCircuit n m
  zNewRat : Fin m → RatPair
  passed : Fin m → Bool

noncomputable def DetTransitionAttemptOut.toIdeal {n m : ℕ} (o : DetTransitionAttemptOut n m) :
    TransitionAttemptOut n m where
  outCircuit := o.outCircuit.toIdeal
  zNew := fun i => (o.zNewRat i).toReal
  passed := o.passed

/-! ### 3C. Exact-Rational Transition Protocol (`detOneTransitionProto`) -/

/-- Exact rational readout for step `k'` of a transition from `DepPrefix`, matching `oneTransitionStepProto`'s
    `readoutStep` identically via `readoutStepRat_toReal` (**closes `D2` & `D3`**). -/
noncomputable def detReadoutStepRat {n m G : ℕ} (aExp uExp : ℕ)
    (dbun : DetSavedGroupBundle n m G) (p_pos_rat z_prev_rat : Fin m → RatPair)
    (k' : ℕ) (out : oneTransitionStepV ((2 : ℝ) ^ (-(aExp : ℤ))) ((2 : ℝ) ^ (-(uExp : ℤ))) dbun.toIdeal k')
    (i : Fin m) : RatPair :=
  let a : ℝ := (2 : ℝ) ^ (-(aExp : ℤ))
  let u : ℝ := (2 : ℝ) ^ (-(uExp : ℤ))
  let r := pauliR a
  let B := pauliB a
  let slotExp_u := pauliSlotCountExp m dbun.k uExp
  let slotExp_ki := if k' = 0 then (dbun.circ (dbun.grp i)).slotExp else slotExp_u
  let uExp_ki := if k' = 0 then dbun.tExp else uExp
  let B_k := if k' = 0 then rotStep r 1 * B else B
  let M_cell := 2 ^ (slotExp_ki + uExp_ki)
  have hN_eq : oneTransitionN u dbun.toIdeal k' i = 4 ^ slotExp_ki := by
    dsimp only [oneTransitionN, slotExp_ki, slotExp_u, DetSavedGroupBundle.toIdeal,
      DetPauliSavedCircuit.toIdeal, DetPauliSavedCircuit.L, u]
    split_ifs
    · rfl
    · exact pauliSlotCount_eq_pow_four_exp dbun.hk
  have hB_pos : 0 < B_k := by
    dsimp only [B_k, B, pauliB]
    split_ifs
    · have hR1 : 1 ≤ r := le_max_left 1 _
      rw [rotStep_one_eq r]
      exact Nat.mul_pos (by omega) (le_max_left 1 _)
    · exact le_max_left 1 _
  have hM_pos : 0 < M_cell := pow_pos (by norm_num) _
  let shots : Fin B_k → Fin (4 ^ slotExp_ki) → Bool × Fin M_cell := fun l s' =>
    let q : Fin (oneTransitionS u dbun.toIdeal k') :=
      oneTransitionShotEquiv u dbun.toIdeal k' ⟨i, Fin.cast hN_eq.symm s'⟩
    let cell := (out l q).2
    have hM_eq : oneTransitionM u dbun.toIdeal k' q = M_cell := by
      dsimp only [oneTransitionM]
      have hi_eq : ((oneTransitionShotEquiv u dbun.toIdeal k').symm q).1 = i := by simp [q]
      rw [hi_eq, hN_eq]
      have hu_eq : (if k' = 0 then dbun.toIdeal.t else u) = (2 : ℝ) ^ (-(uExp_ki : ℤ)) := by
        dsimp only [uExp_ki, DetSavedGroupBundle.toIdeal, u]; split_ifs <;> rfl
      rw [hu_eq]
      exact pauliOffsetCellCount_eq_pow2 slotExp_ki uExp_ki
    ((out l q).1, Fin.cast hM_eq cell)
  let d_ki := if k' = 0 then (p_pos_rat i).divSafe (z_prev_rat i) else RatPair.ofNat 1
  readoutStepRat d_ki uExp_ki slotExp_ki B_k M_cell hB_pos hM_pos shots

lemma detReadoutStepRat_toReal {n m G : ℕ} (aExp uExp : ℕ)
    (dbun : DetSavedGroupBundle n m G) (p_pos_rat z_prev_rat : Fin m → RatPair)
    (k' : ℕ) (out : oneTransitionStepV ((2 : ℝ) ^ (-(aExp : ℤ))) ((2 : ℝ) ^ (-(uExp : ℤ))) dbun.toIdeal k')
    (i : Fin m) :
    let a : ℝ := (2 : ℝ) ^ (-(aExp : ℤ))
    let u : ℝ := (2 : ℝ) ^ (-(uExp : ℤ))
    let r := pauliR a
    let B := pauliB a
    let d0 : Fin m → ℝ := fun i' => (p_pos_rat i').toReal / (z_prev_rat i').toReal
    let B_fn : ℕ → ℕ := fun j => if j = 0 then rotStep r 1 * B else B
    (detReadoutStepRat aExp uExp dbun p_pos_rat z_prev_rat k' out i).toReal =
      ((if k' = 0 then d0 i else 1) / (2 * (if k' = 0 then dbun.toIdeal.t else u) * (B_fn k' : ℝ))) *
        ∑ l : Fin (B_fn k'), (1 / Real.sqrt (oneTransitionN u dbun.toIdeal k' i : ℝ)) *
          ∑ q ∈ Finset.univ.filter (fun q : Fin (oneTransitionS u dbun.toIdeal k') =>
            ((oneTransitionShotEquiv u dbun.toIdeal k').symm q).1 = i),
            (signVal (out l q).1 + cellMidpoint (oneTransitionM u dbun.toIdeal k' q) (out l q).2) := by
  intro a u r B d0 B_fn
  unfold detReadoutStepRat
  dsimp only
  rw [readoutStepRat_toReal]
  let slotExp_u := pauliSlotCountExp m dbun.k uExp
  let slotExp_ki := if k' = 0 then (dbun.circ (dbun.grp i)).slotExp else slotExp_u
  let uExp_ki := if k' = 0 then dbun.tExp else uExp
  have hN_eq : oneTransitionN u dbun.toIdeal k' i = 4 ^ slotExp_ki := by
    dsimp only [oneTransitionN, slotExp_ki, slotExp_u, DetSavedGroupBundle.toIdeal,
      DetPauliSavedCircuit.toIdeal, DetPauliSavedCircuit.L, u]
    split_ifs
    · rfl
    · exact pauliSlotCount_eq_pow_four_exp dbun.hk
  have hd_eq : (if k' = 0 then (p_pos_rat i).divSafe (z_prev_rat i) else RatPair.ofNat 1).toReal =
      if k' = 0 then d0 i else 1 := by
    split_ifs
    · exact RatPair.toReal_divSafe_all _ _
    · simp [RatPair.toReal_ofNat]
  have hu_eq : (2 : ℝ) ^ (-(uExp_ki : ℤ)) = if k' = 0 then dbun.toIdeal.t else u := by
    dsimp only [uExp_ki, DetSavedGroupBundle.toIdeal, u]; split_ifs <;> rfl
  rw [hd_eq, hu_eq]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  · rw [hN_eq]
  · refine Finset.sum_bij (fun s' _ => oneTransitionShotEquiv u dbun.toIdeal k' ⟨i, Fin.cast hN_eq.symm s'⟩)
      (fun s' _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
      (fun s₁ _ s₂ _ h => by
        have h1 := (oneTransitionShotEquiv u dbun.toIdeal k').injective h
        have h2 : Fin.cast hN_eq.symm s₁ = Fin.cast hN_eq.symm s₂ := eq_of_heq (Sigma.mk.inj h1).2
        exact Fin.ext (by simpa using congrArg Fin.val h2))
      (fun q hq => by
        have hi : ((oneTransitionShotEquiv u dbun.toIdeal k').symm q).1 = i := (Finset.mem_filter.mp hq).2
        let idx : Fin (oneTransitionN u dbun.toIdeal k' i) := hi ▸ ((oneTransitionShotEquiv u dbun.toIdeal k').symm q).2
        refine ⟨Fin.cast hN_eq idx, Finset.mem_univ _, ?_⟩
        have hcast : Fin.cast hN_eq.symm (Fin.cast hN_eq idx) = idx := Fin.ext rfl
        rw [hcast]
        have hsig : (⟨i, idx⟩ : Σ i' : Fin m, Fin (oneTransitionN u dbun.toIdeal k' i')) =
            (oneTransitionShotEquiv u dbun.toIdeal k').symm q := by
          dsimp only [idx]
          generalize hq' : (oneTransitionShotEquiv u dbun.toIdeal k').symm q = p at hi ⊢
          rcases p with ⟨i', t'⟩
          dsimp only at hi
          subst hi; rfl
        rw [hsig, Equiv.apply_symm_apply])
      (fun s' _ => by
        congr 1
        have hM_eq : oneTransitionM u dbun.toIdeal k'
            (oneTransitionShotEquiv u dbun.toIdeal k' ⟨i, Fin.cast hN_eq.symm s'⟩) =
            2 ^ (slotExp_ki + uExp_ki) := by
          dsimp only [oneTransitionM]
          rw [Equiv.symm_apply_apply]
          dsimp only
          rw [hN_eq, ← hu_eq]
          exact pauliOffsetCellCount_eq_pow2 slotExp_ki uExp_ki
        unfold cellMidpoint
        simp only [Fin.val_cast, hM_eq]
        rfl)

/-- Extend a `DepPrefix` by deterministic default values (zero `Classical.choice`). -/
private def detExtendDepPrefix {α : ℕ → Type} (dflt : ∀ k, α k) {k : ℕ} (pref : DepPrefix α k) :
    (K : ℕ) → k ≤ K → DepPrefix α K
  | 0, hle => (Nat.eq_zero_of_le_zero hle) ▸ pref
  | K + 1, hle =>
      if h : k = K + 1 then h ▸ pref
      else (detExtendDepPrefix dflt pref K (by omega), dflt K)

private lemma depGet_detExtendDepPrefix {α : ℕ → Type} (dflt : ∀ k, α k)
    (k : ℕ) (pref : DepPrefix α k) (j : ℕ) (hj : j < k) :
    ∀ (K : ℕ) (hle : k ≤ K),
      depGet j (lt_of_lt_of_le hj hle) (detExtendDepPrefix dflt pref K hle) = depGet j hj pref
  | 0, hle => absurd (lt_of_lt_of_le hj hle) (Nat.not_lt_zero j)
  | K + 1, hle => by
      by_cases heq : k = K + 1
      · subst heq
        have h1 : detExtendDepPrefix dflt pref (K + 1) hle = pref := by
          unfold detExtendDepPrefix; simp
        rw [h1]
      · unfold detExtendDepPrefix
        simp only [heq, ↓reduceDIte]
        have hne : j ≠ K := by omega
        rw [depGet_succ_ne j (lt_of_lt_of_le hj hle) hne]
        exact depGet_detExtendDepPrefix dflt k pref j hj K (by omega)

/-- Shared L1-norm bound for exact-rational feedback field coefficients `fieldCoeffRat uExp (pathPredRat ...)`
    derived cleanly from `pauliFeedbackField_coeff_l1_le` + `detReadoutStepRat_toReal`. -/
private lemma detFieldCoeffRat_l1_le {n m G : ℕ}
    (aExp uExp : ℕ) (dbun : DetSavedGroupBundle n m G) (p_pos_rat z_prev_rat : Fin m → RatPair)
    {m_max L_max : ℕ} {t_min : ℝ} (ht_min_pos : 0 < t_min)
    (hm_le : m ≤ m_max) (hL_bun : ∀ g, (dbun.circ g).L ≤ L_max)
    (hL_u : pauliSlotCount m dbun.k ((2 : ℝ) ^ (-(uExp : ℤ))) ≤ L_max)
    (ht_bun : t_min ≤ dbun.toIdeal.t) (ht_u : t_min ≤ (2 : ℝ) ^ (-(uExp : ℤ)))
    (hd0 : ∀ i : Fin m, |(p_pos_rat i).toReal / (z_prev_rat i).toReal| ≤ 2)
    (h : DepPrefix (oneTransitionStepV ((2 : ℝ) ^ (-(aExp : ℤ))) ((2 : ℝ) ^ (-(uExp : ℤ))) dbun.toIdeal)
      (1 * rotStep (pauliR ((2 : ℝ) ^ (-(aExp : ℤ)))) 1 + 1))
    (j : Fin (1 * rotStep (pauliR ((2 : ℝ) ^ (-(aExp : ℤ)))) 1 + 1)) (hj : 0 < j.val) :
    let a : ℝ := (2 : ℝ) ^ (-(aExp : ℤ))
    let r := pauliR a
    (∑ i : Fin m, |(fieldCoeffRat uExp (pathPredRat r 1
      (fun k' : Fin (1 * (256 * r) + 1) =>
        if hk' : k'.val < j.val then
          detReadoutStepRat aExp uExp dbun p_pos_rat z_prev_rat k'.val
            (depGet k'.val (by have := j.isLt; have := rotStep_one_eq (pauliR ((2 : ℝ) ^ (-(aExp : ℤ)))); omega) h) i
        else RatPair.ofNat 0)
      ⟨j.val, by have := j.isLt; have hrot := rotStep_one_eq (pauliR ((2 : ℝ) ^ (-(aExp : ℤ)))); dsimp only [r, a]; omega⟩)).toReal|) ≤
      64 * (m_max : ℝ) * (pauliS a : ℝ) * Real.sqrt (L_max : ℝ) / t_min := by
  intro a r
  have hr1 : 1 ≤ r := le_max_left 1 _
  let u : ℝ := (2 : ℝ) ^ (-(uExp : ℤ))
  have hu_le1 : u ≤ 1 := by
    dsimp only [u]; rw [_root_.zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hcoeff := pauliFeedbackField_coeff_l1_le a u (by positivity) dbun.toIdeal
    (fun i => (p_pos_rat i).toReal) (fun i => (z_prev_rat i).toReal) hd0 hr1 ht_min_pos ht_bun ht_u
    hL_bun hL_u h j hj
  refine (le_of_eq ?_).trans (hcoeff.trans ?_)
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [fieldCoeffRat_toReal]
    have hp := pathPredRat_toReal (r := r) (g := 1) le_rfl hr1
      (fun k' : Fin (1 * (256 * r) + 1) =>
        if hk' : k'.val < j.val then
          detReadoutStepRat aExp uExp dbun p_pos_rat z_prev_rat k'.val
            (depGet k'.val (by have := j.isLt; have := rotStep_one_eq (pauliR ((2 : ℝ) ^ (-(aExp : ℤ)))); omega) h) i
        else RatPair.ofNat 0) j hj
    rw [hp]
    congr 1; congr 1
    unfold pathPred
    refine Finset.sum_congr rfl fun k' hk' => ?_
    have hklt : k'.val < j.val := (Finset.mem_filter.mp hk').2
    congr 1
    dsimp only
    rw [dite_eq_left hklt, dite_eq_left hklt]
    exact detReadoutStepRat_toReal aExp uExp dbun p_pos_rat z_prev_rat k'.val _ i
  · have hu2 : u ^ 2 ≤ 1 := by nlinarith [show 0 ≤ u by positivity]
    have hmR : (m : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast hm_le
    have hmu : (m : ℝ) * u ^ 2 ≤ (m_max : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hbase : 0 ≤ 64 * (pauliS a : ℝ) * Real.sqrt (L_max : ℝ) := by positivity
    have hnum := mul_le_mul_of_nonneg_right hmu hbase
    exact div_le_div_of_nonneg_right (by linarith) ht_min_pos.le

/-- Exact-rational single-step training protocol (`detOneTransitionStepProto`, ZERO `.choose`!).
    Uses `oneTransitionS`/`oneTransitionM`/`oneTransitionShotEquiv` directly for definitional alignment,
    exact power-of-2 offset cells (`D2`), exact `RatPair` readout & prediction (`D3`),
    and `detMultiSlotPOVM synth` with uniform `(R_trot, p_sk, p_bits)`! -/
noncomputable def detOneTransitionStepProto (synth : UniformFiniteSynth1) {n m G : ℕ}
    (aExp uExp : ℕ) (dbun : DetSavedGroupBundle n m G) (p_pos_rat z_prev_rat : Fin m → RatPair)
    (R_trot p_sk p_bits : ℕ) :
    ∀ k' : ℕ, DepPrefix (oneTransitionStepV ((2 : ℝ) ^ (-(aExp : ℤ))) ((2 : ℝ) ^ (-(uExp : ℤ))) dbun.toIdeal) k' →
      AdaptiveBatchProtocol (QubitVec n)
        (oneTransitionStepV ((2 : ℝ) ^ (-(aExp : ℤ))) ((2 : ℝ) ^ (-(uExp : ℤ))) dbun.toIdeal k') 2 :=
  let : Nonempty (Fin (4 * dbun.k)) := ⟨⟨0, by have := dbun.hk; omega⟩⟩
  let a : ℝ := (2 : ℝ) ^ (-(aExp : ℤ))
  let u : ℝ := (2 : ℝ) ^ (-(uExp : ℤ))
  let r := pauliR a
  let s := 1 * rotStep r 1
  let B := pauliB a
  let slotExp_u := pauliSlotCountExp m dbun.k uExp
  let L_u := pauliSlotCount m dbun.k u
  have hL_u_eq : L_u = 4 ^ slotExp_u := pauliSlotCount_eq_pow_four_exp dbun.hk
  let cellExp : ∀ k' : ℕ, Fin (oneTransitionS u dbun.toIdeal k') → ℕ := fun k' q =>
    let i := ((oneTransitionShotEquiv u dbun.toIdeal k').symm q).1
    (if k' = 0 then (dbun.circ (dbun.grp i)).slotExp else slotExp_u) + (if k' = 0 then dbun.tExp else uExp)
  have hM_pow2 : ∀ k' q, oneTransitionM u dbun.toIdeal k' q = 2 ^ (cellExp k' q) := fun k' q => by
    let i := ((oneTransitionShotEquiv u dbun.toIdeal k').symm q).1
    dsimp only [oneTransitionM, oneTransitionN, cellExp, DetSavedGroupBundle.toIdeal,
      DetPauliSavedCircuit.toIdeal, DetPauliSavedCircuit.L, u]
    split_ifs
    · exact pauliOffsetCellCount_eq_pow2 (dbun.circ (dbun.grp i)).slotExp dbun.tExp
    · rw [pauliSlotCount_eq_pow_four_exp dbun.hk]
      exact pauliOffsetCellCount_eq_pow2 slotExp_u uExp
  let B_fn : ℕ → ℕ := fun k' => if k' = 0 then rotStep r 1 * B else B
  let ShotV : ℕ → Type := fun k' => ∀ q : Fin (oneTransitionS u dbun.toIdeal k'), Bool × Fin (oneTransitionM u dbun.toIdeal k' q)
  fun k' pref =>
    if hk0 : k' = 0 then
      let oneShot : AdaptiveBatchProtocol (QubitVec n) (ShotV k') 2 :=
        protoBind (protoDepSeq G fun g => (dbun.circ g).detReadoutProto synth R_trot p_sk p_bits) fun trajs =>
          protoMap (fun cells q =>
            let it := (oneTransitionShotEquiv u dbun.toIdeal k').symm q
            let slotIdx : Fin (dbun.circ (dbun.grp it.1)).L := ⟨it.2.val, by
              have hlt := it.2.isLt; simp only [oneTransitionN, hk0, ↓reduceIte] at hlt; exact hlt⟩
            (WUP.FeedbackInfo.boolToQubit.symm (slotSignBit (trajs (dbun.grp it.1) slotIdx) (dbun.posInGrp it.1)), cells q))
            (detOffsetCellsProto (oneTransitionS u dbun.toIdeal k') (cellExp k')
              (oneTransitionM u dbun.toIdeal k') (hM_pow2 k'))
      protoRepeat (B_fn k') oneShot
    else if hk_lt : k' < s + 1 then
      let y_rat : Fin (1 * (256 * r) + 1) → Fin m → RatPair := fun j i =>
        if hj : j.val < k' then detReadoutStepRat aExp uExp dbun p_pos_rat z_prev_rat j.val (depGet j.val hj pref) i
        else RatPair.ofNat 0
      let cHat_rat : Fin m → RatPair := fun i =>
        pathPredRat r 1 (fun j => y_rat j i) ⟨k', by have := rotStep_one_eq r; dsimp only [s] at hk_lt; omega⟩
      let cF_rat : Fin m → RatPair := fun i => fieldCoeffRat uExp (cHat_rat i)
      let oneShot : AdaptiveBatchProtocol (QubitVec n) (ShotV k') 2 :=
        protoBind (singleCopyStep (detMultiSlotPOVM synth dbun.hk dbun.P_pos cF_rat dbun.P_pos
            (pauliTwoLamRat uExp slotExp_u) R_trot p_sk p_bits (4 ^ slotExp_u))) fun traj =>
          protoMap (fun cells q =>
            let it := (oneTransitionShotEquiv u dbun.toIdeal k').symm q
            let slotIdx : Fin (4 ^ slotExp_u) := ⟨it.2.val, by
              have hlt := it.2.isLt; simp only [oneTransitionN, hk0, ↓reduceIte] at hlt
              exact lt_of_lt_of_eq hlt hL_u_eq⟩
            (WUP.FeedbackInfo.boolToQubit.symm (slotSignBit (traj slotIdx) it.1), cells q))
            (detOffsetCellsProto (oneTransitionS u dbun.toIdeal k') (cellExp k')
              (oneTransitionM u dbun.toIdeal k') (hM_pow2 k'))
      protoRepeat (B_fn k') oneShot
    else
      protoRepeat (B_fn k') (protoMap (fun cells q => (false, cells q))
        (detOffsetCellsProto (oneTransitionS u dbun.toIdeal k') (cellExp k')
          (oneTransitionM u dbun.toIdeal k') (hM_pow2 k')))

/-- Build an exact-rational `DetPauliSavedCircuit n m` from a training prefix (ZERO reals!). -/
noncomputable def detOneTransitionBuildCircuit {n m G : ℕ} (aExp uExp : ℕ)
    (dbun : DetSavedGroupBundle n m G) (p_pos_rat z_prev_rat : Fin m → RatPair)
    (h : DepPrefix (oneTransitionStepV ((2 : ℝ) ^ (-(aExp : ℤ))) ((2 : ℝ) ^ (-(uExp : ℤ))) dbun.toIdeal)
      (1 * rotStep (pauliR ((2 : ℝ) ^ (-(aExp : ℤ)))) 1 + 1)) :
    DetPauliSavedCircuit n m :=
  let r := pauliR ((2 : ℝ) ^ (-(aExp : ℤ)))
  have hr1 : 1 ≤ r := le_max_left 1 _
  { P_pos := dbun.P_pos
    uExp := uExp
    slotExp := pauliSlotCountExp m dbun.k uExp
    k := dbun.k
    hk := dbun.hk
    isCold := false
    rRot := r
    hrRot := hr1
    fieldCoeffsRat := fun j i =>
      have hj_lt : j.val < 256 * r := by simp
      let y_rat : Fin (1 * (256 * r) + 1) → RatPair := fun k' =>
        if hk' : k'.val < j.val + 1 then
          detReadoutStepRat aExp uExp dbun p_pos_rat z_prev_rat k'.val
            (depGet k'.val (by have := rotStep_one_eq (pauliR ((2 : ℝ) ^ (-(aExp : ℤ)))); dsimp only [r] at hj_lt; omega) h) i
        else RatPair.ofNat 0
      fieldCoeffRat uExp (pathPredRat r 1 y_rat ⟨j.val + 1, by omega⟩) }

lemma detOneTransitionBuildCircuit_toIdeal {n m G : ℕ} (aExp uExp : ℕ)
    (ha_le : (2 : ℝ) ^ (-(aExp : ℤ)) ≤ 1 / 8)
    (dbun : DetSavedGroupBundle n m G) (p_pos_rat z_prev_rat : Fin m → RatPair)
    (h : DepPrefix (oneTransitionStepV ((2 : ℝ) ^ (-(aExp : ℤ))) ((2 : ℝ) ^ (-(uExp : ℤ))) dbun.toIdeal)
      (1 * rotStep (pauliR ((2 : ℝ) ^ (-(aExp : ℤ)))) 1 + 1)) :
    (detOneTransitionBuildCircuit aExp uExp dbun p_pos_rat z_prev_rat h).toIdeal =
      oneTransitionBuildCircuit ((2 : ℝ) ^ (-(aExp : ℤ))) ((2 : ℝ) ^ (-(uExp : ℤ))) (by positivity)
        (by positivity) ha_le ⟨aExp, rfl⟩ dbun.toIdeal
        (fun i => (p_pos_rat i).toReal) (fun i => (z_prev_rat i).toReal) h := by
  let a : ℝ := (2 : ℝ) ^ (-(aExp : ℤ))
  let u : ℝ := (2 : ℝ) ^ (-(uExp : ℤ))
  let r := pauliR a
  have hr1 : 1 ≤ r := le_max_left 1 _
  have hs_eq : 256 * r = 1 * rotStep r 1 := by rw [one_mul, rotStep_one_eq]
  have hL_eq : 4 ^ (pauliSlotCountExp m dbun.k uExp) = pauliSlotCount m dbun.k u :=
    (pauliSlotCount_eq_pow_four_exp dbun.hk).symm
  have haux : ∀ (L₁ L₂ : ℕ) (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂) (n₁ n₂ : ℕ) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
      (hL : L₁ = L₂) (hn : n₁ = n₂)
      (w₁ : ProbDistribution (Fin n₁)) (w₂ : ProbDistribution (Fin n₂))
      (f₁ : Fin n₁ → HermitianMat (QubitVec n) ℂ) (f₂ : Fin n₂ → HermitianMat (QubitVec n) ℂ),
      (∀ j : Fin n₁, (w₁ j : ℝ) = (w₂ (Fin.cast hn j) : ℝ)) →
      (∀ j : Fin n₁, f₁ j = f₂ (Fin.cast hn j)) →
      ({ P_pos := dbun.P_pos, u := u, hu := by positivity, k := dbun.k, hk := dbun.hk,
         L := L₁, hL := hL₁, nMix := n₁, hnMix := hn₁, weights := w₁, fields := f₁ } : PauliSavedCircuit n m) =
      ({ P_pos := dbun.P_pos, u := u, hu := by positivity, k := dbun.k, hk := dbun.hk,
         L := L₂, hL := hL₂, nMix := n₂, hnMix := hn₂, weights := w₂, fields := f₂ } : PauliSavedCircuit n m) := by
    intro L₁ L₂ hL₁ hL₂ n₁ n₂ hn₁ hn₂ hL hn w₁ w₂ f₁ f₂ hw hf
    subst hL; subst hn
    congr 1
    · ext j; exact hw j
    · funext j; exact hf j
  refine haux _ _ _ _ _ _ _ _ hL_eq hs_eq _ _ _ _ (fun j => ?_) (fun j => ?_)
  · change ((probMap (Fin.cast rfl) (wPiIdealDist r hr1)) j : ℝ) = _
    rw [probMap_apply]
    have hfilt : Finset.univ.filter (fun x : Fin (256 * r) => Fin.cast rfl x = j) = {j} := by
      ext x; simp
    rw [hfilt, Finset.sum_singleton]
    dsimp only [wPiIdealDist]; rw [probMk'_val, probMk'_val]; rfl
  · rw [pauliFeedbackField_eq_pauliSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    dsimp only [detOneTransitionBuildCircuit]
    rw [fieldCoeffRat_toReal]
    congr 1
    let j' : Fin (1 * rotStep r 1 + 1) := ⟨j.val + 1, by have := j.isLt; omega⟩
    have hp := pathPredRat_toReal (r := r) (g := 1) le_rfl hr1
      (fun k' : Fin (1 * (256 * r) + 1) =>
        if hk' : k'.val < j.val + 1 then
          detReadoutStepRat aExp uExp dbun p_pos_rat z_prev_rat k'.val
            (depGet k'.val (by have hj := j.isLt; have := rotStep_one_eq (pauliR ((2 : ℝ) ^ (-(aExp : ℤ)))); dsimp only [r, a] at hj ⊢; omega) h) i
        else RatPair.ofNat 0) j' (Nat.succ_pos j.val)
    rw [hp]
    unfold pathPred
    refine Finset.sum_congr rfl fun k' hk' => ?_
    have hklt : k'.val < j.val + 1 := (Finset.mem_filter.mp hk').2
    congr 1
    dsimp only
    simp only [Fin.val_cast, hklt, ↓reduceDIte]
    exact detReadoutStepRat_toReal aExp uExp dbun p_pos_rat z_prev_rat k'.val _ i

/-- **100% Deterministic Exact-Rational One-Transition Protocol (`detOneTransitionProto`, ZERO `.choose`!):** -/
noncomputable def detOneTransitionProto (synth : UniformFiniteSynth1) {n m G : ℕ}
    (aExp uExp E : ℕ) (dbun : DetSavedGroupBundle n m G) (p_pos_rat z_prev_rat : Fin m → RatPair)
    (R_trot p_sk p_bits : ℕ) :
    AdaptiveBatchProtocol (QubitVec n) (DetTransitionAttemptOut n m) 2 :=
  let a : ℝ := (2 : ℝ) ^ (-(aExp : ℤ))
  let s := 1 * rotStep (pauliR a) 1
  protoBind (depPathBatchProto (oneTransitionStepV a ((2 : ℝ) ^ (-(uExp : ℤ))) dbun.toIdeal)
      (detOneTransitionStepProto synth aExp uExp dbun p_pos_rat z_prev_rat R_trot p_sk p_bits) (s + 1)) fun h =>
    let C_out := detOneTransitionBuildCircuit aExp uExp dbun p_pos_rat z_prev_rat h
    let V_E := pauliV a E
    have hVE : 0 < V_E := le_max_left 1 _
    protoMap (fun bellOuts : Fin V_E → (Fin n → Qubit × Qubit) =>
      let zNewRat : Fin m → RatPair := fun i => bellTallyRat hVE (dbun.P_pos i) bellOuts
      { outCircuit := C_out
        zNewRat := zNewRat
        passed := fun i => ((p_pos_rat i).mul ⟨1, 2, by norm_num⟩).leCheck (zNewRat i).abs })
      (protoRepeat V_E (C_out.detBellCompareProto synth R_trot p_sk p_bits))

lemma detOneTransitionProto_copies_le (synth : UniformFiniteSynth1) {n m G : ℕ}
    (aExp uExp E : ℕ) (dbun : DetSavedGroupBundle n m G) (p_pos_rat z_prev_rat : Fin m → RatPair)
    (R_trot p_sk p_bits : ℕ)
    (τ : AdaptiveBatchProtocol.Transcript
      (detOneTransitionProto synth aExp uExp E dbun p_pos_rat z_prev_rat R_trot p_sk p_bits)) :
    let a : ℝ := (2 : ℝ) ^ (-(aExp : ℤ))
    AdaptiveBatchProtocol.transcriptCopies τ ≤ G * pauliN a + pauliN a + 2 * pauliV a E := by
  intro a
  let : Nonempty (Fin (4 * dbun.k)) := ⟨⟨0, by have := dbun.hk; omega⟩⟩
  unfold detOneTransitionProto at τ ⊢
  refine protoBind_transcriptCopies_le (C₁ := G * pauliN a + pauliN a) (C₂ := 2 * pauliV a E) _ _ ?_ ?_ τ
  · intro τ₁
    have hsum := depPathBatchProto_copies_le (oneTransitionStepV a ((2 : ℝ) ^ (-(uExp : ℤ))) dbun.toIdeal)
      (detOneTransitionStepProto synth aExp uExp dbun p_pos_rat z_prev_rat R_trot p_sk p_bits)
      (fun k' => if k' = 0 then rotStep (pauliR a) 1 * pauliB a * G else pauliB a) (fun k' pref τk => by
        revert τk
        dsimp only [detOneTransitionStepProto]
        by_cases hk0 : k' = 0
        · subst hk0
          rw [dite_eq_left rfl]
          simp only [↓reduceIte]
          intro τk
          exact protoRepeat_copies_le (C := G) (rotStep (pauliR a) 1 * pauliB a) _
            (fun τs => (protoBind_transcriptCopies_le (C₁ := G) (C₂ := 0) _ _ (fun τd =>
              (protoDepSeq_copies_le G _ (fun _ => 1)
                (fun g τg => (dbun.circ g).detReadoutProto_copies synth R_trot p_sk p_bits τg) τd).trans_eq (by simp))
              (fun _ τo => (protoMap_transcriptCopies _ _ τo).trans_le
                (detOffsetCellsProto_copies _ _ _ _ (protoBindTranscriptEquiv _ _ τo).1).le) τs).trans_eq (Nat.add_zero G)) τk
        · rw [dite_eq_right hk0]
          by_cases hklt : k' < 1 * rotStep (pauliR a) 1 + 1
          · rw [dite_eq_left hklt]
            intro τk
            have hrep := protoRepeat_copies_le (C := 1) (if k' = 0 then rotStep (pauliR a) 1 * pauliB a else pauliB a) _
              (fun τs => (protoBind_transcriptCopies_le (C₁ := 1) (C₂ := 0) _ _
                (fun τm => (singleCopyStep_copies _ τm).le)
                (fun _ τo => (protoMap_transcriptCopies _ _ τo).trans_le
                  (detOffsetCellsProto_copies _ _ _ _ (protoBindTranscriptEquiv _ _ τo).1).le) τs).trans_eq (Nat.add_zero 1)) τk
            simpa only [hk0, ↓reduceIte, mul_one] using hrep
          · rw [dite_eq_right hklt]
            intro τk
            have hrep := protoRepeat_copies_le (C := 0) (if k' = 0 then rotStep (pauliR a) 1 * pauliB a else pauliB a) _
              (fun τs => (protoMap_transcriptCopies _ _ τs).trans_le
                (detOffsetCellsProto_copies _ _ _ _ (protoBindTranscriptEquiv _ _ τs).1).le) τk
            exact hrep.trans (by simp)
        ) (1 * rotStep (pauliR a) 1 + 1) τ₁
    have hcalc : (∑ k' ∈ Finset.range (1 * rotStep (pauliR a) 1 + 1),
        (if k' = 0 then rotStep (pauliR a) 1 * pauliB a * G else pauliB a)) =
        G * pauliN a + pauliN a := by
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, Nat.succ_ne_zero, Finset.sum_const, Finset.card_range, smul_eq_mul,
        one_mul, pauliN, pauliS]
      ring
    exact hsum.trans_eq hcalc
  · intro h τ₂
    dsimp only at τ₂ ⊢
    exact (protoMap_transcriptCopies _ _ τ₂).trans_le
      ((protoRepeat_copies_le (C := 2) (pauliV a E) _
        (fun τb => (detOneTransitionBuildCircuit aExp uExp dbun p_pos_rat z_prev_rat h).detBellCompareProto_copies
          synth R_trot p_sk p_bits τb) (protoBindTranscriptEquiv _ _ τ₂).1).trans_eq (by ring))

/-- Step-0 TV lemma for `detOneTransitionStepProto`. -/
private lemma detOneTransitionStepProto_tv_zero (synth : UniformFiniteSynth1) {n m G : ℕ} (hG : 1 ≤ G)
    (aExp uExp : ℕ) (dbun : DetSavedGroupBundle n m G) (p_pos_rat z_prev_rat : Fin m → RatPair)
    (R_trot p_sk p_bits : ℕ) (hR : 1 ≤ R_trot) (hp : 1 ≤ p_sk)
    {m_max L_max : ℕ} {D_max α_step : ℝ}
    (hmG_le : ∀ g, dbun.mGrp g ≤ m_max)
    (hL_bun : ∀ g, (dbun.circ g).L ≤ L_max)
    (hnMix_bun : ∀ g, (dbun.circ g).nMix ≤ pauliS ((2 : ℝ) ^ (-(aExp : ℤ))))
    (hD_bun : ∀ g j, (∑ i : Fin (dbun.mGrp g), |((dbun.circ g).fieldCoeffsRat j i).toReal|) +
      |(pauliTwoLamRat (dbun.circ g).uExp (dbun.circ g).slotExp).toReal| * (dbun.mGrp g : ℝ) / 2 ≤ D_max)
    (hD2 : D_max ^ 2 / (2 * (R_trot : ℝ)) ≤ α_step / 2)
    (hsyn : (R_trot : ℝ) * ((2 * m_max : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_sk : ℝ)) ≤ α_step / 2)
    (pref : DepPrefix (oneTransitionStepV ((2 : ℝ) ^ (-(aExp : ℤ))) ((2 : ℝ) ^ (-(uExp : ℤ))) dbun.toIdeal) 0)
    (ρ : MState (QubitVec n)) :
    let a : ℝ := (2 : ℝ) ^ (-(aExp : ℤ))
    let u : ℝ := (2 : ℝ) ^ (-(uExp : ℤ))
    ProtoOutTVLe id
      (detOneTransitionStepProto synth aExp uExp dbun p_pos_rat z_prev_rat R_trot p_sk p_bits 0 pref)
      (oneTransitionStepProto a u (by positivity) dbun.toIdeal
        (fun i => (p_pos_rat i).toReal) (fun i => (z_prev_rat i).toReal) 0 pref)
      (AdaptiveBatchProtocol.iidSupply ρ)
      (((rotStep (pauliR a) 1 * pauliB a * G : ℕ) : ℝ) *
        detCopyTVErr (pauliS a) m_max L_max D_max α_step p_bits) := by
  intro a u
  have hD_nn : 0 ≤ D_max := by
    have h0 := hD_bun ⟨0, hG⟩ ⟨0, (dbun.circ ⟨0, hG⟩).hnMix⟩
    exact le_trans (by positivity) h0
  have hα : 0 ≤ α_step := by
    have h0 : (0 : ℝ) ≤ D_max ^ 2 / (2 * (R_trot : ℝ)) := by positivity
    linarith
  have hdep_tv : ProtoOutTVLe (fun f => f)
      (protoDepSeq G fun g => (dbun.circ g).detReadoutProto synth R_trot p_sk p_bits)
      (protoDepSeq G fun g => (dbun.toIdeal.circ g).readoutProto)
      (AdaptiveBatchProtocol.iidSupply ρ)
      (∑ g : Fin G,
        (((dbun.circ g).nMix : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)) +
          ((dbun.circ g).L : ℝ) * (α_step + 2 * (dbun.mGrp g : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ))))) :=
    ProtoOutTVLe.protoDepSeq G (fun _ => id) _ _ (AdaptiveBatchProtocol.iidSupply ρ) _
      (fun g => (dbun.circ g).detReadoutProto_tv synth R_trot p_sk p_bits hR hp (hD_bun g) hD2
        (le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (by exact_mod_cast (show dbun.mGrp g + dbun.mGrp g ≤ 2 * m_max by have := hmG_le g; omega))
          (Nat.cast_nonneg _)) (by positivity)) hsyn) ρ)
  have hsum_le : ∑ g : Fin G,
      (((dbun.circ g).nMix : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)) +
        ((dbun.circ g).L : ℝ) * (α_step + 2 * (dbun.mGrp g : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)))) ≤
      (G : ℝ) * detCopyTVErr (pauliS a) m_max L_max D_max α_step p_bits := by
    calc ∑ g : Fin G, _ ≤ ∑ _g : Fin G, detCopyTVErr (pauliS a) m_max L_max D_max α_step p_bits := by
          refine Finset.sum_le_sum fun g _ => ?_
          unfold detCopyTVErr
          have h1 : ((dbun.circ g).nMix : ℝ) ≤ (pauliS a : ℝ) := by exact_mod_cast hnMix_bun g
          have h2 : ((dbun.circ g).L : ℝ) ≤ (L_max : ℝ) := by exact_mod_cast hL_bun g
          have h3 : (dbun.mGrp g : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast hmG_le g
          have h2p : (0 : ℝ) ≤ (2 : ℝ) ^ (-(p_bits : ℝ)) := by positivity
          have hmL : ((dbun.circ g).L : ℝ) * (dbun.mGrp g : ℝ) ≤ (L_max : ℝ) * (m_max : ℝ) :=
            mul_le_mul h2 h3 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          nlinarith
      _ = (G : ℝ) * detCopyTVErr (pauliS a) m_max L_max D_max α_step p_bits := by simp
  have hdep_tv' := hdep_tv.mono hsum_le
  dsimp only [detOneTransitionStepProto, oneTransitionStepProto]
  rw [dite_eq_left (rfl : (0 : ℕ) = 0), dite_eq_left (rfl : (0 : ℕ) = 0)]
  refine (ProtoOutTVLe.protoRepeat (π := id)
    (ProtoOutTVLe.protoBindVal (πα := fun f => f) (πβ := id) hdep_tv' fun trajs =>
      ProtoOutTVLe.protoMap (π' := id) (detOffsetCellsProto_tv_zero _ _ _ _ _ _) (fun _ => rfl))
    _).mono ?_
  have h1 : (((if (0 : ℕ) = 0 then rotStep (pauliR a) 1 * pauliB a else pauliB a : ℕ) : ℝ)) *
      ((G : ℝ) * detCopyTVErr (pauliS a) m_max L_max D_max α_step p_bits + 0) =
      ((rotStep (pauliR a) 1 * pauliB a * G : ℕ) : ℝ) *
        detCopyTVErr (pauliS a) m_max L_max D_max α_step p_bits := by
    simp only [↓reduceIte, add_zero, Nat.cast_mul]; ring
  exact le_of_eq h1

/-- Standalone cast-length TV bound between `detMultiSlotPOVM` (`4^slotExp_u` slots)
    and `multiSlotPOVM` (`pauliSlotCount` slots), keeping `detOneTransitionStepProto_tv_pos` free of `whnf` blowup. -/
private lemma detMultiSlot_cast_tv (synth : UniformFiniteSynth1) {n m k L₁ L₂ : ℕ}
    (hk : 1 ≤ k) (hEq : L₁ = L₂) (P_pos : Fin m → PauliString n)
    (cF_rat : Fin m → RatPair) (lamRat : RatPair) (F : HermitianMat (QubitVec n) ℂ) (lam : ℝ)
    (R_trot p_sk p_bits : ℕ) (hR : 1 ≤ R_trot) (hp : 1 ≤ p_sk)
    {α_step : ℝ}
    (hD2 : ((∑ i : Fin m, |(cF_rat i).toReal|) + |lamRat.toReal| * (m : ℝ) / 2) ^ 2 / (2 * (R_trot : ℝ)) ≤ α_step / 2)
    (hsyn : (R_trot : ℝ) * ((m + m : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_sk : ℝ)) ≤ α_step / 2)
    (hH : (∑ i : Fin m, (cF_rat i).toReal • pauliHerm (P_pos i)) = F)
    (hlam : lamRat.toReal = lam) (ρ : MState (QubitVec n)) :
    let : Nonempty (Fin (4 * k)) := ⟨⟨0, by omega⟩⟩
    ProtoOutTVLe (fun (traj : Fin L₁ → SlotOutcome m k) (t : Fin L₂) => traj (Fin.cast hEq.symm t))
      (singleCopyStep (detMultiSlotPOVM synth hk P_pos cF_rat P_pos lamRat R_trot p_sk p_bits L₁))
      (singleCopyStep (multiSlotPOVM F (fun i => singleTestOp (P_pos i)) lam hk L₂))
      (AdaptiveBatchProtocol.iidSupply ρ)
      ((L₁ : ℝ) * (α_step + 2 * (m : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)))) := by
  classical
  intro inst f hf0 hf1

  let π := fun (traj : Fin L₁ → SlotOutcome m k) (t : Fin L₂) => traj (Fin.cast hEq.symm t)
  have h1 := probExpect_transcript_eq_output
    (P := singleCopyStep (detMultiSlotPOVM synth hk P_pos cF_rat P_pos lamRat R_trot p_sk p_bits L₁))
    (sup := AdaptiveBatchProtocol.iidSupply ρ) (f := fun traj => f (π traj))
  have h2 := probExpect_transcript_eq_output
    (P := singleCopyStep (multiSlotPOVM F (fun i => singleTestOp (P_pos i)) lam hk L₂))
    (sup := AdaptiveBatchProtocol.iidSupply ρ) (f := f)
  rw [h1, h2, singleCopyStep_outputLaw, singleCopyStep_outputLaw]
  have hmap : probExpect ((detMultiSlotPOVM synth hk P_pos cF_rat P_pos lamRat R_trot p_sk p_bits L₁).measure ρ)
        (fun traj => f (π traj)) =
      probExpect (probMap π ((detMultiSlotPOVM synth hk P_pos cF_rat P_pos lamRat R_trot p_sk p_bits L₁).measure ρ)) f := by
    unfold probExpect
    simp_rw [probMap_apply, Finset.sum_mul]
    rw [← Finset.sum_fiberwise_of_maps_to (g := π) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x hx => ?_
    rw [(Finset.mem_filter.mp hx).2]
  rw [hmap]
  refine (probExpect_diff_le_tvDist _ _ f hf0 hf1).trans ?_
  subst hEq

  have hmap_id : probMap π ((detMultiSlotPOVM synth hk P_pos cF_rat P_pos lamRat R_trot p_sk p_bits L₁).measure ρ) =
      (detMultiSlotPOVM synth hk P_pos cF_rat P_pos lamRat R_trot p_sk p_bits L₁).measure ρ := by
    ext x; rw [probMap_apply]
    have hfilt : Finset.univ.filter (fun z => π z = x) = {x} := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]; rfl
    rw [hfilt, Finset.sum_singleton]
  rw [hmap_id, ← hH, ← hlam]
  exact detMultiSlotPOVM_tvDist_le synth hk P_pos cF_rat P_pos lamRat R_trot p_sk p_bits L₁ hR hp hD2 hsyn ρ
set_option maxHeartbeats 950000 in
/-- Positive-step TV lemma (`0 < k' < s + 1`) for `detOneTransitionStepProto`. -/
private lemma detOneTransitionStepProto_tv_pos (synth : UniformFiniteSynth1) {n m G : ℕ}
    (aExp uExp : ℕ) (dbun : DetSavedGroupBundle n m G) (p_pos_rat z_prev_rat : Fin m → RatPair)
    (R_trot p_sk p_bits : ℕ) (hR : 1 ≤ R_trot) (hp : 1 ≤ p_sk)
    {m_max L_max : ℕ} {t_min α_step : ℝ} (ht_min_pos : 0 < t_min)
    (hm_le : m ≤ m_max) (hL_bun : ∀ g, (dbun.circ g).L ≤ L_max)
    (hL_u : pauliSlotCount m dbun.k ((2 : ℝ) ^ (-(uExp : ℤ))) ≤ L_max)
    (ht_bun : t_min ≤ dbun.toIdeal.t) (ht_u : t_min ≤ (2 : ℝ) ^ (-(uExp : ℤ)))
    (hd0 : ∀ i : Fin m, |(p_pos_rat i).toReal / (z_prev_rat i).toReal| ≤ 2)
    (hD2 : (64 * (m_max : ℝ) * (pauliS ((2 : ℝ) ^ (-(aExp : ℤ))) : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ)) ^ 2 /
        (2 * (R_trot : ℝ)) ≤ α_step / 2)
    (hsyn : (R_trot : ℝ) * ((2 * m_max : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_sk : ℝ)) ≤ α_step / 2)
    {k' : ℕ} (hk0 : k' ≠ 0) (hklt : k' < 1 * rotStep (pauliR ((2 : ℝ) ^ (-(aExp : ℤ)))) 1 + 1)
    (pref : DepPrefix (oneTransitionStepV ((2 : ℝ) ^ (-(aExp : ℤ))) ((2 : ℝ) ^ (-(uExp : ℤ))) dbun.toIdeal) k')
    (ρ : MState (QubitVec n)) :
    let a : ℝ := (2 : ℝ) ^ (-(aExp : ℤ))
    let u : ℝ := (2 : ℝ) ^ (-(uExp : ℤ))
    let D_max : ℝ := 64 * (m_max : ℝ) * (pauliS a : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ)
    ProtoOutTVLe id
      (detOneTransitionStepProto synth aExp uExp dbun p_pos_rat z_prev_rat R_trot p_sk p_bits k' pref)
      (oneTransitionStepProto a u (by positivity) dbun.toIdeal
        (fun i => (p_pos_rat i).toReal) (fun i => (z_prev_rat i).toReal) k' pref)
      (AdaptiveBatchProtocol.iidSupply ρ)
      ((pauliB a : ℝ) * detCopyTVErr (pauliS a) m_max L_max D_max α_step p_bits) := by
  intro a u D_max

  let r := pauliR a
  have hr1 : 1 ≤ r := le_max_left 1 _
  have hu_le1 : u ≤ 1 := by
    dsimp only [u]; rw [_root_.zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  let slotExp_u := pauliSlotCountExp m dbun.k uExp
  have hL_u_eq : pauliSlotCount m dbun.k u = 4 ^ slotExp_u := pauliSlotCount_eq_pow_four_exp dbun.hk
  have hklt_r : k' < 1 * (256 * r) + 1 := by
    have hrot := rotStep_one_eq r
    dsimp only [r, a] at hrot ⊢
    omega
  let dflt : ∀ j : ℕ, oneTransitionStepV a u dbun.toIdeal j := fun _ _ _ => (false, ⟨0, le_max_left 1 _⟩)
  let h_full := detExtendDepPrefix dflt pref (1 * rotStep r 1 + 1) (le_of_lt hklt)
  let y_rat : Fin (1 * (256 * r) + 1) → Fin m → RatPair := fun j i =>
    if hj : j.val < k' then detReadoutStepRat aExp uExp dbun p_pos_rat z_prev_rat j.val (depGet j.val hj pref) i
    else RatPair.ofNat 0
  let cF_rat : Fin m → RatPair := fun i =>
    fieldCoeffRat uExp (pathPredRat r 1 (fun j => y_rat j i) ⟨k', hklt_r⟩)
  have hD_le : (∑ i : Fin m, |(cF_rat i).toReal|) + |(pauliTwoLamRat uExp slotExp_u).toReal| * (m : ℝ) / 2 ≤ D_max := by
    have hlam_le : |(pauliTwoLamRat uExp slotExp_u).toReal| * (m : ℝ) / 2 ≤ (m_max : ℝ) := by
      rw [pauliTwoLamRat_toReal, abs_of_nonneg (by positivity)]
      have hsqrt1 : (1 : ℝ) ≤ Real.sqrt ((4 ^ slotExp_u : ℕ) : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by positivity), one_pow]
        exact_mod_cast (Nat.one_le_pow slotExp_u 4 (by norm_num))
      have hdiv : 2 * u / Real.sqrt ((4 ^ slotExp_u : ℕ) : ℝ) ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      have hmR : (m : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast hm_le
      nlinarith
    have hcoeff := detFieldCoeffRat_l1_le aExp uExp dbun p_pos_rat z_prev_rat ht_min_pos hm_le
      hL_bun hL_u ht_bun ht_u hd0 h_full ⟨k', hklt⟩ (Nat.pos_of_ne_zero hk0)
    have hsum_le : (∑ i : Fin m, |(cF_rat i).toReal|) ≤
        64 * (m_max : ℝ) * (pauliS a : ℝ) * Real.sqrt (L_max : ℝ) / t_min := by
      refine (le_of_eq ?_).trans hcoeff
      refine Finset.sum_congr rfl fun i _ => ?_
      refine congrArg (fun fn => |(fieldCoeffRat uExp (pathPredRat r 1 fn ⟨k', hklt_r⟩)).toReal|) ?_
      funext j
      dsimp only [y_rat]
      split_ifs with hj
      · rw [depGet_detExtendDepPrefix dflt k' pref j.val hj (1 * rotStep r 1 + 1) (le_of_lt hklt)]
      · rfl
    dsimp only [D_max]; linarith

  have hD2_cur : ((∑ i : Fin m, |(cF_rat i).toReal|) +
      |(pauliTwoLamRat uExp slotExp_u).toReal| * (m : ℝ) / 2) ^ 2 / (2 * (R_trot : ℝ)) ≤ α_step / 2 := by
    refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) hD2
    exact pow_le_pow_left₀ (by positivity) hD_le 2
  have hsyn_cur : (R_trot : ℝ) * ((m + m : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_sk : ℝ)) ≤ α_step / 2 := by
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by exact_mod_cast (show m + m ≤ 2 * m_max by omega)) (Nat.cast_nonneg _)) (by positivity)) hsyn
  dsimp only [detOneTransitionStepProto, oneTransitionStepProto]
  rw [dite_eq_right hk0, dite_eq_left hklt, dite_eq_right hk0, dite_eq_left hklt]

  let : Nonempty (Fin (4 * dbun.k)) := ⟨⟨0, by have := dbun.hk; omega⟩⟩
  have hlam_eq : (pauliTwoLamRat uExp slotExp_u).toReal = 2 * u / Real.sqrt ((pauliSlotCount m dbun.k u : ℕ) : ℝ) := by
    rw [pauliTwoLamRat_toReal, hL_u_eq]

  refine (ProtoOutTVLe.protoRepeat (π := id)
    (ε := ((4 ^ slotExp_u : ℕ) : ℝ) * (α_step + 2 * (m : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ))) + 0)
    ?_ _).mono ?_

  · refine ProtoOutTVLe.protoBindVal
      (πα := fun (traj : Fin (4 ^ slotExp_u) → SlotOutcome m dbun.k)
                 (t : Fin (pauliSlotCount m dbun.k u)) => traj (Fin.cast hL_u_eq t))
      (πβ := id) ?_ ?_

    · refine detMultiSlot_cast_tv synth dbun.hk hL_u_eq.symm dbun.P_pos cF_rat
        (pauliTwoLamRat uExp slotExp_u) _ (2 * u / Real.sqrt (pauliSlotCount m dbun.k u : ℝ))
        R_trot p_sk p_bits hR hp hD2_cur hsyn_cur ?_ hlam_eq ρ

      rw [pauliFeedbackField_eq_pauliSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      dsimp only [cF_rat]
      rw [fieldCoeffRat_toReal]
      congr 1
      have hp := pathPredRat_toReal (r := r) (g := 1) le_rfl hr1 (fun j => y_rat j i) ⟨k', hklt⟩ (Nat.pos_of_ne_zero hk0)
      rw [hp]; unfold pathPred
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjlt : j.val < k' := (Finset.mem_filter.mp hj).2
      congr 1
      dsimp only [y_rat]
      rw [dite_eq_left hjlt, dite_eq_left hjlt]
      exact detReadoutStepRat_toReal aExp uExp dbun p_pos_rat z_prev_rat j.val (depGet j.val hjlt pref) i
    · intro traj
      refine ProtoOutTVLe.protoMap (π' := id) (detOffsetCellsProto_tv_zero _ _ _ _ _ _) ?_
      intro cells
      funext q
      rfl
  · have hL4 : ((4 ^ slotExp_u : ℕ) : ℝ) ≤ (L_max : ℝ) := by rw [← hL_u_eq]; exact_mod_cast hL_u
    have hmR : (m : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast hm_le
    have hα : 0 ≤ α_step := by
      have h0 : (0 : ℝ) ≤ D_max ^ 2 / (2 * (R_trot : ℝ)) := by positivity
      linarith
    have hD_nn : 0 ≤ D_max := by dsimp only [D_max]; positivity
    have hinner : ((4 ^ slotExp_u : ℕ) : ℝ) * (α_step + 2 * (m : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ))) + 0 ≤
        detCopyTVErr (pauliS a) m_max L_max D_max α_step p_bits := by
      unfold detCopyTVErr
      have h2p : (0 : ℝ) ≤ (2 : ℝ) ^ (-(p_bits : ℝ)) := by positivity
      have hmL : ((4 ^ slotExp_u : ℕ) : ℝ) * (m : ℝ) ≤ (L_max : ℝ) * (m_max : ℝ) :=
        mul_le_mul hL4 hmR (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      nlinarith [show (0 : ℝ) ≤ (pauliS a : ℝ) from Nat.cast_nonneg _]
    simp only [hk0, ↓reduceIte]
    exact mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg _)

/-- Out-of-range step TV lemma (`k' ≥ s + 1`) for `detOneTransitionStepProto`. -/
private lemma detOneTransitionStepProto_tv_ge (synth : UniformFiniteSynth1) {n m G : ℕ}
    (aExp uExp : ℕ) (dbun : DetSavedGroupBundle n m G) (p_pos_rat z_prev_rat : Fin m → RatPair)
    (R_trot p_sk p_bits : ℕ) {k' : ℕ} (hk0 : k' ≠ 0)
    (hklt : ¬ k' < 1 * rotStep (pauliR ((2 : ℝ) ^ (-(aExp : ℤ)))) 1 + 1)
    (pref : DepPrefix (oneTransitionStepV ((2 : ℝ) ^ (-(aExp : ℤ))) ((2 : ℝ) ^ (-(uExp : ℤ))) dbun.toIdeal) k')
    (ρ : MState (QubitVec n)) :
    let a : ℝ := (2 : ℝ) ^ (-(aExp : ℤ))
    let u : ℝ := (2 : ℝ) ^ (-(uExp : ℤ))
    ProtoOutTVLe id
      (detOneTransitionStepProto synth aExp uExp dbun p_pos_rat z_prev_rat R_trot p_sk p_bits k' pref)
      (oneTransitionStepProto a u (by positivity) dbun.toIdeal
        (fun i => (p_pos_rat i).toReal) (fun i => (z_prev_rat i).toReal) k' pref)
      (AdaptiveBatchProtocol.iidSupply ρ) 0 := by
  classical
  intro a u
  dsimp only [detOneTransitionStepProto, oneTransitionStepProto]
  rw [dite_eq_right hk0, dite_eq_right hklt, dite_eq_right hk0, dite_eq_right hklt]
  refine (ProtoOutTVLe.protoRepeat (π := id)
    (ProtoOutTVLe.protoMap (π' := id)
      (g₁ := fun cells (q : Fin (oneTransitionS u dbun.toIdeal k')) => (false, cells q))
      (g₂ := fun cells (q : Fin (oneTransitionS u dbun.toIdeal k')) => (false, cells q))
      (detOffsetCellsProto_tv_zero (oneTransitionS u dbun.toIdeal k') _ (oneTransitionM u dbun.toIdeal k') _ _ _)
      (fun _ => rfl))
    (if k' = 0 then rotStep (pauliR a) 1 * pauliB a else pauliB a)).mono (by simp)

/-- Full TV bound for `detOneTransitionProto` vs `oneTransitionProto` (`MainCore.lean`). -/
theorem detOneTransitionProto_tv (synth : UniformFiniteSynth1) {n m G : ℕ} (hG : 1 ≤ G)
    (aExp uExp E : ℕ) (ha_le : (2 : ℝ) ^ (-(aExp : ℤ)) ≤ 1 / 8)
    (dbun : DetSavedGroupBundle n m G) (p_pos_rat z_prev_rat : Fin m → RatPair)
    (R_trot p_sk p_bits : ℕ) (hR : 1 ≤ R_trot) (hp : 1 ≤ p_sk)
    {m_max L_max : ℕ} {t_min α_step : ℝ} (ht_min_pos : 0 < t_min)
    (hm_le : m ≤ m_max) (hmG_le : ∀ g, dbun.mGrp g ≤ m_max)
    (hL_bun : ∀ g, (dbun.circ g).L ≤ L_max)
    (hL_u : pauliSlotCount m dbun.k ((2 : ℝ) ^ (-(uExp : ℤ))) ≤ L_max)
    (hnMix_bun : ∀ g, (dbun.circ g).nMix ≤ pauliS ((2 : ℝ) ^ (-(aExp : ℤ))))
    (ht_bun : t_min ≤ dbun.toIdeal.t) (ht_u : t_min ≤ (2 : ℝ) ^ (-(uExp : ℤ)))
    (hd0 : ∀ i : Fin m, |(p_pos_rat i).toReal / (z_prev_rat i).toReal| ≤ 2)
    (hD_bun : ∀ g j, (∑ i : Fin (dbun.mGrp g), |((dbun.circ g).fieldCoeffsRat j i).toReal|) +
      |(pauliTwoLamRat (dbun.circ g).uExp (dbun.circ g).slotExp).toReal| * (dbun.mGrp g : ℝ) / 2 ≤
      64 * (m_max : ℝ) * (pauliS ((2 : ℝ) ^ (-(aExp : ℤ))) : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ))
    (hD2 : (64 * (m_max : ℝ) * (pauliS ((2 : ℝ) ^ (-(aExp : ℤ))) : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ)) ^ 2 /
        (2 * (R_trot : ℝ)) ≤ α_step / 2)
    (hsyn : (R_trot : ℝ) * ((2 * m_max : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_sk : ℝ)) ≤ α_step / 2)
    (ρ : MState (QubitVec n)) :
    let a : ℝ := (2 : ℝ) ^ (-(aExp : ℤ))
    let u : ℝ := (2 : ℝ) ^ (-(uExp : ℤ))
    let D_max : ℝ := 64 * (m_max : ℝ) * (pauliS a : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ)
    ProtoOutTVLe DetTransitionAttemptOut.toIdeal
      (detOneTransitionProto synth aExp uExp E dbun p_pos_rat z_prev_rat R_trot p_sk p_bits)
      (oneTransitionProto a u (by positivity) E (by positivity) ha_le ⟨aExp, rfl⟩ dbun.toIdeal
        (fun i => (p_pos_rat i).toReal) (fun i => (z_prev_rat i).toReal))
      (AdaptiveBatchProtocol.iidSupply ρ)
      (((G * pauliN a + pauliN a + 2 * pauliV a E : ℕ) : ℝ) *
        detCopyTVErr (pauliS a) m_max L_max D_max α_step p_bits) := by
  intro a u D_max
  set ε_c := detCopyTVErr (pauliS a) m_max L_max D_max α_step p_bits
  have hD_nn : 0 ≤ D_max := by dsimp only [D_max]; positivity
  have hα_nn : 0 ≤ α_step := by
    have h0 : (0 : ℝ) ≤ D_max ^ 2 / (2 * (R_trot : ℝ)) := by positivity
    linarith
  have hεc_nn : 0 ≤ ε_c := by dsimp only [ε_c, detCopyTVErr]; positivity
  have hdep : ProtoOutTVLe id
      (depPathBatchProto (oneTransitionStepV a u dbun.toIdeal)
        (detOneTransitionStepProto synth aExp uExp dbun p_pos_rat z_prev_rat R_trot p_sk p_bits)
        (1 * rotStep (pauliR a) 1 + 1))
      (depPathBatchProto (oneTransitionStepV a u dbun.toIdeal)
        (oneTransitionStepProto a u (by positivity) dbun.toIdeal
          (fun i => (p_pos_rat i).toReal) (fun i => (z_prev_rat i).toReal))
        (1 * rotStep (pauliR a) 1 + 1))
      (AdaptiveBatchProtocol.iidSupply ρ)
      (((G * pauliN a + pauliN a : ℕ) : ℝ) * ε_c) := by
    have hsteps := ProtoOutTVLe.depPathBatchProto (oneTransitionStepV a u dbun.toIdeal)
      (detOneTransitionStepProto synth aExp uExp dbun p_pos_rat z_prev_rat R_trot p_sk p_bits)
      (oneTransitionStepProto a u (by positivity) dbun.toIdeal
        (fun i => (p_pos_rat i).toReal) (fun i => (z_prev_rat i).toReal))
      (AdaptiveBatchProtocol.iidSupply ρ)
      (fun k' => ((if k' = 0 then rotStep (pauliR a) 1 * pauliB a * G else pauliB a : ℕ) : ℝ) * ε_c)
      (fun k' pref => by
        by_cases hk0 : k' = 0
        · subst hk0
          exact detOneTransitionStepProto_tv_zero synth hG aExp uExp dbun p_pos_rat z_prev_rat
            R_trot p_sk p_bits hR hp hmG_le hL_bun hnMix_bun hD_bun hD2 hsyn pref ρ
        · by_cases hklt : k' < 1 * rotStep (pauliR a) 1 + 1
          · rw [ite_eq_right hk0]
            exact detOneTransitionStepProto_tv_pos synth aExp uExp dbun p_pos_rat z_prev_rat
              R_trot p_sk p_bits hR hp ht_min_pos hm_le hL_bun hL_u ht_bun ht_u hd0 hD2 hsyn hk0 hklt pref ρ
          · exact (detOneTransitionStepProto_tv_ge synth aExp uExp dbun p_pos_rat z_prev_rat
              R_trot p_sk p_bits hk0 hklt pref ρ).mono (by positivity))
      (1 * rotStep (pauliR a) 1 + 1)
    refine hsteps.mono (le_of_eq ?_)
    rw [← Finset.sum_mul, Finset.sum_range_succ']
    simp only [↓reduceIte, Nat.succ_ne_zero, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, one_mul, pauliN, pauliS]
    push_cast; ring
  unfold detOneTransitionProto oneTransitionProto
  refine (ProtoOutTVLe.protoBindVal
    (ε₁ := ((G * pauliN a + pauliN a : ℕ) : ℝ) * ε_c)
    (ε₂ := ((2 * pauliV a E : ℕ) : ℝ) * ε_c) hdep fun h => ?_).mono (by push_cast; ring_nf; exact le_rfl)
  let C_out := detOneTransitionBuildCircuit aExp uExp dbun p_pos_rat z_prev_rat h
  have hC_eq := detOneTransitionBuildCircuit_toIdeal aExp uExp ha_le dbun p_pos_rat z_prev_rat h
  have hD_out : ∀ j : Fin C_out.nMix,
      (∑ i : Fin m, |(C_out.fieldCoeffsRat j i).toReal|) +
        |(pauliTwoLamRat C_out.uExp C_out.slotExp).toReal| * (m : ℝ) / 2 ≤ D_max := by
    intro j
    have hu_le1 : u ≤ 1 := by
      dsimp only [u]; rw [_root_.zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have hlam_le : |(pauliTwoLamRat C_out.uExp C_out.slotExp).toReal| * (m : ℝ) / 2 ≤ (m_max : ℝ) := by
      have huExp_eq : C_out.uExp = uExp := rfl
      rw [huExp_eq, pauliTwoLamRat_toReal, abs_of_nonneg (by positivity)]
      have hsqrt1 : (1 : ℝ) ≤ Real.sqrt ((4 ^ C_out.slotExp : ℕ) : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by positivity), one_pow]
        exact_mod_cast (Nat.one_le_pow C_out.slotExp 4 (by norm_num))
      have hdiv : 2 * u / Real.sqrt ((4 ^ C_out.slotExp : ℕ) : ℝ) ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      have hmR : (m : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast hm_le
      nlinarith
    have hjlt : j.val + 1 < 1 * rotStep (pauliR a) 1 + 1 := by
      have h1 : j.val < 256 * pauliR a := by
        dsimp only [C_out, DetPauliSavedCircuit.nMix, detOneTransitionBuildCircuit] at j
        exact j.isLt
      have h2 := rotStep_one_eq (pauliR a)
      omega
    have hsum_coeff : ∑ i : Fin m, |(C_out.fieldCoeffsRat j i).toReal| ≤
        64 * (m_max : ℝ) * (pauliS a : ℝ) * Real.sqrt (L_max : ℝ) / t_min :=
      detFieldCoeffRat_l1_le aExp uExp dbun p_pos_rat z_prev_rat ht_min_pos hm_le
        hL_bun hL_u ht_bun ht_u hd0 h ⟨j.val + 1, hjlt⟩ (Nat.succ_pos j.val)
    dsimp only [D_max]; linarith
  have hsyn_m : (R_trot : ℝ) * (m : ℝ) * (2 : ℝ) ^ (-(p_sk : ℝ)) ≤ α_step / 2 :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by exact_mod_cast (show m ≤ 2 * m_max by omega)) (Nat.cast_nonneg _)) (by positivity)) hsyn
  have hbell := C_out.detBellCompareProto_tv synth R_trot p_sk p_bits hR hp hD_out hD2 hsyn_m ρ
  rw [hC_eq] at hbell
  refine (ProtoOutTVLe.protoMap (π' := DetTransitionAttemptOut.toIdeal)
    (ProtoOutTVLe.protoRepeat (π := id) hbell (pauliV a E)) (fun bellOuts => ?_)).mono ?_
  · dsimp only [DetTransitionAttemptOut.toIdeal]
    congr 1
    · funext i; exact bellTallyRat_toReal (le_max_left 1 _) (dbun.P_pos i) bellOuts
    · funext i
      rw [RatPair.leCheck_eq_decide, RatPair.toReal_mul, RatPair.toReal_abs,
        bellTallyRat_toReal (le_max_left 1 _) (dbun.P_pos i) bellOuts]
      have hhalf : (⟨1, 2, by norm_num⟩ : RatPair).toReal = 1 / 2 := by simp [RatPair.toReal]
      rw [hhalf, mul_one_div]; rfl
  · have hC_nMix : (C_out.nMix : ℝ) ≤ (pauliS a : ℝ) := by
      have hnat : C_out.nMix = pauliS a := by
        dsimp only [C_out, DetPauliSavedCircuit.nMix, detOneTransitionBuildCircuit, pauliS]
        exact (rotStep_one_eq (pauliR a)).symm
      rw [hnat]
    have hC_L : (C_out.L : ℝ) ≤ (L_max : ℝ) := by
      dsimp only [C_out, DetPauliSavedCircuit.L, detOneTransitionBuildCircuit]
      rw [← pauliSlotCount_eq_pow_four_exp dbun.hk]
      exact_mod_cast hL_u
    have hinner : ((C_out.nMix : ℝ) + D_max) * (2 : ℝ) ^ (-(p_bits : ℝ)) + (C_out.L : ℝ) * α_step ≤ ε_c := by
      dsimp only [ε_c, detCopyTVErr]
      have h2p : (0 : ℝ) ≤ (2 : ℝ) ^ (-(p_bits : ℝ)) := by positivity
      nlinarith [show (0 : ℝ) ≤ (L_max : ℝ) * (m_max : ℝ) from by positivity]
    have h1 := mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg (pauliV a E))
    push_cast at h1 ⊢
    nlinarith [show (0 : ℝ) ≤ (pauliV a E : ℝ) * ε_c from by positivity]

/-! ### 3D. Exact-Rational Retry Tree, Voting Loop & Full Main-1 Protocol (`detPauliRunProto`) -/

/-- Exact-rational retry-tree state (ZERO real fields!). -/
structure DetRetryTreeState (n m₀ : ℕ) where
  active : Finset (Fin m₀)
  groups : List (Σ m : ℕ, DetPauliSavedCircuit n m)
  hgrp_pos : ∀ g : Fin groups.length, 1 ≤ (groups.get g).1
  assign : ∀ i : Fin m₀, i ∈ active → Σ gIdx : Fin groups.length, Fin (groups.get gIdx).1
  zPrevRat : Fin m₀ → RatPair

namespace DetRetryTreeState

noncomputable def toIdeal {n m₀ : ℕ} (dst : DetRetryTreeState n m₀) : RetryTreeState n m₀ where
  active := dst.active
  groups := dst.groups.map fun p => ⟨p.1, p.2.toIdeal⟩
  assign := fun i hi =>
    let a := dst.assign i hi
    have hlen : a.1.val < (dst.groups.map fun p => (⟨p.1, p.2.toIdeal⟩ : Σ m, PauliSavedCircuit n m)).length := by
      rw [List.length_map]; exact a.1.isLt
    have hfst : ((dst.groups.map fun p => (⟨p.1, p.2.toIdeal⟩ : Σ m, PauliSavedCircuit n m)).get ⟨a.1.val, hlen⟩).1 =
        (dst.groups.get a.1).1 := by simp
    ⟨⟨a.1.val, hlen⟩, hfst.symm ▸ a.2⟩
  zPrev := fun i => (dst.zPrevRat i).toReal

lemma toIdeal_assign_val {n m₀ : ℕ} (dst : DetRetryTreeState n m₀) (i : Fin m₀) (hi : i ∈ dst.active) :
    (dst.toIdeal.assign i hi).1.val = (dst.assign i hi).1.val ∧
    (dst.toIdeal.assign i hi).2.val = (dst.assign i hi).2.val := by
  refine ⟨rfl, ?_⟩

  have hcast : ∀ {a b : ℕ} (h : a = b) (v : Fin a), (h ▸ v).val = v.val := fun h v => by cases h; rfl
  exact hcast _ (dst.assign i hi).2

def restrict {n m₀ : ℕ} (dst : DetRetryTreeState n m₀) (S : Finset (Fin m₀)) (hS : S ⊆ dst.active) :
    DetRetryTreeState n m₀ where
  active := S
  groups := dst.groups
  hgrp_pos := dst.hgrp_pos
  assign := fun i hi => dst.assign i (hS hi)
  zPrevRat := dst.zPrevRat

lemma toIdeal_restrict {n m₀ : ℕ} (dst : DetRetryTreeState n m₀) (S : Finset (Fin m₀)) (hS : S ⊆ dst.active) :
    (dst.restrict S hS).toIdeal = dst.toIdeal.restrict S hS := by
  refine RetryTreeState.ext_eq rfl rfl (fun i h1 h2 => ?_) rfl
  have hL := (dst.restrict S hS).toIdeal_assign_val i h1
  have hR := dst.toIdeal_assign_val i (hS h2)
  exact ⟨hL.1.trans hR.1.symm, hL.2.trans hR.2.symm⟩

def merge {n m₀ : ℕ} (dst₁ dst₂ : DetRetryTreeState n m₀) : DetRetryTreeState n m₀ where
  active := dst₁.active ∪ dst₂.active
  groups := dst₁.groups ++ dst₂.groups
  hgrp_pos := fun g => by
    by_cases hlt : g.val < dst₁.groups.length
    · have hget : (dst₁.groups ++ dst₂.groups).get g = dst₁.groups.get ⟨g.val, hlt⟩ := List.getElem_append_left hlt
      rw [hget]; exact dst₁.hgrp_pos ⟨g.val, hlt⟩
    · have hlt2 : g.val - dst₁.groups.length < dst₂.groups.length := by
        have hlen : (dst₁.groups ++ dst₂.groups).length = dst₁.groups.length + dst₂.groups.length := List.length_append
        have := g.isLt; omega
      have hget : (dst₁.groups ++ dst₂.groups).get g = dst₂.groups.get ⟨g.val - dst₁.groups.length, hlt2⟩ :=
        List.getElem_append_right (Nat.le_of_not_lt hlt)
      rw [hget]; exact dst₂.hgrp_pos ⟨g.val - dst₁.groups.length, hlt2⟩
  assign := fun i hi =>
    if h1 : i ∈ dst₁.active then
      let a₁ := dst₁.assign i h1
      ⟨⟨a₁.1.val, by rw [List.length_append]; omega⟩, by
        have hget : (dst₁.groups ++ dst₂.groups).get ⟨a₁.1.val, by rw [List.length_append]; omega⟩ =
            dst₁.groups.get a₁.1 := List.getElem_append_left a₁.1.isLt
        exact hget ▸ a₁.2⟩
    else
      have h2 : i ∈ dst₂.active := (Finset.mem_union.mp hi).resolve_left h1
      let a₂ := dst₂.assign i h2
      ⟨⟨dst₁.groups.length + a₂.1.val, by rw [List.length_append]; omega⟩, by
        have hget : (dst₁.groups ++ dst₂.groups).get ⟨dst₁.groups.length + a₂.1.val, by rw [List.length_append]; omega⟩ =
            dst₂.groups.get a₂.1 := by simp [List.getElem_append_right]
        exact hget ▸ a₂.2⟩
  zPrevRat := fun i => if i ∈ dst₁.active then dst₁.zPrevRat i else dst₂.zPrevRat i

lemma toIdeal_merge {n m₀ : ℕ} (dst₁ dst₂ : DetRetryTreeState n m₀) :
    (dst₁.merge dst₂).toIdeal = dst₁.toIdeal.merge dst₂.toIdeal := by
  have hcast : ∀ {α : Type} {f : α → ℕ} {x y : α} (h : x = y) (v : Fin (f y)), (h ▸ v).val = v.val :=
    fun h v => by cases h; rfl
  refine RetryTreeState.ext_eq rfl (List.map_append) (fun i h1 h2 => ?_) (by funext i; dsimp only [merge, toIdeal, RetryTreeState.merge]; split_ifs <;> rfl)
  have hL := (dst₁.merge dst₂).toIdeal_assign_val i h1
  by_cases hi1 : i ∈ dst₁.active
  · have hR_g : ((dst₁.toIdeal.merge dst₂.toIdeal).assign i h2).1.val = (dst₁.toIdeal.assign i hi1).1.val := by
      dsimp only [RetryTreeState.merge]; rw [dite_eq_left (show i ∈ dst₁.toIdeal.active from hi1)]
    have hR_p := RetryTreeState.merge_assign_left_val dst₁.toIdeal dst₂.toIdeal i hi1 h2
    have h1v := dst₁.toIdeal_assign_val i hi1
    have hL_g : ((dst₁.merge dst₂).assign i h1).1.val = (dst₁.assign i hi1).1.val := by
      dsimp only [DetRetryTreeState.merge]; rw [dite_eq_left hi1]
    have hL_p : ((dst₁.merge dst₂).assign i h1).2.val = (dst₁.assign i hi1).2.val := by
      dsimp only [DetRetryTreeState.merge]; rw [dite_eq_left hi1]
      exact hcast (f := Sigma.fst) (List.getElem_append_left (dst₁.assign i hi1).1.isLt) (dst₁.assign i hi1).2
    exact ⟨by omega, by omega⟩
  · have hi2 : i ∈ dst₂.active := (Finset.mem_union.mp h1).resolve_left hi1
    have hR_g : ((dst₁.toIdeal.merge dst₂.toIdeal).assign i h2).1.val =
        dst₁.toIdeal.groups.length + (dst₂.toIdeal.assign i hi2).1.val := by
      dsimp only [RetryTreeState.merge]; rw [dite_eq_right (show i ∉ dst₁.toIdeal.active from hi1)]
    have hR_p := RetryTreeState.merge_assign_right_val dst₁.toIdeal dst₂.toIdeal i hi1 hi2 h2
    have h2v := dst₂.toIdeal_assign_val i hi2
    have hL_g : ((dst₁.merge dst₂).assign i h1).1.val = dst₁.groups.length + (dst₂.assign i hi2).1.val := by
      dsimp only [DetRetryTreeState.merge]; rw [dite_eq_right hi1]
    have hL_p : ((dst₁.merge dst₂).assign i h1).2.val = (dst₂.assign i hi2).2.val := by
      dsimp only [DetRetryTreeState.merge]; rw [dite_eq_right hi1]
      exact hcast (f := Sigma.fst)
        (show (dst₁.groups ++ dst₂.groups).get ⟨dst₁.groups.length + (dst₂.assign i hi2).1.val, by rw [List.length_append]; omega⟩ =
          dst₂.groups.get (dst₂.assign i hi2).1 by simp [List.getElem_append_right])
        (dst₂.assign i hi2).2
    have hlen : dst₁.toIdeal.groups.length = dst₁.groups.length := List.length_map _
    exact ⟨by omega, by omega⟩

noncomputable def toBundle {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n) (tExp k : ℕ) (hk : 1 ≤ k)
    (dst : DetRetryTreeState n m₀)
    (huExp : ∀ g : Fin dst.groups.length, (dst.groups.get g).2.uExp = tExp)
    (hk_eq : ∀ g : Fin dst.groups.length, (dst.groups.get g).2.k = k)
    (hP_ok : ∀ i (hi : i ∈ dst.active), (dst.groups.get (dst.assign i hi).1).2.P_pos (dst.assign i hi).2 = P_pos i)
    (hinj : ∀ i₁ (h₁ : i₁ ∈ dst.active) i₂ (h₂ : i₂ ∈ dst.active)
      (hg : (dst.assign i₁ h₁).1 = (dst.assign i₂ h₂).1),
      hg ▸ (dst.assign i₁ h₁).2 = (dst.assign i₂ h₂).2 → i₁ = i₂) :
    DetSavedGroupBundle n dst.active.card dst.groups.length :=
  let eA := dst.active.pauliActiveOrder
  { P_pos := fun idx => P_pos (eA.symm idx).1
    tExp := tExp
    k := k
    hk := hk
    mGrp := fun g => (dst.groups.get g).1
    hmGrp := dst.hgrp_pos
    circ := fun g => (dst.groups.get g).2
    hcirc_uExp := huExp
    hcirc_k := hk_eq
    grp := fun idx => (dst.assign (eA.symm idx).1 (eA.symm idx).2).1
    posInGrp := fun idx => (dst.assign (eA.symm idx).1 (eA.symm idx).2).2
    hpos_P := fun idx => hP_ok (eA.symm idx).1 (eA.symm idx).2
    hpos_inj := fun {idx₁ idx₂} hg hpos => by
      have hi := hinj _ (eA.symm idx₁).2 _ (eA.symm idx₂).2 hg hpos
      exact eA.symm.injective (Subtype.ext hi) }

lemma toBundle_toIdeal {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n)
    (tExp : ℕ) (t : ℝ) (ht : 0 < t) (ht_eq : (2 : ℝ) ^ (-(tExp : ℤ)) = t)
    (k : ℕ) (hk : 1 ≤ k) (dst : DetRetryTreeState n m₀)
    (huExp : ∀ g : Fin dst.groups.length, (dst.groups.get g).2.uExp = tExp)
    (hk_eq : ∀ g : Fin dst.groups.length, (dst.groups.get g).2.k = k)
    (hP_ok : ∀ i (hi : i ∈ dst.active), (dst.groups.get (dst.assign i hi).1).2.P_pos (dst.assign i hi).2 = P_pos i)
    (hinj : ∀ i₁ (h₁ : i₁ ∈ dst.active) i₂ (h₂ : i₂ ∈ dst.active)
      (hg : (dst.assign i₁ h₁).1 = (dst.assign i₂ h₂).1),
      hg ▸ (dst.assign i₁ h₁).2 = (dst.assign i₂ h₂).2 → i₁ = i₂)
    (hu_id : ∀ g : Fin dst.toIdeal.groups.length, (dst.toIdeal.groups.get g).2.u = t)
    (hk_id : ∀ g : Fin dst.toIdeal.groups.length, (dst.toIdeal.groups.get g).2.k = k)
    (hP_id : ∀ i (hi : i ∈ dst.toIdeal.active),
      (dst.toIdeal.groups.get (dst.toIdeal.assign i hi).1).2.P_pos (dst.toIdeal.assign i hi).2 = P_pos i)
    (hinj_id : ∀ i₁ (h₁ : i₁ ∈ dst.toIdeal.active) i₂ (h₂ : i₂ ∈ dst.toIdeal.active)
      (hg : (dst.toIdeal.assign i₁ h₁).1 = (dst.toIdeal.assign i₂ h₂).1),
      hg ▸ (dst.toIdeal.assign i₁ h₁).2 = (dst.toIdeal.assign i₂ h₂).2 → i₁ = i₂) :
    HEq (dst.toBundle P_pos tExp k hk huExp hk_eq hP_ok hinj).toIdeal
      (dst.toIdeal.toBundle P_pos t ht k hk hu_id hk_id hP_id hinj_id) := by
  have hlen : dst.groups.length = dst.toIdeal.groups.length := by simp [toIdeal]
  subst ht_eq
  have haux : ∀ {G₁ G₂ : ℕ} (hG : G₁ = G₂)
      (b₁ : SavedGroupBundle n dst.active.card G₁) (b₂ : SavedGroupBundle n dst.active.card G₂),
      b₁.P_pos = b₂.P_pos → b₁.t = b₂.t → b₁.k = b₂.k →
      (∀ g : Fin G₁, b₁.mGrp g = b₂.mGrp (Fin.cast hG g)) →
      (∀ g : Fin G₁, HEq (b₁.circ g) (b₂.circ (Fin.cast hG g))) →
      (∀ i : Fin dst.active.card, (b₁.grp i).val = (b₂.grp i).val) →
      (∀ i : Fin dst.active.card, (b₁.posInGrp i).val = (b₂.posInGrp i).val) →
      HEq b₁ b₂ := by
    intro G₁ G₂ hG b₁ b₂ hP ht' hk' hm hcirc hgrp hpos
    subst hG
    cases b₁ with
    | mk P₁ t₁ ht₁ k₁ hk₁ m₁ c₁ hcu₁ hck₁ g₁ p₁ hp₁ hi₁ =>
      cases b₂ with
      | mk P₂ t₂ ht₂ k₂ hk₂ m₂ c₂ hcu₂ hck₂ g₂ p₂ hp₂ hi₂ =>
        dsimp only at hP ht' hk' hm hcirc hgrp hpos
        subst hP; subst ht'; subst hk'
        have hm' : m₁ = m₂ := funext hm
        subst hm'
        have hc' : c₁ = c₂ := funext fun g => eq_of_heq (hcirc g)
        subst hc'
        have hg' : g₁ = g₂ := funext fun i => Fin.ext (hgrp i)
        subst hg'
        have hp' : p₁ = p₂ := funext fun i => Fin.ext (hpos i)
        subst hp'
        rfl
  refine haux hlen _ _ rfl rfl rfl (fun g => by simp [toBundle, DetSavedGroupBundle.toIdeal, RetryTreeState.toBundle, toIdeal]; rfl)
    (fun g => by
      dsimp only [toBundle, DetSavedGroupBundle.toIdeal, RetryTreeState.toBundle, toIdeal]
      have hget : (dst.groups.map fun p => (⟨p.1, p.2.toIdeal⟩ : Σ m, PauliSavedCircuit n m)).get (Fin.cast hlen g) =
          ⟨(dst.groups.get g).1, (dst.groups.get g).2.toIdeal⟩ := by simp; exact ⟨rfl, rfl⟩
      rw [hget])
    (fun i => rfl)
    (fun i => ((dst.toIdeal_assign_val _ _).2).symm)

end DetRetryTreeState

/-- Exact-rational output of a retry-tree call (ZERO real fields!). -/
structure DetRetryTreeOut (n m₀ : ℕ) where
  passedState : DetRetryTreeState n m₀
  missed : Finset (Fin m₀)
  voteSign : Fin m₀ → Option Bool

noncomputable def DetRetryTreeOut.toIdeal {n m₀ : ℕ} (o : DetRetryTreeOut n m₀) : RetryTreeOut n m₀ where
  passedState := o.passedState.toIdeal
  missed := o.missed
  voteSign := o.voteSign

/-- Exact-rational quarter combinator mirroring `retryTreeQuarter`. -/
noncomputable def detRetryTreeQuarter {n m₀ : ℕ}
    (sub : ℕ → Bool → ℕ → DetRetryTreeState n m₀ → AdaptiveBatchProtocol (QubitVec n) (DetRetryTreeOut n m₀) 2)
    (qIdx : ℕ) (qFin : Bool) (qE : ℕ) (curSt : DetRetryTreeState n m₀) :
    AdaptiveBatchProtocol (QubitVec n) (DetRetryTreeOut n m₀) 2 :=
  if curSt.active.Nonempty then
    protoBind (sub qIdx qFin qE curSt) fun o₁ =>
      let missSt : DetRetryTreeState n m₀ :=
        if hsub : o₁.missed ⊆ curSt.active then curSt.restrict o₁.missed hsub
        else { active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g,
               assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrevRat := curSt.zPrevRat }
      protoMap (fun o₂ =>
        { passedState := o₁.passedState.merge o₂.passedState
          missed := o₂.missed
          voteSign := fun i => match o₁.voteSign i with | some v => some v | none => o₂.voteSign i })
        (sub qIdx qFin qE missSt)
  else
    .halt { passedState := { active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g,
                             assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrevRat := curSt.zPrevRat }
            missed := ∅, voteSign := fun _ => none }

/-- **100% Deterministic Exact-Rational Recursive 4-Quarter Retry Tree (`detRetryTreeSubProto`,
    ZERO `.choose`, ZERO `Real.sqrt`, ZERO real division!):** -/
noncomputable def detRetryTreeSubProto (synth : UniformFiniteSynth1) {n m₀ : ℕ}
    (P_pos : Fin m₀ → PauliString n) (R aExp : ℕ) (hm₀ : 1 ≤ m₀) (k : ℕ) (hk : 1 ≤ k)
    (p_pos_rat : Fin m₀ → RatPair) (R_trot p_sk p_bits : ℕ) :
    (r idx : ℕ) → (isFinal : Bool) → (E_end : ℕ) → DetRetryTreeState n m₀ →
      AdaptiveBatchProtocol (QubitVec n) (DetRetryTreeOut n m₀) 2
  | 0, idx, isFinal, E_end, dst =>
      let ν := 2 ^ R
      let H := ν ^ 2
      let a : ℝ := (2 : ℝ) ^ (-(aExp : ℤ))
      let tExp_cur := pauliScheduleStrengthExp H m₀ aExp idx
      let tExp_next := pauliScheduleStrengthExp H m₀ aExp (idx + 1)
      if hne : dst.active.Nonempty then
        if hwf : (∀ g : Fin dst.groups.length, (dst.groups.get g).2.uExp = tExp_cur) ∧
            (∀ g : Fin dst.groups.length, (dst.groups.get g).2.k = k) ∧
            (∀ i (hi : i ∈ dst.active), (dst.groups.get (dst.assign i hi).1).2.P_pos (dst.assign i hi).2 = P_pos i) ∧
            (∀ i₁ (h₁ : i₁ ∈ dst.active) i₂ (h₂ : i₂ ∈ dst.active)
              (hg : (dst.assign i₁ h₁).1 = (dst.assign i₂ h₂).1),
              hg ▸ (dst.assign i₁ h₁).2 = (dst.assign i₂ h₂).2 → i₁ = i₂) then
          have hm_act : 1 ≤ dst.active.card := Finset.Nonempty.card_pos hne
          let eA := dst.active.pauliActiveOrder
          let dbun := dst.toBundle P_pos tExp_cur k hk hwf.1 hwf.2.1 hwf.2.2.1 hwf.2.2.2
          let p_act_rat : Fin dst.active.card → RatPair := fun q => p_pos_rat (eA.symm q).1
          let z_act_rat : Fin dst.active.card → RatPair := fun q => dst.zPrevRat (eA.symm q).1
          protoBind (detOneTransitionProto synth aExp tExp_next E_end dbun p_act_rat z_act_rat R_trot p_sk p_bits) fun out =>
            let passedSet : Finset (Fin m₀) :=
              dst.active.filter fun i => if hi : i ∈ dst.active then out.passed (eA ⟨i, hi⟩) = true else false
            let missedSet : Finset (Fin m₀) := dst.active \ passedSet
            let nextSt : DetRetryTreeState n m₀ :=
              { active := passedSet
                groups := [⟨dst.active.card, out.outCircuit⟩]
                hgrp_pos := fun g => by fin_cases g; exact hm_act
                assign := fun i hi => ⟨⟨0, by simp⟩, eA ⟨i, (Finset.mem_filter.mp hi).1⟩⟩
                zPrevRat := fun i => if hi : i ∈ dst.active then out.zNewRat (eA ⟨i, hi⟩) else dst.zPrevRat i }
            if isFinal then
              let V_ν := pauliV a ν
              protoMap (fun reads : Fin V_ν → (Fin out.outCircuit.L → SlotOutcome dst.active.card out.outCircuit.k) =>
                let voteFn : Fin m₀ → Option Bool := fun i =>
                  if hi : i ∈ passedSet then
                    let q := eA ⟨i, (Finset.mem_filter.mp hi).1⟩
                    some (detVoteSignBool (out.zNewRat q) reads q)
                  else none
                { passedState := nextSt, missed := missedSet, voteSign := voteFn })
                (protoRepeat V_ν (out.outCircuit.detReadoutProto synth R_trot p_sk p_bits))
            else
              .halt { passedState := nextSt, missed := missedSet, voteSign := fun _ => none }
        else
          .halt { passedState := { active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g,
                                   assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrevRat := dst.zPrevRat }
                  missed := dst.active, voteSign := fun _ => none }
      else
        .halt { passedState := { active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g,
                                 assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrevRat := dst.zPrevRat }
                missed := ∅, voteSign := fun _ => none }
  | r + 1, idx, isFinal, E_end, dst =>
      let qLen := 4 ^ r
      let kScale := 2 ^ (r + 1)
      let Q := detRetryTreeQuarter (detRetryTreeSubProto synth P_pos R aExp hm₀ k hk p_pos_rat R_trot p_sk p_bits r)
      protoBind (Q idx false kScale dst) fun o0 =>
      protoBind (Q (idx + qLen) false kScale o0.passedState) fun o1 =>
      protoBind (Q (idx + 2 * qLen) false kScale o1.passedState) fun o2 =>
      protoMap (fun o3 =>
        { passedState := o3.passedState
          missed := o0.missed ∪ o1.missed ∪ o2.missed ∪ o3.missed
          voteSign := o3.voteSign })
        (Q (idx + 3 * qLen) isFinal E_end o2.passedState)

private lemma detRetryTreeQuarter_pos {n m₀ : ℕ}
    (sub : ℕ → Bool → ℕ → DetRetryTreeState n m₀ → AdaptiveBatchProtocol (QubitVec n) (DetRetryTreeOut n m₀) 2)
    (qIdx : ℕ) (qFin : Bool) (qE : ℕ) (curSt : DetRetryTreeState n m₀) (hne : curSt.active.Nonempty) :
    detRetryTreeQuarter sub qIdx qFin qE curSt =
      protoBind (sub qIdx qFin qE curSt) fun o₁ =>
        let missSt : DetRetryTreeState n m₀ :=
          if hsub : o₁.missed ⊆ curSt.active then curSt.restrict o₁.missed hsub
          else { active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g,
                 assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrevRat := curSt.zPrevRat }
        protoMap (fun o₂ =>
          { passedState := o₁.passedState.merge o₂.passedState
            missed := o₂.missed
            voteSign := fun i => match o₁.voteSign i with | some v => some v | none => o₂.voteSign i })
          (sub qIdx qFin qE missSt) := by
  unfold detRetryTreeQuarter; exact ite_eq_left hne

private lemma detRetryTreeQuarter_neg {n m₀ : ℕ}
    (sub : ℕ → Bool → ℕ → DetRetryTreeState n m₀ → AdaptiveBatchProtocol (QubitVec n) (DetRetryTreeOut n m₀) 2)
    (qIdx : ℕ) (qFin : Bool) (qE : ℕ) (curSt : DetRetryTreeState n m₀) (hne : ¬ curSt.active.Nonempty) :
    detRetryTreeQuarter sub qIdx qFin qE curSt =
      .halt { passedState := { active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g,
                               assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrevRat := curSt.zPrevRat }
              missed := ∅, voteSign := fun _ => none } := by
  unfold detRetryTreeQuarter; exact ite_eq_right hne

/-- **100% Deterministic Exact-Rational Single-Round Protocol (`detPauliRoundProto`):** -/
noncomputable def detPauliRoundProto (synth : UniformFiniteSynth1) {n m₀ : ℕ}
    (P_pos : Fin m₀ → PauliString n) (R aExp : ℕ) (hm₀ : 1 ≤ m₀) (k : ℕ) (hk : 1 ≤ k)
    (p_pos_rat : Fin m₀ → RatPair) (R_trot p_sk p_bits : ℕ) :
    AdaptiveBatchProtocol (QubitVec n) (DetRetryTreeOut n m₀) 2 :=
  let ν := 2 ^ R
  let H := ν ^ 2
  let a : ℝ := (2 : ℝ) ^ (-(aExp : ℤ))
  let C₀ := detColdStartCircuit P_pos H aExp k hk
  let V_ν := pauliV a ν
  have hVν : 0 < V_ν := le_max_left 1 _
  protoBind (protoRepeat V_ν (C₀.detBellCompareProto synth R_trot p_sk p_bits)) fun bellOuts =>
    let z₀_rat : Fin m₀ → RatPair := fun i => bellTallyRat hVν (P_pos i) bellOuts
    let passed₀ : Finset (Fin m₀) :=
      Finset.univ.filter fun i => ((p_pos_rat i).mul ⟨1, 2, by norm_num⟩).leCheck (z₀_rat i).abs = true
    let missed₀ : Finset (Fin m₀) := Finset.univ \ passed₀
    let initSt : DetRetryTreeState n m₀ :=
      { active := passed₀
        groups := [⟨m₀, C₀⟩]
        hgrp_pos := fun g => by fin_cases g; exact hm₀
        assign := fun i _ => ⟨⟨0, by simp⟩, i⟩
        zPrevRat := z₀_rat }
    protoMap (fun o => { o with missed := missed₀ ∪ o.missed })
      (detRetryTreeSubProto synth P_pos R aExp hm₀ k hk p_pos_rat R_trot p_sk p_bits R 0 true ν initSt)

/-- **100% Deterministic Exact-Rational Weighted-Voting Loop (`detPauliVotingLoopProto`):**
    Uses `pauliPosCountInt` (100% computable `ℕ` arithmetic matching `pauliPositionCount`!). -/
noncomputable def detPauliVotingLoopProto (synth : UniformFiniteSynth1) {n L : ℕ}
    (labels : Fin L → PauliString n) (R aExp : ℕ) (k : ℕ) (hk : 1 ≤ k)
    (p_pilot_rat : Fin L → RatPair) (activeMask : Fin L → Bool)
    (R_trot p_sk p_bits : ℕ) :
    (tLeft : ℕ) → (voteCounts : Fin (max 2 L) → ℕ) →
      AdaptiveBatchProtocol (QubitVec n) (Fin tLeft → Fin L → Option Bool) 2
  | 0, _ => .halt Fin.elim0
  | tLeft + 1, voteCounts =>
      let M₀ := max 2 L
      let ν := 2 ^ R
      let r_cnt : Fin M₀ → ℕ := fun i =>
        if hi : i.val < L then
          if activeMask ⟨i.val, hi⟩ = true then
            pauliPosCountInt M₀ ν ((Finset.univ : Finset (Fin M₀)).sup voteCounts) voteCounts i
          else 0
        else 0
      let m₀ := ∑ i : Fin M₀, r_cnt i
      if hm₀ : 1 ≤ m₀ then
        let ePos : (Σ i : Fin M₀, Fin (r_cnt i)) ≃ Fin m₀ :=
          Fintype.pauliRowsOfCardEq (by simp [m₀, Fintype.card_sigma, Fintype.card_fin])
        let P_pos : Fin m₀ → PauliString n := fun q =>
          let i := (ePos.symm q).1
          if hi : i.val < L then labels ⟨i.val, hi⟩ else pauliId n
        let p_pos_rat : Fin m₀ → RatPair := fun q =>
          let i := (ePos.symm q).1
          if hi : i.val < L then p_pilot_rat ⟨i.val, hi⟩ else RatPair.ofNat 1
        protoBind (detPauliRoundProto synth P_pos R aExp hm₀ k hk p_pos_rat R_trot p_sk p_bits) fun roundOut =>
          let roundVote : Fin L → Option Bool := fun l =>
            if hl : l.val < M₀ then
              let i : Fin M₀ := ⟨l.val, hl⟩
              if hr : 0 < r_cnt i then roundOut.voteSign (ePos ⟨i, ⟨0, hr⟩⟩)
              else none
            else none
          let nextCounts : Fin M₀ → ℕ := fun i =>
            voteCounts i +
              if (if hi : i.val < L then
                    if activeMask ⟨i.val, hi⟩ = true then (roundVote ⟨i.val, hi⟩).isSome else true
                  else true) then 1 else 0
          protoMap (fun rest => Fin.cons roundVote rest)
            (detPauliVotingLoopProto synth labels R aExp k hk p_pilot_rat activeMask R_trot p_sk p_bits tLeft nextCounts)
      else
        .halt (fun _ _ => none)

private lemma detRetry_halt_tv {n m₀ : ℕ} (x : DetRetryTreeOut n m₀) (y : RetryTreeOut n m₀)
    (sup : AdaptiveBatchProtocol.BatchSupply (QubitVec n) 2)
    (h : x.toIdeal = y) :
    ProtoOutTVLe DetRetryTreeOut.toIdeal (.halt x) (.halt y) sup 0 := by
  intro f _ _
  rw [halt_probExpect (f := fun o : DetRetryTreeOut n m₀ => f o.toIdeal), halt_probExpect (f := f)]
  rw [h, sub_self, abs_zero]

set_option maxHeartbeats 6000000 in
/-- Shared structural well-formedness & TV-budget invariant for `detRetryTreeSubProto` & `detPauliRoundProto`. -/
lemma detRetryTreeSubProto_zero_copies_and_tv (synth : UniformFiniteSynth1) {n m₀ : ℕ}
    (P_pos : Fin m₀ → PauliString n) (R aExp : ℕ) (hR : 2 ≤ R)
    (ha_le : (2 : ℝ) ^ (-(aExp : ℤ)) ≤ 1 / 8)
    (hm₀ : 1 ≤ m₀) (k : ℕ) (hk : 1 ≤ k) (p_pos_rat : Fin m₀ → RatPair)
    (hp_pos : ∀ i : Fin m₀, 0 < (p_pos_rat i).toReal)
    (R_trot p_sk p_bits : ℕ) (hR_trot : 1 ≤ R_trot) (hp_sk : 1 ≤ p_sk)
    {m_max L_max : ℕ} {t_min α_step : ℝ} (ht_min_pos : 0 < t_min)
    (hm₀_le : m₀ ≤ m_max)
    (ht_min_le : t_min ≤ pauliStartStrength ((2 ^ R) ^ 2) m₀ ((2 : ℝ) ^ (-(aExp : ℤ))))
    (hL_max : pauliSlotCount m₀ k (pauliC1 * (2 : ℝ) ^ (-(aExp : ℤ))) ≤ L_max)
    (hD2 : (64 * (m_max : ℝ) * (pauliS ((2 : ℝ) ^ (-(aExp : ℤ))) : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ)) ^ 2 /
        (2 * (R_trot : ℝ)) ≤ α_step / 2)
    (hsyn : (R_trot : ℝ) * ((2 * m_max : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_sk : ℝ)) ≤ α_step / 2)
    (idx : ℕ) (isFinal : Bool) (E_end G_in : ℕ) (dst : DetRetryTreeState n m₀)
    (hG_in : dst.groups.length ≤ G_in)
    (hmG : ∀ g : Fin dst.groups.length, (dst.groups.get g).1 ≤ m_max)
    (hL_g : ∀ g : Fin dst.groups.length, (dst.groups.get g).2.L ≤ L_max)
    (hnMix_g : ∀ g : Fin dst.groups.length, (dst.groups.get g).2.nMix ≤ pauliS ((2 : ℝ) ^ (-(aExp : ℤ))))
    (hD_g : ∀ (g : Fin dst.groups.length) (j : Fin (dst.groups.get g).2.nMix),
      (∑ i : Fin (dst.groups.get g).1, |((dst.groups.get g).2.fieldCoeffsRat j i).toReal|) +
        |(pauliTwoLamRat (dst.groups.get g).2.uExp (dst.groups.get g).2.slotExp).toReal| * ((dst.groups.get g).1 : ℝ) / 2 ≤
      64 * (m_max : ℝ) * (pauliS ((2 : ℝ) ^ (-(aExp : ℤ))) : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ))
    (hd0_g : ∀ i ∈ dst.active, |(p_pos_rat i).toReal / (dst.zPrevRat i).toReal| ≤ 2) :
    let a : ℝ := (2 : ℝ) ^ (-(aExp : ℤ))
    let ν := 2 ^ R
    let D_max : ℝ := 64 * (m_max : ℝ) * (pauliS a : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ)
    let cap := G_in * pauliN a + pauliN a + 2 * pauliV a E_end + if isFinal then pauliV a ν else 0
    let prot := detRetryTreeSubProto synth P_pos R aExp hm₀ k hk p_pos_rat R_trot p_sk p_bits 0 idx isFinal E_end dst
    (∀ τ : AdaptiveBatchProtocol.Transcript prot,
      let o := AdaptiveBatchProtocol.transcriptOut τ
      AdaptiveBatchProtocol.transcriptCopies τ ≤ cap ∧
      o.passedState.active ⊆ dst.active ∧
      o.missed ⊆ dst.active ∧
      o.passedState.groups.length ≤ 1 ∧
      (∀ g : Fin o.passedState.groups.length, (o.passedState.groups.get g).1 ≤ m_max) ∧
      (∀ g : Fin o.passedState.groups.length, (o.passedState.groups.get g).2.L ≤ L_max) ∧
      (∀ g : Fin o.passedState.groups.length, (o.passedState.groups.get g).2.nMix ≤ pauliS a) ∧
      (∀ (g : Fin o.passedState.groups.length) (j : Fin (o.passedState.groups.get g).2.nMix),
        (∑ i : Fin (o.passedState.groups.get g).1, |((o.passedState.groups.get g).2.fieldCoeffsRat j i).toReal|) +
          |(pauliTwoLamRat (o.passedState.groups.get g).2.uExp (o.passedState.groups.get g).2.slotExp).toReal| *
            ((o.passedState.groups.get g).1 : ℝ) / 2 ≤ D_max) ∧
      (∀ i ∈ o.passedState.active, |(p_pos_rat i).toReal / (o.passedState.zPrevRat i).toReal| ≤ 2)) ∧
    ∀ ρ : MState (QubitVec n),
      ProtoOutTVLe DetRetryTreeOut.toIdeal prot
        (retryTreeSubProto P_pos R a (by positivity) ha_le ⟨aExp, rfl⟩ hm₀ k hk
          (fun i => (p_pos_rat i).toReal) 0 idx isFinal E_end dst.toIdeal)
        (AdaptiveBatchProtocol.iidSupply ρ)
        ((cap : ℝ) * detCopyTVErr (pauliS a) m_max L_max D_max α_step p_bits) := by
  intro a ν D_max cap prot
  have hH1 : 1 ≤ ν ^ 2 := Nat.one_le_pow 2 ν (Nat.one_le_pow R 2 (by norm_num))
  have hD_nn : 0 ≤ D_max := by dsimp only [D_max]; positivity
  have hα_nn : 0 ≤ α_step := by
    have h0 : (0 : ℝ) ≤ D_max ^ 2 / (2 * (R_trot : ℝ)) := by positivity
    linarith
  have hεc_nn : 0 ≤ detCopyTVErr (pauliS a) m_max L_max D_max α_step p_bits := by
    unfold detCopyTVErr; positivity
  -- Helper: schedule strength bounds for any step `j`
  have ht_bds : ∀ j : ℕ, t_min ≤ pauliScheduleStrength (ν ^ 2) m₀ a j ∧
      pauliScheduleStrength (ν ^ 2) m₀ a j ≤ pauliC1 * a := fun j => by
    have ht0 := pauliStartStrength_spec hH1 hm₀ (by positivity : 0 < a)
    unfold pauliScheduleStrength; split_ifs with hlt
    · refine ⟨?_, ?_⟩
      · have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        nlinarith [ht0.1]
      · have hpow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (ν ^ 2) := pow_le_pow_right₀ (by norm_num) hlt.le
        nlinarith [ht0.2.2.2.2.2, ht0.1]
    · exact ⟨ht_min_le.trans (by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (ν ^ 2) := one_le_pow₀ (by norm_num)
        nlinarith [ht0.1, ht0.2.2.2.2.2]), le_rfl⟩
  let tExp_cur := pauliScheduleStrengthExp (ν ^ 2) m₀ aExp idx
  let tExp_next := pauliScheduleStrengthExp (ν ^ 2) m₀ aExp (idx + 1)
  have ht_cur_eq : pauliScheduleStrength (ν ^ 2) m₀ a idx = (2 : ℝ) ^ (-(tExp_cur : ℤ)) :=
    pauliScheduleStrength_eq_pow_neg_exp hm₀ idx
  have ht_next_eq : pauliScheduleStrength (ν ^ 2) m₀ a (idx + 1) = (2 : ℝ) ^ (-(tExp_next : ℤ)) :=
    pauliScheduleStrength_eq_pow_neg_exp hm₀ (idx + 1)
  have hwf_iff :
      ((∀ g : Fin dst.groups.length, (dst.groups.get g).2.uExp = tExp_cur) ∧
        (∀ g : Fin dst.groups.length, (dst.groups.get g).2.k = k) ∧
        (∀ i (hi : i ∈ dst.active), (dst.groups.get (dst.assign i hi).1).2.P_pos (dst.assign i hi).2 = P_pos i) ∧
        (∀ i₁ (h₁ : i₁ ∈ dst.active) i₂ (h₂ : i₂ ∈ dst.active)
          (hg : (dst.assign i₁ h₁).1 = (dst.assign i₂ h₂).1),
          hg ▸ (dst.assign i₁ h₁).2 = (dst.assign i₂ h₂).2 → i₁ = i₂)) ↔
      ((∀ g : Fin dst.toIdeal.groups.length, (dst.toIdeal.groups.get g).2.u = pauliScheduleStrength (ν ^ 2) m₀ a idx) ∧
        (∀ g : Fin dst.toIdeal.groups.length, (dst.toIdeal.groups.get g).2.k = k) ∧
        (∀ i (hi : i ∈ dst.toIdeal.active), (dst.toIdeal.groups.get (dst.toIdeal.assign i hi).1).2.P_pos (dst.toIdeal.assign i hi).2 = P_pos i) ∧
        (∀ i₁ (h₁ : i₁ ∈ dst.toIdeal.active) i₂ (h₂ : i₂ ∈ dst.toIdeal.active)
          (hg : (dst.toIdeal.assign i₁ h₁).1 = (dst.toIdeal.assign i₂ h₂).1),
          hg ▸ (dst.toIdeal.assign i₁ h₁).2 = (dst.toIdeal.assign i₂ h₂).2 → i₁ = i₂)) := by
    have hpow_inj : ∀ e₁ e₂ : ℕ, (2 : ℝ) ^ (-(e₁ : ℤ)) = (2 : ℝ) ^ (-(e₂ : ℤ)) ↔ e₁ = e₂ := fun e₁ e₂ => by
      constructor
      · intro h
        have h1 : (2 : ℝ) ^ e₁ = (2 : ℝ) ^ e₂ := by
          have := congrArg Inv.inv h
          simpa [_root_.zpow_neg, zpow_natCast] using this
        exact (pow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)) h1
      · rintro rfl; rfl
    have hget_toIdeal : ∀ (g : Fin dst.groups.length),
        dst.toIdeal.groups.get ⟨g.val, by simp [DetRetryTreeState.toIdeal]⟩ =
        ⟨(dst.groups.get g).1, (dst.groups.get g).2.toIdeal⟩ := fun g => by simp [DetRetryTreeState.toIdeal]
    constructor
    · rintro ⟨hu, hk', hP, hinj⟩
      refine ⟨fun g => ?_, fun g => ?_, fun i hi => ?_, fun i₁ h₁ i₂ h₂ hg hp => ?_⟩
      · let g' : Fin dst.groups.length := ⟨g.val, by simpa [DetRetryTreeState.toIdeal] using g.isLt⟩
        have h1 := hget_toIdeal g'
        change (dst.toIdeal.groups.get ⟨g'.val, _⟩).2.u = _
        rw [h1, ht_cur_eq]; dsimp only [DetPauliSavedCircuit.toIdeal]; rw [hu g']
      · let g' : Fin dst.groups.length := ⟨g.val, by simpa [DetRetryTreeState.toIdeal] using g.isLt⟩
        have h1 := hget_toIdeal g'
        change (dst.toIdeal.groups.get ⟨g'.val, _⟩).2.k = k
        rw [h1]; exact hk' g'
      · have hv := dst.toIdeal_assign_val i hi
        let g' := (dst.assign i hi).1
        have hg_eq : (dst.toIdeal.assign i hi).1 = ⟨g'.val, by simp [DetRetryTreeState.toIdeal]⟩ := Fin.ext hv.1
        rw [← hP i hi]
        have h1 := hget_toIdeal g'
        have hidx : ∀ {m₁ m₂ : ℕ} (C₁ : PauliSavedCircuit n m₁) (C₂ : PauliSavedCircuit n m₂)
            (hEq : (⟨m₁, C₁⟩ : Σ m, PauliSavedCircuit n m) = ⟨m₂, C₂⟩) (x : Fin m₁) (y : Fin m₂),
            x.val = y.val → C₁.P_pos x = C₂.P_pos y := by
          intro m₁ m₂ C₁ C₂ hEq x y hxy; cases hEq; congr 1; exact Fin.ext hxy
        exact hidx _ _ ((congrArg dst.toIdeal.groups.get hg_eq).trans h1) _ _ hv.2
      · have hv₁ := dst.toIdeal_assign_val i₁ h₁
        have hv₂ := dst.toIdeal_assign_val i₂ h₂
        have hg' : (dst.assign i₁ h₁).1 = (dst.assign i₂ h₂).1 := Fin.ext (by rw [← hv₁.1, ← hv₂.1, hg])
        refine hinj i₁ h₁ i₂ h₂ hg' (Fin.ext ?_)
        have hcast : ∀ {α : Type} {f : α → ℕ} {x y : α} (h : x = y) (v : Fin (f x)), (h ▸ v).val = v.val :=
          fun h v => by cases h; rfl
        rw [hcast (f := fun g : Fin dst.groups.length => (dst.groups.get g).1) hg' (dst.assign i₁ h₁).2,
          ← hv₁.2, ← hv₂.2]
        have hcp := congrArg Fin.val hp
        rw [hcast (f := fun g : Fin dst.toIdeal.groups.length => (dst.toIdeal.groups.get g).1) hg (dst.toIdeal.assign i₁ h₁).2] at hcp
        exact hcp
    · rintro ⟨hu, hk', hP, hinj⟩
      refine ⟨fun g => ?_, fun g => ?_, fun i hi => ?_, fun i₁ h₁ i₂ h₂ hg hp => ?_⟩
      · have h1 := hu ⟨g.val, by simp [DetRetryTreeState.toIdeal]⟩
        rw [hget_toIdeal g, ht_cur_eq] at h1
        exact (hpow_inj _ _).mp h1
      · have h1 := hk' ⟨g.val, by simp [DetRetryTreeState.toIdeal]⟩
        rw [hget_toIdeal g] at h1; exact h1
      · have hv := dst.toIdeal_assign_val i hi
        let g' := (dst.assign i hi).1
        have hg_eq : (dst.toIdeal.assign i hi).1 = ⟨g'.val, by simp [DetRetryTreeState.toIdeal]⟩ := Fin.ext hv.1
        rw [← hP i hi]
        have h1 := hget_toIdeal g'
        have hidx : ∀ {m₁ m₂ : ℕ} (C₁ : PauliSavedCircuit n m₁) (C₂ : PauliSavedCircuit n m₂)
            (hEq : (⟨m₁, C₁⟩ : Σ m, PauliSavedCircuit n m) = ⟨m₂, C₂⟩) (x : Fin m₁) (y : Fin m₂),
            x.val = y.val → C₂.P_pos y = C₁.P_pos x := by
          intro m₁ m₂ C₁ C₂ hEq x y hxy; cases hEq; congr 1; exact Fin.ext hxy.symm
        exact hidx _ _ ((congrArg dst.toIdeal.groups.get hg_eq).trans h1) _ _ hv.2
      · have hv₁ := dst.toIdeal_assign_val i₁ h₁
        have hv₂ := dst.toIdeal_assign_val i₂ h₂
        have hg' : (dst.toIdeal.assign i₁ h₁).1 = (dst.toIdeal.assign i₂ h₂).1 := Fin.ext (by rw [hv₁.1, hv₂.1, hg])
        refine hinj i₁ h₁ i₂ h₂ hg' (Fin.ext ?_)
        have hcast : ∀ {α : Type} {f : α → ℕ} {x y : α} (h : x = y) (v : Fin (f x)), (h ▸ v).val = v.val :=
          fun h v => by cases h; rfl
        rw [hcast (f := fun g : Fin dst.toIdeal.groups.length => (dst.toIdeal.groups.get g).1) hg' (dst.toIdeal.assign i₁ h₁).2,
          hv₁.2, hv₂.2]
        have hcp := congrArg Fin.val hp
        rw [hcast (f := fun g : Fin dst.groups.length => (dst.groups.get g).1) hg (dst.assign i₁ h₁).2] at hcp
        exact hcp
  by_cases hne : dst.active.Nonempty
  · by_cases hwf : (∀ g : Fin dst.groups.length, (dst.groups.get g).2.uExp = tExp_cur) ∧
        (∀ g : Fin dst.groups.length, (dst.groups.get g).2.k = k) ∧
        (∀ i (hi : i ∈ dst.active), (dst.groups.get (dst.assign i hi).1).2.P_pos (dst.assign i hi).2 = P_pos i) ∧
        (∀ i₁ (h₁ : i₁ ∈ dst.active) i₂ (h₂ : i₂ ∈ dst.active)
          (hg : (dst.assign i₁ h₁).1 = (dst.assign i₂ h₂).1),
          hg ▸ (dst.assign i₁ h₁).2 = (dst.assign i₂ h₂).2 → i₁ = i₂)
    · have hwf_id := hwf_iff.mp hwf
      have hG_pos : 1 ≤ dst.groups.length := by
        obtain ⟨i₀, hi₀⟩ := hne; have := (dst.assign i₀ hi₀).1.isLt; omega
      have hm_act : 1 ≤ dst.active.card := Finset.Nonempty.card_pos hne
      have hm_act_le : dst.active.card ≤ m_max :=
        le_trans (Finset.card_le_univ _ |>.trans (by simp)) hm₀_le
      have hL_next : pauliSlotCount dst.active.card k ((2 : ℝ) ^ (-(tExp_next : ℤ))) ≤ L_max := by
        rw [← ht_next_eq]
        exact (pauliSlotCount_mono hk (Finset.card_le_univ _ |>.trans (by simp))
          (le_trans ht_min_pos.le (ht_bds (idx + 1)).1) (ht_bds (idx + 1)).2).trans hL_max
      let eA := dst.active.pauliActiveOrder
      let dbun := dst.toBundle P_pos tExp_cur k hk hwf.1 hwf.2.1 hwf.2.2.1 hwf.2.2.2
      let p_act_rat : Fin dst.active.card → RatPair := fun q => p_pos_rat (eA.symm q).1
      let z_act_rat : Fin dst.active.card → RatPair := fun q => dst.zPrevRat (eA.symm q).1
      have hd0_act : ∀ q : Fin dst.active.card, |(p_act_rat q).toReal / (z_act_rat q).toReal| ≤ 2 :=
        fun q => hd0_g (eA.symm q).1 (eA.symm q).2
      have ht_bun : t_min ≤ dbun.toIdeal.t := by
        change t_min ≤ (2 : ℝ) ^ (-(tExp_cur : ℤ)); rw [← ht_cur_eq]; exact (ht_bds idx).1
      have ht_next : t_min ≤ (2 : ℝ) ^ (-(tExp_next : ℤ)) := by rw [← ht_next_eq]; exact (ht_bds (idx + 1)).1
      -- Helper: any `out` produced by `detOneTransitionProto` satisfies `D_max` and `zNew` invariants!
      have hout_inv : ∀ (τ₁ : AdaptiveBatchProtocol.Transcript
            (detOneTransitionProto synth aExp tExp_next E_end dbun p_act_rat z_act_rat R_trot p_sk p_bits)),
          let out := AdaptiveBatchProtocol.transcriptOut τ₁
          out.outCircuit.L ≤ L_max ∧
          out.outCircuit.nMix ≤ pauliS a ∧
          (∀ j : Fin out.outCircuit.nMix,
            (∑ i : Fin dst.active.card, |(out.outCircuit.fieldCoeffsRat j i).toReal|) +
              |(pauliTwoLamRat out.outCircuit.uExp out.outCircuit.slotExp).toReal| * (dst.active.card : ℝ) / 2 ≤ D_max) ∧
          (∀ i (hi : i ∈ dst.active), out.passed (eA ⟨i, hi⟩) = true →
            |(p_pos_rat i).toReal / (out.zNewRat (eA ⟨i, hi⟩)).toReal| ≤ 2) := fun τ₁ => by
        obtain ⟨τh, τb, hEq⟩ := protoBind_transcriptOut_exists _ _ τ₁
        obtain ⟨τbell, hEqb⟩ := protoMap_transcriptOut_exists _ _ τb
        dsimp only
        erw [hEq, hEqb]
        let h_pref := AdaptiveBatchProtocol.transcriptOut τh
        let C_out := detOneTransitionBuildCircuit aExp tExp_next dbun p_act_rat z_act_rat h_pref
        have hC_L : C_out.L ≤ L_max := by
          dsimp only [C_out, DetPauliSavedCircuit.L, detOneTransitionBuildCircuit]
          rw [← pauliSlotCount_eq_pow_four_exp dbun.hk]; exact hL_next
        have hC_nMix : C_out.nMix ≤ pauliS a := by
          dsimp only [C_out, DetPauliSavedCircuit.nMix, detOneTransitionBuildCircuit, pauliS]
          exact le_of_eq (rotStep_one_eq (pauliR a)).symm
        refine ⟨hC_L, hC_nMix, fun j => ?_, fun i hi hpass => ?_⟩
        · have hu_le1 : (2 : ℝ) ^ (-(tExp_next : ℤ)) ≤ 1 := by
            rw [_root_.zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
          have hlam_le : |(pauliTwoLamRat C_out.uExp C_out.slotExp).toReal| * (dst.active.card : ℝ) / 2 ≤ (m_max : ℝ) := by
            have huExp_eq : C_out.uExp = tExp_next := rfl
            rw [huExp_eq, pauliTwoLamRat_toReal, abs_of_nonneg (by positivity)]
            have hsqrt1 : (1 : ℝ) ≤ Real.sqrt ((4 ^ C_out.slotExp : ℕ) : ℝ) := by
              rw [Real.le_sqrt (by norm_num) (by positivity), one_pow]
              exact_mod_cast (Nat.one_le_pow C_out.slotExp 4 (by norm_num))
            have hdiv : 2 * (2 : ℝ) ^ (-(tExp_next : ℤ)) / Real.sqrt ((4 ^ C_out.slotExp : ℕ) : ℝ) ≤ 2 := by
              rw [div_le_iff₀ (by linarith)]; nlinarith
            have hmR : (dst.active.card : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast hm_act_le
            nlinarith
          have hjlt : j.val + 1 < 1 * rotStep (pauliR a) 1 + 1 := by
            have h1 : j.val < 256 * pauliR a := by
              dsimp only [C_out, DetPauliSavedCircuit.nMix, detOneTransitionBuildCircuit] at j; exact j.isLt
            have h2 := rotStep_one_eq (pauliR a); omega
          have hsum_c := detFieldCoeffRat_l1_le aExp tExp_next dbun p_act_rat z_act_rat ht_min_pos hm_act_le
            hL_g hL_next ht_bun ht_next hd0_act h_pref ⟨j.val + 1, hjlt⟩ (Nat.succ_pos j.val)
          exact le_trans (add_le_add hsum_c hlam_le) (by dsimp only [D_max]; linarith)
        · dsimp only at hpass
          rw [RatPair.leCheck_eq_decide, decide_eq_true_eq, RatPair.toReal_mul, RatPair.toReal_abs] at hpass
          have hhalf : (⟨1, 2, by norm_num⟩ : RatPair).toReal = 1 / 2 := by simp [RatPair.toReal]
          rw [hhalf, mul_one_div] at hpass
          have hp_eq : (p_act_rat (eA ⟨i, hi⟩)).toReal = (p_pos_rat i).toReal := by
            dsimp only [p_act_rat]; rw [Equiv.symm_apply_apply]
          rw [hp_eq] at hpass
          have hp0 := hp_pos i
          have hz_pos : 0 < |(bellTallyRat (le_max_left 1 _) (dbun.P_pos (eA ⟨i, hi⟩))
              (AdaptiveBatchProtocol.transcriptOut τbell)).toReal| := by linarith
          rw [abs_div, abs_of_pos hp0, div_le_iff₀ hz_pos]; linarith
      -- Combine copy + invariant + TV for `isFinal = false` and `isFinal = true`
      have hprot_eq : prot =
          protoBind (detOneTransitionProto synth aExp tExp_next E_end dbun p_act_rat z_act_rat R_trot p_sk p_bits) fun out =>
            let passedSet : Finset (Fin m₀) :=
              dst.active.filter fun i => if hi : i ∈ dst.active then out.passed (eA ⟨i, hi⟩) = true else false
            let missedSet : Finset (Fin m₀) := dst.active \ passedSet
            let nextSt : DetRetryTreeState n m₀ :=
              { active := passedSet
                groups := [⟨dst.active.card, out.outCircuit⟩]
                hgrp_pos := fun g => by fin_cases g; exact hm_act
                assign := fun i hi => ⟨⟨0, by simp⟩, eA ⟨i, (Finset.mem_filter.mp hi).1⟩⟩
                zPrevRat := fun i => if hi : i ∈ dst.active then out.zNewRat (eA ⟨i, hi⟩) else dst.zPrevRat i }
            if isFinal then
              let V_ν := pauliV a ν
              protoMap (fun reads : Fin V_ν → (Fin out.outCircuit.L → SlotOutcome dst.active.card out.outCircuit.k) =>
                let voteFn : Fin m₀ → Option Bool := fun i =>
                  if hi : i ∈ passedSet then
                    let q := eA ⟨i, (Finset.mem_filter.mp hi).1⟩
                    some (detVoteSignBool (out.zNewRat q) reads q)
                  else none
                { passedState := nextSt, missed := missedSet, voteSign := voteFn })
                (protoRepeat V_ν (out.outCircuit.detReadoutProto synth R_trot p_sk p_bits))
            else
              .halt { passedState := nextSt, missed := missedSet, voteSign := fun _ => none } := by
        dsimp only [prot, detRetryTreeSubProto]; rw [dite_eq_left hne, dite_eq_left hwf]
      have hid_eq : retryTreeSubProto P_pos R a (by positivity) ha_le ⟨aExp, rfl⟩ hm₀ k hk
            (fun i => (p_pos_rat i).toReal) 0 idx isFinal E_end dst.toIdeal =
          protoBind (oneTransitionProto a (pauliScheduleStrength (ν ^ 2) m₀ a (idx + 1))
              (lt_of_lt_of_le ht_min_pos (ht_bds (idx + 1)).1) E_end (by positivity) ha_le ⟨aExp, rfl⟩
              (dst.toIdeal.toBundle P_pos (pauliScheduleStrength (ν ^ 2) m₀ a idx)
                (lt_of_lt_of_le ht_min_pos (ht_bds idx).1) k hk hwf_id.1 hwf_id.2.1 hwf_id.2.2.1 hwf_id.2.2.2)
              (fun q => (p_pos_rat (eA.symm q).1).toReal) (fun q => (dst.zPrevRat (eA.symm q).1).toReal)) fun out =>
            let passedSet : Finset (Fin m₀) :=
              dst.active.filter fun i => if hi : i ∈ dst.active then out.passed (eA ⟨i, hi⟩) = true else false
            let missedSet : Finset (Fin m₀) := dst.active \ passedSet
            let newState : RetryTreeState n m₀ :=
              { active := passedSet
                groups := [⟨dst.active.card, out.outCircuit⟩]
                assign := fun i hi => ⟨⟨0, by simp⟩, eA ⟨i, (Finset.mem_filter.mp hi).1⟩⟩
                zPrev := fun i => if hi : i ∈ dst.active then out.zNew (eA ⟨i, hi⟩) else (dst.zPrevRat i).toReal }
            if isFinal then
              let V_ν := pauliV a ν
              protoMap (fun reads : Fin V_ν → (Fin out.outCircuit.L → SlotOutcome dst.active.card out.outCircuit.k) =>
                let votes : Fin m₀ → Option Bool := fun i =>
                  if hi : i ∈ passedSet then
                    let q := eA ⟨i, (Finset.mem_filter.mp hi).1⟩
                    some (decide (0 ≤ out.zNew q * ∑ s' : Fin V_ν, hashedYOut out.outCircuit.L (reads s') q))
                  else none
                { passedState := newState, missed := missedSet, voteSign := votes })
                (protoRepeat V_ν out.outCircuit.readoutProto)
            else
              .halt { passedState := newState, missed := missedSet, voteSign := fun _ => none } := by
        dsimp only [retryTreeSubProto]; rw [dite_eq_left (show dst.toIdeal.active.Nonempty from hne), dite_eq_left hwf_id] <;> rfl
      constructor
      · intro τ
        revert τ; rw [hprot_eq]; intro τ
        obtain ⟨τ₁, τ₂, hEq⟩ := protoBind_transcriptOut_exists _ _ τ
        have hcp1 : AdaptiveBatchProtocol.transcriptCopies τ₁ ≤ dst.groups.length * pauliN a + pauliN a + 2 * pauliV a E_end :=
          detOneTransitionProto_copies_le synth aExp tExp_next E_end dbun p_act_rat z_act_rat R_trot p_sk p_bits τ₁
        have hG_mul : dst.groups.length * pauliN a ≤ G_in * pauliN a := Nat.mul_le_mul_right _ hG_in
        obtain ⟨hCL, hCnMix, hCD, hCz⟩ := hout_inv τ₁
        cases isFinal with
        | false =>
            dsimp only [Bool.false_eq_true, ↓reduceIte] at τ₂ hEq ⊢
            have hcp : AdaptiveBatchProtocol.transcriptCopies τ ≤ cap := by
              have hle := protoBind_transcriptCopies_le
                (C₁ := G_in * pauliN a + pauliN a + 2 * pauliV a E_end) (C₂ := 0) _ _
                (fun τa => (detOneTransitionProto_copies_le synth aExp tExp_next E_end dbun p_act_rat z_act_rat R_trot p_sk p_bits τa).trans (Nat.add_le_add_right (Nat.add_le_add_right hG_mul _) _))
                (fun _ _ => by simp [AdaptiveBatchProtocol.transcriptCopies]) τ
              dsimp only [cap]; simp only [Bool.false_eq_true, ↓reduceIte] at hle ⊢; omega
            rw [hEq]
            have hhalt : AdaptiveBatchProtocol.transcriptOut τ₂ = _ := rfl
            rw [hhalt]
            refine ⟨hcp, Finset.filter_subset _ _, Finset.sdiff_subset, le_rfl,
              fun g => by fin_cases g; exact hm_act_le,
              fun g => by fin_cases g; exact hCL,
              fun g => by fin_cases g; exact hCnMix,
              fun g j => by fin_cases g; exact hCD j,
              fun i hi => by
                have hiA : i ∈ dst.active := (Finset.mem_filter.mp hi).1
                have hpass : (AdaptiveBatchProtocol.transcriptOut τ₁).passed (eA ⟨i, hiA⟩) = true := by
                  have h2 := (Finset.mem_filter.mp hi).2; simpa [hiA] using h2
                exact (show |(p_pos_rat i).toReal / (if h : i ∈ dst.active then (AdaptiveBatchProtocol.transcriptOut τ₁).zNewRat (eA ⟨i, h⟩) else dst.zPrevRat i).toReal| ≤ 2 by rw [dite_eq_left hiA]; exact hCz i hiA hpass)⟩
        | true =>
            dsimp only [↓reduceIte] at τ₂ hEq ⊢
            have hcp : AdaptiveBatchProtocol.transcriptCopies τ ≤ cap := by
              have hle := protoBind_transcriptCopies_le
                (C₁ := G_in * pauliN a + pauliN a + 2 * pauliV a E_end) (C₂ := pauliV a ν) _ _
                (fun τa => (detOneTransitionProto_copies_le synth aExp tExp_next E_end dbun p_act_rat z_act_rat R_trot p_sk p_bits τa).trans (Nat.add_le_add_right (Nat.add_le_add_right hG_mul _) _))
                (fun out τb => (protoMap_transcriptCopies _ _ τb).trans_le
                  ((protoRepeat_copies_le (C := 1) (pauliV a ν) _
                    (fun τr => out.outCircuit.detReadoutProto_copies synth R_trot p_sk p_bits τr)
                    (protoBindTranscriptEquiv _ _ τb).1).trans_eq (mul_one _))) τ
              dsimp only [cap]; simp only [↓reduceIte]; exact hle
            obtain ⟨τr, hEqr⟩ := protoMap_transcriptOut_exists _ _ τ₂
            rw [hEq, hEqr]
            refine ⟨hcp, Finset.filter_subset _ _, Finset.sdiff_subset, le_rfl,
              fun g => by fin_cases g; exact hm_act_le,
              fun g => by fin_cases g; exact hCL,
              fun g => by fin_cases g; exact hCnMix,
              fun g j => by fin_cases g; exact hCD j,
              fun i hi => by
                have hiA : i ∈ dst.active := (Finset.mem_filter.mp hi).1
                have hpass : (AdaptiveBatchProtocol.transcriptOut τ₁).passed (eA ⟨i, hiA⟩) = true := by
                  have h2 := (Finset.mem_filter.mp hi).2; simpa [hiA] using h2
                exact (show |(p_pos_rat i).toReal / (if h : i ∈ dst.active then (AdaptiveBatchProtocol.transcriptOut τ₁).zNewRat (eA ⟨i, h⟩) else dst.zPrevRat i).toReal| ≤ 2 by rw [dite_eq_left hiA]; exact hCz i hiA hpass)⟩
      · intro ρ
        refine ProtoOutTVLe.of_proto_eq hprot_eq hid_eq ?_
        -- Align `oneTransitionProto` across `HEq dbun.toIdeal dst.toIdeal.toBundle` and `ht_next_eq`
        have hbun_heq := dst.toBundle_toIdeal P_pos tExp_cur (pauliScheduleStrength (ν ^ 2) m₀ a idx)
          (lt_of_lt_of_le ht_min_pos (ht_bds idx).1) ht_cur_eq.symm k hk hwf.1 hwf.2.1 hwf.2.2.1 hwf.2.2.2
          hwf_id.1 hwf_id.2.1 hwf_id.2.2.1 hwf_id.2.2.2
        have htr_eq : oneTransitionProto a ((2 : ℝ) ^ (-(tExp_next : ℤ))) (by positivity) E_end (by positivity)
              ha_le ⟨aExp, rfl⟩ dbun.toIdeal (fun q => (p_act_rat q).toReal) (fun q => (z_act_rat q).toReal) =
            oneTransitionProto a (pauliScheduleStrength (ν ^ 2) m₀ a (idx + 1))
              (lt_of_lt_of_le ht_min_pos (ht_bds (idx + 1)).1) E_end (by positivity) ha_le ⟨aExp, rfl⟩
              (dst.toIdeal.toBundle P_pos (pauliScheduleStrength (ν ^ 2) m₀ a idx)
                (lt_of_lt_of_le ht_min_pos (ht_bds idx).1) k hk hwf_id.1 hwf_id.2.1 hwf_id.2.2.1 hwf_id.2.2.2)
              (fun q => (p_pos_rat (eA.symm q).1).toReal) (fun q => (dst.zPrevRat (eA.symm q).1).toReal) := by
          have hgen : ∀ (u₁ u₂ : ℝ) (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (G₁ G₂ : ℕ)
              (b₁ : SavedGroupBundle n dst.active.card G₁) (b₂ : SavedGroupBundle n dst.active.card G₂),
              u₁ = u₂ → G₁ = G₂ → HEq b₁ b₂ →
              oneTransitionProto a u₁ hu₁ E_end (by positivity) ha_le ⟨aExp, rfl⟩ b₁
                (fun q => (p_pos_rat (eA.symm q).1).toReal) (fun q => (dst.zPrevRat (eA.symm q).1).toReal) =
              oneTransitionProto a u₂ hu₂ E_end (by positivity) ha_le ⟨aExp, rfl⟩ b₂
                (fun q => (p_pos_rat (eA.symm q).1).toReal) (fun q => (dst.zPrevRat (eA.symm q).1).toReal) := by
            intro u₁ u₂ hu₁ hu₂ G₁ G₂ b₁ b₂ hu hG hb; subst hu; subst hG; cases eq_of_heq hb; rfl
          exact hgen _ _ _ _ _ _ _ _ ht_next_eq.symm (by simp [DetRetryTreeState.toIdeal]) hbun_heq
        have htr_tv : ProtoOutTVLe DetTransitionAttemptOut.toIdeal
            (detOneTransitionProto synth aExp tExp_next E_end dbun p_act_rat z_act_rat R_trot p_sk p_bits)
            (oneTransitionProto a (pauliScheduleStrength (ν ^ 2) m₀ a (idx + 1))
              (lt_of_lt_of_le ht_min_pos (ht_bds (idx + 1)).1) E_end (by positivity) ha_le ⟨aExp, rfl⟩
              (dst.toIdeal.toBundle P_pos (pauliScheduleStrength (ν ^ 2) m₀ a idx)
                (lt_of_lt_of_le ht_min_pos (ht_bds idx).1) k hk hwf_id.1 hwf_id.2.1 hwf_id.2.2.1 hwf_id.2.2.2)
              (fun q => (p_pos_rat (eA.symm q).1).toReal) (fun q => (dst.zPrevRat (eA.symm q).1).toReal))
            (AdaptiveBatchProtocol.iidSupply ρ)
            (((G_in * pauliN a + pauliN a + 2 * pauliV a E_end : ℕ) : ℝ) *
              detCopyTVErr (pauliS a) m_max L_max D_max α_step p_bits) := by
          refine ProtoOutTVLe.of_proto_eq rfl htr_eq.symm ?_
          refine (detOneTransitionProto_tv synth hG_pos aExp tExp_next E_end ha_le dbun p_act_rat z_act_rat
            R_trot p_sk p_bits hR_trot hp_sk ht_min_pos hm_act_le hmG hL_g hL_next hnMix_g ht_bun ht_next
            hd0_act hD_g hD2 hsyn ρ).mono ?_
          refine mul_le_mul_of_nonneg_right ?_ hεc_nn
          exact_mod_cast (show dst.groups.length * pauliN a + pauliN a + 2 * pauliV a E_end ≤
            G_in * pauliN a + pauliN a + 2 * pauliV a E_end by have := Nat.mul_le_mul_right (pauliN a) hG_in; omega)
        -- Use `ProtoOutTVLe.protoBind` (which gives `τ₁` so we have `hout_inv τ₁` in the `isFinal = true` branch!)
        have hst_eq : ∀ out : DetTransitionAttemptOut n dst.active.card,
            ({ active := dst.active.filter fun i => if hi : i ∈ dst.active then out.passed (eA ⟨i, hi⟩) = true else false
               groups := [⟨dst.active.card, out.outCircuit⟩]
               hgrp_pos := fun g => by fin_cases g; exact hm_act
               assign := fun i hi => ⟨⟨0, by simp⟩, eA ⟨i, (Finset.mem_filter.mp hi).1⟩⟩
               zPrevRat := fun i => if hi : i ∈ dst.active then out.zNewRat (eA ⟨i, hi⟩) else dst.zPrevRat i } : DetRetryTreeState n m₀).toIdeal =
            { active := dst.active.filter fun i => if hi : i ∈ dst.active then out.toIdeal.passed (eA ⟨i, hi⟩) = true else false
              groups := [⟨dst.active.card, out.toIdeal.outCircuit⟩]
              assign := fun i hi => ⟨⟨0, by simp⟩, eA ⟨i, (Finset.mem_filter.mp hi).1⟩⟩
              zPrev := fun i => if hi : i ∈ dst.active then out.toIdeal.zNew (eA ⟨i, hi⟩) else (dst.zPrevRat i).toReal } := fun out => by
          refine RetryTreeState.ext_eq rfl rfl (fun i hi _ => ?_) (by funext i; dsimp only [DetRetryTreeState.toIdeal, DetTransitionAttemptOut.toIdeal]; split_ifs <;> rfl)
          exact ⟨rfl, (DetRetryTreeState.toIdeal_assign_val _ i hi).2⟩

        cases isFinal with
        | false =>
            dsimp only [Bool.false_eq_true, ↓reduceIte]
            refine (ProtoOutTVLe.protoBindVal (ε₂ := 0) (πβ := DetRetryTreeOut.toIdeal) htr_tv fun out => ?_).mono ?_
            · refine detRetry_halt_tv _ _ _ ?_
              dsimp only [DetRetryTreeOut.toIdeal]
              exact congrArg (fun s => RetryTreeOut.mk s _ _) (hst_eq out)






            · dsimp only [cap]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; exact le_rfl
        | true =>
            dsimp only [↓reduceIte]
            refine (ProtoOutTVLe.protoBind (πβ := DetRetryTreeOut.toIdeal)
              (ε₂ := ((pauliV a ν : ℕ) : ℝ) * detCopyTVErr (pauliS a) m_max L_max D_max α_step p_bits)
              htr_tv fun τ₁ => ?_).mono ?_
            · obtain ⟨hCL, hCnMix, hCD, _⟩ := hout_inv τ₁
              let out := AdaptiveBatchProtocol.transcriptOut τ₁
              have hsyn_cur : (R_trot : ℝ) * ((dst.active.card + dst.active.card : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_sk : ℝ)) ≤ α_step / 2 :=
                le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                  (by exact_mod_cast (show dst.active.card + dst.active.card ≤ 2 * m_max by omega))
                  (Nat.cast_nonneg _)) (by positivity)) hsyn
              have hread := out.outCircuit.detReadoutProto_tv synth R_trot p_sk p_bits hR_trot hp_sk hCD hD2 hsyn_cur ρ
              have hread_le : (out.outCircuit.nMix : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)) +
                  (out.outCircuit.L : ℝ) * (α_step + 2 * (dst.active.card : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ))) ≤
                  detCopyTVErr (pauliS a) m_max L_max D_max α_step p_bits := by
                unfold detCopyTVErr
                have h1 : (out.outCircuit.nMix : ℝ) ≤ (pauliS a : ℝ) := by exact_mod_cast hCnMix
                have h2 : (out.outCircuit.L : ℝ) ≤ (L_max : ℝ) := by exact_mod_cast hCL
                have h3 : (dst.active.card : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast hm_act_le
                have h2p : (0 : ℝ) ≤ (2 : ℝ) ^ (-(p_bits : ℝ)) := by positivity
                have hmL : (out.outCircuit.L : ℝ) * (dst.active.card : ℝ) ≤ (L_max : ℝ) * (m_max : ℝ) :=
                  mul_le_mul h2 h3 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
                nlinarith
              refine ProtoOutTVLe.protoMap (π' := DetRetryTreeOut.toIdeal)
                (ProtoOutTVLe.protoRepeat (π := id) (hread.mono hread_le) (pauliV a ν)) fun reads => ?_
              dsimp only [DetRetryTreeOut.toIdeal]
              congr 1
              · exact hst_eq out
              · funext i
                by_cases hi : i ∈ dst.active.filter fun i => if h : i ∈ dst.active then out.passed (eA ⟨i, h⟩) = true else false
                · erw [dite_eq_left hi, dite_eq_left hi]
                  exact congrArg some (detVoteSignBool_eq_decide out.outCircuit.hL (out.zNewRat _) reads _)
                · erw [dite_eq_right hi, dite_eq_right hi]

            · dsimp only [cap]; simp only [↓reduceIte, Nat.cast_add]; ring_nf; exact le_rfl
    · -- `¬ hwf`
      have hwf_id : ¬ ((∀ g : Fin dst.toIdeal.groups.length, (dst.toIdeal.groups.get g).2.u = pauliScheduleStrength (ν ^ 2) m₀ a idx) ∧
          (∀ g : Fin dst.toIdeal.groups.length, (dst.toIdeal.groups.get g).2.k = k) ∧
          (∀ i (hi : i ∈ dst.toIdeal.active), (dst.toIdeal.groups.get (dst.toIdeal.assign i hi).1).2.P_pos (dst.toIdeal.assign i hi).2 = P_pos i) ∧
          (∀ i₁ (h₁ : i₁ ∈ dst.toIdeal.active) i₂ (h₂ : i₂ ∈ dst.toIdeal.active)
            (hg : (dst.toIdeal.assign i₁ h₁).1 = (dst.toIdeal.assign i₂ h₂).1),
            hg ▸ (dst.toIdeal.assign i₁ h₁).2 = (dst.toIdeal.assign i₂ h₂).2 → i₁ = i₂)) := fun h => hwf (hwf_iff.mpr h)
      have hprot_eq : prot = .halt
          { passedState := { active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g,
                             assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrevRat := dst.zPrevRat }
            missed := dst.active, voteSign := fun _ => none } := by
        dsimp only [prot, detRetryTreeSubProto]; rw [dite_eq_left hne, dite_eq_right hwf]
      have hid_eq : retryTreeSubProto P_pos R a (by positivity) ha_le ⟨aExp, rfl⟩ hm₀ k hk
            (fun i => (p_pos_rat i).toReal) 0 idx isFinal E_end dst.toIdeal = .halt
          { passedState := ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), fun i => (dst.zPrevRat i).toReal⟩
            missed := dst.active, voteSign := fun _ => none } := by
        dsimp only [retryTreeSubProto]; rw [dite_eq_left (show dst.toIdeal.active.Nonempty from hne), dite_eq_right hwf_id] <;> rfl
      constructor
      · intro τ; revert τ; rw [hprot_eq]; intro τ
        refine ⟨Nat.zero_le _, Finset.empty_subset _, Finset.Subset.refl _, Nat.zero_le _,
          fun g => Fin.elim0 g, fun g => Fin.elim0 g, fun g => Fin.elim0 g, fun g => Fin.elim0 g,
          fun _ h => False.elim (Finset.notMem_empty _ h)⟩
      · intro ρ
        refine (ProtoOutTVLe.of_proto_eq hprot_eq hid_eq ?_).mono (by positivity)
        intro f _ _
        have hst : ({ active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g,
                      assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrevRat := dst.zPrevRat } : DetRetryTreeState n m₀).toIdeal =
            ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), fun i => (dst.zPrevRat i).toReal⟩ :=
          RetryTreeState.ext_eq rfl rfl (fun _ h => False.elim (Finset.notMem_empty _ h)) rfl
        rw [halt_probExpect (f := fun o : DetRetryTreeOut n m₀ => f o.toIdeal), halt_probExpect (f := f)]
        dsimp only [DetRetryTreeOut.toIdeal]
        rw [hst, sub_self, abs_zero]

  · -- `¬ hne`
    have hprot_eq : prot = .halt
        { passedState := { active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g,
                           assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrevRat := dst.zPrevRat }
          missed := ∅, voteSign := fun _ => none } := by
      dsimp only [prot, detRetryTreeSubProto]; rw [dite_eq_right hne]
    have hid_eq : retryTreeSubProto P_pos R a (by positivity) ha_le ⟨aExp, rfl⟩ hm₀ k hk
          (fun i => (p_pos_rat i).toReal) 0 idx isFinal E_end dst.toIdeal = .halt
        { passedState := ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), fun i => (dst.zPrevRat i).toReal⟩
          missed := ∅, voteSign := fun _ => none } := by
      dsimp only [retryTreeSubProto]; rw [dite_eq_right (show ¬ dst.toIdeal.active.Nonempty from hne)] <;> rfl
    constructor
    · intro τ; revert τ; rw [hprot_eq]; intro τ
      refine ⟨Nat.zero_le _, Finset.empty_subset _, Finset.empty_subset _, Nat.zero_le _,
        fun g => Fin.elim0 g, fun g => Fin.elim0 g, fun g => Fin.elim0 g, fun g => Fin.elim0 g,
        fun _ h => False.elim (Finset.notMem_empty _ h)⟩
    · intro ρ
      refine (ProtoOutTVLe.of_proto_eq hprot_eq hid_eq ?_).mono (by positivity)
      intro f _ _
      have hst : ({ active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g,
                    assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrevRat := dst.zPrevRat } : DetRetryTreeState n m₀).toIdeal =
          ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), fun i => (dst.zPrevRat i).toReal⟩ :=
        RetryTreeState.ext_eq rfl rfl (fun _ h => False.elim (Finset.notMem_empty _ h)) rfl
      rw [halt_probExpect (f := fun o : DetRetryTreeOut n m₀ => f o.toIdeal), halt_probExpect (f := f)]
      dsimp only [DetRetryTreeOut.toIdeal]
      rw [hst, sub_self, abs_zero]

private lemma protoBind_transcriptCopies_dep_le {d α β : Type} [Fintype d] [DecidableEq d] {B C₁ C₂ : ℕ}
    (P : AdaptiveBatchProtocol d α B) (f : α → AdaptiveBatchProtocol d β B)
    (h₁ : ∀ τ, AdaptiveBatchProtocol.transcriptCopies (P := P) τ ≤ C₁)
    (h₂ : ∀ (τ₁ : AdaptiveBatchProtocol.Transcript P)
        (τ₂ : AdaptiveBatchProtocol.Transcript (f (AdaptiveBatchProtocol.transcriptOut τ₁))),
        AdaptiveBatchProtocol.transcriptCopies τ₂ ≤ C₂)
    (τ : AdaptiveBatchProtocol.Transcript (protoBind P f)) :
    AdaptiveBatchProtocol.transcriptCopies τ ≤ C₁ + C₂ := by
  rw [protoBind_transcriptCopies]
  exact Nat.add_le_add (h₁ _) (h₂ _ _)

private lemma protoBindMap_transcriptOut_exists {d α β γ : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (P : AdaptiveBatchProtocol d α B)
    (Q : α → AdaptiveBatchProtocol d β B)
    (g : α → β → γ)
    (τ : AdaptiveBatchProtocol.Transcript (protoBind P fun a => protoMap (g a) (Q a))) :
    ∃ (τ₁ : AdaptiveBatchProtocol.Transcript P)
      (τ₂ : AdaptiveBatchProtocol.Transcript (Q (AdaptiveBatchProtocol.transcriptOut τ₁))),
      AdaptiveBatchProtocol.transcriptOut τ =
        g (AdaptiveBatchProtocol.transcriptOut τ₁) (AdaptiveBatchProtocol.transcriptOut τ₂) := by
  let f := fun a => protoMap (g a) (Q a)
  refine ⟨(protoBindTranscriptEquiv P f τ).1,
    (protoBindTranscriptEquiv (Q _) (fun b => .halt (g _ b)) (protoBindTranscriptEquiv P f τ).2).1, ?_⟩
  rw [protoBind_transcriptOut P f τ]
  exact protoMap_transcriptOut (g _) (Q _) (protoBindTranscriptEquiv P f τ).2

private lemma protoBind4_transcript_decomp {d α β γ δ ε : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (P0 : AdaptiveBatchProtocol d α B)
    (P1 : α → AdaptiveBatchProtocol d β B)
    (P2 : α → β → AdaptiveBatchProtocol d γ B)
    (P3 : α → β → γ → AdaptiveBatchProtocol d δ B)
    (g : α → β → γ → δ → ε)
    (τ : AdaptiveBatchProtocol.Transcript
      (protoBind P0 fun a => protoBind (P1 a) fun b => protoBind (P2 a b) fun c => protoMap (g a b c) (P3 a b c))) :
    ∃ (τ₀ : AdaptiveBatchProtocol.Transcript P0)
      (τ₁ : AdaptiveBatchProtocol.Transcript (P1 (AdaptiveBatchProtocol.transcriptOut τ₀)))
      (τ₂ : AdaptiveBatchProtocol.Transcript (P2 (AdaptiveBatchProtocol.transcriptOut τ₀) (AdaptiveBatchProtocol.transcriptOut τ₁)))
      (τ₃ : AdaptiveBatchProtocol.Transcript (P3 (AdaptiveBatchProtocol.transcriptOut τ₀) (AdaptiveBatchProtocol.transcriptOut τ₁) (AdaptiveBatchProtocol.transcriptOut τ₂))),
      AdaptiveBatchProtocol.transcriptCopies τ =
        AdaptiveBatchProtocol.transcriptCopies τ₀ + AdaptiveBatchProtocol.transcriptCopies τ₁ +
        AdaptiveBatchProtocol.transcriptCopies τ₂ + AdaptiveBatchProtocol.transcriptCopies τ₃ ∧
      AdaptiveBatchProtocol.transcriptOut τ =
        g (AdaptiveBatchProtocol.transcriptOut τ₀) (AdaptiveBatchProtocol.transcriptOut τ₁)
          (AdaptiveBatchProtocol.transcriptOut τ₂) (AdaptiveBatchProtocol.transcriptOut τ₃) := by
  let f2 := fun a b c => protoMap (g a b c) (P3 a b c)
  let f1 := fun a b => protoBind (P2 a b) (f2 a b)
  let f0 := fun a => protoBind (P1 a) (f1 a)
  obtain ⟨τ₀, r0, hc0, ho0⟩ : ∃ (τ₀ : AdaptiveBatchProtocol.Transcript P0)
      (r0 : AdaptiveBatchProtocol.Transcript (f0 (AdaptiveBatchProtocol.transcriptOut τ₀))),
      AdaptiveBatchProtocol.transcriptCopies τ = AdaptiveBatchProtocol.transcriptCopies τ₀ + AdaptiveBatchProtocol.transcriptCopies r0 ∧
      AdaptiveBatchProtocol.transcriptOut τ = AdaptiveBatchProtocol.transcriptOut r0 :=
    ⟨(protoBindTranscriptEquiv P0 f0 τ).1, (protoBindTranscriptEquiv P0 f0 τ).2,
     protoBind_transcriptCopies P0 f0 τ, protoBind_transcriptOut P0 f0 τ⟩
  obtain ⟨τ₁, r1, hc1, ho1⟩ : ∃ (τ₁ : AdaptiveBatchProtocol.Transcript (P1 (AdaptiveBatchProtocol.transcriptOut τ₀)))
      (r1 : AdaptiveBatchProtocol.Transcript (f1 (AdaptiveBatchProtocol.transcriptOut τ₀) (AdaptiveBatchProtocol.transcriptOut τ₁))),
      AdaptiveBatchProtocol.transcriptCopies r0 = AdaptiveBatchProtocol.transcriptCopies τ₁ + AdaptiveBatchProtocol.transcriptCopies r1 ∧
      AdaptiveBatchProtocol.transcriptOut r0 = AdaptiveBatchProtocol.transcriptOut r1 :=
    ⟨(protoBindTranscriptEquiv (P1 _) (f1 _) r0).1, (protoBindTranscriptEquiv (P1 _) (f1 _) r0).2,
     protoBind_transcriptCopies (P1 _) (f1 _) r0, protoBind_transcriptOut (P1 _) (f1 _) r0⟩
  obtain ⟨τ₂, r2, hc2, ho2⟩ : ∃ (τ₂ : AdaptiveBatchProtocol.Transcript (P2 (AdaptiveBatchProtocol.transcriptOut τ₀) (AdaptiveBatchProtocol.transcriptOut τ₁)))
      (r2 : AdaptiveBatchProtocol.Transcript (f2 (AdaptiveBatchProtocol.transcriptOut τ₀) (AdaptiveBatchProtocol.transcriptOut τ₁) (AdaptiveBatchProtocol.transcriptOut τ₂))),
      AdaptiveBatchProtocol.transcriptCopies r1 = AdaptiveBatchProtocol.transcriptCopies τ₂ + AdaptiveBatchProtocol.transcriptCopies r2 ∧
      AdaptiveBatchProtocol.transcriptOut r1 = AdaptiveBatchProtocol.transcriptOut r2 :=
    ⟨(protoBindTranscriptEquiv (P2 _ _) (f2 _ _) r1).1, (protoBindTranscriptEquiv (P2 _ _) (f2 _ _) r1).2,
     protoBind_transcriptCopies (P2 _ _) (f2 _ _) r1, protoBind_transcriptOut (P2 _ _) (f2 _ _) r1⟩
  refine ⟨τ₀, τ₁, τ₂, (protoBindTranscriptEquiv (P3 _ _ _) (fun d => .halt (g _ _ _ d)) r2).1, ?_, ?_⟩
  · have hc3 := protoMap_transcriptCopies (g _ _ _) (P3 _ _ _) r2
    omega
  · rw [ho0, ho1, ho2]; exact protoMap_transcriptOut (g _ _ _) (P3 _ _ _) r2

lemma detRetryTree_fourQuarters_spec {n m₀ : ℕ}
    (Q : ℕ → Bool → ℕ → DetRetryTreeState n m₀ → AdaptiveBatchProtocol (QubitVec n) (DetRetryTreeOut n m₀) 2)
    (P : AdaptiveBatchProtocol (QubitVec n) (DetRetryTreeOut n m₀) 2)
    (idx r E_end : ℕ) (isFinal : Bool) (cst : DetRetryTreeState n m₀)
    (hP : P = protoBind (Q idx false (2 ^ (r + 1)) cst) fun o0 =>
      protoBind (Q (idx + 4 ^ r) false (2 ^ (r + 1)) o0.passedState) fun o1 =>
      protoBind (Q (idx + 2 * 4 ^ r) false (2 ^ (r + 1)) o1.passedState) fun o2 =>
      protoMap (fun o3 => DetRetryTreeOut.mk o3.passedState (o0.missed ∪ o1.missed ∪ o2.missed ∪ o3.missed) o3.voteSign)
        (Q (idx + 3 * 4 ^ r) isFinal E_end o2.passedState))
    (τ : AdaptiveBatchProtocol.Transcript P) :
    ∃ (τ₀ : AdaptiveBatchProtocol.Transcript (Q idx false (2 ^ (r + 1)) cst))
      (τ₁ : AdaptiveBatchProtocol.Transcript (Q (idx + 4 ^ r) false (2 ^ (r + 1)) (AdaptiveBatchProtocol.transcriptOut τ₀).passedState))
      (τ₂ : AdaptiveBatchProtocol.Transcript (Q (idx + 2 * 4 ^ r) false (2 ^ (r + 1)) (AdaptiveBatchProtocol.transcriptOut τ₁).passedState))
      (τ₃ : AdaptiveBatchProtocol.Transcript (Q (idx + 3 * 4 ^ r) isFinal E_end (AdaptiveBatchProtocol.transcriptOut τ₂).passedState)),
      AdaptiveBatchProtocol.transcriptCopies τ =
        AdaptiveBatchProtocol.transcriptCopies τ₀ + AdaptiveBatchProtocol.transcriptCopies τ₁ +
        AdaptiveBatchProtocol.transcriptCopies τ₂ + AdaptiveBatchProtocol.transcriptCopies τ₃ ∧
      AdaptiveBatchProtocol.transcriptOut τ =
        DetRetryTreeOut.mk (AdaptiveBatchProtocol.transcriptOut τ₃).passedState
          ((AdaptiveBatchProtocol.transcriptOut τ₀).missed ∪ (AdaptiveBatchProtocol.transcriptOut τ₁).missed ∪
           (AdaptiveBatchProtocol.transcriptOut τ₂).missed ∪ (AdaptiveBatchProtocol.transcriptOut τ₃).missed)
          (AdaptiveBatchProtocol.transcriptOut τ₃).voteSign := by
  subst hP
  exact protoBind4_transcript_decomp
    (Q idx false (2 ^ (r + 1)) cst)
    (fun o0 => Q (idx + 4 ^ r) false (2 ^ (r + 1)) o0.passedState)
    (fun _ o1 => Q (idx + 2 * 4 ^ r) false (2 ^ (r + 1)) o1.passedState)
    (fun _ _ o2 => Q (idx + 3 * 4 ^ r) isFinal E_end o2.passedState)
    (fun o0 o1 o2 o3 => DetRetryTreeOut.mk o3.passedState (o0.missed ∪ o1.missed ∪ o2.missed ∪ o3.missed) o3.voteSign)
    τ

lemma detRetryTree_fourQuarters_active_sub {n m₀ : ℕ}
    (Q : ℕ → Bool → ℕ → DetRetryTreeState n m₀ → AdaptiveBatchProtocol (QubitVec n) (DetRetryTreeOut n m₀) 2)
    (P : AdaptiveBatchProtocol (QubitVec n) (DetRetryTreeOut n m₀) 2)
    (idx r E_end : ℕ) (isFinal : Bool) (cst : DetRetryTreeState n m₀)
    (hP : P = protoBind (Q idx false (2 ^ (r + 1)) cst) fun o0 =>
      protoBind (Q (idx + 4 ^ r) false (2 ^ (r + 1)) o0.passedState) fun o1 =>
      protoBind (Q (idx + 2 * 4 ^ r) false (2 ^ (r + 1)) o1.passedState) fun o2 =>
      protoMap (fun o3 => DetRetryTreeOut.mk o3.passedState (o0.missed ∪ o1.missed ∪ o2.missed ∪ o3.missed) o3.voteSign)
        (Q (idx + 3 * 4 ^ r) isFinal E_end o2.passedState))
    (hq : ∀ qIdx' qFin' qE' curSt' (τQ : AdaptiveBatchProtocol.Transcript (Q qIdx' qFin' qE' curSt')),
      (AdaptiveBatchProtocol.transcriptOut τQ).passedState.active ⊆ curSt'.active)
    (τ : AdaptiveBatchProtocol.Transcript P) :
    (AdaptiveBatchProtocol.transcriptOut τ).passedState.active ⊆ cst.active := by
  obtain ⟨t0, t1, t2, t3, _, ho⟩ := detRetryTree_fourQuarters_spec Q P idx r E_end isFinal cst hP τ
  rw [ho]
  exact (hq _ _ _ _ t3).trans ((hq _ _ _ _ t2).trans ((hq _ _ _ _ t1).trans (hq _ _ _ _ t0)))

lemma detRetryTree_fourQuarters_inv {n m₀ : ℕ}
    (Q : ℕ → Bool → ℕ → DetRetryTreeState n m₀ → AdaptiveBatchProtocol (QubitVec n) (DetRetryTreeOut n m₀) 2)
    (P : AdaptiveBatchProtocol (QubitVec n) (DetRetryTreeOut n m₀) 2)
    (idx r E_end G_in : ℕ) (isFinal : Bool) (cst : DetRetryTreeState n m₀)
    (wf : ℕ → DetRetryTreeState n m₀ → Prop)
    (cap : ℕ → Bool → ℕ → ℕ)
    (hP : P = protoBind (Q idx false (2 ^ (r + 1)) cst) fun o0 =>
      protoBind (Q (idx + 4 ^ r) false (2 ^ (r + 1)) o0.passedState) fun o1 =>
      protoBind (Q (idx + 2 * 4 ^ r) false (2 ^ (r + 1)) o1.passedState) fun o2 =>
      protoMap (fun o3 => DetRetryTreeOut.mk o3.passedState (o0.missed ∪ o1.missed ∪ o2.missed ∪ o3.missed) o3.voteSign)
        (Q (idx + 3 * 4 ^ r) isFinal E_end o2.passedState))
    (hq : ∀ qIdx' qFin' qE' Gq' curSt', wf Gq' curSt' →
      ∀ τQ : AdaptiveBatchProtocol.Transcript (Q qIdx' qFin' qE' curSt'),
        AdaptiveBatchProtocol.transcriptCopies τQ ≤ cap Gq' qFin' qE' ∧
        wf (2 ^ (r + 1)) (AdaptiveBatchProtocol.transcriptOut τQ).passedState ∧
        (AdaptiveBatchProtocol.transcriptOut τQ).missed ⊆ curSt'.active)
    (hq_act : ∀ qIdx' qFin' qE' curSt' (τQ : AdaptiveBatchProtocol.Transcript (Q qIdx' qFin' qE' curSt')),
      (AdaptiveBatchProtocol.transcriptOut τQ).passedState.active ⊆ curSt'.active)
    (hwf_st : wf G_in cst)
    (τ : AdaptiveBatchProtocol.Transcript P) :
    AdaptiveBatchProtocol.transcriptCopies τ ≤
      cap G_in false (2 ^ (r + 1)) + cap (2 ^ (r + 1)) false (2 ^ (r + 1)) +
      cap (2 ^ (r + 1)) false (2 ^ (r + 1)) + cap (2 ^ (r + 1)) isFinal E_end ∧
    wf (2 ^ (r + 1)) (AdaptiveBatchProtocol.transcriptOut τ).passedState ∧
    (AdaptiveBatchProtocol.transcriptOut τ).missed ⊆ cst.active := by
  obtain ⟨τ₀, τ₁, τ₂, τ₃, hcop_eq, hout_eq⟩ := detRetryTree_fourQuarters_spec Q P idx r E_end isFinal cst hP τ
  have h0 := hq idx false (2 ^ (r + 1)) G_in cst hwf_st τ₀
  have h1 := hq (idx + 4 ^ r) false (2 ^ (r + 1)) (2 ^ (r + 1)) _ h0.2.1 τ₁
  have h2 := hq (idx + 2 * 4 ^ r) false (2 ^ (r + 1)) (2 ^ (r + 1)) _ h1.2.1 τ₂
  have h3 := hq (idx + 3 * 4 ^ r) isFinal E_end (2 ^ (r + 1)) _ h2.2.1 τ₃
  refine ⟨by rw [hcop_eq]; have := h0.1; have := h1.1; have := h2.1; have := h3.1; omega,
          by rw [hout_eq]; exact h3.2.1, ?_⟩
  rw [hout_eq]
  have hs0 := hq_act idx false (2 ^ (r + 1)) cst τ₀
  have hs1 := (hq_act (idx + 4 ^ r) false (2 ^ (r + 1)) _ τ₁).trans hs0
  have hs2 := (hq_act (idx + 2 * 4 ^ r) false (2 ^ (r + 1)) _ τ₂).trans hs1
  exact Finset.union_subset (Finset.union_subset (Finset.union_subset h0.2.2
    (h1.2.2.trans hs0)) (h2.2.2.trans hs1)) (h3.2.2.trans hs2)

lemma detRetryTree_fourQuarters_tv {n m₀ : ℕ}
    (Q : ℕ → Bool → ℕ → DetRetryTreeState n m₀ → AdaptiveBatchProtocol (QubitVec n) (DetRetryTreeOut n m₀) 2)
    (Qi : ℕ → Bool → ℕ → RetryTreeState n m₀ → AdaptiveBatchProtocol (QubitVec n) (RetryTreeOut n m₀) 2)
    (P : AdaptiveBatchProtocol (QubitVec n) (DetRetryTreeOut n m₀) 2)
    (Pi : AdaptiveBatchProtocol (QubitVec n) (RetryTreeOut n m₀) 2)
    (idx r E_end G_in : ℕ) (isFinal : Bool) (cst : DetRetryTreeState n m₀)
    (wf : ℕ → DetRetryTreeState n m₀ → Prop)
    (ε_fn : ℕ → Bool → ℕ → ℝ)
    (sup : AdaptiveBatchProtocol.BatchSupply (QubitVec n) 2)
    (hP : P = protoBind (Q idx false (2 ^ (r + 1)) cst) fun o0 =>
      protoBind (Q (idx + 4 ^ r) false (2 ^ (r + 1)) o0.passedState) fun o1 =>
      protoBind (Q (idx + 2 * 4 ^ r) false (2 ^ (r + 1)) o1.passedState) fun o2 =>
      protoMap (fun o3 => DetRetryTreeOut.mk o3.passedState (o0.missed ∪ o1.missed ∪ o2.missed ∪ o3.missed) o3.voteSign)
        (Q (idx + 3 * 4 ^ r) isFinal E_end o2.passedState))
    (hPi : Pi = protoBind (Qi idx false (2 ^ (r + 1)) cst.toIdeal) fun o0 =>
      protoBind (Qi (idx + 4 ^ r) false (2 ^ (r + 1)) o0.passedState) fun o1 =>
      protoBind (Qi (idx + 2 * 4 ^ r) false (2 ^ (r + 1)) o1.passedState) fun o2 =>
      protoMap (fun o3 => RetryTreeOut.mk o3.passedState (o0.missed ∪ o1.missed ∪ o2.missed ∪ o3.missed) o3.voteSign)
        (Qi (idx + 3 * 4 ^ r) isFinal E_end o2.passedState))
    (hq_wf : ∀ qIdx' qFin' qE' Gq' curSt', wf Gq' curSt' →
      ∀ τQ : AdaptiveBatchProtocol.Transcript (Q qIdx' qFin' qE' curSt'),
        wf (2 ^ (r + 1)) (AdaptiveBatchProtocol.transcriptOut τQ).passedState)
    (hq_tv : ∀ qIdx' qFin' qE' Gq' curSt', wf Gq' curSt' →
      ProtoOutTVLe DetRetryTreeOut.toIdeal (Q qIdx' qFin' qE' curSt') (Qi qIdx' qFin' qE' curSt'.toIdeal) sup (ε_fn Gq' qFin' qE'))
    (hwf_st : wf G_in cst) :
    ProtoOutTVLe DetRetryTreeOut.toIdeal P Pi sup
      (ε_fn G_in false (2 ^ (r + 1)) +
       (ε_fn (2 ^ (r + 1)) false (2 ^ (r + 1)) +
        (ε_fn (2 ^ (r + 1)) false (2 ^ (r + 1)) +
         ε_fn (2 ^ (r + 1)) isFinal E_end))) := by
  refine ProtoOutTVLe.of_proto_eq hP hPi ?_
  refine ProtoOutTVLe.protoBind (hq_tv idx false (2 ^ (r + 1)) G_in cst hwf_st) (fun τ₀ => ?_)
  have h1 := hq_wf idx false (2 ^ (r + 1)) G_in cst hwf_st τ₀
  refine ProtoOutTVLe.protoBind (hq_tv (idx + 4 ^ r) false (2 ^ (r + 1)) (2 ^ (r + 1)) _ h1) (fun τ₁ => ?_)
  have h2 := hq_wf (idx + 4 ^ r) false (2 ^ (r + 1)) (2 ^ (r + 1)) _ h1 τ₁
  refine ProtoOutTVLe.protoBind (hq_tv (idx + 2 * 4 ^ r) false (2 ^ (r + 1)) (2 ^ (r + 1)) _ h2) (fun τ₂ => ?_)
  have h3 := hq_wf (idx + 2 * 4 ^ r) false (2 ^ (r + 1)) (2 ^ (r + 1)) _ h2 τ₂
  exact ProtoOutTVLe.protoMap (π' := DetRetryTreeOut.toIdeal)
    (hq_tv (idx + 3 * 4 ^ r) isFinal E_end (2 ^ (r + 1)) _ h3) (fun _ => rfl)

lemma detRetryTreeQuarter_active_sub {n m₀ : ℕ}
    (sub : ℕ → Bool → ℕ → DetRetryTreeState n m₀ → AdaptiveBatchProtocol (QubitVec n) (DetRetryTreeOut n m₀) 2)
    (hsub_act : ∀ qIdx qFin qE st (τ : AdaptiveBatchProtocol.Transcript (sub qIdx qFin qE st)),
      (AdaptiveBatchProtocol.transcriptOut τ).passedState.active ⊆ st.active)
    (qIdx : ℕ) (qFin : Bool) (qE : ℕ) (curSt : DetRetryTreeState n m₀)
    (τQ : AdaptiveBatchProtocol.Transcript (detRetryTreeQuarter sub qIdx qFin qE curSt)) :
    (AdaptiveBatchProtocol.transcriptOut τQ).passedState.active ⊆ curSt.active := by
  by_cases hne' : curSt.active.Nonempty
  · have heq' := detRetryTreeQuarter_pos sub qIdx qFin qE curSt hne'
    refine forall_transcriptOut_of_proto_eq heq' (fun o => o.passedState.active ⊆ curSt.active) (fun τa => ?_) τQ
    let missSt : DetRetryTreeOut n m₀ → DetRetryTreeState n m₀ := fun o₁ =>
      if hsub : o₁.missed ⊆ curSt.active then curSt.restrict o₁.missed hsub
      else { active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g, assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrevRat := curSt.zPrevRat }
    let gM : DetRetryTreeOut n m₀ → DetRetryTreeOut n m₀ → DetRetryTreeOut n m₀ := fun o₁ o₂ =>
      { passedState := o₁.passedState.merge o₂.passedState
        missed := o₂.missed
        voteSign := fun i => match o₁.voteSign i with | some v => some v | none => o₂.voteSign i }
    obtain ⟨τ1, τ2, he⟩ := protoBindMap_transcriptOut_exists (sub qIdx qFin qE curSt) (fun o₁ => sub qIdx qFin qE (missSt o₁)) gM τa
    rw [he]
    refine Finset.union_subset (hsub_act _ _ _ _ τ1) ((hsub_act _ _ _ _ τ2).trans ?_)
    dsimp only [missSt]; split_ifs with hs
    · exact hs
    · exact Finset.empty_subset _
  · have heq' := detRetryTreeQuarter_neg sub qIdx qFin qE curSt hne'
    refine forall_transcriptOut_of_proto_eq heq' (fun o => o.passedState.active ⊆ curSt.active) (fun _ => Finset.empty_subset _) τQ

set_option maxHeartbeats 1000000 in
lemma detRetryTreeSubProto_active_sub (synth : UniformFiniteSynth1) {n m₀ : ℕ}
    (P_pos : Fin m₀ → PauliString n) (R aExp : ℕ) (hm₀ : 1 ≤ m₀) (k : ℕ) (hk : 1 ≤ k)
    (p_pos_rat : Fin m₀ → RatPair) (R_trot p_sk p_bits : ℕ)
    (r idx : ℕ) (fin : Bool) (E' : ℕ) (st : DetRetryTreeState n m₀)
    (τq : AdaptiveBatchProtocol.Transcript
      (detRetryTreeSubProto synth P_pos R aExp hm₀ k hk p_pos_rat R_trot p_sk p_bits r idx fin E' st)) :
    (AdaptiveBatchProtocol.transcriptOut τq).passedState.active ⊆ st.active := by
  induction r generalizing idx fin E' st with
  | zero =>

      revert τq
      rw [detRetryTreeSubProto]
      dsimp only
      by_cases hne : st.active.Nonempty
      · rw [dite_eq_left hne]
        by_cases hwf : (∀ g : Fin st.groups.length, (st.groups.get g).2.uExp = pauliScheduleStrengthExp ((2 ^ R) ^ 2) m₀ aExp idx) ∧
            (∀ g : Fin st.groups.length, (st.groups.get g).2.k = k) ∧
            (∀ i (hi : i ∈ st.active), (st.groups.get (st.assign i hi).1).2.P_pos (st.assign i hi).2 = P_pos i) ∧
            (∀ i₁ (h₁ : i₁ ∈ st.active) i₂ (h₂ : i₂ ∈ st.active)
              (hg : (st.assign i₁ h₁).1 = (st.assign i₂ h₂).1),
              hg ▸ (st.assign i₁ h₁).2 = (st.assign i₂ h₂).2 → i₁ = i₂)
        · rw [dite_eq_left hwf]
          cases fin <;> intro τq
          · obtain ⟨_, τ, he⟩ := protoBind_transcriptOut_exists _ _ τq
            rw [he]; exact Finset.filter_subset _ _
          · obtain ⟨_, τ, he⟩ := protoBind_transcriptOut_exists _ _ τq
            rw [he, protoMap_transcriptOut]; exact Finset.filter_subset _ _
        · rw [dite_eq_right hwf]; intro τq; exact Finset.empty_subset _
      · rw [dite_eq_right hne]; intro τq; exact Finset.empty_subset _

  | succ r ihr =>

      let Q := detRetryTreeQuarter (detRetryTreeSubProto synth P_pos R aExp hm₀ k hk p_pos_rat R_trot p_sk p_bits r)
      have hsucc_eq : detRetryTreeSubProto synth P_pos R aExp hm₀ k hk p_pos_rat R_trot p_sk p_bits (r + 1) idx fin E' st =
          protoBind (Q idx false (2 ^ (r + 1)) st) fun o0 =>
          protoBind (Q (idx + 4 ^ r) false (2 ^ (r + 1)) o0.passedState) fun o1 =>
          protoBind (Q (idx + 2 * 4 ^ r) false (2 ^ (r + 1)) o1.passedState) fun o2 =>
          protoMap (fun o3 => DetRetryTreeOut.mk o3.passedState (o0.missed ∪ o1.missed ∪ o2.missed ∪ o3.missed) o3.voteSign)
            (Q (idx + 3 * 4 ^ r) fin E' o2.passedState) := rfl
      exact detRetryTree_fourQuarters_active_sub Q _ idx r E' fin st hsucc_eq
        (fun qIdx' qFin' qE' curSt' τQ => detRetryTreeQuarter_active_sub _ (fun a' b' c' d' t => ihr a' b' c' d' t) qIdx' qFin' qE' curSt' τQ) τq

noncomputable def detRetrySubCap (a : ℝ) (ν : ℕ) : ℕ → ℕ → Bool → ℕ → ℕ := fun r =>
    Nat.rec (motive := fun _ => ℕ → Bool → ℕ → ℕ)
      (fun G_in isFinal E_end => G_in * pauliN a + pauliN a + 2 * pauliV a E_end + if isFinal then pauliV a ν else 0)
      (fun r ih G_in isFinal E_end =>
        (ih G_in false (2 ^ (r + 1)) + ih G_in false (2 ^ (r + 1))) +
        2 * (ih (2 ^ (r + 1)) false (2 ^ (r + 1)) + ih (2 ^ (r + 1)) false (2 ^ (r + 1))) +
        (ih (2 ^ (r + 1)) isFinal E_end + ih (2 ^ (r + 1)) isFinal E_end)) r

set_option maxHeartbeats 4500000 in
lemma detRetryTreeSubProto_copies_and_tv (synth : UniformFiniteSynth1) {n m₀ : ℕ}
    (P_pos : Fin m₀ → PauliString n) (R aExp : ℕ) (hR : 2 ≤ R)
    (ha_le : (2 : ℝ) ^ (-(aExp : ℤ)) ≤ 1 / 8)
    (hm₀ : 1 ≤ m₀) (k : ℕ) (hk : 1 ≤ k) (p_pos_rat : Fin m₀ → RatPair)
    (hp_pos : ∀ i : Fin m₀, 0 < (p_pos_rat i).toReal)
    (R_trot p_sk p_bits : ℕ) (hR_trot : 1 ≤ R_trot) (hp_sk : 1 ≤ p_sk)
    {m_max L_max : ℕ} {t_min α_step : ℝ} (ht_min_pos : 0 < t_min)
    (hm₀_le : m₀ ≤ m_max)
    (ht_min_le : t_min ≤ pauliStartStrength ((2 ^ R) ^ 2) m₀ ((2 : ℝ) ^ (-(aExp : ℤ))))
    (hL_max : pauliSlotCount m₀ k (pauliC1 * (2 : ℝ) ^ (-(aExp : ℤ))) ≤ L_max)
    (hD2 : (64 * (m_max : ℝ) * (pauliS ((2 : ℝ) ^ (-(aExp : ℤ))) : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ)) ^ 2 /
        (2 * (R_trot : ℝ)) ≤ α_step / 2)
    (hsyn : (R_trot : ℝ) * ((2 * m_max : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_sk : ℝ)) ≤ α_step / 2)
    (r idx : ℕ) (isFinal : Bool) (E_end G_in : ℕ) (dst : DetRetryTreeState n m₀)
    (hG_in : dst.groups.length ≤ G_in)
    (hmG : ∀ g : Fin dst.groups.length, (dst.groups.get g).1 ≤ m_max)
    (hL_g : ∀ g : Fin dst.groups.length, (dst.groups.get g).2.L ≤ L_max)
    (hnMix_g : ∀ g : Fin dst.groups.length, (dst.groups.get g).2.nMix ≤ pauliS ((2 : ℝ) ^ (-(aExp : ℤ))))
    (hD_g : ∀ (g : Fin dst.groups.length) (j : Fin (dst.groups.get g).2.nMix),
      (∑ i : Fin (dst.groups.get g).1, |((dst.groups.get g).2.fieldCoeffsRat j i).toReal|) +
        |(pauliTwoLamRat (dst.groups.get g).2.uExp (dst.groups.get g).2.slotExp).toReal| * ((dst.groups.get g).1 : ℝ) / 2 ≤
      64 * (m_max : ℝ) * (pauliS ((2 : ℝ) ^ (-(aExp : ℤ))) : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ))
    (hd0_g : ∀ i ∈ dst.active, |(p_pos_rat i).toReal / (dst.zPrevRat i).toReal| ≤ 2) :
    let a : ℝ := (2 : ℝ) ^ (-(aExp : ℤ))
    let ν := 2 ^ R
    let D_max : ℝ := 64 * (m_max : ℝ) * (pauliS a : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ)
    let cap := detRetrySubCap a ν r G_in isFinal E_end
    let prot := detRetryTreeSubProto synth P_pos R aExp hm₀ k hk p_pos_rat R_trot p_sk p_bits r idx isFinal E_end dst
    (∀ τ : AdaptiveBatchProtocol.Transcript prot,
      AdaptiveBatchProtocol.transcriptCopies τ ≤ cap) ∧
    ∀ ρ : MState (QubitVec n),
      ProtoOutTVLe DetRetryTreeOut.toIdeal prot
        (retryTreeSubProto P_pos R a (by positivity) ha_le ⟨aExp, rfl⟩ hm₀ k hk
          (fun i => (p_pos_rat i).toReal) r idx isFinal E_end dst.toIdeal)
        (AdaptiveBatchProtocol.iidSupply ρ)
        ((cap : ℝ) * detCopyTVErr (pauliS a) m_max L_max D_max α_step p_bits) := by
  intro a ν D_max cap prot
  have ha_pos : 0 < a := by positivity
  have ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)) := ⟨aExp, rfl⟩
  let p_pos := fun i => (p_pos_rat i).toReal
  let subCap := detRetrySubCap a ν
  let ε_c := detCopyTVErr (pauliS a) m_max L_max D_max α_step p_bits
  have hD_nn : 0 ≤ D_max := by dsimp only [D_max]; positivity
  have hα_nn : 0 ≤ α_step := by
    have h0 : (0 : ℝ) ≤ D_max ^ 2 / (2 * (R_trot : ℝ)) := by positivity
    have := h0.trans hD2
    linarith
  have hεc_nn : 0 ≤ ε_c := by dsimp only [ε_c, detCopyTVErr]; positivity
  have hsubCap_zero : ∀ G_in isFinal E_end,
      subCap 0 G_in isFinal E_end = G_in * pauliN a + pauliN a + 2 * pauliV a E_end + if isFinal then pauliV a ν else 0 :=
    fun _ _ _ => rfl
  have hsubCap_succ : ∀ r G_in isFinal E_end,
      subCap (r + 1) G_in isFinal E_end =
        (subCap r G_in false (2 ^ (r + 1)) + subCap r G_in false (2 ^ (r + 1))) +
        2 * (subCap r (2 ^ (r + 1)) false (2 ^ (r + 1)) + subCap r (2 ^ (r + 1)) false (2 ^ (r + 1))) +
        (subCap r (2 ^ (r + 1)) isFinal E_end + subCap r (2 ^ (r + 1)) isFinal E_end) :=
    fun _ _ _ _ => rfl
  let cstWf : ℕ → DetRetryTreeState n m₀ → Prop := fun G_in cst =>
    cst.groups.length ≤ G_in ∧
    (∀ g : Fin cst.groups.length, (cst.groups.get g).1 ≤ m_max ∧
      (cst.groups.get g).2.L ≤ L_max ∧
      (cst.groups.get g).2.nMix ≤ pauliS a ∧
      (∀ j : Fin (cst.groups.get g).2.nMix,
        (∑ i : Fin (cst.groups.get g).1, |((cst.groups.get g).2.fieldCoeffsRat j i).toReal|) +
          |(pauliTwoLamRat (cst.groups.get g).2.uExp (cst.groups.get g).2.slotExp).toReal| *
            ((cst.groups.get g).1 : ℝ) / 2 ≤ D_max)) ∧
    (∀ i ∈ cst.active, |p_pos i / (cst.zPrevRat i).toReal| ≤ 2)
  have hcstWf_restrict : ∀ G_in cst S hS, cstWf G_in cst → cstWf G_in (cst.restrict S hS) :=
    fun _ _ _ hS h => ⟨h.1, h.2.1, fun i hi => h.2.2 i (hS hi)⟩
  have hcstWf_merge : ∀ G₁ G₂ cst₁ cst₂, cstWf G₁ cst₁ → cstWf G₂ cst₂ → cstWf (G₁ + G₂) (cst₁.merge cst₂) := by
    intro G₁ G₂ cst₁ cst₂ h₁ h₂
    refine ⟨by simp [DetRetryTreeState.merge]; omega, fun g => ?_, fun i hi => ?_⟩
    · by_cases hg : g.val < cst₁.groups.length
      · have hget : ((cst₁.merge cst₂).groups).get g = cst₁.groups.get ⟨g.val, hg⟩ := by
          dsimp only [DetRetryTreeState.merge]; exact List.getElem_append_left hg
        rw [hget]; exact h₁.2.1 ⟨g.val, hg⟩
      · have hg2 : g.val - cst₁.groups.length < cst₂.groups.length := by
          have hlen : (cst₁.merge cst₂).groups.length = cst₁.groups.length + cst₂.groups.length := List.length_append
          have hlt := g.isLt; omega
        have hget : ((cst₁.merge cst₂).groups).get g = cst₂.groups.get ⟨g.val - cst₁.groups.length, hg2⟩ := by
          dsimp only [DetRetryTreeState.merge]
          exact List.getElem_append_right (Nat.le_of_not_lt hg)
        rw [hget]; exact h₂.2.1 ⟨g.val - cst₁.groups.length, hg2⟩
    · dsimp only [DetRetryTreeState.merge] at hi ⊢
      by_cases hi1 : i ∈ cst₁.active
      · rw [ite_eq_left hi1]; exact h₁.2.2 i hi1
      · rw [ite_eq_right hi1]; exact h₂.2.2 i ((Finset.mem_union.mp hi).resolve_left hi1)
  have hcstWf_empty : ∀ G_in zP, cstWf G_in
      { active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g,
        assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrevRat := zP } :=
    fun _ _ => ⟨Nat.zero_le _, fun g => Fin.elim0 g, fun _ h => (Finset.notMem_empty _ h).elim⟩
  -- Main induction on `r`: copies, `cstWf` preservation, `missed ⊆ active`, AND `ProtoOutTVLe`!
  have hsub_all : ∀ (r idx : ℕ) (isFinal : Bool) (E_end G_in : ℕ) (cst : DetRetryTreeState n m₀),
      cstWf G_in cst →
      let cP := detRetryTreeSubProto synth P_pos R aExp hm₀ k hk p_pos_rat R_trot p_sk p_bits r idx isFinal E_end cst
      let iP := retryTreeSubProto P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos r idx isFinal E_end cst.toIdeal
      (∀ τ : AdaptiveBatchProtocol.Transcript cP,
        AdaptiveBatchProtocol.transcriptCopies τ ≤ subCap r G_in isFinal E_end ∧
        cstWf (2 ^ r) (AdaptiveBatchProtocol.transcriptOut τ).passedState ∧
        (AdaptiveBatchProtocol.transcriptOut τ).missed ⊆ cst.active) ∧
      (∀ ρ : MState (QubitVec n),
        ProtoOutTVLe DetRetryTreeOut.toIdeal cP iP (AdaptiveBatchProtocol.iidSupply ρ)
          (Nat.cast (R := ℝ) (subCap r G_in isFinal E_end) * ε_c)) := by
    intro r; induction r with
    | zero =>
        intro idx isFinal E_end G_in cst hwf_st

        have h0 := detRetryTreeSubProto_zero_copies_and_tv synth P_pos R aExp hR ha_le hm₀ k hk
          p_pos_rat hp_pos R_trot p_sk p_bits hR_trot hp_sk ht_min_pos hm₀_le ht_min_le hL_max hD2 hsyn
          idx isFinal E_end G_in cst hwf_st.1 (fun g => (hwf_st.2.1 g).1)
          (fun g => (hwf_st.2.1 g).2.1) (fun g => (hwf_st.2.1 g).2.2.1)
          (fun g => (hwf_st.2.1 g).2.2.2) hwf_st.2.2
        refine ⟨fun τ => ?_, h0.2⟩
        obtain ⟨hc, _, hm, hG, hM, hL, hN, hD, hz⟩ := h0.1 τ
        exact ⟨hc, ⟨hG, fun g => ⟨hM g, hL g, hN g, hD g⟩, hz⟩, hm⟩
    | succ r ih =>
        intro idx isFinal E_end G_in cst hwf_st
        -- Quarter helper from `ih`
        let cSub := detRetryTreeSubProto synth P_pos R aExp hm₀ k hk p_pos_rat R_trot p_sk p_bits r
        let iSub := retryTreeSubProto P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos r
        let cQ := detRetryTreeQuarter cSub
        let iQ := retryTreeQuarter iSub
        have hQ_all : ∀ (qIdx : ℕ) (qFin : Bool) (qE Gq : ℕ) (qSt : DetRetryTreeState n m₀),
            cstWf Gq qSt →
            (∀ τ : AdaptiveBatchProtocol.Transcript (cQ qIdx qFin qE qSt),
              AdaptiveBatchProtocol.transcriptCopies τ ≤ subCap r Gq qFin qE + subCap r Gq qFin qE ∧
              cstWf (2 ^ (r + 1)) (AdaptiveBatchProtocol.transcriptOut τ).passedState ∧
              (AdaptiveBatchProtocol.transcriptOut τ).missed ⊆ qSt.active) ∧
            ∀ ρ : MState (QubitVec n),
              ProtoOutTVLe DetRetryTreeOut.toIdeal (cQ qIdx qFin qE qSt) (iQ qIdx qFin qE qSt.toIdeal)
                (AdaptiveBatchProtocol.iidSupply ρ) (((subCap r Gq qFin qE + subCap r Gq qFin qE : ℕ) : ℝ) * ε_c) := by
          intro qIdx qFin qE Gq qSt hqwf
          by_cases hne : qSt.active.Nonempty
          · have hcQ : cQ qIdx qFin qE qSt = protoBind (cSub qIdx qFin qE qSt) fun o₁ =>
                let missSt : DetRetryTreeState n m₀ :=
                  if hsub : o₁.missed ⊆ qSt.active then qSt.restrict o₁.missed hsub
                  else { active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g, assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrevRat := qSt.zPrevRat }
                protoMap (fun o₂ =>
                  { passedState := o₁.passedState.merge o₂.passedState, missed := o₂.missed,
                    voteSign := fun i => match o₁.voteSign i with | some v => some v | none => o₂.voteSign i })
                  (cSub qIdx qFin qE missSt) := by dsimp only [cQ, detRetryTreeQuarter]; exact ite_eq_left hne
            have hiQ := retryTreeQuarter_pos iSub qIdx qFin qE qSt.toIdeal hne
            have hih1 := ih qIdx qFin qE Gq qSt hqwf
            refine ⟨fun τ => ?_, fun ρ => ?_⟩
            · have hcop := transcriptCopies_le_nat_of_proto_eq hcQ (subCap r Gq qFin qE + subCap r Gq qFin qE) (fun τ' =>
                protoBind_transcriptCopies_dep_le _ _ (fun τ₁ => (hih1.1 τ₁).1) (fun τ₁ τ₂ => by
                  rw [protoMap_transcriptCopies]
                  have hsub := (hih1.1 τ₁).2.2
                  have hmwf : cstWf Gq (if h : (AdaptiveBatchProtocol.transcriptOut τ₁).missed ⊆ qSt.active then
                      qSt.restrict (AdaptiveBatchProtocol.transcriptOut τ₁).missed h
                    else { active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g, assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrevRat := qSt.zPrevRat }) := by
                    rw [dite_eq_left hsub]; exact hcstWf_restrict _ _ _ hsub hqwf
                  exact ((ih qIdx qFin qE Gq _ hmwf).1 _).1) τ') τ
              have hout := forall_transcriptOut_of_proto_eq hcQ
                (fun o => cstWf (2 ^ (r + 1)) o.passedState ∧ o.missed ⊆ qSt.active) (fun τ' => by
                  obtain ⟨τ₁, τ₂, heq⟩ := protoBind_transcriptOut_exists _ _ τ'
                  obtain ⟨τ₂', heq2⟩ := protoMap_transcriptOut_exists _ _ τ₂
                  rw [heq, heq2]
                  have hsub := (hih1.1 τ₁).2.2
                  have hmwf : cstWf Gq (if h : (AdaptiveBatchProtocol.transcriptOut τ₁).missed ⊆ qSt.active then
                      qSt.restrict (AdaptiveBatchProtocol.transcriptOut τ₁).missed h
                    else { active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g, assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrevRat := qSt.zPrevRat }) := by
                    rw [dite_eq_left hsub]; exact hcstWf_restrict _ _ _ hsub hqwf
                  have h2 := (ih qIdx qFin qE Gq _ hmwf).1 τ₂'
                  refine ⟨?_, ?_⟩
                  · have hm := hcstWf_merge _ _ _ _ (hih1.1 τ₁).2.1 h2.2.1
                    rwa [show 2 ^ r + 2 ^ r = 2 ^ (r + 1) by rw [pow_succ']; ring] at hm
                  · have hact_eq : (if h : (AdaptiveBatchProtocol.transcriptOut τ₁).missed ⊆ qSt.active then
                        qSt.restrict (AdaptiveBatchProtocol.transcriptOut τ₁).missed h
                      else { active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g, assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrevRat := qSt.zPrevRat }).active =
                        (AdaptiveBatchProtocol.transcriptOut τ₁).missed := by rw [dite_eq_left hsub]; rfl
                    have h2m := h2.2.2
                    rw [hact_eq] at h2m
                    exact h2m.trans hsub) τ
              exact ⟨hcop, hout.1, hout.2⟩
            · refine ProtoOutTVLe.of_proto_eq hcQ hiQ ?_
              refine (ProtoOutTVLe.protoBind (ε₂ := Nat.cast (R := ℝ) (subCap r Gq qFin qE) * ε_c) (hih1.2 ρ) (fun τ₁ => ?_)).mono ?_
              · have hsub := (hih1.1 τ₁).2.2
                have hmwf : cstWf Gq (if h : (AdaptiveBatchProtocol.transcriptOut τ₁).missed ⊆ qSt.active then
                    qSt.restrict (AdaptiveBatchProtocol.transcriptOut τ₁).missed h
                  else { active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g, assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrevRat := qSt.zPrevRat }) := by
                  rw [dite_eq_left hsub]; exact hcstWf_restrict _ _ _ hsub hqwf
                have hih2 := (ih qIdx qFin qE Gq _ hmwf).2 ρ
                have hmiss_eq : (if h : (AdaptiveBatchProtocol.transcriptOut τ₁).missed ⊆ qSt.active then
                    qSt.restrict (AdaptiveBatchProtocol.transcriptOut τ₁).missed h
                  else { active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g, assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrevRat := qSt.zPrevRat }).toIdeal =
                    (if h : (AdaptiveBatchProtocol.transcriptOut τ₁).toIdeal.missed ⊆ qSt.toIdeal.active then
                      qSt.toIdeal.restrict (AdaptiveBatchProtocol.transcriptOut τ₁).toIdeal.missed h
                    else { active := ∅, groups := [], assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrev := qSt.toIdeal.zPrev }) := by
                  rw [dite_eq_left hsub, dite_eq_left (show (AdaptiveBatchProtocol.transcriptOut τ₁).toIdeal.missed ⊆ qSt.toIdeal.active from hsub)]
                  exact qSt.toIdeal_restrict _ hsub
                rw [hmiss_eq] at hih2
                exact ProtoOutTVLe.protoMap (π' := DetRetryTreeOut.toIdeal) hih2 (fun o₂ => by
                  dsimp only [DetRetryTreeOut.toIdeal]; congr 1; exact DetRetryTreeState.toIdeal_merge _ _)
              · push_cast; ring_nf; exact le_rfl
          · have hcQ : cQ qIdx qFin qE qSt = .halt
                { passedState := { active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g, assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrevRat := qSt.zPrevRat }
                  missed := ∅, voteSign := fun _ => none } := by dsimp only [cQ, detRetryTreeQuarter]; exact ite_eq_right hne
            have hiQ := retryTreeQuarter_neg iSub qIdx qFin qE qSt.toIdeal hne
            refine ⟨fun τ => ?_, fun ρ => ?_⟩
            · have h1 := transcriptCopies_le_nat_of_proto_eq hcQ (subCap r Gq qFin qE + subCap r Gq qFin qE) (fun _ => by simp [AdaptiveBatchProtocol.transcriptCopies]) τ
              have h2 := forall_transcriptOut_of_proto_eq hcQ (fun o => cstWf (2 ^ (r + 1)) o.passedState ∧ o.missed ⊆ qSt.active)
                (fun _ => ⟨hcstWf_empty _ _, Finset.empty_subset _⟩) τ
              exact ⟨h1, h2.1, h2.2⟩
            · refine ProtoOutTVLe.of_proto_eq hcQ hiQ (fun f _ _ => ?_)
              rw [halt_probExpect (f := fun o : DetRetryTreeOut n m₀ => f o.toIdeal), halt_probExpect (f := f)]
              dsimp only [DetRetryTreeOut.toIdeal]
              have hst :
                  ({ active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g
                     assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrevRat := qSt.zPrevRat } : DetRetryTreeState n m₀).toIdeal =
                  { active := ∅, groups := [], assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrev := qSt.toIdeal.zPrev } :=
                RetryTreeState.ext_eq rfl rfl (fun _ h => (Finset.notMem_empty _ h).elim) rfl
              rw [hst, sub_self, abs_zero]; positivity
        -- Chain 4 quarters using `hQ_all`!
        have hc_succ : detRetryTreeSubProto synth P_pos R aExp hm₀ k hk p_pos_rat R_trot p_sk p_bits (r + 1) idx isFinal E_end cst =
            protoBind (cQ idx false (2 ^ (r + 1)) cst) fun o0 =>
            protoBind (cQ (idx + 4 ^ r) false (2 ^ (r + 1)) o0.passedState) fun o1 =>
            protoBind (cQ (idx + 2 * 4 ^ r) false (2 ^ (r + 1)) o1.passedState) fun o2 =>
            protoMap (fun o3 => DetRetryTreeOut.mk o3.passedState (o0.missed ∪ o1.missed ∪ o2.missed ∪ o3.missed) o3.voteSign)
              (cQ (idx + 3 * 4 ^ r) isFinal E_end o2.passedState) := rfl
        have hi_succ := retryTreeSubProto_succ P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos r idx isFinal E_end cst.toIdeal
        refine ⟨fun τ => ?_, fun ρ => ?_⟩
        · have hinv := detRetryTree_fourQuarters_inv cQ _ idx r E_end G_in isFinal cst cstWf
            (fun Gq qFin qE => subCap r Gq qFin qE + subCap r Gq qFin qE) hc_succ
            (fun qIdx' qFin' qE' Gq' curSt' hwf' => (hQ_all qIdx' qFin' qE' Gq' curSt' hwf').1)
            (fun qIdx' qFin' qE' curSt' τQ => detRetryTreeQuarter_active_sub cSub
              (fun qI qF qE'' qS t => detRetryTreeSubProto_active_sub synth P_pos R aExp hm₀ k hk p_pos_rat R_trot p_sk p_bits r qI qF qE'' qS t)
              qIdx' qFin' qE' curSt' τQ)
            hwf_st τ
          exact ⟨by rw [hsubCap_succ]; have := hinv.1; omega, hinv.2.1, hinv.2.2⟩
        · refine (detRetryTree_fourQuarters_tv cQ iQ _ _ idx r E_end G_in isFinal cst cstWf
            (fun Gq qFin qE => ((subCap r Gq qFin qE + subCap r Gq qFin qE : ℕ) : ℝ) * ε_c)
            (AdaptiveBatchProtocol.iidSupply ρ) hc_succ hi_succ
            (fun qIdx' qFin' qE' Gq' curSt' hwf' τQ => ((hQ_all qIdx' qFin' qE' Gq' curSt' hwf').1 τQ).2.1)
            (fun qIdx' qFin' qE' Gq' curSt' hwf' => (hQ_all qIdx' qFin' qE' Gq' curSt' hwf').2 ρ)
            hwf_st).mono ?_
          rw [hsubCap_succ]; push_cast; ring_nf; exact le_rfl
  have h := hsub_all r idx isFinal E_end G_in dst
    ⟨hG_in, fun g => ⟨hmG g, hL_g g, hnMix_g g, hD_g g⟩, hd0_g⟩
  exact ⟨fun τ => (h.1 τ).1, h.2⟩

end DeterministicMain1Protocol

end WUP.PauliTomography
