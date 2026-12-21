import WUP.GeneralTomography.StructuralSynthesisTraced
import WUP.GeneralTomography.StructuralSpaceSlotCache

/-! The three finite pilot requests are controlled before synthesis. The same
words may be embedded on arbitrary wire pairs in the pilot and the slot. -/
noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations WUP.BlockEncoding SKTrace Matrix SynthesisWork
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

private lemma hadamard1Mat_unitary_cache : hadamard1Mat ∈ Matrix.unitaryGroup Qubit ℂ := by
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

private lemma tGate1Mat_unitary_cache : tGate1Mat ∈ Matrix.unitaryGroup Qubit ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext a b
  have hexp : starRingEnd ℂ (Complex.exp (Complex.I * Real.pi / 4)) * Complex.exp (Complex.I * Real.pi / 4) = 1 := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    have hconj : starRingEnd ℂ (Complex.I * ↑Real.pi / 4) = -(Complex.I * ↑Real.pi / 4) := by
      simp [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat, neg_div]
    rw [hconj, neg_add_cancel, Complex.exp_zero]
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, tGate1Mat, Fin.sum_univ_two, hexp]

private lemma tDagGate1Mat_unitary_cache : tDagGate1Mat ∈ Matrix.unitaryGroup Qubit ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext a b
  have hexp : starRingEnd ℂ (Complex.exp (-(Complex.I * Real.pi) / 4)) * Complex.exp (-(Complex.I * Real.pi) / 4) = 1 := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    have hconj : starRingEnd ℂ (-(Complex.I * ↑Real.pi) / 4) = -(-(Complex.I * ↑Real.pi) / 4) := by
      simp [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat, neg_div]
    rw [hconj, neg_add_cancel, Complex.exp_zero]
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, tDagGate1Mat, Fin.sum_univ_two, hexp]

inductive PilotOp
  | h | t | td

namespace PilotOp

def target : PilotOp → Matrix Qubit Qubit ℂ
  | h => hadamard1Mat
  | t => tGate1Mat
  | td => tDagGate1Mat

def entries (b : ℕ) : PilotOp → DyadicMat 1
  | h => pilotHEntry b
  | t => pilotTEntry b false
  | td => pilotTEntry b true

def input (o : PilotOp) (p : ℕ) :=
  ctrl1DyadicMat (finiteEntryBits 2 p) (o.entries (finiteEntryBits 2 p))

def word (o : PilotOp) (p : ℕ) := (tFiniteSynthComp 2 p (o.input p)).raw.val

theorem word_eq (o : PilotOp) (p : ℕ) :
    o.word p = unconditionalFiniteSynthSpec.synth 2 p (o.input p) := by
  rw [word, tFiniteSynthComp_raw]
  rfl

theorem request (o : PilotOp) {p : ℕ} (hp : 1 ≤ p) :
    Certified 2 p (o.input p) ∧ RotationRun p (o.entries (finiteEntryBits 2 p)) ∧
    ∃ φ : ℝ, ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord (o.word p) -
      ctrl1Mat (mat1OfQubit o.target)‖ ≤ (2 : ℝ)^(-(p:ℝ)) := by
  have hu : o.target ∈ Matrix.unitaryGroup Qubit ℂ := by
    cases o
    · exact hadamard1Mat_unitary_cache
    · exact tGate1Mat_unitary_cache
    · exact tDagGate1Mat_unitary_cache
  have he (b : ℕ) : roundNearestMat b (mat1OfQubit o.target) = o.entries b := by
    cases o
    · exact pilotHEntry_eq b
    · exact (pilotTEntry_eq b).1
    · exact (pilotTEntry_eq b).2
  have hc := ctrl1Mat_mem_unitary (mat1OfQubit_mem_unitary hu)
  have herr : ∀ i j, ‖decodeFiniteMat 2 (finiteEntryBits 2 p) (o.input p) i j -
      ctrl1Mat (mat1OfQubit o.target) i j‖ ≤ (2:ℝ)^(-(finiteEntryBits 2 p:ℝ)) := by
    rw [decodeFiniteMat_eq_decodeDyadicMat, input, ← he]
    exact decodeDyadicMat_ctrl1_err (by positivity) (decodeDyadicMat_roundNearest_err _ _)
  have hcert := certify_of_approx hp hc herr
  refine ⟨hcert, rotationRun hp _ (mat1OfQubit_mem_unitary hu) ?_, hcert.compatible _ hc herr⟩
  rw [← he]
  exact decodeDyadicMat_roundNearest_err _ _

end PilotOp

def tracedCtrlGate {d N : ℕ} (p : ℕ) (c : Fin N) (e : Fin d ↪ Fin N)
    (h : ∀ i, c ≠ e i) : CliffordTGate d → List (CliffordTGate N)
  | .H i => embedCliffordTWord (pairEmb c (e i) (h i)) (PilotOp.h.word p)
  | .T i => embedCliffordTWord (pairEmb c (e i) (h i)) (PilotOp.t.word p)
  | .Tdag i => embedCliffordTWord (pairEmb c (e i) (h i)) (PilotOp.td.word p)
  | .CNOT i j hij => toffoliWord c (e i) (e j) (h i) (h j) (e.injective.ne hij)

theorem tracedCtrlGate_eq {d N : ℕ} (p : ℕ) (c : Fin N) (e : Fin d ↪ Fin N)
    (h : ∀ i, c ≠ e i) :
    tracedCtrlGate p c e h = finiteCtrlGate p c e h := by
  funext g
  cases g <;> simp only [tracedCtrlGate, PilotOp.word_eq, finiteCtrlGate] <;> rfl

def pilotTraceCost (p : ℕ) :=
  tracedBits 2 p (PilotOp.h.input p) + tracedBits 2 p (PilotOp.t.input p) +
    tracedBits 2 p (PilotOp.td.input p)

theorem pilotTraceCost_le {p : ℕ} (hp : 1 ≤ p) : pilotTraceCost p ≤ 3 * bitCap 2 p := by
  have hc (o : PilotOp) := (o.request hp).1.charged
  have := Nat.add_le_add (Nat.add_le_add (hc .h) (hc .t)) (hc .td)
  unfold pilotTraceCost
  omega

lemma pilotControlCacheWork_precision (p : ℕ) : p ≤ pilotControlCacheWork p := by
  let b := finiteEntryBits 2 p
  have hR : sramWorstBitOps (pilotRootProgram b) = 4 * sramAluCost (2*b+4) +
      2 * sramMulCost (2*b+4) := by
    dsimp only [pilotRootProgram, SRamProg.seqList, sramWorstBitOps, sramInstrCost]
    ring
  have hr : p ≤ sramWorstBitOps (pilotRootProgram b) := by
    rw [hR, sramAluCost, sramWordWidth]
    unfold b finiteEntryBits
    omega
  exact hr.trans (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans
    (Nat.le_add_right _ _))

theorem pilotTraceCost_upgrade :
    ∃ A d : ℕ, ∀ {p T : ℕ}, 1 ≤ p → pilotControlCacheWork p ≤ T →
      pilotTraceCost p ≤ pilotControlCacheWork p * (A * (T+1)^d) := by
  obtain ⟨A,d,h⟩ := bitCap_uniform 2
  refine ⟨3*A,d,?_⟩
  intro p T hp ht
  have hprec := pilotControlCacheWork_precision p
  refine (pilotTraceCost_le hp).trans ?_
  have hc := (h 2 p le_rfl).trans (Nat.mul_le_mul_left A
    (Nat.pow_le_pow_left (Nat.succ_le_succ (hprec.trans ht)) d))
  rw [mul_assoc 3 A]
  exact (Nat.mul_le_mul_left 3 hc).trans (Nat.le_mul_of_pos_left _ (hp.trans hprec))

end WUP.GeneralTomography

