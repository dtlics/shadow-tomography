import WUP.GeneralTomography.StructuralSpaceFinitePilot

/-! Exact finite inputs for the pilot's controlled H, T and inverse T synthesis. -/
noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations WUP.BlockEncoding Matrix
set_option maxHeartbeats 2000000

def pilotRoot (b : ℕ) : ℕ := (Nat.sqrt (2 * (2 ^ b)^2) + 1) / 2

private lemma pilotRoot_bounds (b : ℕ) :
    2 * (pilotRoot b : ℝ) - 1 < Real.sqrt 2 * (2:ℝ)^b ∧
      Real.sqrt 2 * (2:ℝ)^b < 2 * (pilotRoot b : ℝ) + 1 := by
  let t := 2 * (2 ^ b : ℕ)^2
  let n := Nat.sqrt t
  let k := pilotRoot b
  let x := Real.sqrt 2 * (2:ℝ)^b
  have hx : 0 < x := by unfold x; positivity
  have hsq : x^2 = (t:ℝ) := by
    simp [x,t,mul_pow,Real.sq_sqrt]
  have hlo : (n:ℝ) * n ≤ (t:ℝ) := by exact_mod_cast Nat.sqrt_le t
  have hhi : (t:ℝ) < ((n:ℝ)+1) * (n+1) := by exact_mod_cast Nat.lt_succ_sqrt t
  have hn : k = (n+1)/2 := rfl
  have hn₁ : (2:ℝ)*k ≤ (n:ℝ)+1 := by exact_mod_cast (show 2*k ≤ n+1 by omega)
  have hn₂ : (n:ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast (show n ≤ 2*k by omega)
  have hn₃ : (n:ℝ) ≤ x := by nlinarith
  have hn₄ : x < (n:ℝ)+1 := by nlinarith
  change 2*(k:ℝ)-1 < x ∧ x < 2*(k:ℝ)+1
  refine ⟨lt_of_le_of_ne (by linarith) ?_, by linarith⟩
  intro he
  have hodd : (2:ℤ)*(2*(k:ℤ)^2-2*k)+1 = (t:ℤ) := by
    apply_fun (fun z : ℤ => (z:ℝ)) using Int.cast_injective
    push_cast
    nlinarith [congrArg (fun z : ℝ => z^2) he]
  have heven : (t:ℤ) = 2 * ((2^b : ℕ)^2 : ℕ) := by simp [t]
  omega

lemma pilotRoot_round (b : ℕ) :
    roundNearestReal b (Real.sqrt 2 / 2) = (pilotRoot b : ℤ) ∧
    roundNearestReal b (-(Real.sqrt 2 / 2)) = -(pilotRoot b : ℤ) := by
  obtain ⟨hl,hr⟩ := pilotRoot_bounds b
  unfold roundNearestReal
  constructor <;> rw [Int.floor_eq_iff] <;> push_cast <;> constructor <;> linarith

private lemma pilotRoundZero (b : ℕ) : roundNearestReal b 0 = 0 := by
  rw [roundNearestReal, Int.floor_eq_iff]; norm_num

private lemma pilotRoundOne (b : ℕ) : roundNearestReal b 1 = (2:ℤ)^b := by
  rw [roundNearestReal, Int.floor_eq_iff]; push_cast; constructor <;> linarith

def pilotHEntry (b : ℕ) : DyadicMat 1 :=
  fun x y => (if x 0 = 1 ∧ y 0 = 1 then -(pilotRoot b : ℤ) else pilotRoot b,0)

def pilotTEntry (b : ℕ) (adj : Bool) : DyadicMat 1 :=
  fun x y => if x 0 = y 0 then
    if x 0 = 0 then ((2:ℤ)^b,0) else
      ((pilotRoot b : ℤ),if adj then -(pilotRoot b : ℤ) else pilotRoot b)
    else (0,0)

lemma pilotHEntry_eq (b : ℕ) :
    roundNearestMat b (mat1OfQubit hadamard1Mat) = pilotHEntry b := by
  funext x y
  simp only [roundNearestMat, mat1OfQubit, pilotHEntry, hadamard1Mat,
    Matrix.smul_apply, smul_eq_mul]
  generalize x 0 = u
  generalize y 0 = v
  fin_cases u <;> fin_cases v <;>
    simp [roundNearestComplex, (pilotRoot_round b).1, (pilotRoot_round b).2, pilotRoundZero]

lemma pilotTEntry_eq (b : ℕ) :
    roundNearestMat b (mat1OfQubit tGate1Mat) = pilotTEntry b false ∧
    roundNearestMat b (mat1OfQubit tDagGate1Mat) = pilotTEntry b true := by
  have he : Complex.exp (Complex.I * Real.pi / 4) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) + Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [show Complex.I * Real.pi / 4 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    ring
  have hd : Complex.exp (-Complex.I * Real.pi / 4) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) - Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [show -Complex.I * Real.pi / 4 = ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast; ring
  constructor <;> funext x y <;>
    simp only [roundNearestMat, mat1OfQubit, pilotTEntry, tGate1Mat, tDagGate1Mat, he, hd,
      Matrix.diagonal_apply] <;>
    generalize x 0 = u <;> generalize y 0 = v <;> fin_cases u <;> fin_cases v <;>
    simp [roundNearestComplex, (pilotRoot_round b).1, (pilotRoot_round b).2,
      pilotRoundZero, pilotRoundOne]

def finiteCtrlGate {d N : ℕ} (p : ℕ) (c : Fin N) (e : Fin d ↪ Fin N)
    (h : ∀ i, c ≠ e i) : CliffordTGate d → List (CliffordTGate N)
  | .H i => embedCliffordTWord (pairEmb c (e i) (h i))
      (unconditionalFiniteSynthSpec.synth 2 p (ctrl1DyadicMat (unconditionalFiniteSynthSpec.entryBits 2 p) (pilotHEntry (unconditionalFiniteSynthSpec.entryBits 2 p))))
  | .T i => embedCliffordTWord (pairEmb c (e i) (h i))
      (unconditionalFiniteSynthSpec.synth 2 p (ctrl1DyadicMat (unconditionalFiniteSynthSpec.entryBits 2 p) (pilotTEntry (unconditionalFiniteSynthSpec.entryBits 2 p) false)))
  | .Tdag i => embedCliffordTWord (pairEmb c (e i) (h i))
      (unconditionalFiniteSynthSpec.synth 2 p (ctrl1DyadicMat (unconditionalFiniteSynthSpec.entryBits 2 p) (pilotTEntry (unconditionalFiniteSynthSpec.entryBits 2 p) true)))
  | .CNOT i j hij => toffoliWord c (e i) (e j) (h i) (h j) (e.injective.ne hij)

lemma finiteCtrlGate_eq {d N : ℕ} (p : ℕ) (c : Fin N) (e : Fin d ↪ Fin N)
    (h : ∀ i, c ≠ e i) :
    compiledCtrlCliffordTGateWord unconditionalFiniteSynthSpec p c e h = finiteCtrlGate p c e h := by
  funext g
  cases g with
  | H i =>
    simp only [compiledCtrlCliffordTGateWord, compiledCtrlLocalGateWord, finiteCtrlGate]
    rw [pilotHEntry_eq]
  | T i =>
    simp only [compiledCtrlCliffordTGateWord, compiledCtrlLocalGateWord, finiteCtrlGate]
    rw [(pilotTEntry_eq _).1]
  | Tdag i =>
    simp only [compiledCtrlCliffordTGateWord, compiledCtrlLocalGateWord, finiteCtrlGate]
    rw [(pilotTEntry_eq _).2]
  | CNOT _ _ _ => rfl

def finiteCounterPilot {X a d : ℕ} (p : ℕ)
    (w : List (CliffordTGate (a+d))) : List (CliffordTGate (pilotTotal X a d)) :=
  let z := pilotZeroCheckWord X a d
  let ctrl := w.flatMap (finiteCtrlGate p (pilotEn X a d) (pilotShDataEmb X a d)
    (offsetEmb_ne_wire _ _ (Or.inr (by omega))))
  (List.replicate (X-1) (pilotCounterGuardWord X a d ++ adjointCliffordTWord z ++ ctrl ++ z)).flatten

theorem pilotRealizedStep_finite_circuit {X K n a B : ℕ} (hK : K ≤ B)
    (p : ℕ) (w : List (CliffordTGate (a+K*n))) :
    (pilotRealizedStep hK X unconditionalFiniteSynthSpec p w).circuit =
      embedCliffordTWord (pilotDataFirstWireEquiv X a (K*n)).symm.toEmbedding
        (finiteCounterPilot (X := X) (a := a) (d := K*n) p w) := by
  simp only [pilotRealizedStep, compiledPilotStepWord, pilotOneStepWord,
    compiledCtrlCliffordTWord, finiteCounterPilot]
  erw [finiteCtrlGate_eq]

def pilotRootProgram (b : ℕ) : SRamProg 4 0 (2*b+4) :=
  SRamProg.seqList [
    .instr (.loadConst 0 (sramWrap _ (2 * (2 ^ b)^2))),
    .instr (.sqrtWord 0 0),
    .instr (.loadConst 1 (sramWrap _ 1)),
    .instr (.addMod 0 0 1),
    .instr (.loadConst 2 (sramWrap _ 2)),
    .instr (.divMod 0 3 0 2)]

theorem pilotRootProgram_spec (b : ℕ) (coins : ℕ → Bool) (st : SRamState 4 0 (2*b+4)) :
    ((sramFinalState (pilotRootProgram b) coins st).regs 0).val = pilotRoot b := by
  let t := 2 * (2 ^ b : ℕ)^2
  have hu : 2^(2*b+4) = 8*t := by
    unfold t; rw [pow_add, mul_comm 2 b, pow_mul]; ring
  have ht : 0 < t := by unfold t; positivity
  have hr := Nat.sqrt_le_self t
  have h0 : t < 2^(2*b+4) := by omega
  have h1 : 1 < 2^(2*b+4) := by omega
  have h2 : 2 < 2^(2*b+4) := by omega
  have h3 : Nat.sqrt t < 2^(2*b+4) := by omega
  have h4 : Nat.sqrt t + 1 < 2^(2*b+4) := by omega
  have h5 : (Nat.sqrt t + 1)/2 < 2^(2*b+4) := by omega
  dsimp only [sramFinalState, pilotRootProgram, SRamProg.seqList, execSRam_seq, execSRam_instr,
    execSRamInstr, SRamState.setReg, execSRam]
  simp [Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3,
    Nat.mod_eq_of_lt h4, Nat.mod_eq_of_lt h5, pilotRoot, t]

/-- Generation cost for the common radical and three reusable controlled-gate words. -/
def pilotControlCacheWork (p : ℕ) : ℕ :=
  let b := finiteEntryBits 2 p
  let sk := fun u => skSramOverhead * finiteSynthSteps 2 p (ctrl1DyadicMat b u)
  sramWorstBitOps (pilotRootProgram b) + sk (pilotHEntry b) +
    sk (pilotTEntry b false) + sk (pilotTEntry b true)

theorem pilotControlCacheWork_le (p : ℕ) (hp : 1 ≤ p) :
    let W := 2 * finiteEntryBits 2 p + 4
    pilotControlCacheWork p ≤ 4 * sramAluCost W + 2 * sramMulCost W +
      3 * structuralSKBitOps 2 p := by
  intro W
  let b := finiteEntryBits 2 p
  have hR : sramWorstBitOps (pilotRootProgram b) = 4 * sramAluCost W + 2 * sramMulCost W := by
    dsimp only [pilotRootProgram, SRamProg.seqList, sramWorstBitOps, sramInstrCost, W, b]
    ring
  have hH := structuralSKBitOps_ge_mul_steps 2 p hp (ctrl1DyadicMat b (pilotHEntry b))
  have hT := structuralSKBitOps_ge_mul_steps 2 p hp (ctrl1DyadicMat b (pilotTEntry b false))
  have hD := structuralSKBitOps_ge_mul_steps 2 p hp (ctrl1DyadicMat b (pilotTEntry b true))
  dsimp only [pilotControlCacheWork]
  dsimp only [b] at hR hH hT hD
  omega

end WUP.GeneralTomography

