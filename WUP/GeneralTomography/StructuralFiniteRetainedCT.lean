import WUP.GeneralTomography.StructuralFiniteRetainedCTCost
import WUP.GeneralTomography.StructuralRetainedCTConstants

/-! Finite generation of a controlled Clifford+T word on the given wires.
The one-time initialization at each precision is included separately from the
cost of the finite synthesis calls and the exact Toffoli emissions. -/
noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations WUP.BlockEncoding
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000

def retainedCTSetup (p : ℕ) : ℕ :=
  sramWorstBitOps (retainedCTConstants (finiteEntryBits 2 p))

theorem retainedCTSetup_le (p : ℕ) (hp : 1 ≤ p) :
    retainedCTSetup p ≤ RetainedSynth.skCap p := by
  have hl : 1000000 ≤ ⌈(skSramOverhead:ℝ)*finiteConstC*(16:ℝ)^finitePolyDeg⌉₊ := by
    rw [← Nat.cast_le (α := ℝ)]
    refine le_trans ?_ (Nat.le_ceil _)
    have h : (1:ℝ) ≤ ((fpSU2StepConst + fpSU2BaseConst + fpSU2NetBits + 1 : ℕ) : ℝ)^3 := by
      apply one_le_pow₀
      exact_mod_cast (show 1 ≤ fpSU2StepConst + fpSU2BaseConst + fpSU2NetBits + 1 from Nat.le_add_left _ _)
    unfold finiteConstC skSramOverhead finitePolyDeg
    push_cast only [Nat.cast_ofNat]
    linarith only [h]
  refine le_trans ?_ (Nat.mul_le_mul hl (Nat.pow_le_pow_right hp (show 2 ≤ finitePolyDeg by decide)))
  unfold retainedCTSetup
  rw [(retainedCTConstants_spec _).2.1]
  simp only [sramAluCost, sramWordWidth, sramMulCost, finiteEntryBits, max_eq_right (show
    1 ≤ 2*(p+8*2+32)+3 by omega)]
  nlinarith [Nat.mul_le_mul_right p hp]

/-- A synthesis descriptor records the actual finite word and bit-operation
    charge of its two-qubit SK call. -/
def retainedCTCall {N : ℕ} (p : ℕ) (ctrl target : Fin N) (hne : ctrl ≠ target)
    (u : DyadicMat 1) : List (CliffordTGate N) × ℕ :=
  let mat := ctrl1DyadicMat (finiteEntryBits 2 p) u
  (embedCliffordTWord (pairEmb ctrl target hne) (finiteSynth 2 p mat),
    skSramOverhead * finiteSynthSteps 2 p mat)

/-- The RAM values a and r hold the fixed-point unit and half-root respectively. -/
def retainedCTDispatch {d N : ℕ} (p a r : ℕ)
    (ctrl : Fin N) (emb : Fin d ↪ Fin N) (hctrl : ∀ i, ctrl ≠ emb i) :
    CliffordTGate d → List (CliffordTGate N) × ℕ
  | .H i => retainedCTCall p ctrl (emb i) (hctrl i)
      (fun x y => (if x 0 = 1 ∧ y 0 = 1 then -(r:ℤ) else (r:ℤ), 0))
  | .T i => retainedCTCall p ctrl (emb i) (hctrl i)
      (fun x y => if x 0 = y 0 then (if x 0 = 0 then (a,0) else (r,r)) else (0,0))
  | .Tdag i => retainedCTCall p ctrl (emb i) (hctrl i)
      (fun x y => if x 0 = y 0 then (if x 0 = 0 then (a,0) else (r,-(r:ℤ))) else (0,0))
  | .CNOT i j h => (toffoliWord ctrl (emb i) (emb j) (hctrl i) (hctrl j) (emb.injective.ne h), 15)

theorem retainedCTDispatch_spec {d N : ℕ} (p : ℕ) (hp : 1 ≤ p)
    (ctrl : Fin N) (emb : Fin d ↪ Fin N) (hctrl : ∀ i, ctrl ≠ emb i)
    (g : CliffordTGate d) :
    let b := finiteEntryBits 2 p
    let out := retainedCTDispatch p (2^b) (retainedHalfRoot b) ctrl emb hctrl g
    out.1 = compiledCtrlCliffordTGateWord unconditionalFiniteSynthSpec p ctrl emb hctrl g ∧
      out.2 ≤ retainedCTGateWork p g := by
  let b := finiteEntryBits 2 p
  have ha : ((2^b:ℕ):ℤ) = (2:ℤ)^b := by push_cast; rfl
  have he : unconditionalFiniteSynthSpec.entryBits 2 p = b := rfl
  have hs : ∀ u, unconditionalFiniteSynthSpec.synth 2 p u = finiteSynth 2 p u :=
    fun u => (SynthesisWork.finiteCall 2 p hp u).1
  cases g with
  | CNOT => exact ⟨rfl,le_rfl⟩
  | H i =>
    constructor
    · simp only [retainedCTDispatch, retainedCTCall, compiledCtrlCliffordTGateWord, compiledCtrlLocalGateWord, he, hs, retainedHadamardEntry_eq]
      try rfl
    · simp only [retainedCTDispatch, retainedCTCall, retainedCTGateWork]
      exact structuralSKBitOps_ge_mul_steps 2 p hp _
  | T i =>
    constructor
    · simp only [retainedCTDispatch, retainedCTCall, compiledCtrlCliffordTGateWord, compiledCtrlLocalGateWord, he, hs, (retainedPhaseEntry_eq b).1]
      unfold retainedPhaseEntry
      rw [← ha]
      try rfl
    · simp only [retainedCTDispatch, retainedCTCall, retainedCTGateWork]
      exact structuralSKBitOps_ge_mul_steps 2 p hp _
  | Tdag i =>
    constructor
    · simp only [retainedCTDispatch, retainedCTCall, compiledCtrlCliffordTGateWord, compiledCtrlLocalGateWord, he, hs, (retainedPhaseEntry_eq b).2]
      unfold retainedPhaseEntry
      rw [← ha]
      try rfl
    · simp only [retainedCTDispatch, retainedCTCall, retainedCTGateWork]
      exact structuralSKBitOps_ge_mul_steps 2 p hp _

theorem retainedCTRun_spec {d N : ℕ} (p : ℕ) (hp : 1 ≤ p)
    (ctrl : Fin N) (emb : Fin d ↪ Fin N) (hctrl : ∀ i, ctrl ≠ emb i)
    (w : List (CliffordTGate d)) (cs : ℕ → Bool)
    (st : SRamState 3 0 (2*finiteEntryBits 2 p+3)) :
    let b := finiteEntryBits 2 p
    let u := sramFinalState (retainedCTConstants b) cs st
    let dispatch := retainedCTDispatch p (u.regs 0).val (u.regs 1).val ctrl emb hctrl
    w.flatMap (fun g => (dispatch g).1) =
      compiledCtrlCliffordTWord unconditionalFiniteSynthSpec p ctrl emb hctrl w ∧
    (w.map (fun g => (dispatch g).2)).sum ≤ retainedCTWork p w ∧
    sramBitOps (retainedCTConstants b) cs st + (w.map (fun g => (dispatch g).2)).sum ≤
      (w.length * ctrlCTGateMaxLen unconditionalFiniteSynthSpec p + 1) *
        (1 + RetainedSynth.skCap p) := by
  let b := finiteEntryBits 2 p
  obtain ⟨h₀,h₁⟩ := (retainedCTConstants_spec b).2.2 cs st
  let D := retainedCTDispatch p (2^b) (retainedHalfRoot b) ctrl emb hctrl
  have hword : w.flatMap (fun g => (D g).1) =
      compiledCtrlCliffordTWord unconditionalFiniteSynthSpec p ctrl emb hctrl w := by
    unfold compiledCtrlCliffordTWord
    exact congrArg (fun f => w.flatMap f)
      (funext fun g => (retainedCTDispatch_spec p hp ctrl emb hctrl g).1)
  have hcost : (w.map (fun g => (D g).2)).sum ≤ retainedCTWork p w := by
    clear hword
    induction w with
    | nil => exact le_rfl
    | cons g w ih =>
      simp only [retainedCTWork, List.map_cons, List.sum_cons] at ih ⊢
      exact Nat.add_le_add (retainedCTDispatch_spec p hp ctrl emb hctrl g).2 ih
  dsimp only
  rw [h₀,h₁]
  refine ⟨hword, hcost, ?_⟩
  conv_rhs => rw [Nat.succ_mul]
  rw [Nat.add_comm (sramBitOps _ _ _)]
  exact Nat.add_le_add (hcost.trans (retainedCTWork_le p hp w))
    ((sramBitOps_le_worst _ cs st).trans ((retainedCTSetup_le p hp).trans (Nat.le_add_left _ _)))

/-- A nonempty invocation can include initialization without enlarging the
    word-length budget. An empty list can be emitted without initialization. -/
theorem retainedCTSetup_add_work_le {d : ℕ} (p : ℕ) (hp : 1 ≤ p)
    (w : List (CliffordTGate d)) (hw : w ≠ []) :
    retainedCTSetup p + retainedCTWork p w ≤
      (w.length * ctrlCTGateMaxLen unconditionalFiniteSynthSpec p) * (1 + RetainedSynth.skCap p) := by
  cases w with
  | nil => contradiction
  | cons g w =>
    have h15 : 15 ≤ ctrlCTGateMaxLen unconditionalFiniteSynthSpec p := le_max_left _ _
    have hc := RetainedSynth.skCap_le (by decide : 2 ≤ 4) hp le_rfl
    have hs := retainedCTSetup_le p hp
    have hfirst : retainedCTSetup p + retainedCTGateWork p g ≤
        ctrlCTGateMaxLen unconditionalFiniteSynthSpec p * (1 + RetainedSynth.skCap p) := by
      apply le_trans _ (Nat.mul_le_mul_right (1 + RetainedSynth.skCap p) h15)
      cases g <;> simp only [retainedCTGateWork] <;> omega
    conv_rhs => rw [List.length_cons, Nat.succ_mul, Nat.add_mul, Nat.add_comm]
    simp only [retainedCTWork, List.map_cons, List.sum_cons, ← Nat.add_assoc]
    exact Nat.add_le_add hfirst (retainedCTWork_le p hp w)

end WUP.GeneralTomography




