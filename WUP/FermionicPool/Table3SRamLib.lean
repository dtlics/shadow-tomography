import WUP.FermionicPool.Table3StructuralCore
import WUP.Foundations.StructuralCostModel

/-!
# Zero-HOAS `SRamProg` Classical Controller Library & Pure-Clifford `RealizedProtocol` Primitives
(`WUP.FermionicPool.Table3SRamLib`)

Companion foundation for `WUP.FermionicPool.Table3Structural` closing the **`POOL`** classical
controller and pure-Clifford structural invariants (the paper correspondence review):

1. **Section 1 — Pure-Clifford Structural Predicates on `RealizedProtocol`:**
   - `PureCliffordRealizedStep n B`: extends `RealizedQuantumStep n B` with `q_anc = 0` and
     `IsPureClifford circuit` (`H, S, S†, CNOT` only — ZERO standalone `T`/`T†` gates!).
   - `RealizedProtocol.IsPureCliffordStatic` and `RealizedProtocol.AllExecutedCircuitsPureClifford`:
     enforces that EVERY statically or dynamically executed quantum step along EVERY reachable
     branch of `P.toCosted init` executes an `IsPureClifford` circuit with `0` ancillas and
     `≤ B * n` live qubits (`≤ n` for Row 1, `≤ 2n` for Row 2).
   - Impossibility check: no `AllExecutedCircuitsPureClifford` step can execute `[.T i]` or `[.Tdag i]`.
2. **Section 2 — Certified Zero-HOAS `SRamProg` Table-3 Classical Library:**
   - `sramCopySlice` / `sramCopyTwoSlices` (`_spec`, exact `readGateBuf` roundtrip preserving `IsPureClifford`),
   - `sramMaskParityReadout` (`_spec` = `maskParityReadout`) + `bellMajoranaReadout_eq_maskParityReadout`,
   - `sramThresholdFilter` (`_spec` exact cleared-denominator inequality via `sramRatCmpLt`),
   - `sramKeyValSortDesc` & `sramKeepTopK` (`_spec` exact permutation, descending order, top-`k` dominance),
   - `sramSignedExcGradOne` & `sramSignedExcGradAll` (`_spec` exact `4 * signedExcGradOfWords` via signed ops),
   - `sramArgmaxCandidate` (`_spec` exact `argmaxCandidate` optimality on magnitudes),
   - `sramFisherYatesSwap` & `sramFisherYatesDraw` (`2n`-step `sramBuildAndSampleCDF` + in-place array swap),
   - `fixedPointQuantize_grad_err`: exact quantization error bound `≤ ε / 8` absorbed into `ε / 2` slack.
3. **Section 3 — Exact `O(n²)`-Gate Pure-Clifford Majorana-Braid Diagonalizer (`majoranaBraidWord`):**
   - Realizes the diagonalization of `permPair (fisherYatesEquiv (2 * n) tup)` for EVERY
     `tup : FisherYatesTuple (2 * n)` directly as `2n` pure-Clifford swap words (`≤ 16n² + 4n` gates,
     `IsPureClifford`, `0` ancillas, `O(n³)` swap table in RAM — ZERO `(2n)!` exponential table!).
-/

namespace WUP.FermionicPool

open BigOperators Matrix WUP.Foundations
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

/-! ## Section 1: Pure-Clifford Structural Predicates on `RealizedProtocol` -/

section PureCliffordRealized

/-- A strictly ancilla-free, pure-Clifford quantum measurement step (`H, S, S†, CNOT` only —
    ZERO standalone `T`/`T†` gates, `q_anc = 0`, `stepLiveQubits = k * n ≤ B * n`). -/
structure PureCliffordRealizedStep (n B : ℕ) extends RealizedQuantumStep n B where
  q_anc_zero : q_anc = 0
  pure_clifford : IsPureClifford circuit

namespace PureCliffordRealizedStep

lemma liveQubits_eq {n B : ℕ} (s : PureCliffordRealizedStep n B) :
    s.toRealizedQuantumStep.stepLiveQubits = s.k * n := by
  simp [RealizedQuantumStep.stepLiveQubits, s.q_anc_zero]

lemma liveQubits_le {n B : ℕ} (s : PureCliffordRealizedStep n B) :
    s.toRealizedQuantumStep.stepLiveQubits ≤ B * n := by
  rw [s.liveQubits_eq]
  exact Nat.mul_le_mul_right n s.hk

lemma exists_pureCliffordGateList {n B : ℕ} (s : PureCliffordRealizedStep n B) :
    ∃ pc : List (PureCliffordGate (s.k * n + s.q_anc)),
      PureCliffordGate.wordToCliffordT pc = s.circuit :=
  (isPureClifford_iff_exists_pureCliffordGateList s.circuit).mp s.pure_clifford

lemma even_T_and_Tdag {n B : ℕ} (s : PureCliffordRealizedStep n B) :
    Even (s.circuit.countP (fun g => match g with | .T _ => true | _ => false)) ∧
    Even (s.circuit.countP (fun g => match g with | .Tdag _ => true | _ => false)) := by
  have h := s.pure_clifford.even_T_and_Tdag_counts
  constructor
  · convert h.1 with g; cases g <;> rfl
  · convert h.2 with g; cases g <;> rfl

lemma circuit_ne_single_T {n B : ℕ} (s : PureCliffordRealizedStep n B)
    (i : Fin (s.k * n + s.q_anc)) : s.circuit ≠ [.T i] := by
  intro h; exact single_T_not_isPureClifford i (h ▸ s.pure_clifford)

lemma circuit_ne_single_Tdag {n B : ℕ} (s : PureCliffordRealizedStep n B)
    (i : Fin (s.k * n + s.q_anc)) : s.circuit ≠ [.Tdag i] := by
  intro h; exact single_Tdag_not_isPureClifford i (h ▸ s.pure_clifford)

end PureCliffordRealizedStep

/-- Static ancilla-free & pure-Clifford structural check on a `RealizedProtocol`. -/
def isPureCliffordStatic {n B R M_mem W : ℕ} :
    RealizedProtocol n B R M_mem W → Prop
  | .halt => True
  | .runSRam _ cont => isPureCliffordStatic cont
  | .ifRegNz _ t e => isPureCliffordStatic t ∧ isPureCliffordStatic e
  | .seqLoop _ body cont => isPureCliffordStatic body ∧ isPureCliffordStatic cont
  | .qMeasureStatic step _ cont =>
      IsPureClifford step.circuit ∧ step.q_anc = 0 ∧ isPureCliffordStatic cont
  | .qMeasureDynamic _ _ q_anc _ _ _ _ cont => q_anc = 0 ∧ isPureCliffordStatic cont

/-- Every static pure-Clifford `RealizedProtocol` has structural `worstPeakQubits ≤ B * n`
    (`≤ n` for Row 1 `B = 1`, `≤ 2n` for Row 2 `B = 2`). -/
theorem isPureCliffordStatic_worstPeakQubits_le {n B R M_mem W : ℕ} :
    ∀ {P : RealizedProtocol n B R M_mem W},
      isPureCliffordStatic P → P.worstPeakQubits ≤ B * n
  | .halt, _ => Nat.zero_le _
  | .runSRam _ cont, h => isPureCliffordStatic_worstPeakQubits_le (P := cont) h
  | .ifRegNz _ t e, ⟨ht, he⟩ =>
      max_le (isPureCliffordStatic_worstPeakQubits_le (P := t) ht)
        (isPureCliffordStatic_worstPeakQubits_le (P := e) he)
  | .seqLoop m body cont, ⟨hb, hc⟩ => by
      dsimp only [RealizedProtocol.worstPeakQubits]
      split_ifs
      · exact isPureCliffordStatic_worstPeakQubits_le (P := cont) hc
      · exact max_le (isPureCliffordStatic_worstPeakQubits_le (P := body) hb)
          (isPureCliffordStatic_worstPeakQubits_le (P := cont) hc)
  | .qMeasureStatic step _ cont, ⟨_, hanc, hc⟩ => by
      dsimp only [RealizedProtocol.worstPeakQubits, RealizedQuantumStep.stepLiveQubits]
      rw [hanc, Nat.add_zero]
      exact max_le (Nat.mul_le_mul_right n step.hk)
        (isPureCliffordStatic_worstPeakQubits_le (P := cont) hc)
  | .qMeasureDynamic k_c hk _ _ _ _ _ cont, ⟨hanc, hc⟩ => by
      dsimp only [RealizedProtocol.worstPeakQubits]
      rw [hanc, Nat.add_zero]
      exact max_le (Nat.mul_le_mul_right n hk)
        (isPureCliffordStatic_worstPeakQubits_le (P := cont) hc)

/-- Non-mutual CPS Prop-iteration helper (structurally recursive in `iters`, zero `termination_by`). -/
def iterPropK {α : Type} (step : α → (α → Prop) → Prop) : ℕ → α → (α → Prop) → Prop
  | 0, st, k => k st
  | m + 1, st, k => step st (fun st' => iterPropK step m st' k)

/-- **Dynamic Execution Pure-Clifford Invariant (`AllExecutedCircuitsPureCliffordK`):**
    Guarantees along EVERY reachable branch of `P` from state `st` (including every coin string
    and every quantum measurement outcome!) that EVERY executed `qMeasureStatic` AND EVERY
    decoded `readGateBuf` in `qMeasureDynamic` satisfies `IsPureClifford circuit` and `q_anc = 0`! -/
def AllExecutedCircuitsPureCliffordK {n B R M_mem W : ℕ} :
    RealizedProtocol n B R M_mem W → SRamState R M_mem W → (SRamState R M_mem W → Prop) → Prop
  | .halt, st, post => post st
  | .runSRam prog cont, st, post =>
      if sramMaxCoins prog = 0 then
        AllExecutedCircuitsPureCliffordK cont (sramFinalState prog (fun _ => false) st) post
      else
        ∀ cs : BitWord (sramMaxCoins prog),
          AllExecutedCircuitsPureCliffordK cont
            (sramFinalState prog (sramCoinStream st.coinIdx (sramMaxCoins prog) cs) st) post
  | .ifRegNz rCond t e, st, post =>
      if (st.regs rCond).val ≠ 0 then AllExecutedCircuitsPureCliffordK t st post
      else AllExecutedCircuitsPureCliffordK e st post
  | .seqLoop iters body cont, st, post =>
      iterPropK (AllExecutedCircuitsPureCliffordK body) iters st
        (fun s' => AllExecutedCircuitsPureCliffordK cont s' post)
  | .qMeasureStatic step outAddr cont, st, post =>
      IsPureClifford step.circuit ∧ step.q_anc = 0 ∧
        ∀ y : QubitVec (step.k * n + step.q_anc),
          AllExecutedCircuitsPureCliffordK cont (writeMeasBits outAddr y st) post
  | .qMeasureDynamic k_c _ q_anc gateBufAddr rLen maxLen outAddr cont, st, post =>
      let len := min (st.regs rLen).val maxLen
      let q := k_c * n + q_anc
      IsPureClifford (readGateBuf st gateBufAddr len q) ∧ q_anc = 0 ∧
        ∀ y : QubitVec q,
          AllExecutedCircuitsPureCliffordK cont (writeMeasBits outAddr y st) post

/-- Dynamic pure-Clifford execution invariant starting from `init` (for full protocol execution). -/
def AllExecutedCircuitsPureClifford {n B R M_mem W : ℕ}
    (P : RealizedProtocol n B R M_mem W) (init : SRamState R M_mem W) : Prop :=
  AllExecutedCircuitsPureCliffordK P init (fun _ => True)

lemma allExecutedCircuitsPureCliffordK_mono {n B R M_mem W : ℕ} :
    ∀ {P : RealizedProtocol n B R M_mem W} {st : SRamState R M_mem W}
      {post₁ post₂ : SRamState R M_mem W → Prop},
      AllExecutedCircuitsPureCliffordK P st post₁ →
      (∀ s, post₁ s → post₂ s) →
      AllExecutedCircuitsPureCliffordK P st post₂
  | .halt, _, _, _, h, himp => himp _ h
  | .runSRam prog cont, st, _, _, h, himp => by
      dsimp only [AllExecutedCircuitsPureCliffordK] at h ⊢
      split_ifs at h ⊢
      · exact allExecutedCircuitsPureCliffordK_mono (P := cont) h himp
      · intro cs; exact allExecutedCircuitsPureCliffordK_mono (P := cont) (h cs) himp
  | .ifRegNz rCond t e, st, _, _, h, himp => by
      dsimp only [AllExecutedCircuitsPureCliffordK] at h ⊢
      split_ifs at h ⊢
      · exact allExecutedCircuitsPureCliffordK_mono (P := t) h himp
      · exact allExecutedCircuitsPureCliffordK_mono (P := e) h himp
  | .seqLoop iters body cont, st, post₁, post₂, h, himp => by
      dsimp only [AllExecutedCircuitsPureCliffordK] at h ⊢
      have hgo : ∀ m s,
          iterPropK (AllExecutedCircuitsPureCliffordK body) m s
            (fun s' => AllExecutedCircuitsPureCliffordK cont s' post₁) →
          iterPropK (AllExecutedCircuitsPureCliffordK body) m s
            (fun s' => AllExecutedCircuitsPureCliffordK cont s' post₂) := by
        intro m
        induction m with
        | zero =>
            intro s hm
            exact allExecutedCircuitsPureCliffordK_mono (P := cont) hm himp
        | succ m ih =>
            intro s hm
            exact allExecutedCircuitsPureCliffordK_mono (P := body) hm (fun s' hs' => ih s' hs')
      exact hgo iters st h
  | .qMeasureStatic step outAddr cont, st, _, _, ⟨hp, ha, hc⟩, himp =>
      ⟨hp, ha, fun y => allExecutedCircuitsPureCliffordK_mono (P := cont) (hc y) himp⟩
  | .qMeasureDynamic k_c hk q_anc buf rL mL outAddr cont, st, _, _, ⟨hp, ha, hc⟩, himp =>
      ⟨hp, ha, fun y => allExecutedCircuitsPureCliffordK_mono (P := cont) (hc y) himp⟩

lemma allExecutedCircuitsPureCliffordK_compose {n B R M_mem W : ℕ} :
    ∀ {P Q : RealizedProtocol n B R M_mem W} {st : SRamState R M_mem W}
      {post : SRamState R M_mem W → Prop},
      AllExecutedCircuitsPureCliffordK P st (fun s => AllExecutedCircuitsPureCliffordK Q s post) →
      AllExecutedCircuitsPureCliffordK (P.compose Q) st post
  | .halt, _, _, _, h => h
  | .runSRam prog cont, Q, st, post, h => by
      dsimp only [RealizedProtocol.compose, AllExecutedCircuitsPureCliffordK] at h ⊢
      split_ifs at h ⊢
      · exact allExecutedCircuitsPureCliffordK_compose (P := cont) h
      · intro cs; exact allExecutedCircuitsPureCliffordK_compose (P := cont) (h cs)
  | .ifRegNz rCond t e, Q, st, post, h => by
      dsimp only [RealizedProtocol.compose, AllExecutedCircuitsPureCliffordK] at h ⊢
      split_ifs at h ⊢
      · exact allExecutedCircuitsPureCliffordK_compose (P := t) h
      · exact allExecutedCircuitsPureCliffordK_compose (P := e) h
  | .seqLoop iters body cont, Q, st, post, h => by
      dsimp only [RealizedProtocol.compose, AllExecutedCircuitsPureCliffordK] at h ⊢
      have hgo : ∀ m s,
          iterPropK (AllExecutedCircuitsPureCliffordK body) m s
            (fun s' => AllExecutedCircuitsPureCliffordK cont s'
              (fun s'' => AllExecutedCircuitsPureCliffordK Q s'' post)) →
          iterPropK (AllExecutedCircuitsPureCliffordK body) m s
            (fun s' => AllExecutedCircuitsPureCliffordK (cont.compose Q) s' post) := by
        intro m
        induction m with
        | zero => intro s hm; exact allExecutedCircuitsPureCliffordK_compose (P := cont) hm
        | succ m ih =>
            intro s hm
            exact allExecutedCircuitsPureCliffordK_mono (P := body) hm (fun s' hs' => ih s' hs')
      exact hgo iters st h
  | .qMeasureStatic step outAddr cont, Q, st, post, ⟨hp, ha, hc⟩ =>
      ⟨hp, ha, fun y => allExecutedCircuitsPureCliffordK_compose (P := cont) (hc y)⟩
  | .qMeasureDynamic k_c hk q_anc buf rL mL outAddr cont, Q, st, post, ⟨hp, ha, hc⟩ =>
      ⟨hp, ha, fun y => allExecutedCircuitsPureCliffordK_compose (P := cont) (hc y)⟩

/-- Helper lemma: reading back memory after `writeMeasBits` recovers the exact `q` measured bits
    at `[outAddr, outAddr + q)` and leaves all other memory cells untouched. -/
lemma writeMeasBits_mem {R M_mem W q : ℕ} (hW : 1 ≤ W) (outAddr : ℕ)
    (hfit : outAddr + q ≤ M_mem) (y : QubitVec q) (st : SRamState R M_mem W) :
    let st' := writeMeasBits outAddr y st
    (∀ i : Fin q, (st'.mem ⟨outAddr + i.val, by omega⟩).val = (y i).val) ∧
    (∀ a : Fin M_mem, (a.val < outAddr ∨ outAddr + q ≤ a.val) → st'.mem a = st.mem a) ∧
    st'.regs = st.regs ∧ st'.coinIdx = st.coinIdx := by
  have h1lt : 1 < 2 ^ W := by
    calc 1 < 2 ^ 1 := by decide
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by omega) hW
  have hinv : ∀ (m : ℕ) (hm : m ≤ q),
      let sm := Fin.foldl m (fun s (i : Fin m) =>
        s.writeMemNat (outAddr + i.val) (sramWrap W (y ⟨i.val, by omega⟩).val)) st
      (∀ (j : ℕ) (hj : j < m), (sm.mem ⟨outAddr + j, by omega⟩).val = (y ⟨j, by omega⟩).val) ∧
      (∀ a : Fin M_mem, (a.val < outAddr ∨ outAddr + m ≤ a.val) → sm.mem a = st.mem a) ∧
      sm.regs = st.regs ∧ sm.coinIdx = st.coinIdx := by
    intro m
    induction m with
    | zero =>
        intro _
        refine ⟨fun j hj => by omega, fun a _ => rfl, rfl, rfl⟩
    | succ m ih =>
        intro hm
        have hstep : Fin.foldl (m + 1) (fun s (i : Fin (m + 1)) =>
            s.writeMemNat (outAddr + i.val) (sramWrap W (y ⟨i.val, by omega⟩).val)) st =
            (Fin.foldl m (fun s (i : Fin m) =>
              s.writeMemNat (outAddr + i.val) (sramWrap W (y ⟨i.val, by omega⟩).val)) st).writeMemNat
              (outAddr + m) (sramWrap W (y ⟨m, by omega⟩).val) := by
          rw [Fin.foldl_succ_last]; rfl
        have prev := ih (by omega)
        set sm := Fin.foldl m (fun s (i : Fin m) =>
          s.writeMemNat (outAddr + i.val) (sramWrap W (y ⟨i.val, by omega⟩).val)) st
        have hltM : outAddr + m < M_mem := by omega
        have hM_pos' : 0 < M_mem := by omega
        have hy_lt : (y ⟨m, by omega⟩).val < 2 ^ W := by
          have := (y ⟨m, by omega⟩).isLt; omega
        dsimp only
        rw [hstep]
        simp only [SRamState.writeMemNat, dite_eq_left hM_pos', Nat.mod_eq_of_lt hltM, SRamState.setMem]
        refine ⟨?_, ?_, prev.2.2.1, prev.2.2.2⟩
        · intro j hj
          by_cases hjm : j = m
          · subst hjm
            simp only [Function.update_self, sramWrap_val_of_lt hy_lt]
          · have hne : (⟨outAddr + j, by omega⟩ : Fin M_mem) ≠ ⟨outAddr + m, hltM⟩ := by
              intro h; apply hjm; have := congrArg Fin.val h; dsimp only at this; omega
            rw [Function.update_of_ne hne]
            exact prev.1 j (by omega)
        · intro a ha
          have hne : a ≠ ⟨outAddr + m, hltM⟩ := by
            intro h; subst h; dsimp only at ha; omega
          rw [Function.update_of_ne hne]
          exact prev.2.1 a (by rcases ha with h | h <;> [left; right] <;> omega)
  by_cases hq0 : q = 0
  · subst hq0
    refine ⟨fun i => i.elim0, fun _ _ => rfl, rfl, rfl⟩
  · have hres := hinv q le_rfl
    exact ⟨fun i => hres.1 i.val i.isLt, hres.2.1, hres.2.2.1, hres.2.2.2⟩

/-- Same `writeMeasBits` lemma without requiring `0 < M_mem` when `q = 0` (already handled cleanly). -/
lemma writeMeasBits_readMemNat {R M_mem W q : ℕ} (hW : 1 ≤ W) (outAddr : ℕ)
    (hfit : outAddr + q ≤ M_mem) (y : QubitVec q) (st : SRamState R M_mem W) (i : Fin q) :
    ((writeMeasBits outAddr y st).readMemNat (outAddr + i.val)).val = (y i).val := by
  have hi := i.isLt
  have hM_pos : 0 < M_mem := by omega
  have hltM : outAddr + i.val < M_mem := by omega
  simp only [SRamState.readMemNat, dite_eq_left hM_pos, Nat.mod_eq_of_lt hltM]
  exact (writeMeasBits_mem hW outAddr hfit y st).1 i

end PureCliffordRealized

/-! ## Section 2: Certified Computable Zero-HOAS `SRamProg` Table-3 Classical Library -/

section Table3SRamLibrary

/-! ### 2.1 Memory Slice Copy & Pure-Clifford Gate Buffer Emission -/

private lemma execSRam_repeatN_succ_right {R M_mem W : ℕ} (body : SRamProg R M_mem W)
    (coins : ℕ → Bool) :
    ∀ (k : ℕ) (s : SRamState R M_mem W),
      (execSRam (.repeatN (k + 1) body) coins s).1 =
      (execSRam body coins (execSRam (.repeatN k body) coins s).1).1
  | 0, s => by rw [execSRam_repeatN_succ, execSRam_repeatN_zero]; rfl
  | k + 1, s => by rw [execSRam_repeatN_succ, execSRam_repeatN_succ]; exact execSRam_repeatN_succ_right body coins k _

private lemma execSRam_loadIndexed {R M_mem W : ℕ} (hM_pos : 0 < M_mem) (hM_lt : M_mem < 2 ^ W)
    (base : ℕ) (rIdx rAddr rDst : Fin R) (hIA : rIdx ≠ rAddr)
    (coins : ℕ → Bool) (st : SRamState R M_mem W)
    (hfit : base + (st.regs rIdx).val < M_mem) :
    (execSRam (SRamProg.seqList [
      .instr (.loadConst rAddr (sramWrap W base)),
      .instr (.addMod rAddr rAddr rIdx),
      .instr (.loadMem rDst rAddr)
    ]) coins st).1 =
    (st.setReg rAddr (sramWrap W (base + (st.regs rIdx).val))).setReg rDst
      (st.mem ⟨base + (st.regs rIdx).val, hfit⟩) := by
  have hbW : base < 2 ^ W := by omega
  have hbmW : base + (st.regs rIdx).val < 2 ^ W := lt_trans hfit hM_lt
  simp only [SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr,
    SRamState.setReg, SRamState.readMemNat, hM_pos, ↓reduceDIte, Function.update_self,
    Function.update_of_ne hIA, sramWrap_val_of_lt hbW, sramWrap_val_of_lt hbmW,
    Nat.mod_eq_of_lt hfit]
  ext <;> simp [Function.update_idem]

private lemma execSRam_storeIndexed {R M_mem W : ℕ} (hM_pos : 0 < M_mem) (hM_lt : M_mem < 2 ^ W)
    (base : ℕ) (rIdx rAddr rVal : Fin R) (hIA : rIdx ≠ rAddr) (hVA : rVal ≠ rAddr)
    (coins : ℕ → Bool) (st : SRamState R M_mem W)
    (hfit : base + (st.regs rIdx).val < M_mem) :
    (execSRam (SRamProg.seqList [
      .instr (.loadConst rAddr (sramWrap W base)),
      .instr (.addMod rAddr rAddr rIdx),
      .instr (.storeMem rAddr rVal)
    ]) coins st).1 =
    (st.setReg rAddr (sramWrap W (base + (st.regs rIdx).val))).setMem
      ⟨base + (st.regs rIdx).val, hfit⟩ (st.regs rVal) := by
  have hbW : base < 2 ^ W := by omega
  have hbmW : base + (st.regs rIdx).val < 2 ^ W := lt_trans hfit hM_lt
  simp only [SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr,
    SRamState.setReg, SRamState.writeMemNat, SRamState.setMem, hM_pos, ↓reduceDIte,
    Function.update_self, Function.update_of_ne hIA, Function.update_of_ne hVA,
    sramWrap_val_of_lt hbW, sramWrap_val_of_lt hbmW, Nat.mod_eq_of_lt hfit]
  ext <;> simp [Function.update_idem]

/-- Copy `len` words from `mem[srcBase .. srcBase + len - 1]` to `mem[dstBase .. dstBase + len - 1]`,
    preserving all memory outside `[dstBase, dstBase + len)` (`0` coins, `O(len * (clog M + W))` bitOps). -/
def sramCopySlice {R M_mem W : ℕ} (len srcBase dstBase : ℕ)
    (rI rSrc rDst rVal rOne : Fin R) : SRamProg R M_mem W :=
  SRamProg.seqList [
    .instr (.loadConst rI (sramZero W)),
    .instr (.loadConst rOne (sramWrap W 1)),
    .repeatN len (SRamProg.seqList [
      .instr (.loadConst rSrc (sramWrap W srcBase)),
      .instr (.addMod rSrc rSrc rI),
      .instr (.loadMem rVal rSrc),
      .instr (.loadConst rDst (sramWrap W dstBase)),
      .instr (.addMod rDst rDst rI),
      .instr (.storeMem rDst rVal),
      .instr (.addMod rI rI rOne)
    ])
  ]

lemma sramCopySlice_maxCoins {R M_mem W : ℕ} (len srcBase dstBase : ℕ)
    (rI rSrc rDst rVal rOne : Fin R) :
    sramMaxCoins (sramCopySlice (M_mem := M_mem) (W := W) len srcBase dstBase rI rSrc rDst rVal rOne) = 0 := by
  simp [sramCopySlice, SRamProg.seqList, sramMaxCoins, sramInstrCoins]

lemma sramCopySlice_worstBitOps {R M_mem W : ℕ} (len srcBase dstBase : ℕ)
    (rI rSrc rDst rVal rOne : Fin R) :
    sramWorstBitOps (sramCopySlice (M_mem := M_mem) (W := W) len srcBase dstBase rI rSrc rDst rVal rOne) ≤
      (20 * len + 8) * sramWordWidth W + 2 * len * sramMemOpCost M_mem W := by
  simp only [sramCopySlice, SRamProg.seqList, sramWorstBitOps, sramInstrCost, sramAluCost]
  nlinarith

/-- Exact functional specification of `sramCopySlice` on disjoint source and destination slices. -/
theorem sramCopySlice_spec {R M_mem W : ℕ} (hW : 1 ≤ W)
    {len srcBase dstBase : ℕ}
    (hsrc_fit : srcBase + len ≤ M_mem) (hdst_fit : dstBase + len ≤ M_mem)
    (hM_lt : M_mem < 2 ^ W)
    (hdisj : srcBase + len ≤ dstBase ∨ dstBase + len ≤ srcBase)
    {rI rSrc rDst rVal rOne : Fin R}
    (h01 : rI ≠ rSrc) (h02 : rI ≠ rDst) (h03 : rI ≠ rVal) (h04 : rI ≠ rOne)
    (_h12 : rSrc ≠ rDst) (_h13 : rSrc ≠ rVal) (h14 : rSrc ≠ rOne)
    (h23 : rDst ≠ rVal) (h24 : rDst ≠ rOne) (h34 : rVal ≠ rOne)
    (coins : ℕ → Bool) (st : SRamState R M_mem W) :
    let st' := sramFinalState (sramCopySlice len srcBase dstBase rI rSrc rDst rVal rOne) coins st
    (∀ j : Fin len, st'.mem ⟨dstBase + j.val, by omega⟩ = st.mem ⟨srcBase + j.val, by omega⟩) ∧
    (∀ a : Fin M_mem, (a.val < dstBase ∨ dstBase + len ≤ a.val) → st'.mem a = st.mem a) ∧
    st'.coinIdx = st.coinIdx := by
  have h1lt : 1 < 2 ^ W := by
    calc 1 < 2 ^ 1 := by decide
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by omega) hW
  let body : SRamProg R M_mem W := SRamProg.seqList [
    .instr (.loadConst rSrc (sramWrap W srcBase)),
    .instr (.addMod rSrc rSrc rI),
    .instr (.loadMem rVal rSrc),
    .instr (.loadConst rDst (sramWrap W dstBase)),
    .instr (.addMod rDst rDst rI),
    .instr (.storeMem rDst rVal),
    .instr (.addMod rI rI rOne)
  ]
  have hinv : ∀ (m : ℕ) (hm : m ≤ len) (s0 : SRamState R M_mem W),
      (s0.regs rI).val = 0 → (s0.regs rOne).val = 1 →
      s0.mem = st.mem →
      let sm := (execSRam (.repeatN m body) coins s0).1
      (sm.regs rI).val = m ∧ (sm.regs rOne).val = 1 ∧
      (∀ (j : ℕ) (hj : j < m), sm.mem ⟨dstBase + j, by omega⟩ = st.mem ⟨srcBase + j, by omega⟩) ∧
      (∀ a : Fin M_mem, (a.val < dstBase ∨ dstBase + m ≤ a.val) → sm.mem a = st.mem a) ∧
      sm.coinIdx = s0.coinIdx := by
    intro m
    induction m with
    | zero =>
        intro _ s0 hi ho hmem
        simp only [execSRam_repeatN_zero, and_true]
        exact ⟨hi, ho, fun j hj => by omega, fun a _ => by rw [hmem]⟩
    | succ m ih =>
        intro hm s0 hi ho hmem
        have prev := ih (by omega) s0 hi ho hmem
        set sm := (execSRam (.repeatN m body) coins s0).1
        rcases prev with ⟨hidx, hone, hcopied, hframe, hcoin⟩
        dsimp only
        rw [execSRam_repeatN_succ_right]
        have hM_pos : 0 < M_mem := by omega
        have hsm_ltM : srcBase + m < M_mem := by omega
        have hdm_ltM : dstBase + m < M_mem := by omega
        have hm1_ltW : m + 1 < 2 ^ W := by omega
        have hsrc_out : (⟨srcBase + m, hsm_ltM⟩ : Fin M_mem).val < dstBase ∨
            dstBase + m ≤ (⟨srcBase + m, hsm_ltM⟩ : Fin M_mem).val := by
          dsimp only; rcases hdisj with h | h <;> omega
        have hval_eq : sm.mem ⟨srcBase + m, hsm_ltM⟩ = st.mem ⟨srcBase + m, hsm_ltM⟩ :=
          hframe _ hsrc_out
        have hbody :
            (execSRam body coins sm).1.regs rI = sramWrap W (m + 1) ∧
            (execSRam body coins sm).1.regs rOne = sm.regs rOne ∧
            (execSRam body coins sm).1.mem =
              Function.update sm.mem ⟨dstBase + m, hdm_ltM⟩ (st.mem ⟨srcBase + m, hsm_ltM⟩) ∧
            (execSRam body coins sm).1.coinIdx = sm.coinIdx := by
          let s1 := (execSRam (SRamProg.seqList [
            .instr (.loadConst rSrc (sramWrap W srcBase)),
            .instr (.addMod rSrc rSrc rI),
            .instr (.loadMem rVal rSrc)
          ]) coins sm).1
          have hs1 : s1 = (sm.setReg rSrc (sramWrap W (srcBase + m))).setReg rVal (st.mem ⟨srcBase + m, hsm_ltM⟩) := by
            have h := execSRam_loadIndexed hM_pos hM_lt srcBase rI rSrc rVal h01 coins sm (by rw [hidx]; exact hsm_ltM)
            simpa only [hidx, hval_eq] using h
          let s2 := (execSRam (SRamProg.seqList [
            .instr (.loadConst rDst (sramWrap W dstBase)),
            .instr (.addMod rDst rDst rI),
            .instr (.storeMem rDst rVal)
          ]) coins s1).1
          have hs1_I : (s1.regs rI).val = m := by
            rw [hs1]; simp [SRamState.setReg, Function.update_of_ne h03, Function.update_of_ne h01, hidx]
          have hs1_V : s1.regs rVal = st.mem ⟨srcBase + m, hsm_ltM⟩ := by
            rw [hs1]; simp [SRamState.setReg]
          have hs2 : s2 = (s1.setReg rDst (sramWrap W (dstBase + m))).setMem
              ⟨dstBase + m, hdm_ltM⟩ (st.mem ⟨srcBase + m, hsm_ltM⟩) := by
            have h := execSRam_storeIndexed hM_pos hM_lt dstBase rI rDst rVal h02 h23.symm coins s1
              (by rw [hs1_I]; exact hdm_ltM)
            simpa only [hs1_I, hs1_V] using h
          have hstep_eq : (execSRam body coins sm).1 = execSRamInstr (.addMod rI rI rOne) coins s2 := rfl
          rw [hstep_eq, hs2, hs1]
          simp only [execSRamInstr, SRamState.setReg, SRamState.setMem, Function.update_self,
            Function.update_of_ne h01, Function.update_of_ne h02, Function.update_of_ne h03,
            Function.update_of_ne h04.symm, Function.update_of_ne h14.symm, Function.update_of_ne h24.symm,
            Function.update_of_ne h34.symm, hidx, hone, and_self]
        rcases hbody with ⟨hrI, hrO, hmu, hcn⟩
        refine ⟨by rw [hrI, sramWrap_val_of_lt hm1_ltW], by rw [hrO, hone], ?_, ?_, hcn.trans hcoin⟩
        · intro j hj
          rw [hmu]
          by_cases hjm : j = m
          · subst hjm; simp
          · have hne : (⟨dstBase + j, by omega⟩ : Fin M_mem) ≠ ⟨dstBase + m, hdm_ltM⟩ := by
              intro h; apply hjm; have := congrArg Fin.val h; dsimp only at this; omega
            rw [Function.update_of_ne hne]
            exact hcopied j (by omega)
        · intro a ha
          rw [hmu]
          have hne : a ≠ ⟨dstBase + m, hdm_ltM⟩ := by
            intro h; subst h; dsimp only at ha; omega
          rw [Function.update_of_ne hne]
          exact hframe a (by rcases ha with h | h <;> [left; right] <;> omega)
  let s0 := (execSRam (SRamProg.seqList [
    .instr (.loadConst rI (sramZero W)),
    .instr (.loadConst rOne (sramWrap W 1))
  ]) coins st).1
  have hsplit : sramFinalState (sramCopySlice len srcBase dstBase rI rSrc rDst rVal rOne) coins st =
      (execSRam (.repeatN len body) coins s0).1 := rfl
  rw [hsplit]
  have hW0 : 0 < W := by omega
  have hs0 : (s0.regs rI).val = 0 ∧ (s0.regs rOne).val = 1 ∧ s0.mem = st.mem ∧ s0.coinIdx = st.coinIdx := by
    simp [s0, SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr, SRamState.setReg,
      Function.update_of_ne h04, hW0]
  have hres := hinv len le_rfl s0 hs0.1 hs0.2.1 hs0.2.2.1
  exact ⟨fun j => hres.2.2.1 j.val j.isLt, hres.2.2.2.1, hres.2.2.2.2.trans hs0.2.2.2⟩

/-- Dynamic-offset circuit copy from a fixed-stride circuit table: given `rIdx` (table entry index),
    reads `len` encoded `CliffordTGate q` words from `mem[tableBase + rIdx * stride ..]` and copies
    them into `mem[dstBase .. dstBase + maxSlot - 1]`, storing the actual length from
    `mem[lenTableBase + rIdx]` into `rOutLen`. -/
def sramCopyIndexedGateSlot {R M_mem W : ℕ} (maxSlot tableBase lenTableBase stride dstBase : ℕ)
    (rIdx rOutLen rI rBase rAddr rDst rVal rCmp rOne : Fin R) : SRamProg R M_mem W :=
  SRamProg.seqList [
    .instr (.loadConst rOne (sramWrap W 1)),
    .instr (.loadConst rAddr (sramWrap W lenTableBase)),
    .instr (.addMod rAddr rAddr rIdx),
    .instr (.loadMem rOutLen rAddr),
    .instr (.loadConst rVal (sramWrap W stride)),
    .instr (.mulLo rBase rIdx rVal),
    .instr (.loadConst rVal (sramWrap W tableBase)),
    .instr (.addMod rBase rBase rVal),
    .instr (.loadConst rI (sramZero W)),
    .repeatN maxSlot (SRamProg.seqList [
      .instr (.cmpLt rCmp rI rOutLen),
      .ifNz rCmp (SRamProg.seqList [
        .instr (.addMod rAddr rBase rI),
        .instr (.loadMem rVal rAddr),
        .instr (.loadConst rDst (sramWrap W dstBase)),
        .instr (.addMod rDst rDst rI),
        .instr (.storeMem rDst rVal)
      ]) .nop,
      .instr (.addMod rI rI rOne)
    ])
  ]

lemma sramCopyIndexedGateSlot_maxCoins {R M_mem W : ℕ}
    (maxSlot tableBase lenTableBase stride dstBase : ℕ)
    (rIdx rOutLen rI rBase rAddr rDst rVal rCmp rOne : Fin R) :
    sramMaxCoins (sramCopyIndexedGateSlot (M_mem := M_mem) (W := W)
      maxSlot tableBase lenTableBase stride dstBase rIdx rOutLen rI rBase rAddr rDst rVal rCmp rOne) = 0 := by
  simp [sramCopyIndexedGateSlot, SRamProg.seqList, sramMaxCoins, sramInstrCoins]

lemma sramCopyIndexedGateSlot_worstBitOps {R M_mem W : ℕ}
    (maxSlot tableBase lenTableBase stride dstBase : ℕ)
    (rIdx rOutLen rI rBase rAddr rDst rVal rCmp rOne : Fin R) :
    sramWorstBitOps (sramCopyIndexedGateSlot (M_mem := M_mem) (W := W)
      maxSlot tableBase lenTableBase stride dstBase rIdx rOutLen rI rBase rAddr rDst rVal rCmp rOne) ≤
      16 * (sramWordWidth W) ^ 2 + (21 * maxSlot + 28) * sramWordWidth W +
        (2 * maxSlot + 1) * sramMemOpCost M_mem W := by
  simp only [sramCopyIndexedGateSlot, SRamProg.seqList, sramWorstBitOps, sramInstrCost,
    sramAluCost, sramMulCost, max_eq_left (Nat.zero_le _)]
  nlinarith

/-- Decoding a contiguous buffer of `encodeCliffordTGate W` words recovers the EXACT circuit list. -/
lemma readGateBuf_of_encoded {R M_mem W q : ℕ} (hW : 2 ≤ W) (hq : q ≤ 2 ^ sramGateWireBits W)
    (st : SRamState R M_mem W) (bufAddr : ℕ) (circ : List (CliffordTGate q))
    (hfit : bufAddr + circ.length ≤ M_mem)
    (hmem : ∀ (j : ℕ) (hj : j < circ.length),
      st.mem ⟨bufAddr + j, by omega⟩ = encodeCliffordTGate W (circ[j])) :
    readGateBuf st bufAddr circ.length q = circ := by
  by_cases hnil : circ = []
  · subst hnil; simp [readGateBuf]
  · have hpos : 0 < circ.length := List.length_pos_iff.mpr hnil
    have hM_pos : 0 < M_mem := by omega
    unfold readGateBuf
    have hfun : ∀ j ∈ List.range circ.length,
        decodeCliffordTGate W q (st.readMemNat (bufAddr + j)) =
          if hj : j < circ.length then some (circ[j]) else none := by
      intro j hj
      have hjlt : j < circ.length := List.mem_range.mp hj
      have hltM : bufAddr + j < M_mem := by omega
      simp only [hjlt, ↓reduceDIte, SRamState.readMemNat, dite_eq_left hM_pos, Nat.mod_eq_of_lt hltM,
        hmem j hjlt, decodeCliffordTGate_encodeCliffordTGate hW hq]
    have h1 : (List.range circ.length).filterMap (fun idx =>
        decodeCliffordTGate W q (st.readMemNat (bufAddr + idx))) =
        (List.range circ.length).filterMap (fun idx =>
          if hj : idx < circ.length then some (circ[idx]) else none) := by
      refine List.filterMap_congr fun j hj => hfun j hj
    have hmap : (List.range circ.length).filterMap (fun idx =>
          if hj : idx < circ.length then some (circ[idx]) else none) =
          (List.finRange circ.length).map (fun j => circ[j.val]) := by
      have hsub : ∀ (m : ℕ) (hm : m ≤ circ.length),
          (List.range m).filterMap (fun idx =>
            if hj : idx < circ.length then some (circ[idx]) else none) =
          (List.finRange m).map (fun j => circ[j.val]'(by omega)) := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ih =>
            intro hm
            rw [List.range_succ, List.filterMap_append, ih (by omega)]
            simp only [List.filterMap_cons, List.filterMap_nil, show m < circ.length by omega, ↓reduceDIte]
            apply List.ext_getElem
            · simp
            · intro i hi1 hi2
              simp only [List.length_append, List.length_map, List.length_finRange, List.length_singleton] at hi1 hi2
              by_cases him : i < m
              · rw [List.getElem_append_left (by simp [him])]; simp
              · have hieq : i = m := by omega
                subst hieq
                rw [List.getElem_append_right (by simp)]; simp
      exact hsub circ.length le_rfl
    rw [h1, hmap]
    apply List.ext_getElem <;> simp

/-! ### 2.2 XOR-Parity & Bell-Parity Readout (`sramMaskParityReadout`) -/

/-- Zero-HOAS `SRamProg` computing `maskParityReadout flip mask x`:
    reads initial sign bit `flip ∈ {0, 1}` from `mem[flipAddr]`, XORs `mem[maskBase + j] & mem[measBase + j]`
    over `j = 0 .. q - 1`, and writes `1 ^^^ parityOdd` (`1` for `+1`/true, `0` for `-1`/false)
    into `rOut`. Uses 0 coins and `O(q * (clog M + W))` bitOps! -/
def sramMaskParityReadout {R M_mem W : ℕ} (q flipAddr maskBase measBase : ℕ)
    (rOut rI rAddr rM rX rOne : Fin R) : SRamProg R M_mem W :=
  SRamProg.seqList [
    .instr (.loadConst rOne (sramWrap W 1)),
    .instr (.loadConst rAddr (sramWrap W flipAddr)),
    .instr (.loadMem rOut rAddr),
    .instr (.loadConst rI (sramZero W)),
    .repeatN q (SRamProg.seqList [
      .instr (.loadConst rAddr (sramWrap W maskBase)),
      .instr (.addMod rAddr rAddr rI),
      .instr (.loadMem rM rAddr),
      .instr (.loadConst rAddr (sramWrap W measBase)),
      .instr (.addMod rAddr rAddr rI),
      .instr (.loadMem rX rAddr),
      .instr (.bitAnd rM rM rX),
      .instr (.bitXor rOut rOut rM),
      .instr (.addMod rI rI rOne)
    ]),
    .instr (.bitXor rOut rOut rOne)
  ]

lemma sramMaskParityReadout_maxCoins {R M_mem W : ℕ} (q flipAddr maskBase measBase : ℕ)
    (rOut rI rAddr rM rX rOne : Fin R) :
    sramMaxCoins (sramMaskParityReadout (M_mem := M_mem) (W := W) q flipAddr maskBase measBase
      rOut rI rAddr rM rX rOne) = 0 := by
  simp [sramMaskParityReadout, SRamProg.seqList, sramMaxCoins, sramInstrCoins]

lemma sramMaskParityReadout_worstBitOps {R M_mem W : ℕ} (q flipAddr maskBase measBase : ℕ)
    (rOut rI rAddr rM rX rOne : Fin R) :
    sramWorstBitOps (sramMaskParityReadout (M_mem := M_mem) (W := W) q flipAddr maskBase measBase
      rOut rI rAddr rM rX rOne) ≤
      (28 * q + 16) * sramWordWidth W + (2 * q + 1) * sramMemOpCost M_mem W := by
  simp only [sramMaskParityReadout, SRamProg.seqList, sramWorstBitOps, sramInstrCost, sramAluCost]
  nlinarith

/-- Exact functional equivalence between `sramMaskParityReadout` and `maskParityReadout`! -/
theorem sramMaskParityReadout_spec {R M_mem W : ℕ} (hW : 1 ≤ W)
    {q flipAddr maskBase measBase : ℕ}
    (hf_fit : flipAddr < M_mem) (hm_fit : maskBase + q ≤ M_mem) (hx_fit : measBase + q ≤ M_mem)
    (hM_lt : M_mem < 2 ^ W)
    {rOut rI rAddr rM rX rOne : Fin R}
    (h01 : rOut ≠ rI) (h02 : rOut ≠ rAddr) (h03 : rOut ≠ rM) (h04 : rOut ≠ rX) (h05 : rOut ≠ rOne)
    (h12 : rI ≠ rAddr) (h13 : rI ≠ rM) (h14 : rI ≠ rX) (h15 : rI ≠ rOne)
    (h23 : rAddr ≠ rM) (_h24 : rAddr ≠ rX) (h25 : rAddr ≠ rOne)
    (h34 : rM ≠ rX) (h35 : rM ≠ rOne) (h45 : rX ≠ rOne)
    (coins : ℕ → Bool) (st : SRamState R M_mem W)
    (flip : Bool) (mask : Fin q → Bool) (x : QubitVec q)
    (hflip : (st.mem ⟨flipAddr, hf_fit⟩).val = if flip then 1 else 0)
    (hmask : ∀ j : Fin q, (st.mem ⟨maskBase + j.val, by omega⟩).val = if mask j then 1 else 0)
    (hmeas : ∀ j : Fin q, (st.mem ⟨measBase + j.val, by omega⟩).val = (x j).val) :
    let st' := sramFinalState
      (sramMaskParityReadout q flipAddr maskBase measBase rOut rI rAddr rM rX rOne) coins st
    (st'.regs rOut).val = (if maskParityReadout flip mask x then 1 else 0) ∧
    st'.mem = st.mem ∧ st'.coinIdx = st.coinIdx := by
  have hM_pos : 0 < M_mem := by omega
  have h1lt : 1 < 2 ^ W := by
    calc 1 < 2 ^ 1 := by decide
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by omega) hW
  have hb_lt : ∀ b : Bool, (if b then 1 else 0) < 2 ^ W := fun b => by
    cases b <;> simp [h1lt]
  let body : SRamProg R M_mem W := SRamProg.seqList [
    .instr (.loadConst rAddr (sramWrap W maskBase)),
    .instr (.addMod rAddr rAddr rI),
    .instr (.loadMem rM rAddr),
    .instr (.loadConst rAddr (sramWrap W measBase)),
    .instr (.addMod rAddr rAddr rI),
    .instr (.loadMem rX rAddr),
    .instr (.bitAnd rM rM rX),
    .instr (.bitXor rOut rOut rM),
    .instr (.addMod rI rI rOne)
  ]
  have hinv : ∀ (m : ℕ) (hm : m ≤ q) (s0 : SRamState R M_mem W),
      (s0.regs rI).val = 0 → (s0.regs rOne).val = 1 →
      (s0.regs rOut).val = (if flip then 1 else 0) →
      s0.mem = st.mem →
      let sm := (execSRam (.repeatN m body) coins s0).1
      (sm.regs rI).val = m ∧ (sm.regs rOne).val = 1 ∧
      (sm.regs rOut).val =
        (if ((List.finRange m).foldl
          (fun acc (j : Fin m) => xor acc (mask ⟨j.val, by omega⟩ && decide (x ⟨j.val, by omega⟩ = 1)))
          flip) then 1 else 0) ∧
      sm.mem = st.mem ∧ sm.coinIdx = s0.coinIdx := by
    intro m
    induction m with
    | zero =>
        intro _ s0 hi ho hout hmem
        simp only [execSRam_repeatN_zero, List.finRange_zero, List.foldl_nil, and_true]
        exact ⟨hi, ho, hout, hmem⟩
    | succ m ih =>
        intro hm s0 hi ho hout hmem
        have prev := ih (by omega) s0 hi ho hout hmem
        set sm := (execSRam (.repeatN m body) coins s0).1
        rcases prev with ⟨hidx, hone, hpar, hmem_eq, hcoin⟩
        dsimp only
        rw [execSRam_repeatN_succ_right]
        have hmm_ltM : maskBase + m < M_mem := by omega
        have hxm_ltM : measBase + m < M_mem := by omega
        have hm1_ltW : m + 1 < 2 ^ W := by omega
        set accM : Bool := (List.finRange m).foldl
          (fun acc (j : Fin m) => xor acc (mask ⟨j.val, by omega⟩ && decide (x ⟨j.val, by omega⟩ = 1))) flip
        have hand_eq : (if mask ⟨m, by omega⟩ then 1 else 0) &&& (x ⟨m, by omega⟩).val =
            if (mask ⟨m, by omega⟩ && decide (x ⟨m, by omega⟩ = 1)) then 1 else 0 := by
          generalize x ⟨m, by omega⟩ = qx
          cases mask ⟨m, by omega⟩ <;> fin_cases qx <;> decide
        have hxor_eq : (if accM then 1 else 0) ^^^
            (if (mask ⟨m, by omega⟩ && decide (x ⟨m, by omega⟩ = 1)) then 1 else 0) =
            if xor accM (mask ⟨m, by omega⟩ && decide (x ⟨m, by omega⟩ = 1)) then 1 else 0 := by
          cases accM <;> cases (mask ⟨m, by omega⟩ && decide (x ⟨m, by omega⟩ = 1)) <;> decide
        have hfold_succ :
            (List.finRange (m + 1)).foldl
              (fun acc (j : Fin (m + 1)) =>
                xor acc (mask ⟨j.val, by omega⟩ && decide (x ⟨j.val, by omega⟩ = 1))) flip =
            xor accM (mask ⟨m, by omega⟩ && decide (x ⟨m, by omega⟩ = 1)) := by
          have hfin : List.finRange (m + 1) =
              (List.finRange m).map (fun j => ⟨j.val, by omega⟩) ++ [⟨m, by omega⟩] := by
            apply List.ext_getElem
            · simp
            · intro i hi1 hi2
              simp only [List.length_finRange, List.length_append, List.length_map, List.length_singleton] at hi1 hi2
              by_cases him : i < m
              · rw [List.getElem_append_left (by simp [him])]; ext; simp
              · have hieq : i = m := by omega
                subst hieq; rw [List.getElem_append_right (by simp)]; ext; simp
          rw [hfin, List.foldl_append, List.foldl_map]; rfl
        have hbody :
            (execSRam body coins sm).1.regs rI = sramWrap W (m + 1) ∧
            (execSRam body coins sm).1.regs rOne = sm.regs rOne ∧
            (execSRam body coins sm).1.regs rOut =
              sramWrap W (if xor accM (mask ⟨m, by omega⟩ && decide (x ⟨m, by omega⟩ = 1)) then 1 else 0) ∧
            (execSRam body coins sm).1.mem = st.mem ∧
            (execSRam body coins sm).1.coinIdx = sm.coinIdx := by
          let s1 := (execSRam (SRamProg.seqList [
            .instr (.loadConst rAddr (sramWrap W maskBase)),
            .instr (.addMod rAddr rAddr rI),
            .instr (.loadMem rM rAddr)
          ]) coins sm).1
          have hs1 : s1 = (sm.setReg rAddr (sramWrap W (maskBase + m))).setReg rM (st.mem ⟨maskBase + m, hmm_ltM⟩) := by
            have h := execSRam_loadIndexed hM_pos hM_lt maskBase rI rAddr rM h12 coins sm (by rw [hidx]; exact hmm_ltM)
            simpa only [hidx, hmem_eq] using h
          have hs1_I : (s1.regs rI).val = m := by
            rw [hs1]; simp [SRamState.setReg, Function.update_of_ne h13, Function.update_of_ne h12, hidx]
          have hs1_mem : s1.mem = st.mem := by rw [hs1]; exact hmem_eq
          let s2 := (execSRam (SRamProg.seqList [
            .instr (.loadConst rAddr (sramWrap W measBase)),
            .instr (.addMod rAddr rAddr rI),
            .instr (.loadMem rX rAddr)
          ]) coins s1).1
          have hs2 : s2 = (s1.setReg rAddr (sramWrap W (measBase + m))).setReg rX (st.mem ⟨measBase + m, hxm_ltM⟩) := by
            have h := execSRam_loadIndexed hM_pos hM_lt measBase rI rAddr rX h12 coins s1 (by rw [hs1_I]; exact hxm_ltM)
            simpa only [hs1_I, hs1_mem] using h
          have hstep_eq : (execSRam body coins sm).1 = (execSRam (SRamProg.seqList [
            .instr (.bitAnd rM rM rX),
            .instr (.bitXor rOut rOut rM),
            .instr (.addMod rI rI rOne)
          ]) coins s2).1 := rfl
          have hs2_M : (s2.regs rM).val = if mask ⟨m, by omega⟩ then 1 else 0 := by
            rw [hs2, hs1]
            simp [SRamState.setReg, Function.update_of_ne h34, Function.update_of_ne h23.symm, hmask ⟨m, by omega⟩]
          have hs2_X : (s2.regs rX).val = (x ⟨m, by omega⟩).val := by
            rw [hs2]; simp [SRamState.setReg, hmeas ⟨m, by omega⟩]
          have hs2_Out : (s2.regs rOut).val = if accM then 1 else 0 := by
            rw [hs2, hs1]
            simp [SRamState.setReg, Function.update_of_ne h04, Function.update_of_ne h02,
              Function.update_of_ne h03, hpar]
          have hs2_I : (s2.regs rI).val = m := by
            rw [hs2, hs1]
            simp [SRamState.setReg, Function.update_of_ne h14, Function.update_of_ne h12,
              Function.update_of_ne h13, hidx]
          have hs2_One : s2.regs rOne = sm.regs rOne := by
            rw [hs2, hs1]
            simp [SRamState.setReg, Function.update_of_ne h45.symm, Function.update_of_ne h25.symm,
              Function.update_of_ne h35.symm]
          have hs2_mem : s2.mem = st.mem := by rw [hs2, hs1]; exact hmem_eq
          have hs2_coin : s2.coinIdx = sm.coinIdx := by rw [hs2, hs1]; rfl
          rw [hstep_eq]
          simp only [SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr, SRamState.setReg,
            Function.update_self, Function.update_of_ne h01, Function.update_of_ne h01.symm,
            Function.update_of_ne h03, Function.update_of_ne h05.symm,
            Function.update_of_ne h13, Function.update_of_ne h15.symm, Function.update_of_ne h35.symm,
            hs2_M, hs2_X, hs2_Out, hs2_I, hs2_One, hs2_mem, hs2_coin, hone, hand_eq,
            sramWrap_val_of_lt (hb_lt _), hxor_eq, and_self]
        rcases hbody with ⟨hrI, hrO, hrOut, hme, hcn⟩
        refine ⟨by rw [hrI, sramWrap_val_of_lt hm1_ltW], by rw [hrO, hone], ?_, hme, hcn.trans hcoin⟩
        rw [hrOut, sramWrap_val_of_lt (hb_lt _), hfold_succ]
  let s0 := (execSRam (SRamProg.seqList [
    .instr (.loadConst rOne (sramWrap W 1)),
    .instr (.loadConst rAddr (sramWrap W flipAddr)),
    .instr (.loadMem rOut rAddr),
    .instr (.loadConst rI (sramZero W))
  ]) coins st).1
  have hW0 : 0 < W := by omega
  have hfa_ltW : flipAddr < 2 ^ W := lt_trans hf_fit hM_lt
  have hs0 : (s0.regs rI).val = 0 ∧ (s0.regs rOne).val = 1 ∧
      (s0.regs rOut).val = (if flip then 1 else 0) ∧ s0.mem = st.mem ∧ s0.coinIdx = st.coinIdx := by
    simp [s0, SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr,
      SRamState.setReg, SRamState.readMemNat, hM_pos, hW0,
      Function.update_of_ne h01, Function.update_of_ne h05.symm,
      Function.update_of_ne h15.symm, Function.update_of_ne h25.symm,
      Nat.mod_eq_of_lt hfa_ltW, Nat.mod_eq_of_lt hf_fit, hflip]
  have hloop := hinv q le_rfl s0 hs0.1 hs0.2.1 hs0.2.2.1 hs0.2.2.2.1
  set sq := (execSRam (.repeatN q body) coins s0).1
  have hsplit : sramFinalState
      (sramMaskParityReadout q flipAddr maskBase measBase rOut rI rAddr rM rX rOne) coins st =
      execSRamInstr (.bitXor rOut rOut rOne) coins sq := rfl
  rw [hsplit]
  simp only [execSRamInstr, SRamState.setReg, Function.update_self, hloop.2.2.1, hloop.2.1,
    hloop.2.2.2.1, hloop.2.2.2.2, hs0.2.2.2.2, and_true]
  set par : Bool := (List.finRange q).foldl (fun acc j => xor acc (mask j && decide (x j = 1))) flip
  have hneg_xor : ((if par then 1 else 0) ^^^ 1) = (if !par then 1 else 0) := by cases par <;> decide
  rw [hneg_xor, sramWrap_val_of_lt (hb_lt (!par))]
  rfl

/-- Explicit `flip` bit for reducing Bell-basis parity readout (`bellMajoranaReadout`) directly to
    `maskParityReadout` on `2 * n` qubits! -/
def bellPauliFlip {n : ℕ} (P : PauliString n) : Bool :=
  ((List.finRange n).countP (fun k => decide (P k = .Y))) % 2 == 1

/-- Explicit `2 * n`-bit mask for reducing `bellMajoranaReadout` directly to `maskParityReadout`. -/
def bellPauliMask {n : ℕ} (P : PauliString n) (j : Fin (2 * n)) : Bool :=
  if h : j.val < n then
    decide (P ⟨j.val, h⟩ = .X ∨ P ⟨j.val, h⟩ = .Y)
  else
    decide (P ⟨j.val - n, by omega⟩ = .Z ∨ P ⟨j.val - n, by omega⟩ = .Y)

/-- **Exact Bell-to-XOR-Mask Equivalence (`bellMajoranaReadout_eq_maskParityReadout`):**
    `bellMajoranaReadout L x r` is IDENTICAL to `maskParityReadout` on `2 * n` bits with
    `(bellPauliFlip, bellPauliMask)`, so `sramMaskParityReadout` computes BOTH Row-1 group readouts
    AND Row-2 Bell readouts with ZERO extra primitives! -/
theorem bellMajoranaReadout_eq_maskParityReadout {n m : ℕ}
    (L : Fin m → Finset (Fin (2 * n))) (x : QubitVec (2 * n)) (r : Fin m) :
    bellMajoranaReadout L x r =
      maskParityReadout (bellPauliFlip (majoranaWordPauli n (L r)))
        (bellPauliMask (majoranaWordPauli n (L r))) x := by
  set P := majoranaWordPauli n (L r)
  rw [bellMajoranaReadout, maskParityReadout_eq_decide]
  congr 1
  have hflip_prod : (if bellPauliFlip P then (-1 : ℝ) else 1) =
      ∏ k : Fin n, if P k = .Y then (-1 : ℝ) else 1 := by
    have hcount : ∀ (l : List (Fin n)),
        (if (l.countP (fun k => decide (P k = .Y))) % 2 == 1 then (-1 : ℝ) else 1) =
          (l.map fun k => if P k = .Y then (-1 : ℝ) else 1).prod := by
      intro l
      induction l with
      | nil => simp
      | cons a rest ih =>
          simp only [List.countP_cons, List.map_cons, List.prod_cons]
          by_cases ha : P a = .Y
          · simp only [ha, decide_true, ↓reduceIte, ← ih]
            rcases Nat.mod_two_eq_zero_or_one (rest.countP (fun k => decide (P k = .Y))) with h0 | h1
            · simp [Nat.add_mod, h0]
            · simp [Nat.add_mod, h1]
          · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte, one_mul, add_zero, ← ih]
    rw [bellPauliFlip, hcount (List.finRange n), ← List.prod_toFinset _ (List.nodup_finRange n)]
    congr 1; ext k; simp
  have hsplit : (∏ j : Fin (2 * n), if bellPauliMask P j ∧ x j = 1 then (-1 : ℝ) else 1) =
      (∏ k : Fin n, if bellPauliMask P ⟨k.val, by omega⟩ ∧ x ⟨k.val, by omega⟩ = 1 then (-1 : ℝ) else 1) *
      (∏ k : Fin n, if bellPauliMask P ⟨n + k.val, by omega⟩ ∧ x ⟨n + k.val, by omega⟩ = 1 then (-1 : ℝ) else 1) := by
    let e2 : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
      { toFun := Sum.elim (fun k => ⟨k.val, by omega⟩) (fun k => ⟨n + k.val, by omega⟩)
        invFun := fun j => if h : j.val < n then Sum.inl ⟨j.val, h⟩ else Sum.inr ⟨j.val - n, by omega⟩
        left_inv := fun s => by
          cases s with
          | inl k => simp [k.isLt]
          | inr k =>
              have hnot : ¬ (n + k.val < n) := by omega
              simp only [Sum.elim_inr, hnot, ↓reduceDIte]
              congr 1; ext; dsimp; omega
        right_inv := fun j => by
          by_cases h : j.val < n
          · simp [h]
          · simp only [h, ↓reduceDIte, Sum.elim_inr]; ext; dsimp; omega }
    rw [← Equiv.prod_comp e2, Fintype.prod_sum_type]
    rfl
  rw [hflip_prod, hsplit, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
    WUP.PauliTomography.bellPauliSign]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  have h1lt : k.val < n := k.isLt
  have h2ge : ¬ (n + k.val < n) := by omega
  have hsub : n + k.val - n = k.val := by omega
  simp only [bellOutcomeEquiv, Equiv.coe_fn_mk, bellPauliMask, h1lt, h2ge, ↓reduceDIte, hsub, Fin.eta]
  have h1 : ∀ (p : Pauli1) (q1 q2 : Qubit),
      WUP.PauliTomography.bellPauli1Sign p (q1, q2) =
        (if p = .Y then (-1 : ℝ) else 1) *
          ((if decide (p = .X ∨ p = .Y) = true ∧ q1 = 1 then (-1 : ℝ) else 1) *
            (if decide (p = .Z ∨ p = .Y) = true ∧ q2 = 1 then (-1 : ℝ) else 1)) := by
    intro p q1 q2
    cases p <;> fin_cases q1 <;> fin_cases q2 <;> norm_num [WUP.PauliTomography.bellPauli1Sign]
  exact h1 (majoranaWordPauli n (L r) k) (x ⟨k.val, by omega⟩) (x ⟨n + k.val, by omega⟩)

/-! ### 2.3 Exact Cleared-Denominator Threshold Filter (`sramThresholdFilter`) -/

/-- Zero-HOAS `SRamProg` testing `K` sign-magnitude numerators `(numM[0..K-1])` against exact
    rational threshold `threshNum / threshDen` at common denominator `denom`:
    writes `mem[activeBase + j] := 1` iff `threshNum * denom ≤ numM[j] * threshDen`
    (equivalently `¬ (numM[j] * threshDen < threshNum * denom)` via `sramRatCmpLt`),
    and counts survivors in `rSurv`. Uses `0` coins and `O(K * (W² + clog M))` bitOps! -/
def sramThresholdFilter {R M_mem W : ℕ}
    (K magBase activeBase denom threshNum threshDen : ℕ)
    (rI rSurv rAddr rMag rDen rTN rTD rCmp rT1 rT2 rOne : Fin R) : SRamProg R M_mem W :=
  SRamProg.seqList [
    .instr (.loadConst rOne (sramWrap W 1)),
    .instr (.loadConst rDen (sramWrap W denom)),
    .instr (.loadConst rTN (sramWrap W threshNum)),
    .instr (.loadConst rTD (sramWrap W threshDen)),
    .instr (.loadConst rSurv (sramZero W)),
    .instr (.loadConst rI (sramZero W)),
    .repeatN K (SRamProg.seqList [
      .instr (.loadConst rAddr (sramWrap W magBase)),
      .instr (.addMod rAddr rAddr rI),
      .instr (.loadMem rMag rAddr),
      sramRatCmpLt rMag rDen rTN rTD rCmp rT1 rT2,
      .instr (.bitXor rCmp rCmp rOne),
      .instr (.loadConst rAddr (sramWrap W activeBase)),
      .instr (.addMod rAddr rAddr rI),
      .instr (.storeMem rAddr rCmp),
      .instr (.addMod rSurv rSurv rCmp),
      .instr (.addMod rI rI rOne)
    ])
  ]

lemma sramThresholdFilter_maxCoins {R M_mem W : ℕ}
    (K magBase activeBase denom threshNum threshDen : ℕ)
    (rI rSurv rAddr rMag rDen rTN rTD rCmp rT1 rT2 rOne : Fin R) :
    sramMaxCoins (sramThresholdFilter (M_mem := M_mem) (W := W)
      K magBase activeBase denom threshNum threshDen
      rI rSurv rAddr rMag rDen rTN rTD rCmp rT1 rT2 rOne) = 0 := by
  simp [sramThresholdFilter, SRamProg.seqList, sramMaxCoins, sramInstrCoins, sramRatCmpLt_maxCoins]

lemma sramThresholdFilter_worstBitOps {R M_mem W : ℕ}
    (K magBase activeBase denom threshNum threshDen : ℕ)
    (rI rSurv rAddr rMag rDen rTN rTD rCmp rT1 rT2 rOne : Fin R) :
    sramWorstBitOps (sramThresholdFilter (M_mem := M_mem) (W := W)
      K magBase activeBase denom threshNum threshDen
      rI rSurv rAddr rMag rDen rTN rTD rCmp rT1 rT2 rOne) ≤
      32 * K * (sramWordWidth W) ^ 2 + (32 * K + 24) * sramWordWidth W +
        2 * K * sramMemOpCost M_mem W := by
  simp only [sramThresholdFilter, SRamProg.seqList, sramWorstBitOps, sramInstrCost,
    sramAluCost, sramRatCmpLt_worstBitOps, sramMulCost]
  nlinarith

/-- Exact functional specification of `sramThresholdFilter`: ZERO floating-point error! -/
theorem sramThresholdFilter_spec {R M_mem W : ℕ} (hW : 1 ≤ W)
    {K magBase activeBase denom threshNum threshDen : ℕ}
    (hmag_fit : magBase + K ≤ M_mem) (hact_fit : activeBase + K ≤ M_mem)
    (hM_lt : M_mem < 2 ^ W)
    (hdisj : magBase + K ≤ activeBase ∨ activeBase + K ≤ magBase)
    (hden_lt : denom < 2 ^ W) (htn_lt : threshNum < 2 ^ W) (htd_lt : threshDen < 2 ^ W)
    (hprodR : threshNum * denom < 2 ^ W)
    {rI rSurv rAddr rMag rDen rTN rTD rCmp rT1 rT2 rOne : Fin R}
    (hRegs : [rI, rSurv, rAddr, rMag, rDen, rTN, rTD, rCmp, rT1, rT2, rOne].Nodup)
    (coins : ℕ → Bool) (st : SRamState R M_mem W)
    (hprodL : ∀ j : Fin K, (st.mem ⟨magBase + j.val, by omega⟩).val * threshDen < 2 ^ W) :
    let st' := sramFinalState
      (sramThresholdFilter K magBase activeBase denom threshNum threshDen
        rI rSurv rAddr rMag rDen rTN rTD rCmp rT1 rT2 rOne) coins st
    (∀ j : Fin K,
      (st'.mem ⟨activeBase + j.val, by omega⟩).val =
        if threshNum * denom ≤ (st.mem ⟨magBase + j.val, by omega⟩).val * threshDen then 1 else 0) ∧
    (∀ a : Fin M_mem, (a.val < activeBase ∨ activeBase + K ≤ a.val) → st'.mem a = st.mem a) ∧
    st'.coinIdx = st.coinIdx := by
  have h1lt : 1 < 2 ^ W := by
    calc 1 < 2 ^ 1 := by decide
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by omega) hW
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hRegs
  rcases hRegs with ⟨⟨hI_S, hI_A, hI_M, hI_D, hI_TN, hI_TD, hI_C, hI_1, hI_2, hI_O⟩,
    ⟨hS_A, hS_M, hS_D, hS_TN, hS_TD, hS_C, hS_1, hS_2, hS_O⟩,
    ⟨hA_M, hA_D, hA_TN, hA_TD, hA_C, hA_1, hA_2, hA_O⟩,
    ⟨hM_D, hM_TN, hM_TD, hM_C, hM_1, hM_2, hM_O⟩,
    ⟨hD_TN, hD_TD, hD_C, hD_1, hD_2, hD_O⟩,
    ⟨hTN_TD, hTN_C, hTN_1, hTN_2, hTN_O⟩,
    ⟨hTD_C, hTD_1, hTD_2, hTD_O⟩,
    ⟨hC_1, hC_2, hC_O⟩, ⟨h1_2, h1_O⟩, h2_O, _⟩
  let body : SRamProg R M_mem W := SRamProg.seqList [
    .instr (.loadConst rAddr (sramWrap W magBase)),
    .instr (.addMod rAddr rAddr rI),
    .instr (.loadMem rMag rAddr),
    sramRatCmpLt rMag rDen rTN rTD rCmp rT1 rT2,
    .instr (.bitXor rCmp rCmp rOne),
    .instr (.loadConst rAddr (sramWrap W activeBase)),
    .instr (.addMod rAddr rAddr rI),
    .instr (.storeMem rAddr rCmp),
    .instr (.addMod rSurv rSurv rCmp),
    .instr (.addMod rI rI rOne)
  ]
  have hinv : ∀ (m : ℕ) (hm : m ≤ K) (s0 : SRamState R M_mem W),
      (s0.regs rI).val = 0 → (s0.regs rOne).val = 1 →
      (s0.regs rDen).val = denom → (s0.regs rTN).val = threshNum → (s0.regs rTD).val = threshDen →
      s0.mem = st.mem →
      let sm := (execSRam (.repeatN m body) coins s0).1
      (sm.regs rI).val = m ∧ (sm.regs rOne).val = 1 ∧
      (sm.regs rDen).val = denom ∧ (sm.regs rTN).val = threshNum ∧ (sm.regs rTD).val = threshDen ∧
      (∀ (j : ℕ) (hj : j < m),
        (sm.mem ⟨activeBase + j, by omega⟩).val =
          if threshNum * denom ≤ (st.mem ⟨magBase + j, by omega⟩).val * threshDen then 1 else 0) ∧
      (∀ a : Fin M_mem, (a.val < activeBase ∨ activeBase + m ≤ a.val) → sm.mem a = st.mem a) ∧
      sm.coinIdx = s0.coinIdx := by
    intro m
    induction m with
    | zero =>
        intro _ s0 hi ho hd htn htd hmem
        simp only [execSRam_repeatN_zero, and_true]
        exact ⟨hi, ho, hd, htn, htd, fun j hj => by omega, fun a _ => by rw [hmem]⟩
    | succ m ih =>
        intro hm s0 hi ho hd htn htd hmem
        have prev := ih (by omega) s0 hi ho hd htn htd hmem
        set sm := (execSRam (.repeatN m body) coins s0).1
        rcases prev with ⟨hidx, hone, hden_s, htn_s, htd_s, hfilt, hframe, hcoin⟩
        dsimp only
        rw [execSRam_repeatN_succ_right]
        have hM_pos : 0 < M_mem := by omega
        have hmm_ltM : magBase + m < M_mem := by omega
        have ham_ltM : activeBase + m < M_mem := by omega
        have hm1_ltW : m + 1 < 2 ^ W := by omega
        have hmag_out : (⟨magBase + m, hmm_ltM⟩ : Fin M_mem).val < activeBase ∨
            activeBase + m ≤ (⟨magBase + m, hmm_ltM⟩ : Fin M_mem).val := by
          dsimp only; rcases hdisj with h | h <;> omega
        have hmag_eq : sm.mem ⟨magBase + m, hmm_ltM⟩ = st.mem ⟨magBase + m, hmm_ltM⟩ :=
          hframe _ hmag_out
        have hL_lt : (st.mem ⟨magBase + m, hmm_ltM⟩).val * threshDen < 2 ^ W :=
          hprodL ⟨m, by omega⟩
        have hcmp_lt : (if (st.mem ⟨magBase + m, hmm_ltM⟩).val * threshDen < threshNum * denom
            then 1 else 0) < 2 ^ W := by split_ifs <;> omega
        have hxor_bit : ((if (st.mem ⟨magBase + m, hmm_ltM⟩).val * threshDen < threshNum * denom
            then 1 else 0) ^^^ 1) =
            (if threshNum * denom ≤ (st.mem ⟨magBase + m, hmm_ltM⟩).val * threshDen then 1 else 0) := by
          by_cases hlt : (st.mem ⟨magBase + m, hmm_ltM⟩).val * threshDen < threshNum * denom
          · have hnge : ¬ (threshNum * denom ≤ (st.mem ⟨magBase + m, hmm_ltM⟩).val * threshDen) := by omega
            simp [hlt, hnge]
          · have hge : threshNum * denom ≤ (st.mem ⟨magBase + m, hmm_ltM⟩).val * threshDen := by omega
            simp [hlt, hge]
        have hbit_lt : (if threshNum * denom ≤ (st.mem ⟨magBase + m, hmm_ltM⟩).val * threshDen
            then 1 else 0) < 2 ^ W := by split_ifs <;> omega
        have hbody :
            (execSRam body coins sm).1.regs rI = sramWrap W (m + 1) ∧
            (execSRam body coins sm).1.regs rOne = sm.regs rOne ∧
            (execSRam body coins sm).1.regs rDen = sm.regs rDen ∧
            (execSRam body coins sm).1.regs rTN = sm.regs rTN ∧
            (execSRam body coins sm).1.regs rTD = sm.regs rTD ∧
            (execSRam body coins sm).1.mem =
              Function.update sm.mem ⟨activeBase + m, ham_ltM⟩
                (sramWrap W (if threshNum * denom ≤ (st.mem ⟨magBase + m, hmm_ltM⟩).val * threshDen then 1 else 0)) ∧
            (execSRam body coins sm).1.coinIdx = sm.coinIdx := by
          let s1 := (execSRam (SRamProg.seqList [
            .instr (.loadConst rAddr (sramWrap W magBase)),
            .instr (.addMod rAddr rAddr rI),
            .instr (.loadMem rMag rAddr)
          ]) coins sm).1
          have hs1 : s1 = (sm.setReg rAddr (sramWrap W (magBase + m))).setReg rMag (st.mem ⟨magBase + m, hmm_ltM⟩) := by
            have h := execSRam_loadIndexed hM_pos hM_lt magBase rI rAddr rMag hI_A coins sm (by rw [hidx]; exact hmm_ltM)
            simpa only [hidx, hmag_eq] using h
          let s2 := (execSRam (SRamProg.seqList [
            sramRatCmpLt rMag rDen rTN rTD rCmp rT1 rT2,
            .instr (.bitXor rCmp rCmp rOne)
          ]) coins s1).1
          have hs1_M : s1.regs rMag = st.mem ⟨magBase + m, hmm_ltM⟩ := by rw [hs1]; simp [SRamState.setReg]
          have hs1_D : s1.regs rDen = sm.regs rDen := by
            rw [hs1]; simp [SRamState.setReg, Function.update_of_ne hM_D.symm, Function.update_of_ne hA_D.symm]
          have hs1_TN : s1.regs rTN = sm.regs rTN := by
            rw [hs1]; simp [SRamState.setReg, Function.update_of_ne hM_TN.symm, Function.update_of_ne hA_TN.symm]
          have hs1_TD : s1.regs rTD = sm.regs rTD := by
            rw [hs1]; simp [SRamState.setReg, Function.update_of_ne hM_TD.symm, Function.update_of_ne hA_TD.symm]
          have hs1_O : s1.regs rOne = sm.regs rOne := by
            rw [hs1]; simp [SRamState.setReg, Function.update_of_ne hM_O.symm, Function.update_of_ne hA_O.symm]
          have hs1_I : s1.regs rI = sm.regs rI := by
            rw [hs1]; simp [SRamState.setReg, Function.update_of_ne hI_M, Function.update_of_ne hI_A]
          have hs1_mem : s1.mem = sm.mem := by rw [hs1]; rfl
          have hs1_coin : s1.coinIdx = sm.coinIdx := by rw [hs1]; rfl
          have hs2_C : s2.regs rCmp = sramWrap W
              (if threshNum * denom ≤ (st.mem ⟨magBase + m, hmm_ltM⟩).val * threshDen then 1 else 0) := by
            simp only [s2, sramRatCmpLt, SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr,
              SRamState.setReg, Function.update_self,
              Function.update_of_ne h1_2, Function.update_of_ne hD_1, Function.update_of_ne hTN_1,
              Function.update_of_ne hC_O.symm, Function.update_of_ne h1_O.symm, Function.update_of_ne h2_O.symm,
              hs1_M, hs1_D, hs1_TN, hs1_TD, hs1_O, hden_s, htn_s, htd_s, hone,
              sramWrap_val_of_lt hL_lt, sramWrap_val_of_lt hprodR, sramWrap_val_of_lt hcmp_lt, hxor_bit]
          have hs2_I : s2.regs rI = sm.regs rI := by
            simp only [s2, sramRatCmpLt, SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr,
              SRamState.setReg, Function.update_of_ne hI_C, Function.update_of_ne hI_2, Function.update_of_ne hI_1, hs1_I]
          have hs2_O : s2.regs rOne = sm.regs rOne := by
            simp only [s2, sramRatCmpLt, SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr,
              SRamState.setReg, Function.update_of_ne hC_O.symm, Function.update_of_ne h2_O.symm,
              Function.update_of_ne h1_O.symm, hs1_O]
          have hs2_D : s2.regs rDen = sm.regs rDen := by
            simp only [s2, sramRatCmpLt, SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr,
              SRamState.setReg, Function.update_of_ne hD_C, Function.update_of_ne hD_2, Function.update_of_ne hD_1, hs1_D]
          have hs2_TN : s2.regs rTN = sm.regs rTN := by
            simp only [s2, sramRatCmpLt, SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr,
              SRamState.setReg, Function.update_of_ne hTN_C, Function.update_of_ne hTN_2, Function.update_of_ne hTN_1, hs1_TN]
          have hs2_TD : s2.regs rTD = sm.regs rTD := by
            simp only [s2, sramRatCmpLt, SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr,
              SRamState.setReg, Function.update_of_ne hTD_C, Function.update_of_ne hTD_2, Function.update_of_ne hTD_1, hs1_TD]
          have hs2_mem : s2.mem = sm.mem := by
            simp only [s2, sramRatCmpLt, SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr,
              SRamState.setReg, hs1_mem]
          have hs2_coin : s2.coinIdx = sm.coinIdx := by
            simp only [s2, sramRatCmpLt, SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr,
              SRamState.setReg, hs1_coin]
          let s3 := (execSRam (SRamProg.seqList [
            .instr (.loadConst rAddr (sramWrap W activeBase)),
            .instr (.addMod rAddr rAddr rI),
            .instr (.storeMem rAddr rCmp)
          ]) coins s2).1
          have hs3 : s3 = (s2.setReg rAddr (sramWrap W (activeBase + m))).setMem
              ⟨activeBase + m, ham_ltM⟩ (s2.regs rCmp) := by
            have h := execSRam_storeIndexed hM_pos hM_lt activeBase rI rAddr rCmp hI_A hA_C.symm coins s2
              (by rw [hs2_I, hidx]; exact ham_ltM)
            simpa only [hs2_I, hidx] using h
          have hstep_eq : (execSRam body coins sm).1 = (execSRam (SRamProg.seqList [
            .instr (.addMod rSurv rSurv rCmp),
            .instr (.addMod rI rI rOne)
          ]) coins s3).1 := rfl
          rw [hstep_eq, hs3]
          simp only [SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr, SRamState.setReg,
            SRamState.setMem, Function.update_self,
            Function.update_of_ne hI_S, Function.update_of_ne hI_A,
            Function.update_of_ne hI_O.symm, Function.update_of_ne hS_O.symm, Function.update_of_ne hA_O.symm,
            Function.update_of_ne hI_D.symm, Function.update_of_ne hS_D.symm, Function.update_of_ne hA_D.symm,
            Function.update_of_ne hI_TN.symm, Function.update_of_ne hS_TN.symm, Function.update_of_ne hA_TN.symm,
            Function.update_of_ne hI_TD.symm, Function.update_of_ne hS_TD.symm, Function.update_of_ne hA_TD.symm,
            hs2_I, hs2_O, hs2_D, hs2_TN, hs2_TD, hs2_C, hs2_mem, hs2_coin, hidx, hone, and_self]
        rcases hbody with ⟨hrI, hrO, hrD, hrTN, hrTD, hmu, hcn⟩
        refine ⟨by rw [hrI, sramWrap_val_of_lt hm1_ltW], by rw [hrO, hone],
          by rw [hrD, hden_s], by rw [hrTN, htn_s], by rw [hrTD, htd_s], ?_, ?_, hcn.trans hcoin⟩
        · intro j hj
          rw [hmu]
          by_cases hjm : j = m
          · subst hjm; rw [Function.update_self, sramWrap_val_of_lt hbit_lt]
          · have hne : (⟨activeBase + j, by omega⟩ : Fin M_mem) ≠ ⟨activeBase + m, ham_ltM⟩ := by
              intro h; apply hjm; have := congrArg Fin.val h; dsimp only at this; omega
            rw [Function.update_of_ne hne]
            exact hfilt j (by omega)
        · intro a ha
          rw [hmu]
          have hne : a ≠ ⟨activeBase + m, ham_ltM⟩ := by
            intro h; subst h; dsimp only at ha; omega
          rw [Function.update_of_ne hne]
          exact hframe a (by rcases ha with h | h <;> [left; right] <;> omega)
  let s0 := (execSRam (SRamProg.seqList [
    .instr (.loadConst rOne (sramWrap W 1)),
    .instr (.loadConst rDen (sramWrap W denom)),
    .instr (.loadConst rTN (sramWrap W threshNum)),
    .instr (.loadConst rTD (sramWrap W threshDen)),
    .instr (.loadConst rSurv (sramZero W)),
    .instr (.loadConst rI (sramZero W))
  ]) coins st).1
  have hsplit : sramFinalState
      (sramThresholdFilter K magBase activeBase denom threshNum threshDen
        rI rSurv rAddr rMag rDen rTN rTD rCmp rT1 rT2 rOne) coins st =
      (execSRam (.repeatN K body) coins s0).1 := rfl
  rw [hsplit]
  have hW0 : 0 < W := by omega
  have hs0 : (s0.regs rI).val = 0 ∧ (s0.regs rOne).val = 1 ∧
      (s0.regs rDen).val = denom ∧ (s0.regs rTN).val = threshNum ∧ (s0.regs rTD).val = threshDen ∧
      s0.mem = st.mem ∧ s0.coinIdx = st.coinIdx := by
    simp [s0, SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr, SRamState.setReg, hW0,
      Function.update_of_ne hI_D.symm, Function.update_of_ne hI_TN.symm,
      Function.update_of_ne hI_TD.symm, Function.update_of_ne hI_O.symm,
      Function.update_of_ne hS_D.symm, Function.update_of_ne hS_TN.symm,
      Function.update_of_ne hS_TD.symm, Function.update_of_ne hS_O.symm,
      Function.update_of_ne hD_TN, Function.update_of_ne hD_TD, Function.update_of_ne hD_O.symm,
      Function.update_of_ne hTN_TD, Function.update_of_ne hTN_O.symm, Function.update_of_ne hTD_O.symm,
      Nat.mod_eq_of_lt hden_lt, Nat.mod_eq_of_lt htn_lt, Nat.mod_eq_of_lt htd_lt]
  have hres := hinv K le_rfl s0 hs0.1 hs0.2.1 hs0.2.2.1 hs0.2.2.2.1 hs0.2.2.2.2.1 hs0.2.2.2.2.2.1
  exact ⟨fun j => hres.2.2.2.2.2.1 j.val j.isLt, hres.2.2.2.2.2.2.1,
    hres.2.2.2.2.2.2.2.trans hs0.2.2.2.2.2.2⟩

/-! ### 2.4 In-Place Descending Key-Value Sort & `keepTopK` (`sramKeyValSortDesc`) -/

/-- Zero-HOAS `SRamProg` sorting `len` parallel `(mag[j], id[j])` entries in **descending order
    of magnitude** (`mag[0] ≥ mag[1] ≥ ... ≥ mag[len - 1]`), swapping both arrays together so
    `mem[idBase .. idBase + k - 1]` contains an exact `keepTopK` shortlist!
    Uses `0` coins and `O(len² * (clog M + W))` bitOps. -/
def sramKeyValSortDesc {R M_mem W : ℕ} (len magBase idBase : ℕ)
    (rI rA rB rMA rMB rIDA rIDB rCmp rOne : Fin R) : SRamProg R M_mem W :=
  if len ≤ 1 then .nop
  else
    .seq (.instr (.loadConst rOne (sramWrap W 1)))
      (.repeatN (len - 1)
        (.seq (.instr (.loadConst rI (sramZero W)))
          (.repeatN (len - 1) (SRamProg.seqList [
            .instr (.loadConst rA (sramWrap W magBase)),
            .instr (.addMod rA rA rI),
            .instr (.addMod rB rA rOne),
            .instr (.loadMem rMA rA),
            .instr (.loadMem rMB rB),
            .instr (.cmpLt rCmp rMA rMB),
            .ifNz rCmp (SRamProg.seqList [
              .instr (.storeMem rA rMB),
              .instr (.storeMem rB rMA),
              .instr (.loadConst rA (sramWrap W idBase)),
              .instr (.addMod rA rA rI),
              .instr (.addMod rB rA rOne),
              .instr (.loadMem rIDA rA),
              .instr (.loadMem rIDB rB),
              .instr (.storeMem rA rIDB),
              .instr (.storeMem rB rIDA)
            ]) .nop,
            .instr (.addMod rI rI rOne)
          ]))))

lemma sramKeyValSortDesc_maxCoins {R M_mem W : ℕ} (len magBase idBase : ℕ)
    (rI rA rB rMA rMB rIDA rIDB rCmp rOne : Fin R) :
    sramMaxCoins (sramKeyValSortDesc (M_mem := M_mem) (W := W)
      len magBase idBase rI rA rB rMA rMB rIDA rIDB rCmp rOne) = 0 := by
  unfold sramKeyValSortDesc; split_ifs <;> simp [SRamProg.seqList, sramMaxCoins, sramInstrCoins]

lemma sramKeyValSortDesc_worstBitOps {R M_mem W : ℕ} (len magBase idBase : ℕ)
    (rI rA rB rMA rMB rIDA rIDB rCmp rOne : Fin R) :
    sramWorstBitOps (sramKeyValSortDesc (M_mem := M_mem) (W := W)
      len magBase idBase rI rA rB rMA rMB rIDA rIDB rCmp rOne) ≤
      (33 * len * len + 4 * len + 4) * sramWordWidth W + 8 * len * len * sramMemOpCost M_mem W := by
  unfold sramKeyValSortDesc
  split_ifs with h
  · simp [sramWorstBitOps]
  · simp only [SRamProg.seqList, sramWorstBitOps, sramInstrCost, sramAluCost,
      max_eq_left (Nat.zero_le _)]
    have hle : len - 1 ≤ len := Nat.sub_le len 1
    have hsq : (len - 1) * (len - 1) ≤ len * len := Nat.mul_le_mul hle hle
    nlinarith [sramWordWidth_pos W, sramMemOpCost_ge_two M_mem W]

def sramKeyValSortStepProg {R M_mem W : ℕ} (magBase idBase : ℕ)
    (rI rA rB rMA rMB rIDA rIDB rCmp rOne : Fin R) : SRamProg R M_mem W :=
  SRamProg.seqList [
    .instr (.loadConst rA (sramWrap W magBase)),
    .instr (.addMod rA rA rI),
    .instr (.addMod rB rA rOne),
    .instr (.loadMem rMA rA),
    .instr (.loadMem rMB rB),
    .instr (.cmpLt rCmp rMA rMB),
    .ifNz rCmp (SRamProg.seqList [
      .instr (.storeMem rA rMB),
      .instr (.storeMem rB rMA),
      .instr (.loadConst rA (sramWrap W idBase)),
      .instr (.addMod rA rA rI),
      .instr (.addMod rB rA rOne),
      .instr (.loadMem rIDA rA),
      .instr (.loadMem rIDB rB),
      .instr (.storeMem rA rIDB),
      .instr (.storeMem rB rIDA)
    ]) .nop,
    .instr (.addMod rI rI rOne)
  ]

private lemma sramKeyValSortDesc_four_update {M_mem W len magBase idBase m : ℕ}
    (hmag_fit : magBase + len ≤ M_mem) (hid_fit : idBase + len ≤ M_mem)
    (hdisj : magBase + len ≤ idBase ∨ idBase + len ≤ magBase)
    (hm : m < len - 1) (mem : Fin M_mem → Fin (2 ^ W)) :
    let hmi_ltM : magBase + m < M_mem := by omega
    let hmi1_ltM : magBase + m + 1 < M_mem := by omega
    let hii_ltM : idBase + m < M_mem := by omega
    let hii1_ltM : idBase + m + 1 < M_mem := by omega
    let mem' :=
      Function.update
        (Function.update
          (Function.update
            (Function.update mem ⟨magBase + m, hmi_ltM⟩ (mem ⟨magBase + m + 1, hmi1_ltM⟩))
            ⟨magBase + m + 1, hmi1_ltM⟩ (mem ⟨magBase + m, hmi_ltM⟩))
          ⟨idBase + m, hii_ltM⟩ (mem ⟨idBase + m + 1, hii1_ltM⟩))
        ⟨idBase + m + 1, hii1_ltM⟩ (mem ⟨idBase + m, hii_ltM⟩)
    let jm : Fin len := ⟨m, by omega⟩
    let jm1 : Fin len := ⟨m + 1, by omega⟩
    (∀ j : Fin len,
      mem' ⟨magBase + j.val, by omega⟩ = mem ⟨magBase + (Equiv.swap jm jm1 j).val, by omega⟩ ∧
      mem' ⟨idBase + j.val, by omega⟩ = mem ⟨idBase + (Equiv.swap jm jm1 j).val, by omega⟩) ∧
    (∀ a : Fin M_mem, (a.val < magBase ∨ magBase + len ≤ a.val) →
      (a.val < idBase ∨ idBase + len ≤ a.val) → mem' a = mem a) := by
  intro hmi_ltM hmi1_ltM hii_ltM hii1_ltM mem' jm jm1
  have hne_mm : (⟨magBase + m, hmi_ltM⟩ : Fin M_mem) ≠ ⟨magBase + m + 1, hmi1_ltM⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hne_ii : (⟨idBase + m, hii_ltM⟩ : Fin M_mem) ≠ ⟨idBase + m + 1, hii1_ltM⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hne_i0_m1 : (⟨idBase + m, hii_ltM⟩ : Fin M_mem) ≠ ⟨magBase + m + 1, hmi1_ltM⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; rcases hdisj with hd | hd <;> omega
  have hne_i0_m0 : (⟨idBase + m, hii_ltM⟩ : Fin M_mem) ≠ ⟨magBase + m, hmi_ltM⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; rcases hdisj with hd | hd <;> omega
  have hne_i1_m1 : (⟨idBase + m + 1, hii1_ltM⟩ : Fin M_mem) ≠ ⟨magBase + m + 1, hmi1_ltM⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; rcases hdisj with hd | hd <;> omega
  have hne_i1_m0 : (⟨idBase + m + 1, hii1_ltM⟩ : Fin M_mem) ≠ ⟨magBase + m, hmi_ltM⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; rcases hdisj with hd | hd <;> omega
  refine ⟨fun j => ⟨?_, ?_⟩, fun a ham hai => ?_⟩
  · rcases j with ⟨jv, hjv⟩
    by_cases hjm : jv = m
    · subst hjm
      have hsw : Equiv.swap jm jm1 ⟨jv, hjv⟩ = jm1 := Equiv.swap_apply_left jm jm1
      simp only [mem', hsw, jm1, Function.update_of_ne hne_i1_m0.symm,
        Function.update_of_ne hne_i0_m0.symm, Function.update_of_ne hne_mm, Function.update_self]
      rfl
    · by_cases hjm1 : jv = m + 1
      · subst hjm1
        have hsw : Equiv.swap jm jm1 ⟨m + 1, hjv⟩ = jm := Equiv.swap_apply_right jm jm1
        have ha1 : (⟨magBase + (m + 1), by omega⟩ : Fin M_mem) = ⟨magBase + m + 1, hmi1_ltM⟩ := by
          ext; dsimp; omega
        simp only [mem', hsw, jm, ha1, Function.update_of_ne hne_i1_m1.symm,
          Function.update_of_ne hne_i0_m1.symm, Function.update_self]
      · have hne1 : (⟨jv, hjv⟩ : Fin len) ≠ jm := fun h => hjm (congrArg Fin.val h)
        have hne2 : (⟨jv, hjv⟩ : Fin len) ≠ jm1 := fun h => hjm1 (congrArg Fin.val h)
        have hsw : Equiv.swap jm jm1 ⟨jv, hjv⟩ = ⟨jv, hjv⟩ := Equiv.swap_apply_of_ne_of_ne hne1 hne2
        have h1 : (⟨magBase + jv, by omega⟩ : Fin M_mem) ≠ ⟨magBase + m, hmi_ltM⟩ := by
          intro h; apply hjm; have := congrArg Fin.val h; dsimp at this; omega
        have h2 : (⟨magBase + jv, by omega⟩ : Fin M_mem) ≠ ⟨magBase + m + 1, hmi1_ltM⟩ := by
          intro h; apply hjm1; have := congrArg Fin.val h; dsimp at this; omega
        have h3 : (⟨magBase + jv, by omega⟩ : Fin M_mem) ≠ ⟨idBase + m + 1, hii1_ltM⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; rcases hdisj with hd | hd <;> omega
        have h4 : (⟨magBase + jv, by omega⟩ : Fin M_mem) ≠ ⟨idBase + m, hii_ltM⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; rcases hdisj with hd | hd <;> omega
        dsimp only [mem']
        simp only [hsw, Function.update_of_ne h3, Function.update_of_ne h4,
          Function.update_of_ne h2, Function.update_of_ne h1]
  · rcases j with ⟨jv, hjv⟩
    by_cases hjm : jv = m
    · subst hjm
      have hsw : Equiv.swap jm jm1 ⟨jv, hjv⟩ = jm1 := Equiv.swap_apply_left jm jm1
      have ha1 : (⟨idBase + (jv + 1), by omega⟩ : Fin M_mem) = ⟨idBase + jv + 1, hii1_ltM⟩ := by
        ext; dsimp; omega
      simp only [mem', hsw, jm1, ha1, Function.update_of_ne hne_ii, Function.update_self]
    · by_cases hjm1 : jv = m + 1
      · subst hjm1
        have hsw : Equiv.swap jm jm1 ⟨m + 1, hjv⟩ = jm := Equiv.swap_apply_right jm jm1
        have ha1 : (⟨idBase + (m + 1), by omega⟩ : Fin M_mem) = ⟨idBase + m + 1, hii1_ltM⟩ := by
          ext; dsimp; omega
        simp only [mem', hsw, jm, ha1, Function.update_self]
      · have hne1 : (⟨jv, hjv⟩ : Fin len) ≠ jm := fun h => hjm (congrArg Fin.val h)
        have hne2 : (⟨jv, hjv⟩ : Fin len) ≠ jm1 := fun h => hjm1 (congrArg Fin.val h)
        have hsw : Equiv.swap jm jm1 ⟨jv, hjv⟩ = ⟨jv, hjv⟩ := Equiv.swap_apply_of_ne_of_ne hne1 hne2
        have h1 : (⟨idBase + jv, by omega⟩ : Fin M_mem) ≠ ⟨idBase + m, hii_ltM⟩ := by
          intro h; apply hjm; have := congrArg Fin.val h; dsimp at this; omega
        have h2 : (⟨idBase + jv, by omega⟩ : Fin M_mem) ≠ ⟨idBase + m + 1, hii1_ltM⟩ := by
          intro h; apply hjm1; have := congrArg Fin.val h; dsimp at this; omega
        have h3 : (⟨idBase + jv, by omega⟩ : Fin M_mem) ≠ ⟨magBase + m + 1, hmi1_ltM⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; rcases hdisj with hd | hd <;> omega
        have h4 : (⟨idBase + jv, by omega⟩ : Fin M_mem) ≠ ⟨magBase + m, hmi_ltM⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; rcases hdisj with hd | hd <;> omega
        dsimp only [mem']
        simp only [hsw, Function.update_of_ne h2, Function.update_of_ne h1,
          Function.update_of_ne h3, Function.update_of_ne h4]
  · have h1 : a ≠ ⟨magBase + m, hmi_ltM⟩ := fun h => by subst h; dsimp at ham; omega
    have h2 : a ≠ ⟨magBase + m + 1, hmi1_ltM⟩ := fun h => by subst h; dsimp at ham; omega
    have h3 : a ≠ ⟨idBase + m, hii_ltM⟩ := fun h => by subst h; dsimp at hai; omega
    have h4 : a ≠ ⟨idBase + m + 1, hii1_ltM⟩ := fun h => by subst h; dsimp at hai; omega
    dsimp only [mem']
    rw [Function.update_of_ne h4, Function.update_of_ne h3,
      Function.update_of_ne h2, Function.update_of_ne h1]

lemma sramKeyValSortDesc_step_spec {R M_mem W : ℕ} (hW : 1 ≤ W)
    {len magBase idBase : ℕ} (hlen1 : ¬ len ≤ 1)
    (hmag_fit : magBase + len ≤ M_mem) (hid_fit : idBase + len ≤ M_mem)
    (hM_lt : M_mem < 2 ^ W)
    (hdisj : magBase + len ≤ idBase ∨ idBase + len ≤ magBase)
    {rI rA rB rMA rMB rIDA rIDB rCmp rOne : Fin R}
    (hRegs : [rI, rA, rB, rMA, rMB, rIDA, rIDB, rCmp, rOne].Nodup)
    (coins : ℕ → Bool) (s : SRamState R M_mem W) (m : ℕ) (hm : m < len - 1)
    (hidx : (s.regs rI).val = m) (hone : (s.regs rOne).val = 1) :
    let s' := (execSRam (sramKeyValSortStepProg magBase idBase rI rA rB rMA rMB rIDA rIDB rCmp rOne) coins s).1
    let jm : Fin len := ⟨m, by omega⟩
    let jm1 : Fin len := ⟨m + 1, by omega⟩
    let sw : Bool := decide ((s.mem ⟨magBase + m, by omega⟩).val < (s.mem ⟨magBase + m + 1, by omega⟩).val)
    (s'.regs rI).val = m + 1 ∧ (s'.regs rOne).val = 1 ∧
    (∀ j : Fin len,
      s'.mem ⟨magBase + j.val, by omega⟩ =
        s.mem ⟨magBase + (if sw then Equiv.swap jm jm1 j else j).val, by omega⟩ ∧
      s'.mem ⟨idBase + j.val, by omega⟩ =
        s.mem ⟨idBase + (if sw then Equiv.swap jm jm1 j else j).val, by omega⟩) ∧
    (∀ a : Fin M_mem, (a.val < magBase ∨ magBase + len ≤ a.val) →
      (a.val < idBase ∨ idBase + len ≤ a.val) → s'.mem a = s.mem a) ∧
    s'.coinIdx = s.coinIdx := by
  have hM_pos : 0 < M_mem := by omega
  have h1lt : 1 < 2 ^ W := by
    calc 1 < 2 ^ 1 := by decide
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by omega) hW
  have hm_ltW : magBase < 2 ^ W := by omega
  have hmi_ltM : magBase + m < M_mem := by omega
  have hmi1_ltM : magBase + m + 1 < M_mem := by omega
  have hmi_ltW : magBase + m < 2 ^ W := lt_trans hmi_ltM hM_lt
  have hmi1_ltW : magBase + m + 1 < 2 ^ W := lt_trans hmi1_ltM hM_lt
  have hi_ltW : idBase < 2 ^ W := by omega
  have hii_ltM : idBase + m < M_mem := by omega
  have hii1_ltM : idBase + m + 1 < M_mem := by omega
  have hii_ltW : idBase + m < 2 ^ W := lt_trans hii_ltM hM_lt
  have hii1_ltW : idBase + m + 1 < 2 ^ W := lt_trans hii1_ltM hM_lt
  have hm1_ltW : m + 1 < 2 ^ W := by omega
  have hne_i0_m1 : (⟨idBase + m, hii_ltM⟩ : Fin M_mem) ≠ ⟨magBase + m + 1, hmi1_ltM⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; rcases hdisj with hd | hd <;> omega
  have hne_i0_m0 : (⟨idBase + m, hii_ltM⟩ : Fin M_mem) ≠ ⟨magBase + m, hmi_ltM⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; rcases hdisj with hd | hd <;> omega
  have hne_i1_m1 : (⟨idBase + m + 1, hii1_ltM⟩ : Fin M_mem) ≠ ⟨magBase + m + 1, hmi1_ltM⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; rcases hdisj with hd | hd <;> omega
  have hne_i1_m0 : (⟨idBase + m + 1, hii1_ltM⟩ : Fin M_mem) ≠ ⟨magBase + m, hmi_ltM⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; rcases hdisj with hd | hd <;> omega
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hRegs
  rcases hRegs with ⟨⟨hI_A, hI_B, hI_MA, hI_MB, hI_IA, hI_IB, hI_C, hI_O⟩,
    ⟨hA_B, hA_MA, hA_MB, hA_IA, hA_IB, hA_C, hA_O⟩,
    ⟨hB_MA, hB_MB, hB_IA, hB_IB, hB_C, hB_O⟩,
    ⟨hMA_MB, hMA_IA, hMA_IB, hMA_C, hMA_O⟩,
    ⟨hMB_IA, hMB_IB, hMB_C, hMB_O⟩,
    ⟨hIA_IB, hIA_C, hIA_O⟩, ⟨hIB_C, hIB_O⟩, hC_O, _⟩
  let s1 := (execSRam (SRamProg.seqList [
    .instr (.loadConst rA (sramWrap W magBase)),
    .instr (.addMod rA rA rI),
    .instr (.addMod rB rA rOne),
    .instr (.loadMem rMA rA),
    .instr (.loadMem rMB rB),
    .instr (.cmpLt rCmp rMA rMB)
  ]) coins s).1
  have hs1 : s1.regs rA = sramWrap W (magBase + m) ∧
      s1.regs rB = sramWrap W (magBase + m + 1) ∧
      s1.regs rMA = s.mem ⟨magBase + m, hmi_ltM⟩ ∧
      s1.regs rMB = s.mem ⟨magBase + m + 1, hmi1_ltM⟩ ∧
      s1.regs rCmp = sramWrap W (if (s.mem ⟨magBase + m, hmi_ltM⟩).val < (s.mem ⟨magBase + m + 1, hmi1_ltM⟩).val then 1 else 0) ∧
      s1.regs rI = s.regs rI ∧ s1.regs rOne = s.regs rOne ∧
      s1.mem = s.mem ∧ s1.coinIdx = s.coinIdx := by
    dsimp only [s1, SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr,
      SRamState.setReg, SRamState.readMemNat]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
    · simp [Function.update_of_ne hA_C, Function.update_of_ne hA_MB, Function.update_of_ne hA_MA,
        Function.update_of_ne hA_B, Function.update_of_ne hI_A, hidx, Nat.mod_eq_of_lt hm_ltW]
    · simp [Function.update_of_ne hB_C, Function.update_of_ne hB_MB, Function.update_of_ne hB_MA,
        Function.update_of_ne hI_A, Function.update_of_ne hA_O.symm,
        hidx, hone, Nat.mod_eq_of_lt hm_ltW, Nat.mod_eq_of_lt hmi_ltW]
    · simp [hM_pos, Function.update_of_ne hMA_C, Function.update_of_ne hMA_MB,
        Function.update_of_ne hA_B, Function.update_of_ne hI_A, hidx,
        Nat.mod_eq_of_lt hm_ltW, Nat.mod_eq_of_lt hmi_ltW, Nat.mod_eq_of_lt hmi_ltM]
    · simp [hM_pos, Function.update_of_ne hMB_C, Function.update_of_ne hB_MA,
        Function.update_of_ne hI_A, Function.update_of_ne hA_O.symm,
        hidx, hone, Nat.mod_eq_of_lt hm_ltW, Nat.mod_eq_of_lt hmi_ltW, Nat.mod_eq_of_lt hmi1_ltW,
        Nat.mod_eq_of_lt hmi1_ltM]
    · simp [hM_pos, Function.update_of_ne hMA_MB, Function.update_of_ne hB_MA,
        Function.update_of_ne hA_B,
        Function.update_of_ne hI_A, Function.update_of_ne hA_O.symm,
        hidx, hone, Nat.mod_eq_of_lt hm_ltW, Nat.mod_eq_of_lt hmi_ltW, Nat.mod_eq_of_lt hmi1_ltW,
        Nat.mod_eq_of_lt hmi_ltM, Nat.mod_eq_of_lt hmi1_ltM]
    · simp [Function.update_of_ne hI_C, Function.update_of_ne hI_MB, Function.update_of_ne hI_MA,
        Function.update_of_ne hI_B, Function.update_of_ne hI_A]
    · simp [Function.update_of_ne hC_O.symm, Function.update_of_ne hMB_O.symm, Function.update_of_ne hMA_O.symm,
        Function.update_of_ne hB_O.symm, Function.update_of_ne hA_O.symm]
  let pSwap : SRamProg R M_mem W := SRamProg.seqList [
    .instr (.storeMem rA rMB),
    .instr (.storeMem rB rMA),
    .instr (.loadConst rA (sramWrap W idBase)),
    .instr (.addMod rA rA rI),
    .instr (.addMod rB rA rOne),
    .instr (.loadMem rIDA rA),
    .instr (.loadMem rIDB rB),
    .instr (.storeMem rA rIDB),
    .instr (.storeMem rB rIDA)
  ]
  have hstep_eq : (execSRam (sramKeyValSortStepProg magBase idBase rI rA rB rMA rMB rIDA rIDB rCmp rOne) coins s).1 =
      execSRamInstr (.addMod rI rI rOne) coins (execSRam (.ifNz rCmp pSwap .nop) coins s1).1 := rfl
  dsimp only
  rw [hstep_eq]
  by_cases hlt : (s.mem ⟨magBase + m, hmi_ltM⟩).val < (s.mem ⟨magBase + m + 1, hmi1_ltM⟩).val
  · have hcmp1 : (s1.regs rCmp).val = 1 := by
      rw [hs1.2.2.2.2.1, ite_eq_left hlt, sramWrap_val_of_lt h1lt]
    have hif : (execSRam (.ifNz rCmp pSwap .nop) coins s1).1 = (execSRam pSwap coins s1).1 := by
      dsimp only [execSRam]; rw [hcmp1]; simp
    rw [hif]
    let s2 := (execSRam (SRamProg.seqList [
      .instr (.storeMem rA rMB),
      .instr (.storeMem rB rMA)
    ]) coins s1).1
    have hs2 : s2.regs = s1.regs ∧
        s2.mem = Function.update (Function.update s.mem ⟨magBase + m, hmi_ltM⟩ (s.mem ⟨magBase + m + 1, hmi1_ltM⟩))
          ⟨magBase + m + 1, hmi1_ltM⟩ (s.mem ⟨magBase + m, hmi_ltM⟩) ∧
        s2.coinIdx = s.coinIdx := by
      simp only [s2, SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr,
        SRamState.writeMemNat, SRamState.setMem, hM_pos, ↓reduceDIte,
        hs1.1, hs1.2.1, hs1.2.2.1, hs1.2.2.2.1, hs1.2.2.2.2.2.2.2.1, hs1.2.2.2.2.2.2.2.2,
        sramWrap_val_of_lt hmi_ltW, sramWrap_val_of_lt hmi1_ltW,
        Nat.mod_eq_of_lt hmi_ltM, Nat.mod_eq_of_lt hmi1_ltM, and_self]
    let s3 := (execSRam (SRamProg.seqList [
      .instr (.loadConst rA (sramWrap W idBase)),
      .instr (.addMod rA rA rI),
      .instr (.addMod rB rA rOne),
      .instr (.loadMem rIDA rA),
      .instr (.loadMem rIDB rB)
    ]) coins s2).1
    have hs2_id0 : s2.mem ⟨idBase + m, hii_ltM⟩ = s.mem ⟨idBase + m, hii_ltM⟩ := by
      rw [hs2.2.1, Function.update_of_ne hne_i0_m1, Function.update_of_ne hne_i0_m0]
    have hs2_id1 : s2.mem ⟨idBase + m + 1, hii1_ltM⟩ = s.mem ⟨idBase + m + 1, hii1_ltM⟩ := by
      rw [hs2.2.1, Function.update_of_ne hne_i1_m1, Function.update_of_ne hne_i1_m0]
    have hs3 : s3.regs rA = sramWrap W (idBase + m) ∧
        s3.regs rB = sramWrap W (idBase + m + 1) ∧
        s3.regs rIDA = s.mem ⟨idBase + m, hii_ltM⟩ ∧
        s3.regs rIDB = s.mem ⟨idBase + m + 1, hii1_ltM⟩ ∧
        s3.regs rI = s.regs rI ∧ s3.regs rOne = s.regs rOne ∧
        s3.mem = s2.mem ∧ s3.coinIdx = s.coinIdx := by
      dsimp only [s3, SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr,
        SRamState.setReg, SRamState.readMemNat]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, hs2.2.2⟩
      · simp [Function.update_of_ne hA_IB, Function.update_of_ne hA_IA, Function.update_of_ne hA_B,
          Function.update_of_ne hI_A, hs2.1, hs1.2.2.2.2.2.1, hidx, Nat.mod_eq_of_lt hi_ltW]
      · simp [Function.update_of_ne hB_IB, Function.update_of_ne hB_IA,
          Function.update_of_ne hI_A, Function.update_of_ne hA_O.symm,
          hs2.1, hs1.2.2.2.2.2.1, hs1.2.2.2.2.2.2.1, hidx, hone,
          Nat.mod_eq_of_lt hi_ltW, Nat.mod_eq_of_lt hii_ltW]
      · simp [hM_pos, Function.update_of_ne hIA_IB, Function.update_of_ne hA_B, Function.update_of_ne hI_A,
          hs2.1, hs1.2.2.2.2.2.1, hidx, Nat.mod_eq_of_lt hi_ltW, Nat.mod_eq_of_lt hii_ltW,
          Nat.mod_eq_of_lt hii_ltM, hs2_id0]
      · simp [hM_pos, Function.update_of_ne hB_IA,
          Function.update_of_ne hI_A, Function.update_of_ne hA_O.symm,
          hs2.1, hs1.2.2.2.2.2.1, hs1.2.2.2.2.2.2.1, hidx, hone,
          Nat.mod_eq_of_lt hi_ltW, Nat.mod_eq_of_lt hii_ltW, Nat.mod_eq_of_lt hii1_ltW,
          Nat.mod_eq_of_lt hii1_ltM, hs2_id1]
      · simp [Function.update_of_ne hI_IB, Function.update_of_ne hI_IA, Function.update_of_ne hI_B,
          Function.update_of_ne hI_A, hs2.1, hs1.2.2.2.2.2.1]
      · simp [Function.update_of_ne hIB_O.symm, Function.update_of_ne hIA_O.symm,
          Function.update_of_ne hB_O.symm, Function.update_of_ne hA_O.symm,
          hs2.1, hs1.2.2.2.2.2.2.1]
    have hpSwap_eq : (execSRam pSwap coins s1).1 = (execSRam (SRamProg.seqList [
      .instr (.storeMem rA rIDB),
      .instr (.storeMem rB rIDA)
    ]) coins s3).1 := rfl
    rw [hpSwap_eq]
    simp only [SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr, SRamState.setReg,
      SRamState.writeMemNat, SRamState.setMem, hM_pos, ↓reduceDIte, Function.update_self,
      Function.update_of_ne hI_O.symm, hs3.1, hs3.2.1, hs3.2.2.1, hs3.2.2.2.1, hs3.2.2.2.2.1,
      hs3.2.2.2.2.2.1, hs3.2.2.2.2.2.2.1, hs3.2.2.2.2.2.2.2, hs2.2.1, hidx, hone,
      sramWrap_val_of_lt hii_ltW, sramWrap_val_of_lt hii1_ltW,
      Nat.mod_eq_of_lt hii_ltM, Nat.mod_eq_of_lt hii1_ltM, sramWrap_val_of_lt hm1_ltW,
      hlt, decide_true, ↓reduceIte]
    have hfour := sramKeyValSortDesc_four_update hmag_fit hid_fit hdisj hm s.mem
    exact ⟨trivial, trivial, hfour.1, hfour.2, trivial⟩
  · have hcmp0 : (s1.regs rCmp).val = 0 := by
      rw [hs1.2.2.2.2.1, ite_eq_right hlt]; simp
    have hif : (execSRam (.ifNz rCmp pSwap .nop) coins s1).1 = s1 := by
      dsimp only [execSRam]; rw [hcmp0]; simp
    rw [hif]
    simp only [execSRamInstr, SRamState.setReg, Function.update_self,
      Function.update_of_ne hI_O.symm, hs1.2.2.2.2.2.1, hs1.2.2.2.2.2.2.1,
      hs1.2.2.2.2.2.2.2.1, hs1.2.2.2.2.2.2.2.2, hidx, hone, sramWrap_val_of_lt hm1_ltW,
      hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, trivial, fun _ => ⟨trivial, trivial⟩, fun _ _ _ => trivial, trivial⟩

/-- Exact functional specification of `sramKeyValSortDesc` (certified permutation + descending
    order + exact `keepTopK` dominance for every `k ≤ len`!). -/
theorem sramKeyValSortDesc_spec {R M_mem W : ℕ} (hW : 1 ≤ W)
    {len magBase idBase : ℕ}
    (hmag_fit : magBase + len ≤ M_mem) (hid_fit : idBase + len ≤ M_mem)
    (hM_lt : M_mem < 2 ^ W)
    (hdisj : magBase + len ≤ idBase ∨ idBase + len ≤ magBase)
    {rI rA rB rMA rMB rIDA rIDB rCmp rOne : Fin R}
    (hRegs : [rI, rA, rB, rMA, rMB, rIDA, rIDB, rCmp, rOne].Nodup)
    (coins : ℕ → Bool) (st : SRamState R M_mem W) :
    let st' := sramFinalState
      (sramKeyValSortDesc len magBase idBase rI rA rB rMA rMB rIDA rIDB rCmp rOne) coins st
    (∃ π : Equiv.Perm (Fin len), ∀ j : Fin len,
      st'.mem ⟨magBase + j.val, by omega⟩ = st.mem ⟨magBase + (π j).val, by omega⟩ ∧
      st'.mem ⟨idBase + j.val, by omega⟩ = st.mem ⟨idBase + (π j).val, by omega⟩) ∧
    (∀ a b : Fin len, a.val ≤ b.val →
      (st'.mem ⟨magBase + b.val, by omega⟩).val ≤ (st'.mem ⟨magBase + a.val, by omega⟩).val) ∧
    (∀ a : Fin M_mem, (a.val < magBase ∨ magBase + len ≤ a.val) →
      (a.val < idBase ∨ idBase + len ≤ a.val) → st'.mem a = st.mem a) ∧
    st'.coinIdx = st.coinIdx := by
  by_cases hlen1 : len ≤ 1
  · dsimp only [sramFinalState, sramKeyValSortDesc]
    rw [ite_eq_left hlen1]
    refine ⟨⟨Equiv.refl _, fun j => ⟨rfl, rfl⟩⟩, fun a b _ => ?_, fun _ _ _ => rfl, rfl⟩
    have hab : a = b := Fin.ext (by omega)
    subst hab; exact le_rfl
  · have hI_O : rI ≠ rOne := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hRegs
      exact hRegs.1.2.2.2.2.2.2.2
    let stepBody : SRamProg R M_mem W :=
      sramKeyValSortStepProg magBase idBase rI rA rB rMA rMB rIDA rIDB rCmp rOne
    let passBody : SRamProg R M_mem W :=
      .seq (.instr (.loadConst rI (sramZero W))) (.repeatN (len - 1) stepBody)
    have hstep_adj := fun (s : SRamState R M_mem W) (m : ℕ) (hm : m < len - 1)
        (hidx : (s.regs rI).val = m) (hone : (s.regs rOne).val = 1) =>
      sramKeyValSortDesc_step_spec hW hlen1 hmag_fit hid_fit hM_lt hdisj hRegs coins s m hm hidx hone
    -- Inner pass pushes the minimum of prefix `[0 .. len - 1 - p]` to the end (`len - 1 - p`)
    -- AND preserves permutation + sorted suffix `[len - p .. len - 1]`!
    have hpass : ∀ (s : SRamState R M_mem W) (p : ℕ) (hp : p < len),
        (s.regs rOne).val = 1 →
        (∀ a b : Fin len, len - p ≤ a.val → a.val ≤ b.val →
          (s.mem ⟨magBase + b.val, by omega⟩).val ≤ (s.mem ⟨magBase + a.val, by omega⟩).val) →
        (∀ a b : Fin len, a.val < len - p → len - p ≤ b.val →
          (s.mem ⟨magBase + b.val, by omega⟩).val ≤ (s.mem ⟨magBase + a.val, by omega⟩).val) →
        let s' := (execSRam passBody coins s).1
        (s'.regs rOne).val = 1 ∧
        (∃ π : Equiv.Perm (Fin len), ∀ j : Fin len,
          s'.mem ⟨magBase + j.val, by omega⟩ = s.mem ⟨magBase + (π j).val, by omega⟩ ∧
          s'.mem ⟨idBase + j.val, by omega⟩ = s.mem ⟨idBase + (π j).val, by omega⟩) ∧
        (∀ a b : Fin len, len - (p + 1) ≤ a.val → a.val ≤ b.val →
          (s'.mem ⟨magBase + b.val, by omega⟩).val ≤ (s'.mem ⟨magBase + a.val, by omega⟩).val) ∧
        (∀ a b : Fin len, a.val < len - (p + 1) → len - (p + 1) ≤ b.val →
          (s'.mem ⟨magBase + b.val, by omega⟩).val ≤ (s'.mem ⟨magBase + a.val, by omega⟩).val) ∧
        (∀ a : Fin M_mem, (a.val < magBase ∨ magBase + len ≤ a.val) →
          (a.val < idBase ∨ idBase + len ≤ a.val) → s'.mem a = s.mem a) ∧
        s'.coinIdx = s.coinIdx := by
      intro s p hp hone hsuf hdom
      let s0 := (execSRam (.instr (.loadConst rI (sramZero W))) coins s).1
      have hpass_eq : (execSRam passBody coins s).1 = (execSRam (.repeatN (len - 1) stepBody) coins s0).1 := rfl
      rw [hpass_eq]
      have hs0 : (s0.regs rI).val = 0 ∧ (s0.regs rOne).val = 1 ∧ s0.mem = s.mem ∧ s0.coinIdx = s.coinIdx := by
        simp [s0, execSRam_instr, execSRamInstr, SRamState.setReg, Function.update_of_ne hI_O.symm, hone]
      -- Inner induction on `m ≤ len - 1`: after `m` adjacent steps,
      -- (1) permutation of `s`, (2) `mem[m] ≤ mem[j]` for all `j ≤ m`,
      -- (3) suffix `[len - p .. len - 1]` is untouched (so still sorted and ≤ prefix `[0 .. len - p - 1]`)!
      have hinner : ∀ (m : ℕ) (hm : m ≤ len - 1),
          let sm := (execSRam (.repeatN m stepBody) coins s0).1
          (sm.regs rI).val = m ∧ (sm.regs rOne).val = 1 ∧
          (∃ π : Equiv.Perm (Fin len), ∀ j : Fin len,
            sm.mem ⟨magBase + j.val, by omega⟩ = s.mem ⟨magBase + (π j).val, by omega⟩ ∧
            sm.mem ⟨idBase + j.val, by omega⟩ = s.mem ⟨idBase + (π j).val, by omega⟩) ∧
          (∀ j : Fin len, j.val ≤ m →
            (sm.mem ⟨magBase + m, by omega⟩).val ≤ (sm.mem ⟨magBase + j.val, by omega⟩).val) ∧
          (∀ j : Fin len, len - p ≤ j.val →
            sm.mem ⟨magBase + j.val, by omega⟩ = s.mem ⟨magBase + j.val, by omega⟩) ∧
          (∀ a b : Fin len, a.val < len - p → len - p ≤ b.val →
            (sm.mem ⟨magBase + b.val, by omega⟩).val ≤ (sm.mem ⟨magBase + a.val, by omega⟩).val) ∧
          (∀ a : Fin M_mem, (a.val < magBase ∨ magBase + len ≤ a.val) →
            (a.val < idBase ∨ idBase + len ≤ a.val) → sm.mem a = s.mem a) ∧
          sm.coinIdx = s.coinIdx := by
        intro m
        induction m with
        | zero =>
            intro _
            simp only [execSRam_repeatN_zero]
            refine ⟨hs0.1, hs0.2.1, ⟨Equiv.refl _, fun _ => by rw [hs0.2.2.1]; exact ⟨rfl, rfl⟩⟩,
              fun j hj => by have hj0 : j.val = 0 := Nat.eq_zero_of_le_zero hj; simp only [hj0, le_refl],
              fun j _ => by rw [hs0.2.2.1],
              fun a b ha hb => by rw [hs0.2.2.1]; exact hdom a b ha hb,
              fun a _ _ => by rw [hs0.2.2.1], hs0.2.2.2⟩
        | succ m ihm =>
            intro hm
            have prev := ihm (by omega)
            set sm := (execSRam (.repeatN m stepBody) coins s0).1
            rcases prev with ⟨hidx, ho, ⟨π, hπ⟩, hmin, hsuf_eq, hdom_m, hframe, hcoin⟩
            dsimp only
            rw [execSRam_repeatN_succ_right]
            have hadj := hstep_adj sm m (by omega) hidx ho
            rcases hadj with ⟨hidx', ho', hsw, hframe', hcoin'⟩
            set sw : Bool := decide ((sm.mem ⟨magBase + m, by omega⟩).val < (sm.mem ⟨magBase + m + 1, by omega⟩).val)
            let jm : Fin len := ⟨m, by omega⟩
            let jm1 : Fin len := ⟨m + 1, by omega⟩
            let σ : Equiv.Perm (Fin len) := if sw then Equiv.swap jm jm1 else Equiv.refl _
            have hsw_val : ∀ j : Fin len,
                (execSRam stepBody coins sm).1.mem ⟨magBase + j.val, by omega⟩ =
                  sm.mem ⟨magBase + (σ j).val, by omega⟩ ∧
                (execSRam stepBody coins sm).1.mem ⟨idBase + j.val, by omega⟩ =
                  sm.mem ⟨idBase + (σ j).val, by omega⟩ := fun j => by
              have hj := hsw j
              by_cases hswT : sw = true
              · have hswT' : decide ((sm.mem ⟨magBase + m, by omega⟩).val < (sm.mem ⟨magBase + m + 1, by omega⟩).val) = true := hswT
                simp only [σ, hswT, ↓reduceIte]; simp only [hswT', ↓reduceIte] at hj; exact hj
              · have hswF : sw = false := Bool.eq_false_iff.mpr hswT
                have hswF' : decide ((sm.mem ⟨magBase + m, by omega⟩).val < (sm.mem ⟨magBase + m + 1, by omega⟩).val) = false := hswF
                simp only [σ, hswF, Bool.false_eq_true, ↓reduceIte]; simp only [hswF', Bool.false_eq_true, ↓reduceIte] at hj; exact hj
            have hsw_no : len - p ≤ m + 1 → sw = false := by
              intro hge
              by_cases hmlt : m < len - p
              · have hge' : (sm.mem ⟨magBase + m + 1, by omega⟩).val ≤ (sm.mem ⟨magBase + m, by omega⟩).val :=
                  hdom_m ⟨m, by omega⟩ ⟨m + 1, by omega⟩ hmlt hge
                dsimp only [sw]; simp [Nat.not_lt.mpr hge']
              · have hmge : len - p ≤ m := by omega
                have h1 := hsuf_eq ⟨m, by omega⟩ hmge
                have h2 := hsuf_eq ⟨m + 1, by omega⟩ (show len - p ≤ m + 1 by omega)
                have ha_eq : (⟨magBase + m + 1, by omega⟩ : Fin M_mem) = ⟨magBase + (m + 1), by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                have hge' : (sm.mem ⟨magBase + m + 1, by omega⟩).val ≤ (sm.mem ⟨magBase + m, by omega⟩).val := by
                  rw [ha_eq, h1, h2]; exact hsuf ⟨m, by omega⟩ ⟨m + 1, by omega⟩ hmge (show m ≤ m + 1 by omega)
                dsimp only [sw]; simp [Nat.not_lt.mpr hge']
            refine ⟨hidx', ho', ⟨σ.trans π, fun j => ?_⟩, ?_, ?_, ?_,
              fun a ham hai => (hframe' a ham hai).trans (hframe a ham hai), hcoin'.trans hcoin⟩
            · exact ⟨(hsw_val j).1.trans (hπ (σ j)).1, (hsw_val j).2.trans (hπ (σ j)).2⟩
            · intro j hj
              rw [(hsw_val ⟨m + 1, by omega⟩).1, (hsw_val j).1]
              by_cases hlt : (sm.mem ⟨magBase + m, by omega⟩).val < (sm.mem ⟨magBase + m + 1, by omega⟩).val
              · have hswT : sw = true := by simp [sw, hlt]
                have hσm1 : σ jm1 = jm := by simp [σ, hswT]
                change (sm.mem ⟨magBase + (σ jm1).val, by omega⟩).val ≤ _
                simp only [hσm1]
                by_cases hjm : j = jm
                · subst hjm
                  have hσm : σ jm = jm1 := by simp [σ, hswT]
                  simp only [hσm]; exact le_of_lt hlt
                · by_cases hjm1 : j = jm1
                  · subst hjm1; simp only [hσm1, le_rfl]
                  · have hσj : σ j = j := by simp [σ, hswT, Equiv.swap_apply_of_ne_of_ne hjm hjm1]
                    simp only [hσj]; exact hmin j (by
                      have : j.val ≠ m + 1 := fun h => hjm1 (Fin.ext h)
                      omega)
              · have hswF : sw = false := by simp [sw, hlt]
                have hσid : ∀ x, σ x = x := fun x => by simp [σ, hswF]
                simp only [hσid]
                by_cases hjm1 : j.val = m + 1
                · simp only [hjm1, le_rfl]
                · exact (Nat.le_of_not_lt hlt).trans (hmin j (by omega))
            · intro j hj
              rw [(hsw_val j).1]
              by_cases hge : len - p ≤ m + 1
              · have hF : sw = false := hsw_no hge
                have hσj : σ j = j := by simp [σ, hF]
                simp only [hσj]; exact hsuf_eq j hj
              · have hne1 : j ≠ jm := fun h => by subst h; dsimp [jm] at hj; omega
                have hne2 : j ≠ jm1 := fun h => by subst h; dsimp [jm1] at hj; omega
                have hσj : σ j = j := by
                  dsimp only [σ]; cases sw <;> simp [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
                simp only [hσj]; exact hsuf_eq j hj
            · intro a b ha hb
              rw [(hsw_val a).1, (hsw_val b).1]
              by_cases hge : len - p ≤ m + 1
              · have hF : sw = false := hsw_no hge
                have hσid : ∀ x, σ x = x := fun x => by simp [σ, hF]
                simp only [hσid]; exact hdom_m a b ha hb
              · have hb_ne1 : b ≠ jm := fun h => by subst h; dsimp [jm] at hb; omega
                have hb_ne2 : b ≠ jm1 := fun h => by subst h; dsimp [jm1] at hb; omega
                have hσb : σ b = b := by
                  dsimp only [σ]; cases sw <;> simp [Equiv.swap_apply_of_ne_of_ne hb_ne1 hb_ne2]
                have hσa_lt : (σ a).val < len - p := by
                  dsimp only [σ]
                  by_cases hswT : sw = true
                  · simp only [hswT, ↓reduceIte]
                    by_cases ha1 : a = jm
                    · subst ha1; simp [jm, jm1]; omega
                    · by_cases ha2 : a = jm1
                      · subst ha2; simp [jm, jm1]; omega
                      · rw [Equiv.swap_apply_of_ne_of_ne ha1 ha2]; exact ha
                  · simp [hswT, ha]
                simp only [hσb]; exact hdom_m (σ a) b hσa_lt hb
      -- Extract at `m = len - 1 - p` and observe remaining steps `(len - 1 - p) .. (len - 1)` do NOT swap!
      have hres_all := hinner (len - 1) le_rfl
      have hres_mid := hinner (len - 1 - p) (by omega)
      -- Show the final state `s_fin = repeatN (len - 1) stepBody` agrees on `[0 .. len - 1]` with `s_mid`!
      have htail_id : ∀ (k : ℕ) (hk : len - 1 - p + k ≤ len - 1),
          (execSRam (.repeatN (len - 1 - p + k) stepBody) coins s0).1.mem =
          (execSRam (.repeatN (len - 1 - p) stepBody) coins s0).1.mem := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ihk =>
            intro hk
            rw [show len - 1 - p + (k + 1) = len - 1 - p + k + 1 by omega, execSRam_repeatN_succ_right]
            have hprev_in := hinner (len - 1 - p + k) (by omega)
            have hprev_eq := ihk (by omega)
            set sk := (execSRam (.repeatN (len - 1 - p + k) stepBody) coins s0).1
            have hadj := hstep_adj sk (len - 1 - p + k) (by omega) hprev_in.1 hprev_in.2.1
            have hnosw : ¬ ((sk.mem ⟨magBase + (len - 1 - p + k), by omega⟩).val <
                (sk.mem ⟨magBase + (len - 1 - p + k) + 1, by omega⟩).val) := by
              apply Nat.not_lt.mpr
              by_cases hk0 : k = 0
              · subst hk0
                have hpos : len - 1 - p + 0 < len - p := by omega
                have hpos1 : len - p ≤ len - 1 - p + 0 + 1 := by omega
                exact hprev_in.2.2.2.2.2.1 ⟨len - 1 - p + 0, by omega⟩ ⟨len - 1 - p + 0 + 1, by omega⟩ hpos hpos1
              · have h1 := hprev_in.2.2.2.2.1 ⟨len - 1 - p + k, by omega⟩ (show len - p ≤ len - 1 - p + k by omega)
                have h2 := hprev_in.2.2.2.2.1 ⟨len - 1 - p + k + 1, by omega⟩ (show len - p ≤ len - 1 - p + k + 1 by omega)
                have ha_eq : (⟨magBase + (len - 1 - p + k) + 1, by omega⟩ : Fin M_mem) =
                    ⟨magBase + (len - 1 - p + k + 1), by omega⟩ := Fin.ext (by dsimp; omega)
                rw [ha_eq, h1, h2]
                exact hsuf ⟨len - 1 - p + k, by omega⟩ ⟨len - 1 - p + k + 1, by omega⟩
                  (show len - p ≤ len - 1 - p + k by omega) (show len - 1 - p + k ≤ len - 1 - p + k + 1 by omega)
            have hswF : decide ((sk.mem ⟨magBase + (len - 1 - p + k), by omega⟩).val <
                (sk.mem ⟨magBase + (len - 1 - p + k) + 1, by omega⟩).val) = false := by
              simp [hnosw]
            funext a
            by_cases hm_a : magBase ≤ a.val ∧ a.val < magBase + len
            · let j : Fin len := ⟨a.val - magBase, by omega⟩
              have ha_eq : a = ⟨magBase + j.val, by omega⟩ := by ext; dsimp [j]; omega
              rw [ha_eq]
              have hstep_j := (hadj.2.2.1 j).1
              simp only [hswF, Bool.false_eq_true, ↓reduceIte] at hstep_j
              exact hstep_j.trans (congrFun hprev_eq _)
            · by_cases hi_a : idBase ≤ a.val ∧ a.val < idBase + len
              · let j : Fin len := ⟨a.val - idBase, by omega⟩
                have ha_eq : a = ⟨idBase + j.val, by omega⟩ := by ext; dsimp [j]; omega
                rw [ha_eq]
                have hstep_j := (hadj.2.2.1 j).2
                simp only [hswF, Bool.false_eq_true, ↓reduceIte] at hstep_j
                exact hstep_j.trans (congrFun hprev_eq _)
              · exact (hadj.2.2.2.1 a (by omega) (by omega)).trans (congrFun hprev_eq a)
      have hmem_fin_eq : (execSRam (.repeatN (len - 1) stepBody) coins s0).1.mem =
          (execSRam (.repeatN (len - 1 - p) stepBody) coins s0).1.mem := by
        have h := htail_id p (by omega)
        rwa [show len - 1 - p + p = len - 1 by omega] at h
      refine ⟨hres_all.2.1, hres_all.2.2.1, ?_, ?_, hres_all.2.2.2.2.2.2.1, hres_all.2.2.2.2.2.2.2⟩
      · intro a b ha hab
        rw [hmem_fin_eq]
        by_cases ha_eq : a.val = len - 1 - p
        · by_cases hb_eq : b.val = len - 1 - p
          · simp only [ha_eq, hb_eq, le_rfl]
          · exact hres_mid.2.2.2.2.2.1 a b (by omega) (by omega)
        · have h1 := hres_mid.2.2.2.2.1 a (by omega)
          have h2 := hres_mid.2.2.2.2.1 b (by omega)
          rw [h1, h2]; exact hsuf a b (by omega) hab
      · intro a b ha hb
        rw [hmem_fin_eq]
        by_cases hb_eq : b.val = len - 1 - p
        · have h := hres_mid.2.2.2.1 a (by omega)
          simp only [hb_eq]; exact h
        · exact hres_mid.2.2.2.2.2.1 a b (by omega) (by omega)
    -- Outer induction on `p ≤ len - 1` passes!
    have houter : ∀ (p : ℕ) (hp : p ≤ len - 1) (s0 : SRamState R M_mem W),
        (s0.regs rOne).val = 1 → s0.mem = st.mem →
        let sp := (execSRam (.repeatN p passBody) coins s0).1
        (sp.regs rOne).val = 1 ∧
        (∃ π : Equiv.Perm (Fin len), ∀ j : Fin len,
          sp.mem ⟨magBase + j.val, by omega⟩ = st.mem ⟨magBase + (π j).val, by omega⟩ ∧
          sp.mem ⟨idBase + j.val, by omega⟩ = st.mem ⟨idBase + (π j).val, by omega⟩) ∧
        (∀ a b : Fin len, len - p ≤ a.val → a.val ≤ b.val →
          (sp.mem ⟨magBase + b.val, by omega⟩).val ≤ (sp.mem ⟨magBase + a.val, by omega⟩).val) ∧
        (∀ a b : Fin len, a.val < len - p → len - p ≤ b.val →
          (sp.mem ⟨magBase + b.val, by omega⟩).val ≤ (sp.mem ⟨magBase + a.val, by omega⟩).val) ∧
        (∀ a : Fin M_mem, (a.val < magBase ∨ magBase + len ≤ a.val) →
          (a.val < idBase ∨ idBase + len ≤ a.val) → sp.mem a = st.mem a) ∧
        sp.coinIdx = s0.coinIdx := by
      intro p
      induction p with
      | zero =>
          intro _ s0 ho hmem
          simp only [execSRam_repeatN_zero, and_true]
          refine ⟨ho, ⟨Equiv.refl _, fun _ => by rw [hmem]; exact ⟨rfl, rfl⟩⟩,
            fun a _ ha _ => by omega, fun _ b _ hb => by omega,
            fun _ _ _ => by rw [hmem]⟩
      | succ p ihp =>
          intro hp s0 ho hmem
          have prev := ihp (by omega) s0 ho hmem
          set sp := (execSRam (.repeatN p passBody) coins s0).1
          rcases prev with ⟨ho_p, ⟨π₁, hπ₁⟩, hsuf_p, hdom_p, hframe_p, hcoin_p⟩
          dsimp only
          rw [execSRam_repeatN_succ_right]
          have hp1 := hpass sp p (by omega) ho_p hsuf_p hdom_p
          rcases hp1 with ⟨ho', ⟨π₂, hπ₂⟩, hsuf', hdom', hframe', hcoin'⟩
          refine ⟨ho', ⟨π₂.trans π₁, fun j =>
            ⟨(hπ₂ j).1.trans (hπ₁ (π₂ j)).1, (hπ₂ j).2.trans (hπ₁ (π₂ j)).2⟩⟩,
            hsuf', hdom',
            fun a ham hai => (hframe' a ham hai).trans (hframe_p a ham hai),
            hcoin'.trans hcoin_p⟩
    let s0 := (execSRam (.instr (.loadConst rOne (sramWrap W 1))) coins st).1
    have hsplit : sramFinalState
        (sramKeyValSortDesc len magBase idBase rI rA rB rMA rMB rIDA rIDB rCmp rOne) coins st =
        (execSRam (.repeatN (len - 1) passBody) coins s0).1 := by
      dsimp only [sramFinalState, sramKeyValSortDesc]
      rw [ite_eq_right hlen1]; rfl
    rw [hsplit]
    have hW0 : 0 < W := by omega
    have hs0 : (s0.regs rOne).val = 1 ∧ s0.mem = st.mem ∧ s0.coinIdx = st.coinIdx := by
      simp [s0, execSRam_instr, execSRamInstr, SRamState.setReg, hW0]
    have hfin := houter (len - 1) le_rfl s0 hs0.1 hs0.2.1
    refine ⟨hfin.2.1, fun a b hab => ?_, hfin.2.2.2.2.1, hfin.2.2.2.2.2.trans hs0.2.2⟩
    by_cases ha0 : a.val = 0
    · by_cases hb0 : b.val = 0
      · simp only [ha0, hb0, le_rfl]
      · exact hfin.2.2.2.1 a b (by omega) (by omega)
    · exact hfin.2.2.1 a b (by omega) hab

/-! ### 2.5 Exact Signed Excitation Gradient Reconstruction (`sramSignedExcGradOne`) & Argmax (`sramArgmaxCandidate`) -/

/-- Exact integer scaled coefficient `4 * c.wordCoeff j ∈ {-4, -1, 1, 4}` for every candidate `c`. -/
noncomputable def excWordCoeffInt {n : ℕ} {isOcc : Fin n → Bool} (c : ExcitationCandidate n isOcc)
    (j : Fin c.numWords) : ℤ :=
  if c.rank = 1 then
    if 0 ≤ c.wordCoeff j then 4 else -4
  else
    if 0 ≤ c.wordCoeff j then 1 else -1

lemma excWordCoeffInt_eq {n : ℕ} {isOcc : Fin n → Bool} (c : ExcitationCandidate n isOcc)
    (j : Fin c.numWords) :
    ((excWordCoeffInt c j : ℤ) : ℝ) = 4 * c.wordCoeff j := by
  have habs := c.wordExpansion_spec.2.1 j
  unfold excWordCoeffInt
  cases c with
  | single a p ha hp =>
      have hnum : (ExcitationCandidate.single a p ha hp).numWords = 2 := by
        simp [ExcitationCandidate.numWords, ExcitationCandidate.rank]
      have hr : (ExcitationCandidate.single a p ha hp).rank = 1 := rfl
      rw [hnum] at habs
      simp only [hr, ↓reduceIte]
      by_cases hnn : 0 ≤ (ExcitationCandidate.single a p ha hp).wordCoeff j
      · rw [abs_of_nonneg hnn] at habs; rw [ite_eq_left hnn]; push_cast; linarith
      · rw [abs_of_neg (lt_of_not_ge hnn)] at habs; rw [ite_eq_right hnn]; push_cast; linarith
  | double a b p q hab hpq ha hb hp hq =>
      have hnum : (ExcitationCandidate.double a b p q hab hpq ha hb hp hq).numWords = 8 := by
        simp [ExcitationCandidate.numWords, ExcitationCandidate.rank]
      have hr : (ExcitationCandidate.double a b p q hab hpq ha hb hp hq).rank = 2 := rfl
      rw [hnum] at habs
      simp only [hr, show ¬ (2 = 1) by omega, ↓reduceIte]
      by_cases hnn : 0 ≤ (ExcitationCandidate.double a b p q hab hpq ha hb hp hq).wordCoeff j
      · rw [abs_of_nonneg hnn] at habs; rw [ite_eq_left hnn]; push_cast; linarith
      · rw [abs_of_neg (lt_of_not_ge hnn)] at habs; rw [ite_eq_right hnn]; push_cast; linarith

lemma excWordCoeffInt_natAbs_le_four {n : ℕ} {isOcc : Fin n → Bool} (c : ExcitationCandidate n isOcc)
    (j : Fin c.numWords) : (excWordCoeffInt c j).natAbs ≤ 4 := by
  unfold excWordCoeffInt; split_ifs <;> decide

/-- Zero-HOAS `SRamProg` computing ONE candidate's scaled signed excitation gradient
    `4 * signedExcGradOfWords wEst c = ∑_{j < 8} (4 * c.wordCoeff j) * wEst[idx[j]]`
    directly using `sramSignedMul` and `sramSignedAdd` over 8 slots (`0` coins, `O(W² + clog M)` bitOps)!
    Reads `(coeffS[0..7], coeffM[0..7], wordIdx[0..7])` at `cSBase, cMBase, wIdxBase`, looks up
    `(wS[wordIdx[j]], wM[wordIdx[j]])` at `wSBase, wMBase`, and writes `(rAccS, rAccM)`. -/
def sramSignedExcGradOne {R M_mem W : ℕ}
    (cSBase cMBase wIdxBase wSBase wMBase : ℕ)
    (rJ rOne rAddr rIdx rCS rCM rXS rXM rPS rPM rAccS rAccM rNS rNM rCmp : Fin R) :
    SRamProg R M_mem W :=
  SRamProg.seqList [
    .instr (.loadConst rJ (sramZero W)),
    .instr (.loadConst rOne (sramWrap W 1)),
    .instr (.loadConst rAccS (sramZero W)),
    .instr (.loadConst rAccM (sramZero W)),
    .repeatN 8 (SRamProg.seqList [
      .instr (.loadConst rAddr (sramWrap W cSBase)),
      .instr (.addMod rAddr rAddr rJ),
      .instr (.loadMem rCS rAddr),
      .instr (.loadConst rAddr (sramWrap W cMBase)),
      .instr (.addMod rAddr rAddr rJ),
      .instr (.loadMem rCM rAddr),
      .instr (.loadConst rAddr (sramWrap W wIdxBase)),
      .instr (.addMod rAddr rAddr rJ),
      .instr (.loadMem rIdx rAddr),
      .instr (.loadConst rAddr (sramWrap W wSBase)),
      .instr (.addMod rAddr rAddr rIdx),
      .instr (.loadMem rXS rAddr),
      .instr (.loadConst rAddr (sramWrap W wMBase)),
      .instr (.addMod rAddr rAddr rIdx),
      .instr (.loadMem rXM rAddr),
      sramSignedMul rCS rCM rXS rXM rPS rPM,
      sramSignedAdd rAccS rAccM rPS rPM rNS rNM rCmp,
      .instr (.mov rAccS rNS),
      .instr (.mov rAccM rNM),
      .instr (.addMod rJ rJ rOne)
    ])
  ]

lemma sramSignedExcGradOne_maxCoins {R M_mem W : ℕ}
    (cSBase cMBase wIdxBase wSBase wMBase : ℕ)
    (rJ rOne rAddr rIdx rCS rCM rXS rXM rPS rPM rAccS rAccM rNS rNM rCmp : Fin R) :
    sramMaxCoins (sramSignedExcGradOne (M_mem := M_mem) (W := W)
      cSBase cMBase wIdxBase wSBase wMBase
      rJ rOne rAddr rIdx rCS rCM rXS rXM rPS rPM rAccS rAccM rNS rNM rCmp) = 0 := by
  simp [sramSignedExcGradOne, SRamProg.seqList, sramMaxCoins, sramInstrCoins,
    sramSignedMul_maxCoins, sramSignedAdd_maxCoins]

lemma sramSignedExcGradOne_worstBitOps {R M_mem W : ℕ}
    (cSBase cMBase wIdxBase wSBase wMBase : ℕ)
    (rJ rOne rAddr rIdx rCS rCM rXS rXM rPS rPM rAccS rAccM rNS rNM rCmp : Fin R) :
    sramWorstBitOps (sramSignedExcGradOne (M_mem := M_mem) (W := W)
      cSBase cMBase wIdxBase wSBase wMBase
      rJ rOne rAddr rIdx rCS rCM rXS rXM rPS rPM rAccS rAccM rNS rNM rCmp) ≤
      128 * (sramWordWidth W) ^ 2 + 664 * sramWordWidth W + 40 * sramMemOpCost M_mem W := by
  simp only [sramSignedExcGradOne, SRamProg.seqList, sramWorstBitOps, sramInstrCost, sramAluCost]
  have hm := sramSignedMul_worstBitOps (M_mem := M_mem) (W := W) rCS rCM rXS rXM rPS rPM
  have ha := sramSignedAdd_worstBitOps (M_mem := M_mem) (W := W) rAccS rAccM rPS rPM rNS rNM rCmp
  nlinarith

private lemma sramSignedMul_reg_of_ne {R M_mem W : ℕ}
    (rSA rMA rSB rMB rDS rDM r : Fin R) (h1 : r ≠ rDS) (h2 : r ≠ rDM)
    (coins : ℕ → Bool) (st : SRamState R M_mem W) :
    (sramFinalState (sramSignedMul rSA rMA rSB rMB rDS rDM) coins st).regs r = st.regs r := by
  dsimp only [sramFinalState, sramSignedMul, SRamProg.seqList, execSRam_seq, execSRam_instr,
    execSRamInstr, SRamState.setReg, execSRam]
  split_ifs <;> simp [Function.update_of_ne h1, Function.update_of_ne h2]

private lemma sramSignedAdd_reg_of_ne {R M_mem W : ℕ}
    (rSA rMA rSB rMB rDS rDM rCmp r : Fin R) (h1 : r ≠ rDS) (h2 : r ≠ rDM) (h3 : r ≠ rCmp)
    (coins : ℕ → Bool) (st : SRamState R M_mem W) :
    (sramFinalState (sramSignedAdd rSA rMA rSB rMB rDS rDM rCmp) coins st).regs r = st.regs r := by
  dsimp only [sramFinalState, sramSignedAdd, SRamProg.seqList, execSRam_seq, execSRam_instr,
    execSRamInstr, SRamState.setReg, execSRam]
  split_ifs <;> simp [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]

/-- Exact functional specification of `sramSignedExcGradOne`: computes the EXACT 8-term signed
    integer linear combination `∑_{j < 8} coeff[j] * w[wordIdx[j]]` with ZERO rounding error! -/
theorem sramSignedExcGradOne_spec {R M_mem W : ℕ} (hW : 1 ≤ W)
    {cSBase cMBase wIdxBase wSBase wMBase numWords : ℕ}
    (hcS : cSBase + 8 ≤ M_mem) (hcM : cMBase + 8 ≤ M_mem) (hwI : wIdxBase + 8 ≤ M_mem)
    (hwS : wSBase + numWords ≤ M_mem) (hwM : wMBase + numWords ≤ M_mem)
    (hM_lt : M_mem < 2 ^ W)
    {rJ rOne rAddr rIdx rCS rCM rXS rXM rPS rPM rAccS rAccM rNS rNM rCmp : Fin R}
    (hRegs : [rJ, rOne, rAddr, rIdx, rCS, rCM, rXS, rXM, rPS, rPM, rAccS, rAccM, rNS, rNM, rCmp].Nodup)
    (coins : ℕ → Bool) (st : SRamState R M_mem W)
    (hidx_lt : ∀ j : Fin 8, (st.mem ⟨wIdxBase + j.val, by omega⟩).val < numWords)
    (hcs_bit : ∀ j : Fin 8, (st.mem ⟨cSBase + j.val, by omega⟩).val ≤ 1)
    (hws_bit : ∀ k : Fin numWords, (st.mem ⟨wSBase + k.val, by omega⟩).val ≤ 1)
    (hno_ovf : (∑ j : Fin 8,
      (st.mem ⟨cMBase + j.val, by omega⟩).val *
        (st.mem ⟨wMBase + (st.mem ⟨wIdxBase + j.val, by omega⟩).val, by
          have := hidx_lt j; omega⟩).val) < 2 ^ W) :
    let st' := sramFinalState
      (sramSignedExcGradOne cSBase cMBase wIdxBase wSBase wMBase
        rJ rOne rAddr rIdx rCS rCM rXS rXM rPS rPM rAccS rAccM rNS rNM rCmp) coins st
    sramSignedVal (st'.regs rAccS) (st'.regs rAccM) =
      ∑ j : Fin 8,
        sramSignedVal (st.mem ⟨cSBase + j.val, by omega⟩) (st.mem ⟨cMBase + j.val, by omega⟩) *
        sramSignedVal
          (st.mem ⟨wSBase + (st.mem ⟨wIdxBase + j.val, by omega⟩).val, by have := hidx_lt j; omega⟩)
          (st.mem ⟨wMBase + (st.mem ⟨wIdxBase + j.val, by omega⟩).val, by have := hidx_lt j; omega⟩) ∧
    (st'.regs rAccS).val ≤ 1 ∧
    st'.mem = st.mem ∧ st'.coinIdx = st.coinIdx := by
  have hM_pos : 0 < M_mem := by omega
  have h1lt : 1 < 2 ^ W := by
    calc 1 < 2 ^ 1 := by decide
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by omega) hW
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hRegs
  rcases hRegs with ⟨⟨hJ1, hJ2, hJ3, hJ4, hJ5, hJ6, hJ7, hJ8, hJ9, hJ10, hJ11, hJ12, hJ13, hJ14⟩,
    ⟨hO2, hO3, hO4, hO5, hO6, hO7, hO8, hO9, hO10, hO11, hO12, hO13, hO14⟩,
    ⟨hA3, hA4, hA5, hA6, hA7, hA8, hA9, hA10, hA11, hA12, hA13, hA14⟩,
    ⟨hI4, hI5, hI6, hI7, hI8, hI9, hI10, hI11, hI12, hI13, hI14⟩,
    ⟨hCS5, hCS6, hCS7, hCS8, hCS9, hCS10, hCS11, hCS12, hCS13, hCS14⟩,
    ⟨hCM6, hCM7, hCM8, hCM9, hCM10, hCM11, hCM12, hCM13, hCM14⟩,
    ⟨hXS7, hXS8, hXS9, hXS10, hXS11, hXS12, hXS13, hXS14⟩,
    ⟨hXM8, hXM9, hXM10, hXM11, hXM12, hXM13, hXM14⟩,
    ⟨hPS9, hPS10, hPS11, hPS12, hPS13, hPS14⟩,
    ⟨hPM10, hPM11, hPM12, hPM13, hPM14⟩,
    ⟨hAS11, hAS12, hAS13, hAS14⟩,
    ⟨hAM12, hAM13, hAM14⟩, ⟨hNS13, hNS14⟩, hNM14, _⟩
  let term : Fin 8 → ℤ := fun j =>
    sramSignedVal (st.mem ⟨cSBase + j.val, by omega⟩) (st.mem ⟨cMBase + j.val, by omega⟩) *
    sramSignedVal
      (st.mem ⟨wSBase + (st.mem ⟨wIdxBase + j.val, by omega⟩).val, by have := hidx_lt j; omega⟩)
      (st.mem ⟨wMBase + (st.mem ⟨wIdxBase + j.val, by omega⟩).val, by have := hidx_lt j; omega⟩)
  let magT : Fin 8 → ℕ := fun j =>
    (st.mem ⟨cMBase + j.val, by omega⟩).val *
      (st.mem ⟨wMBase + (st.mem ⟨wIdxBase + j.val, by omega⟩).val, by have := hidx_lt j; omega⟩).val
  let body : SRamProg R M_mem W := SRamProg.seqList [
    .instr (.loadConst rAddr (sramWrap W cSBase)),
    .instr (.addMod rAddr rAddr rJ),
    .instr (.loadMem rCS rAddr),
    .instr (.loadConst rAddr (sramWrap W cMBase)),
    .instr (.addMod rAddr rAddr rJ),
    .instr (.loadMem rCM rAddr),
    .instr (.loadConst rAddr (sramWrap W wIdxBase)),
    .instr (.addMod rAddr rAddr rJ),
    .instr (.loadMem rIdx rAddr),
    .instr (.loadConst rAddr (sramWrap W wSBase)),
    .instr (.addMod rAddr rAddr rIdx),
    .instr (.loadMem rXS rAddr),
    .instr (.loadConst rAddr (sramWrap W wMBase)),
    .instr (.addMod rAddr rAddr rIdx),
    .instr (.loadMem rXM rAddr),
    sramSignedMul rCS rCM rXS rXM rPS rPM,
    sramSignedAdd rAccS rAccM rPS rPM rNS rNM rCmp,
    .instr (.mov rAccS rNS),
    .instr (.mov rAccM rNM),
    .instr (.addMod rJ rJ rOne)
  ]
  have hinv : ∀ (m : ℕ) (hm : m ≤ 8) (s0 : SRamState R M_mem W),
      (s0.regs rJ).val = 0 → (s0.regs rOne).val = 1 →
      (s0.regs rAccS).val = 0 → (s0.regs rAccM).val = 0 →
      s0.mem = st.mem →
      let sm := (execSRam (.repeatN m body) coins s0).1
      (sm.regs rJ).val = m ∧ (sm.regs rOne).val = 1 ∧
      sramSignedVal (sm.regs rAccS) (sm.regs rAccM) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => j.val < m), term j ∧
      (sm.regs rAccS).val ≤ 1 ∧
      (sm.regs rAccM).val ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => j.val < m), magT j ∧
      sm.mem = st.mem ∧ sm.coinIdx = s0.coinIdx := by
    intro m
    induction m with
    | zero =>
        intro _ s0 hj ho hAS hAM hmem
        simp only [execSRam_repeatN_zero, and_true]
        refine ⟨hj, ho, ?_, by omega, by omega, hmem⟩
        simp [sramSignedVal, hAS, hAM]
    | succ m ihm =>
        intro hm s0 hj ho hAS hAM hmem
        have prev := ihm (by omega) s0 hj ho hAS hAM hmem
        set sm := (execSRam (.repeatN m body) coins s0).1
        rcases prev with ⟨hidx, hone, hval, hSbit, hMle, hmem_eq, hcoin⟩
        dsimp only
        rw [execSRam_repeatN_succ_right]
        let jm : Fin 8 := ⟨m, by omega⟩
        set widx := (st.mem ⟨wIdxBase + m, by omega⟩).val
        have hwidx_lt : widx < numWords := hidx_lt jm
        -- Split `body` into 5 indexed loads, mul phase, add phase, and trailing mov+inc phase!
        let s1a := (execSRam (SRamProg.seqList [
          .instr (.loadConst rAddr (sramWrap W cSBase)),
          .instr (.addMod rAddr rAddr rJ),
          .instr (.loadMem rCS rAddr)
        ]) coins sm).1
        let s1b := (execSRam (SRamProg.seqList [
          .instr (.loadConst rAddr (sramWrap W cMBase)),
          .instr (.addMod rAddr rAddr rJ),
          .instr (.loadMem rCM rAddr)
        ]) coins s1a).1
        let s1c := (execSRam (SRamProg.seqList [
          .instr (.loadConst rAddr (sramWrap W wIdxBase)),
          .instr (.addMod rAddr rAddr rJ),
          .instr (.loadMem rIdx rAddr)
        ]) coins s1b).1
        let s1d := (execSRam (SRamProg.seqList [
          .instr (.loadConst rAddr (sramWrap W wSBase)),
          .instr (.addMod rAddr rAddr rIdx),
          .instr (.loadMem rXS rAddr)
        ]) coins s1c).1
        let s1 := (execSRam (SRamProg.seqList [
          .instr (.loadConst rAddr (sramWrap W wMBase)),
          .instr (.addMod rAddr rAddr rIdx),
          .instr (.loadMem rXM rAddr)
        ]) coins s1d).1
        let s2 := sramFinalState (sramSignedMul rCS rCM rXS rXM rPS rPM) coins s1
        let s3 := sramFinalState (sramSignedAdd rAccS rAccM rPS rPM rNS rNM rCmp) coins s2
        let pTail : SRamProg R M_mem W := SRamProg.seqList [
          .instr (.mov rAccS rNS),
          .instr (.mov rAccM rNM),
          .instr (.addMod rJ rJ rOne)
        ]
        have hdecomp : (execSRam body coins sm).1 = (execSRam pTail coins s3).1 := rfl
        rw [hdecomp]
        have hs1a : s1a = (sm.setReg rAddr (sramWrap W (cSBase + m))).setReg rCS (st.mem ⟨cSBase + m, by omega⟩) := by
          have h := execSRam_loadIndexed hM_pos hM_lt cSBase rJ rAddr rCS hJ2 coins sm (by rw [hidx]; omega)
          simpa only [hidx, hmem_eq] using h
        have hs1a_J : (s1a.regs rJ).val = m := by
          rw [hs1a]; simp [SRamState.setReg, Function.update_of_ne hJ4, Function.update_of_ne hJ2, hidx]
        have hs1a_mem : s1a.mem = st.mem := by rw [hs1a]; exact hmem_eq
        have hs1b : s1b = (s1a.setReg rAddr (sramWrap W (cMBase + m))).setReg rCM (st.mem ⟨cMBase + m, by omega⟩) := by
          have h := execSRam_loadIndexed hM_pos hM_lt cMBase rJ rAddr rCM hJ2 coins s1a (by rw [hs1a_J]; omega)
          simpa only [hs1a_J, hs1a_mem] using h
        have hs1b_J : (s1b.regs rJ).val = m := by
          rw [hs1b]; simp [SRamState.setReg, Function.update_of_ne hJ5, Function.update_of_ne hJ2, hs1a_J]
        have hs1b_mem : s1b.mem = st.mem := by rw [hs1b]; exact hs1a_mem
        have hs1c : s1c = (s1b.setReg rAddr (sramWrap W (wIdxBase + m))).setReg rIdx (st.mem ⟨wIdxBase + m, by omega⟩) := by
          have h := execSRam_loadIndexed hM_pos hM_lt wIdxBase rJ rAddr rIdx hJ2 coins s1b (by rw [hs1b_J]; omega)
          simpa only [hs1b_J, hs1b_mem] using h
        have hs1c_Idx : (s1c.regs rIdx).val = widx := by
          rw [hs1c]; simp [SRamState.setReg, widx]
        have hs1c_mem : s1c.mem = st.mem := by rw [hs1c]; exact hs1b_mem
        have hs1d : s1d = (s1c.setReg rAddr (sramWrap W (wSBase + widx))).setReg rXS (st.mem ⟨wSBase + widx, by omega⟩) := by
          have h := execSRam_loadIndexed hM_pos hM_lt wSBase rIdx rAddr rXS hA3.symm coins s1c (by rw [hs1c_Idx]; omega)
          simpa only [hs1c_Idx, hs1c_mem] using h
        have hs1d_Idx : (s1d.regs rIdx).val = widx := by
          rw [hs1d]; simp [SRamState.setReg, Function.update_of_ne hI6, Function.update_of_ne hA3.symm, hs1c_Idx]
        have hs1d_mem : s1d.mem = st.mem := by rw [hs1d]; exact hs1c_mem
        have hs1e : s1 = (s1d.setReg rAddr (sramWrap W (wMBase + widx))).setReg rXM (st.mem ⟨wMBase + widx, by omega⟩) := by
          have h := execSRam_loadIndexed hM_pos hM_lt wMBase rIdx rAddr rXM hA3.symm coins s1d (by rw [hs1d_Idx]; omega)
          simpa only [hs1d_Idx, hs1d_mem] using h
        have hs1 : s1.regs rCS = st.mem ⟨cSBase + m, by omega⟩ ∧
            s1.regs rCM = st.mem ⟨cMBase + m, by omega⟩ ∧
            s1.regs rXS = st.mem ⟨wSBase + widx, by omega⟩ ∧
            s1.regs rXM = st.mem ⟨wMBase + widx, by omega⟩ ∧
            s1.regs rAccS = sm.regs rAccS ∧ s1.regs rAccM = sm.regs rAccM ∧
            s1.regs rJ = sm.regs rJ ∧ s1.regs rOne = sm.regs rOne ∧
            s1.mem = st.mem ∧ s1.coinIdx = sm.coinIdx := by
          rw [hs1e, hs1d, hs1c, hs1b, hs1a]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hmem_eq, rfl⟩
          · simp [SRamState.setReg, Function.update_of_ne hCS7, Function.update_of_ne hA4.symm,
              Function.update_of_ne hCS6, Function.update_of_ne hI4.symm, Function.update_of_ne hCS5]
          · simp [SRamState.setReg, Function.update_of_ne hCM7, Function.update_of_ne hA5.symm,
              Function.update_of_ne hCM6, Function.update_of_ne hI5.symm]
          · simp [SRamState.setReg, Function.update_of_ne hXS7, Function.update_of_ne hA6.symm]
          · simp [SRamState.setReg]
          · simp [SRamState.setReg, Function.update_of_ne hXM10.symm, Function.update_of_ne hA10.symm,
              Function.update_of_ne hXS10.symm, Function.update_of_ne hI10.symm,
              Function.update_of_ne hCM10.symm, Function.update_of_ne hCS10.symm]
          · simp [SRamState.setReg, Function.update_of_ne hXM11.symm, Function.update_of_ne hA11.symm,
              Function.update_of_ne hXS11.symm, Function.update_of_ne hI11.symm,
              Function.update_of_ne hCM11.symm, Function.update_of_ne hCS11.symm]
          · simp [SRamState.setReg, Function.update_of_ne hJ7, Function.update_of_ne hJ2,
              Function.update_of_ne hJ6, Function.update_of_ne hJ3,
              Function.update_of_ne hJ5, Function.update_of_ne hJ4]
          · simp [SRamState.setReg, Function.update_of_ne hO7, Function.update_of_ne hO2,
              Function.update_of_ne hO6, Function.update_of_ne hO3,
              Function.update_of_ne hO5, Function.update_of_ne hO4]
        have hfilt_succ :
            Finset.univ.filter (fun j : Fin 8 => j.val < m + 1) =
            insert jm (Finset.univ.filter (fun j : Fin 8 => j.val < m)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, jm]
          omega
        have hjm_not : jm ∉ Finset.univ.filter (fun j : Fin 8 => j.val < m) := by simp [jm]
        have hsum_mag_succ :
            (∑ j ∈ Finset.univ.filter (fun j : Fin 8 => j.val < m + 1), magT j) =
            (∑ j ∈ Finset.univ.filter (fun j : Fin 8 => j.val < m), magT j) + magT jm := by
          rw [hfilt_succ, Finset.sum_insert hjm_not, add_comm]
        have hsum_mag_lt :
            (∑ j ∈ Finset.univ.filter (fun j : Fin 8 => j.val < m + 1), magT j) < 2 ^ W :=
          lt_of_le_of_lt (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _) hno_ovf
        have hmul_lt : (s1.regs rCM).val * (s1.regs rXM).val < 2 ^ W := by
          rw [hs1.2.1, hs1.2.2.2.1]
          have : magT jm ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => j.val < m + 1), magT j := by
            rw [hsum_mag_succ]; exact Nat.le_add_left _ _
          exact lt_of_le_of_lt this hsum_mag_lt
        have hmul_spec := sramSignedMul_spec hW hPS9 hCS9.symm hXS9.symm coins s1
          (by rw [hs1.1]; exact hcs_bit jm) (by rw [hs1.2.2.1]; exact hws_bit ⟨widx, hwidx_lt⟩) hmul_lt
        have hs2_pres : s2.regs rAccS = sm.regs rAccS ∧ s2.regs rAccM = sm.regs rAccM ∧
            s2.regs rJ = sm.regs rJ ∧ s2.regs rOne = sm.regs rOne ∧
            (s2.regs rPM).val = magT jm := by
          refine ⟨(sramSignedMul_reg_of_ne _ _ _ _ _ _ rAccS hPS10.symm hPM10.symm coins s1).trans hs1.2.2.2.2.1,
            (sramSignedMul_reg_of_ne _ _ _ _ _ _ rAccM hPS11.symm hPM11.symm coins s1).trans hs1.2.2.2.2.2.1,
            (sramSignedMul_reg_of_ne _ _ _ _ _ _ rJ hJ8 hJ9 coins s1).trans hs1.2.2.2.2.2.2.1,
            (sramSignedMul_reg_of_ne _ _ _ _ _ _ rOne hO8 hO9 coins s1).trans hs1.2.2.2.2.2.2.2.1, ?_⟩
          have habs_val : (s2.regs rPM).val = (sramSignedVal (s2.regs rPS) (s2.regs rPM)).natAbs := by
            unfold sramSignedVal; split_ifs <;> simp
          have h1 : (sramSignedVal (s1.regs rCS) (s1.regs rCM)).natAbs = (st.mem ⟨cMBase + m, by omega⟩).val := by
            rw [hs1.2.1]; unfold sramSignedVal; split_ifs <;> simp
          have h2 : (sramSignedVal (s1.regs rXS) (s1.regs rXM)).natAbs = (st.mem ⟨wMBase + widx, by omega⟩).val := by
            rw [hs1.2.2.2.1]; unfold sramSignedVal; split_ifs <;> simp
          rw [habs_val, hmul_spec.1, Int.natAbs_mul, h1, h2]
        have hadd_lt : (s2.regs rAccM).val + (s2.regs rPM).val < 2 ^ W := by
          rw [hs2_pres.2.1, hs2_pres.2.2.2.2]; omega
        have hadd_spec := sramSignedAdd_spec hW hAS14.symm hAM14.symm hPS14.symm hPM14.symm
          hNS13 hAS12.symm hAM12.symm hPS12.symm hPM12.symm hAS13.symm hAM13.symm hPS13.symm hPM13.symm
          coins s2 (by rw [hs2_pres.1]; exact hSbit) hmul_spec.2.1 hadd_lt
        have hs3_pres : s3.regs rJ = sm.regs rJ ∧ s3.regs rOne = sm.regs rOne ∧
            (s3.regs rNM).val ≤ (sm.regs rAccM).val + magT jm := by
          have hJ_pres : s3.regs rJ = sm.regs rJ :=
            (sramSignedAdd_reg_of_ne _ _ _ _ _ _ _ rJ hJ12 hJ13 hJ14 coins s2).trans hs2_pres.2.2.1
          have hO_pres : s3.regs rOne = sm.regs rOne :=
            (sramSignedAdd_reg_of_ne _ _ _ _ _ _ _ rOne hO12 hO13 hO14 coins s2).trans hs2_pres.2.2.2.1
          have hNM_le : (s3.regs rNM).val ≤ (sm.regs rAccM).val + magT jm := by
            have habs_val : (s3.regs rNM).val = (sramSignedVal (s3.regs rNS) (s3.regs rNM)).natAbs := by
              unfold sramSignedVal; split_ifs <;> simp
            have h1 : (sramSignedVal (s2.regs rAccS) (s2.regs rAccM)).natAbs = (sm.regs rAccM).val := by
              rw [hs2_pres.1, hs2_pres.2.1]; unfold sramSignedVal; split_ifs <;> simp
            have h2 : (sramSignedVal (s2.regs rPS) (s2.regs rPM)).natAbs = magT jm := by
              rw [← hs2_pres.2.2.2.2]; unfold sramSignedVal; split_ifs <;> simp
            rw [habs_val, hadd_spec.1]
            exact (Int.natAbs_add_le _ _).trans (by rw [h1, h2])
          exact ⟨hJ_pres, hO_pres, hNM_le⟩
        have hm1_ltW : m + 1 < 2 ^ W := by omega
        have h3m : s3.mem = st.mem :=
          hadd_spec.2.2.1.trans (hmul_spec.2.2.1.trans hs1.2.2.2.2.2.2.2.2.1)
        have h3c : s3.coinIdx = sm.coinIdx :=
          hadd_spec.2.2.2.trans (hmul_spec.2.2.2.trans hs1.2.2.2.2.2.2.2.2.2)
        have htail :
            (execSRam pTail coins s3).1.regs rJ = sramWrap W (m + 1) ∧
            (execSRam pTail coins s3).1.regs rOne = sm.regs rOne ∧
            (execSRam pTail coins s3).1.regs rAccS = s3.regs rNS ∧
            (execSRam pTail coins s3).1.regs rAccM = s3.regs rNM ∧
            (execSRam pTail coins s3).1.mem = st.mem ∧
            (execSRam pTail coins s3).1.coinIdx = sm.coinIdx := by
          simp only [pTail, SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr,
            SRamState.setReg, Function.update_self,
            Function.update_of_ne hJ1.symm, Function.update_of_ne hJ10, Function.update_of_ne hJ10.symm,
            Function.update_of_ne hJ11, Function.update_of_ne hJ11.symm,
            Function.update_of_ne hO10, Function.update_of_ne hO11,
            Function.update_of_ne hAS11, Function.update_of_ne hAS13.symm,
            hs3_pres.1, hs3_pres.2.1, hidx, hone, h3m, h3c, and_self]
        rcases htail with ⟨hrJ, hrO, hrAS, hrAM, hme, hcn⟩
        refine ⟨by rw [hrJ, sramWrap_val_of_lt hm1_ltW], by rw [hrO, hone], ?_,
          by rw [hrAS]; exact hadd_spec.2.1, by rw [hrAM, hsum_mag_succ]; exact hs3_pres.2.2.trans (by omega),
          hme, hcn.trans hcoin⟩
        rw [hrAS, hrAM, hadd_spec.1, hs2_pres.1, hs2_pres.2.1, hval, hmul_spec.1,
          hs1.1, hs1.2.1, hs1.2.2.1, hs1.2.2.2.1, hfilt_succ, Finset.sum_insert hjm_not, add_comm]
  let s0 := (execSRam (SRamProg.seqList [
    .instr (.loadConst rJ (sramZero W)),
    .instr (.loadConst rOne (sramWrap W 1)),
    .instr (.loadConst rAccS (sramZero W)),
    .instr (.loadConst rAccM (sramZero W))
  ]) coins st).1
  have hsplit : sramFinalState
      (sramSignedExcGradOne cSBase cMBase wIdxBase wSBase wMBase
        rJ rOne rAddr rIdx rCS rCM rXS rXM rPS rPM rAccS rAccM rNS rNM rCmp) coins st =
      (execSRam (.repeatN 8 body) coins s0).1 := rfl
  rw [hsplit]
  have hW0 : 0 < W := by omega
  have hs0 : (s0.regs rJ).val = 0 ∧ (s0.regs rOne).val = 1 ∧
      (s0.regs rAccS).val = 0 ∧ (s0.regs rAccM).val = 0 ∧
      s0.mem = st.mem ∧ s0.coinIdx = st.coinIdx := by
    simp [s0, SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr, SRamState.setReg, hW0,
      Function.update_of_ne hJ1, Function.update_of_ne hJ10, Function.update_of_ne hJ11,
      Function.update_of_ne hO10, Function.update_of_ne hO11, Function.update_of_ne hAS11]
  have hres := hinv 8 le_rfl s0 hs0.1 hs0.2.1 hs0.2.2.1 hs0.2.2.2.1 hs0.2.2.2.2.1
  have hall : Finset.univ.filter (fun j : Fin 8 => j.val < 8) = Finset.univ := by
    ext j; simp
  refine ⟨?_, hres.2.2.2.1, hres.2.2.2.2.2.1, hres.2.2.2.2.2.2.trans hs0.2.2.2.2.2⟩
  rw [hres.2.2.1, hall]

/-- Zero-HOAS `SRamProg` selecting the exact argmax candidate index over `C ≥ 1` candidate
    magnitudes stored at `mem[magBase .. magBase + C - 1]`: writes `bestIdx ∈ Fin C` into `rBestIdx`
    and `bestMag` into `rBestMag` (`0` coins, `O(C * (clog M + W))` bitOps)! -/
def sramArgmaxCandidate {R M_mem W : ℕ} (C magBase : ℕ)
    (rBestIdx rBestMag rI rAddr rVal rCmp rOne : Fin R) : SRamProg R M_mem W :=
  SRamProg.seqList [
    .instr (.loadConst rOne (sramWrap W 1)),
    .instr (.loadConst rBestIdx (sramZero W)),
    .instr (.loadConst rAddr (sramWrap W magBase)),
    .instr (.loadMem rBestMag rAddr),
    .instr (.loadConst rI (sramZero W)),
    .repeatN C (SRamProg.seqList [
      .instr (.loadConst rAddr (sramWrap W magBase)),
      .instr (.addMod rAddr rAddr rI),
      .instr (.loadMem rVal rAddr),
      .instr (.cmpLt rCmp rBestMag rVal),
      .ifNz rCmp
        (.seq (.instr (.mov rBestMag rVal)) (.instr (.mov rBestIdx rI)))
        .nop,
      .instr (.addMod rI rI rOne)
    ])
  ]

lemma sramArgmaxCandidate_maxCoins {R M_mem W : ℕ} (C magBase : ℕ)
    (rBestIdx rBestMag rI rAddr rVal rCmp rOne : Fin R) :
    sramMaxCoins (sramArgmaxCandidate (M_mem := M_mem) (W := W) C magBase
      rBestIdx rBestMag rI rAddr rVal rCmp rOne) = 0 := by
  simp [sramArgmaxCandidate, SRamProg.seqList, sramMaxCoins, sramInstrCoins]

lemma sramArgmaxCandidate_worstBitOps {R M_mem W : ℕ} (C magBase : ℕ)
    (rBestIdx rBestMag rI rAddr rVal rCmp rOne : Fin R) :
    sramWorstBitOps (sramArgmaxCandidate (M_mem := M_mem) (W := W) C magBase
      rBestIdx rBestMag rI rAddr rVal rCmp rOne) ≤
      (25 * C + 16) * sramWordWidth W + (C + 1) * sramMemOpCost M_mem W := by
  simp only [sramArgmaxCandidate, SRamProg.seqList, sramWorstBitOps, sramInstrCost,
    sramAluCost, max_eq_left (Nat.zero_le _)]
  nlinarith

/-- Exact functional specification of `sramArgmaxCandidate`: finds `bestIdx < C` attaining the
    exact maximum magnitude `∀ j : Fin C, mag[j] ≤ mag[bestIdx]` (breaking ties in favor of the
    FIRST maximal index, matching `argmaxCandidate`)! -/
theorem sramArgmaxCandidate_spec {R M_mem W : ℕ} (hW : 1 ≤ W)
    {C magBase : ℕ} (hC : 1 ≤ C) (hfit : magBase + C ≤ M_mem) (hM_lt : M_mem < 2 ^ W)
    {rBestIdx rBestMag rI rAddr rVal rCmp rOne : Fin R}
    (hRegs : [rBestIdx, rBestMag, rI, rAddr, rVal, rCmp, rOne].Nodup)
    (coins : ℕ → Bool) (st : SRamState R M_mem W) :
    let st' := sramFinalState
      (sramArgmaxCandidate C magBase rBestIdx rBestMag rI rAddr rVal rCmp rOne) coins st
    ∃ hbest : (st'.regs rBestIdx).val < C,
      (st'.regs rBestMag).val = (st.mem ⟨magBase + (st'.regs rBestIdx).val, by omega⟩).val ∧
      (∀ j : Fin C, (st.mem ⟨magBase + j.val, by omega⟩).val ≤
        (st.mem ⟨magBase + (st'.regs rBestIdx).val, by omega⟩).val) ∧
      st'.mem = st.mem ∧ st'.coinIdx = st.coinIdx := by
  have hM_pos : 0 < M_mem := by omega
  have hW0 : 0 < W := by omega
  have h1lt : 1 < 2 ^ W := by
    calc 1 < 2 ^ 1 := by decide
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by omega) hW
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hRegs
  rcases hRegs with ⟨⟨hB_M, hB_I, hB_A, hB_V, hB_C, hB_O⟩,
    ⟨hM_I, hM_A, hM_V, hM_C, hM_O⟩,
    ⟨hI_A, hI_V, hI_C, hI_O⟩, ⟨hA_V, hA_C, hA_O⟩, ⟨hV_C, hV_O⟩, hC_O, _⟩
  let body : SRamProg R M_mem W := SRamProg.seqList [
    .instr (.loadConst rAddr (sramWrap W magBase)),
    .instr (.addMod rAddr rAddr rI),
    .instr (.loadMem rVal rAddr),
    .instr (.cmpLt rCmp rBestMag rVal),
    .ifNz rCmp (.seq (.instr (.mov rBestMag rVal)) (.instr (.mov rBestIdx rI))) .nop,
    .instr (.addMod rI rI rOne)
  ]
  have hinv : ∀ (m : ℕ) (hm : m ≤ C) (s0 : SRamState R M_mem W),
      (s0.regs rI).val = 0 → (s0.regs rOne).val = 1 →
      (s0.regs rBestIdx).val = 0 →
      (s0.regs rBestMag).val = (st.readMemNat magBase).val →
      s0.mem = st.mem →
      let sm := (execSRam (.repeatN m body) coins s0).1
      (sm.regs rI).val = m ∧ (sm.regs rOne).val = 1 ∧
      (sm.regs rBestIdx).val < C ∧
      (sm.regs rBestMag).val = (st.readMemNat (magBase + (sm.regs rBestIdx).val)).val ∧
      (∀ (j : ℕ) (hj : j < m),
        (st.mem ⟨magBase + j, by omega⟩).val ≤ (sm.regs rBestMag).val) ∧
      sm.mem = st.mem ∧ sm.coinIdx = s0.coinIdx := by
    intro m
    induction m with
    | zero =>
        intro _ s0 hi ho hb hbm hmem
        simp only [execSRam_repeatN_zero, and_true]
        exact ⟨hi, ho, by omega, by simpa [hb] using hbm, fun j hj => by omega, hmem⟩
    | succ m ihm =>
        intro hm s0 hi ho hb hbm hmem
        have prev := ihm (by omega) s0 hi ho hb hbm hmem
        set sm := (execSRam (.repeatN m body) coins s0).1
        rcases prev with ⟨hidx, hone, hbest_lt, hbest_val, hdom, hmem_eq, hcoin⟩
        dsimp only
        rw [execSRam_repeatN_succ_right]
        have hmm_ltM : magBase + m < M_mem := by omega
        have hm1_ltW : m + 1 < 2 ^ W := by omega
        have hcmp_lt : (if (sm.regs rBestMag).val < (st.mem ⟨magBase + m, hmm_ltM⟩).val
            then 1 else 0) < 2 ^ W := by split_ifs <;> omega
        let s1 := (execSRam (SRamProg.seqList [
          .instr (.loadConst rAddr (sramWrap W magBase)),
          .instr (.addMod rAddr rAddr rI),
          .instr (.loadMem rVal rAddr)
        ]) coins sm).1
        have hs1 : s1 = (sm.setReg rAddr (sramWrap W (magBase + m))).setReg rVal (st.mem ⟨magBase + m, hmm_ltM⟩) := by
          have h := execSRam_loadIndexed hM_pos hM_lt magBase rI rAddr rVal hI_A coins sm (by rw [hidx]; exact hmm_ltM)
          simpa only [hidx, hmem_eq] using h
        have hs1_V : s1.regs rVal = st.mem ⟨magBase + m, hmm_ltM⟩ := by rw [hs1]; simp [SRamState.setReg]
        have hs1_BM : s1.regs rBestMag = sm.regs rBestMag := by
          rw [hs1]; simp [SRamState.setReg, Function.update_of_ne hM_V, Function.update_of_ne hM_A]
        have hs1_BI : s1.regs rBestIdx = sm.regs rBestIdx := by
          rw [hs1]; simp [SRamState.setReg, Function.update_of_ne hB_V, Function.update_of_ne hB_A]
        have hs1_I : s1.regs rI = sm.regs rI := by
          rw [hs1]; simp [SRamState.setReg, Function.update_of_ne hI_V, Function.update_of_ne hI_A]
        have hs1_O : s1.regs rOne = sm.regs rOne := by
          rw [hs1]; simp [SRamState.setReg, Function.update_of_ne hV_O.symm, Function.update_of_ne hA_O.symm]
        have hs1_mem : s1.mem = st.mem := by rw [hs1]; exact hmem_eq
        have hs1_coin : s1.coinIdx = sm.coinIdx := by rw [hs1]; rfl
        let s2 := execSRamInstr (.cmpLt rCmp rBestMag rVal) coins s1
        let pUpd : SRamProg R M_mem W := .seq (.instr (.mov rBestMag rVal)) (.instr (.mov rBestIdx rI))
        have hstep_eq : (execSRam body coins sm).1 =
            execSRamInstr (.addMod rI rI rOne) coins (execSRam (.ifNz rCmp pUpd .nop) coins s2).1 := rfl
        rw [hstep_eq]
        have hs2_C : s2.regs rCmp = sramWrap W
            (if (sm.regs rBestMag).val < (st.mem ⟨magBase + m, hmm_ltM⟩).val then 1 else 0) := by
          simp [s2, execSRamInstr, SRamState.setReg, hs1_BM, hs1_V]
        have hs2_V : s2.regs rVal = st.mem ⟨magBase + m, hmm_ltM⟩ := by
          simp [s2, execSRamInstr, SRamState.setReg, Function.update_of_ne hV_C, hs1_V]
        have hs2_BM : s2.regs rBestMag = sm.regs rBestMag := by
          simp [s2, execSRamInstr, SRamState.setReg, Function.update_of_ne hM_C, hs1_BM]
        have hs2_BI : s2.regs rBestIdx = sm.regs rBestIdx := by
          simp [s2, execSRamInstr, SRamState.setReg, Function.update_of_ne hB_C, hs1_BI]
        have hs2_I : s2.regs rI = sm.regs rI := by
          simp [s2, execSRamInstr, SRamState.setReg, Function.update_of_ne hI_C, hs1_I]
        have hs2_O : s2.regs rOne = sm.regs rOne := by
          simp [s2, execSRamInstr, SRamState.setReg, Function.update_of_ne hC_O.symm, hs1_O]
        have hs2_mem : s2.mem = st.mem := hs1_mem
        have hs2_coin : s2.coinIdx = sm.coinIdx := hs1_coin
        by_cases hlt : (sm.regs rBestMag).val < (st.mem ⟨magBase + m, hmm_ltM⟩).val
        · have hcmp1 : (s2.regs rCmp).val = 1 := by
            rw [hs2_C, ite_eq_left hlt, sramWrap_val_of_lt h1lt]
          have hif : (execSRam (.ifNz rCmp pUpd .nop) coins s2).1 = (execSRam pUpd coins s2).1 := by
            dsimp only [execSRam]; rw [hcmp1]; simp
          have hread_m : (st.readMemNat (magBase + m)).val = (st.mem ⟨magBase + m, hmm_ltM⟩).val := by
            simp [SRamState.readMemNat, hM_pos, Nat.mod_eq_of_lt hmm_ltM]
          rw [hif]
          simp only [pUpd, execSRam_seq, execSRam_instr, execSRamInstr, SRamState.setReg,
            Function.update_self, Function.update_of_ne hB_M.symm, Function.update_of_ne hB_I,
            Function.update_of_ne hB_I.symm, Function.update_of_ne hB_O.symm,
            Function.update_of_ne hM_I, Function.update_of_ne hM_I.symm, Function.update_of_ne hM_O.symm,
            Function.update_of_ne hI_O.symm, hs2_V, hs2_I, hs2_O, hs2_mem, hs2_coin,
            hidx, hone, sramWrap_val_of_lt hm1_ltW, hread_m]
          refine ⟨trivial, trivial, by omega, trivial, fun j hj => ?_, trivial, hcoin⟩
          by_cases hjm : j = m
          · subst hjm; exact le_rfl
          · exact (hdom j (by omega)).trans (le_of_lt hlt)
        · have hcmp0 : (s2.regs rCmp).val = 0 := by
            rw [hs2_C, ite_eq_right hlt]; simp
          have hif : (execSRam (.ifNz rCmp pUpd .nop) coins s2).1 = s2 := by
            dsimp only [execSRam]; rw [hcmp0]; simp
          rw [hif]
          simp only [execSRamInstr, SRamState.setReg, Function.update_self,
            Function.update_of_ne hI_O.symm, Function.update_of_ne hB_I, Function.update_of_ne hM_I,
            hs2_I, hs2_O, hs2_BI, hs2_BM, hs2_mem, hs2_coin, hidx, hone, sramWrap_val_of_lt hm1_ltW]
          refine ⟨trivial, trivial, hbest_lt, hbest_val, fun j hj => ?_, trivial, hcoin⟩
          by_cases hjm : j = m
          · subst hjm; exact Nat.le_of_not_lt hlt
          · exact hdom j (by omega)
  let s0 := (execSRam (SRamProg.seqList [
    .instr (.loadConst rOne (sramWrap W 1)),
    .instr (.loadConst rBestIdx (sramZero W)),
    .instr (.loadConst rAddr (sramWrap W magBase)),
    .instr (.loadMem rBestMag rAddr),
    .instr (.loadConst rI (sramZero W))
  ]) coins st).1
  have hmb_ltM : magBase < M_mem := by omega
  have hmb_ltW : magBase < 2 ^ W := lt_trans hmb_ltM hM_lt
  have hs0 : (s0.regs rI).val = 0 ∧ (s0.regs rOne).val = 1 ∧ (s0.regs rBestIdx).val = 0 ∧
      (s0.regs rBestMag).val = (st.readMemNat magBase).val ∧
      s0.mem = st.mem ∧ s0.coinIdx = st.coinIdx := by
    simp [s0, SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr,
      SRamState.setReg, SRamState.readMemNat, hM_pos, hW0,
      Function.update_of_ne hB_M, Function.update_of_ne hB_I, Function.update_of_ne hB_A,
      Function.update_of_ne hB_O.symm, Function.update_of_ne hM_I,
      Function.update_of_ne hM_O.symm, Function.update_of_ne hI_O.symm,
      Function.update_of_ne hA_O.symm, Nat.mod_eq_of_lt hmb_ltW]
  have hsplit : sramFinalState
      (sramArgmaxCandidate C magBase rBestIdx rBestMag rI rAddr rVal rCmp rOne) coins st =
      (execSRam (.repeatN C body) coins s0).1 := rfl
  rcases hinv C le_rfl s0 hs0.1 hs0.2.1 hs0.2.2.1 hs0.2.2.2.1 hs0.2.2.2.2.1 with
    ⟨_, _, hbest, hbm, hdom, hmem_e, hcn⟩
  have hbest' : ((sramFinalState
      (sramArgmaxCandidate C magBase rBestIdx rBestMag rI rAddr rVal rCmp rOne) coins st).regs rBestIdx).val < C := by
    rw [hsplit]; exact hbest
  have hbm' : ((sramFinalState
      (sramArgmaxCandidate C magBase rBestIdx rBestMag rI rAddr rVal rCmp rOne) coins st).regs rBestMag).val =
      (st.mem ⟨magBase + ((sramFinalState
        (sramArgmaxCandidate C magBase rBestIdx rBestMag rI rAddr rVal rCmp rOne) coins st).regs rBestIdx).val,
        by omega⟩).val := by
    have hltM : magBase + ((execSRam (.repeatN C body) coins s0).1.regs rBestIdx).val < M_mem := by omega
    have hread : (st.readMemNat (magBase + ((execSRam (.repeatN C body) coins s0).1.regs rBestIdx).val)).val =
        (st.mem ⟨magBase + ((execSRam (.repeatN C body) coins s0).1.regs rBestIdx).val, hltM⟩).val := by
      simp [SRamState.readMemNat, hM_pos, Nat.mod_eq_of_lt hltM]
    simpa only [hsplit, hread] using hbm
  refine ⟨hbest', hbm', fun j => ?_, (congrArg SRamState.mem hsplit).trans hmem_e,
    (congrArg SRamState.coinIdx hsplit).trans (hcn.trans hs0.2.2.2.2.2)⟩
  rw [← hbm', hsplit]
  exact hdom j.val j.isLt

/-! ### 2.6 Zero-HOAS `SRamProg` Fisher-Yates Tuple Sampler (`sramFisherYatesDraw`) -/

/-- Zero-HOAS `SRamProg` drawing a complete `FisherYatesTuple m` by running `m` sequential
    `sramBuildAndSampleCDF` draws (on pre-loaded dyadic uniform weights of size `m - k` at
    `wBase + k * m`, writing `j_k ∈ Fin (m - k)` into `mem[outBase + k]`).
    Consumes exact `m * pBits` fair coins and `O(m² * (clog M + W) + m * pBits * W)` bitOps! -/
def sramFisherYatesDraw {R M_mem W : ℕ} (m wBase cBase outBase pBits : ℕ)
    (rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp : Fin R) : SRamProg R M_mem W :=
  SRamProg.seqList ((List.finRange m).map fun k : Fin m =>
    SRamProg.seqList [
      sramBuildAndSampleCDF (m - k.val) (wBase + k.val * m) cBase pBits
        rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp,
      .instr (.loadConst rAddr (sramWrap W (outBase + k.val))),
      .instr (.storeMem rAddr rLo)
    ])

lemma sramFisherYatesDraw_maxCoins {R M_mem W : ℕ} (m wBase cBase outBase pBits : ℕ)
    (rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp : Fin R) :
    sramMaxCoins (sramFisherYatesDraw (M_mem := M_mem) (W := W) m wBase cBase outBase pBits
      rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp) = m * pBits := by
  unfold sramFisherYatesDraw
  rw [SRamProg.seqList_maxCoins, List.map_map]
  have hconst : ∀ k ∈ List.finRange m,
      (sramMaxCoins ∘ fun k : Fin m =>
        SRamProg.seqList [
          sramBuildAndSampleCDF (M_mem := M_mem) (W := W) (m - k.val) (wBase + k.val * m) cBase pBits
            rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp,
          .instr (.loadConst rAddr (sramWrap W (outBase + k.val))),
          .instr (.storeMem rAddr rLo)
        ]) k = pBits := fun k _ => by
    simp [SRamProg.seqList, sramMaxCoins, sramInstrCoins, sramBuildAndSampleCDF_maxCoins]
  have hmap : (List.finRange m).map (sramMaxCoins ∘ fun k : Fin m =>
      SRamProg.seqList [
        sramBuildAndSampleCDF (M_mem := M_mem) (W := W) (m - k.val) (wBase + k.val * m) cBase pBits
          rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp,
        .instr (.loadConst rAddr (sramWrap W (outBase + k.val))),
        .instr (.storeMem rAddr rLo)
      ]) = List.replicate m pBits :=
    List.eq_replicate_iff.mpr ⟨by simp, fun x hx => by
      rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
      exact hconst k hk⟩
  rw [hmap, List.sum_replicate, smul_eq_mul]

lemma sramFisherYatesDraw_worstBitOps {R M_mem W : ℕ} (m wBase cBase outBase pBits : ℕ)
    (rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp : Fin R) :
    sramWorstBitOps (sramFisherYatesDraw (M_mem := M_mem) (W := W) m wBase cBase outBase pBits
      rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp) ≤
      m * ((24 * m + 25 * Nat.clog 2 (max 2 m) + 8 * pBits + 36) * sramWordWidth W +
        (2 * m + Nat.clog 2 (max 2 m) + 2) * sramMemOpCost M_mem W + pBits) := by
  unfold sramFisherYatesDraw
  rw [SRamProg.seqList_worstBitOps, List.map_map]
  have hle : ∀ x ∈ (List.finRange m).map (sramWorstBitOps (M_mem := M_mem) (W := W) ∘ fun k : Fin m =>
      SRamProg.seqList [
        sramBuildAndSampleCDF (M_mem := M_mem) (W := W) (m - k.val) (wBase + k.val * m) cBase pBits
          rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp,
        .instr (.loadConst rAddr (sramWrap W (outBase + k.val))),
        .instr (.storeMem rAddr rLo)
      ]),
      x ≤ (24 * m + 25 * Nat.clog 2 (max 2 m) + 8 * pBits + 36) * sramWordWidth W +
        (2 * m + Nat.clog 2 (max 2 m) + 2) * sramMemOpCost M_mem W + pBits := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨k, _, rfl⟩
    simp only [Function.comp_apply, SRamProg.seqList, sramWorstBitOps, sramInstrCost, sramAluCost]
    have h1 := sramBuildAndSampleCDF_worstBitOps_le (M_mem := M_mem) (W := W)
      (m - k.val) (wBase + k.val * m) cBase pBits
      rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp
    have hsub : m - k.val ≤ m := Nat.sub_le m k.val
    have hclog : Nat.clog 2 (max 2 (m - k.val)) ≤ Nat.clog 2 (max 2 m) :=
      Nat.clog_mono_right 2 (max_le_max_left 2 hsub)
    nlinarith [sramWordWidth_pos W, sramMemOpCost_ge_two M_mem W]
  refine (List.sum_le_length_nsmul _ _ hle).trans_eq ?_
  simp

/-! ### 2.7 Exact Fixed-Point Quantization Slack for Signed Gradients & Argmax -/

/-- Quantize any real number `x : ℝ` to a `P`-bit fixed-point integer `⌊x * 2^P⌋`. -/
noncomputable def fpQuantInt (P : ℕ) (x : ℝ) : ℤ :=
  Int.floor (x * (2 : ℝ) ^ P)

/-- Reconstructed real value `fpQuantInt P x / 2^P` has exact error `< 2^{-P}`! -/
lemma fpQuantInt_err_le (P : ℕ) (x : ℝ) :
    |((fpQuantInt P x : ℤ) : ℝ) / (2 : ℝ) ^ P - x| ≤ (2 : ℝ) ^ (-(P : ℝ)) := by
  have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ P := pow_pos zero_lt_two P
  have hfl : ((fpQuantInt P x : ℤ) : ℝ) ≤ x * (2 : ℝ) ^ P := Int.floor_le _
  have hlt : x * (2 : ℝ) ^ P < ((fpQuantInt P x : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  have hsub : ((fpQuantInt P x : ℤ) : ℝ) / (2 : ℝ) ^ P - x =
      (((fpQuantInt P x : ℤ) : ℝ) - x * (2 : ℝ) ^ P) / (2 : ℝ) ^ P := by
    field_simp [h2p_pos.ne']
  rw [hsub, abs_div, abs_of_pos h2p_pos, Real.rpow_neg zero_le_two, Real.rpow_natCast, ← one_div]
  apply div_le_div_of_nonneg_right _ h2p_pos.le
  rw [abs_le]
  constructor <;> linarith

/-- **Exact Fixed-Point Word-to-Excitation Transfer (`fixedPoint_signedExcGrad_err_le`):**
    If every Majorana word gradient is estimated within `ε / 8` by `wReal T`, and we quantize
    each `wReal T` to a `P`-bit signed integer `wInt T = fpQuantInt P (wReal T)` with
    `2^{-P} ≤ ε / 8`, then the EXACT integer computation
    `gInt c = ∑_{j < c.numWords} excWordCoeffInt c j * wInt (c.wordSupp j)`
    (realized with ZERO error by `sramSignedExcGradOne`!) satisfies:
    1. `|gInt c / (4 * 2^P) - c.grad H ρ| ≤ ε / 2` for EVERY candidate `c`, AND
    2. ANY `cBest` maximizing `|gInt c|` (realized with ZERO error by `sramArgmaxCandidate`!)
       is `ε`-optimal: `∀ c, |c.grad H ρ| ≤ |cBest.grad H ρ| + ε`! -/
theorem fixedPoint_signedExcGrad_err_le {n P : ℕ} {isOcc : Fin n → Bool}
    (H : FermionicObjective n) (ρ : MState (QubitVec n))
    (wReal : Finset (Fin (2 * n)) → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hP : (2 : ℝ) ^ (-(P : ℝ)) ≤ ε / 8)
    (hwords : ∀ T : Finset (Fin (2 * n)), (T.card = 2 ∨ T.card = 4) →
      |wReal T - gradVal H.mat ρ (majoranaWordHerm n T)| ≤ ε / 8) :
    let wQuant : Finset (Fin (2 * n)) → ℝ := fun T => ((fpQuantInt P (wReal T) : ℤ) : ℝ) / (2 : ℝ) ^ P
    let gInt : ExcitationCandidate n isOcc → ℤ := fun c =>
      ∑ j : Fin c.numWords, excWordCoeffInt c j * fpQuantInt P (wReal (c.wordSupp j))
    (∀ c : ExcitationCandidate n isOcc,
      ((gInt c : ℤ) : ℝ) / (4 * (2 : ℝ) ^ P) = signedExcGradOfWords wQuant c) ∧
    (∀ c : ExcitationCandidate n isOcc,
      |((gInt c : ℤ) : ℝ) / (4 * (2 : ℝ) ^ P) - c.grad H ρ| ≤ ε / 2) ∧
    (∀ cBest : ExcitationCandidate n isOcc,
      (∀ c : ExcitationCandidate n isOcc, (gInt c).natAbs ≤ (gInt cBest).natAbs) →
      ∀ c : ExcitationCandidate n isOcc, |c.grad H ρ| ≤ |cBest.grad H ρ| + ε) := by
  intro wQuant gInt
  have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ P := pow_pos zero_lt_two P
  have hgEq : ∀ c : ExcitationCandidate n isOcc,
      ((gInt c : ℤ) : ℝ) / (4 * (2 : ℝ) ^ P) = signedExcGradOfWords wQuant c := by
    intro c
    dsimp only [gInt, signedExcGradOfWords, wQuant]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [excWordCoeffInt_eq c j]
    field_simp [h2p_pos.ne']
  have hq_err : ∀ T : Finset (Fin (2 * n)), (T.card = 2 ∨ T.card = 4) →
      |wQuant T - gradVal H.mat ρ (majoranaWordHerm n T)| ≤ ε / 4 := by
    intro T hT
    have h1 := fpQuantInt_err_le P (wReal T)
    have h2 := hwords T hT
    have htri := abs_add_le (wQuant T - wReal T) (wReal T - gradVal H.mat ρ (majoranaWordHerm n T))
    have hcancel : (wQuant T - wReal T) + (wReal T - gradVal H.mat ρ (majoranaWordHerm n T)) =
        wQuant T - gradVal H.mat ρ (majoranaWordHerm n T) := by ring
    rw [hcancel] at htri
    linarith only [htri, h1, h2, hP]
  have hgrad_err : ∀ c : ExcitationCandidate n isOcc,
      |((gInt c : ℤ) : ℝ) / (4 * (2 : ℝ) ^ P) - c.grad H ρ| ≤ ε / 2 := by
    intro c
    rw [hgEq c]
    have h := signedExcGradOfWords_err_le H ρ wQuant (div_nonneg hε.le (by norm_num)) hq_err c
    linarith only [h]
  refine ⟨hgEq, hgrad_err, fun cBest hmax c => ?_⟩
  have hmag_le : |((gInt c : ℤ) : ℝ) / (4 * (2 : ℝ) ^ P)| ≤
      |((gInt cBest : ℤ) : ℝ) / (4 * (2 : ℝ) ^ P)| := by
    rw [abs_div, abs_div, abs_of_pos (mul_pos (by norm_num) h2p_pos)]
    apply div_le_div_of_nonneg_right _ (mul_nonneg (by norm_num) h2p_pos.le)
    have hcast : ∀ z : ℤ, |(z : ℝ)| = (z.natAbs : ℝ) := fun z => by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
    rw [hcast, hcast]
    exact_mod_cast hmax c
  have h1 := abs_sub_abs_le_abs_sub (c.grad H ρ) (((gInt c : ℤ) : ℝ) / (4 * (2 : ℝ) ^ P))
  have h2 := abs_sub_abs_le_abs_sub (((gInt cBest : ℤ) : ℝ) / (4 * (2 : ℝ) ^ P)) (cBest.grad H ρ)
  have h3 := hgrad_err c
  have h4 := hgrad_err cBest
  rw [abs_sub_comm] at h3
  linarith only [h1, h2, h3, h4, hmag_le]

end Table3SRamLibrary

/-! ## Section 3: Exact `O(n²)`-Gate Pure-Clifford Majorana-Braid Diagonalizer (`majoranaBraidWord`) -/

section MajoranaBraidPureClifford

/-- Elementary pure-Clifford Majorana swap word (`≤ 8n + 2` gates, `IsPureClifford`):
    `[]` if `a = b`, else `majoranaShiftWord n {a, b} (-1)`. -/
noncomputable def majoranaSwapWord (n : ℕ) (a b : Fin (2 * n)) : List (CliffordTGate n) :=
  if a = b then [] else majoranaShiftWord n {a, b} (-1)

lemma majoranaSwapWord_pureClifford (n : ℕ) (a b : Fin (2 * n)) :
    IsPureClifford (majoranaSwapWord n a b) := by
  unfold majoranaSwapWord
  split_ifs
  · exact .nil
  · exact majoranaShiftWord_pureClifford n {a, b} (-1)

lemma majoranaSwapWord_length_le (n : ℕ) (a b : Fin (2 * n)) :
    (majoranaSwapWord n a b).length ≤ 8 * n + 2 := by
  unfold majoranaSwapWord
  split_ifs
  · simp
  · exact majoranaShiftWord_length_le n {a, b} (-1)

private lemma majoranaWord_pair_eq (n : ℕ) {a b : Fin (2 * n)} (hab : a < b) :
    majoranaWord n {a, b} = Complex.I • (majoranaMat n a * majoranaMat n b) := by
  have hne : a ≠ b := ne_of_lt hab
  have hcard : ({a, b} : Finset (Fin (2 * n))).card = 2 := Finset.card_pair hne
  have hsort : ({a, b} : Finset (Fin (2 * n))).sort (· ≤ ·) = [a, b] := by
    have hlen : (({a, b} : Finset (Fin (2 * n))).sort (· ≤ ·)).length = 2 := by
      rw [Finset.length_sort, hcard]
    have hnd := ({a, b} : Finset (Fin (2 * n))).sort_nodup (· ≤ ·)
    have hst := ({a, b} : Finset (Fin (2 * n))).pairwise_sort (· ≤ ·)
    cases hl : ({a, b} : Finset (Fin (2 * n))).sort (· ≤ ·) with
    | nil => simp [hl] at hlen
    | cons x rest =>
        cases rest with
        | nil => simp [hl] at hlen
        | cons y rest' =>
            cases rest' with
            | cons _ _ => simp [hl] at hlen
            | nil =>
                have hx : x ∈ ({a, b} : Finset (Fin (2 * n))) :=
                  (Finset.mem_sort (· ≤ ·)).mp (by rw [hl]; simp)
                have hy : y ∈ ({a, b} : Finset (Fin (2 * n))) :=
                  (Finset.mem_sort (· ≤ ·)).mp (by rw [hl]; simp)
                rw [hl, List.nodup_cons] at hnd
                rw [hl, List.pairwise_cons] at hst
                have hxy_le : x ≤ y := hst.1 y (by simp)
                have hxy_ne : x ≠ y := fun h => hnd.1 (by simp [h])
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
                rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
                · exact False.elim (hxy_ne rfl)
                · rfl
                · exact False.elim (not_lt.mpr hxy_le hab)
                · exact False.elim (hxy_ne rfl)
  unfold majoranaWord
  rw [hcard, hsort]
  simp [majoranaPhase, majoranaListProd]

/-- Exact sign tracked by a single Majorana swap `(a, b)` on index `c`. -/
def majoranaSwapSign {n : ℕ} (a b c : Fin (2 * n)) : ℝ :=
  if a = b then 1
  else if c = a then (if a < b then -1 else 1)
  else if c = b then (if a < b then 1 else -1)
  else 1

lemma majoranaSwapSign_cases {n : ℕ} (a b c : Fin (2 * n)) :
    majoranaSwapSign a b c = 1 ∨ majoranaSwapSign a b c = -1 := by
  unfold majoranaSwapSign; split_ifs <;> simp

/-- **Exact Majorana Braid Swap Conjugation Law (`majoranaSwapWord_conj`):**
    Conjugating ANY Majorana operator `γ_c` by `evalCliffordTWord (majoranaSwapWord n a b)`
    swaps `γ_a ↔ γ_b` (up to `majoranaSwapSign a b c ∈ {±1}`) and fixes every `γ_c` (`c ∉ {a, b}`)! -/
theorem majoranaSwapWord_conj (n : ℕ) (a b c : Fin (2 * n)) :
    evalCliffordTWord (majoranaSwapWord n a b) * majoranaMat n c *
      (evalCliffordTWord (majoranaSwapWord n a b))ᴴ =
      (majoranaSwapSign a b c : ℂ) • majoranaMat n (Equiv.swap a b c) := by
  by_cases hab : a = b
  · subst hab
    simp [majoranaSwapWord, majoranaSwapSign, evalCliffordTWord]
  · have hspec := majoranaShiftWord_spec n {a, b} (Or.inr rfl)
    rcases hspec with ⟨φ, hφ⟩
    have hU : evalCliffordTWord (majoranaSwapWord n a b) =
        Complex.exp (-(Complex.I * (φ : ℂ))) •
          reversedShiftUnitary (majoranaWordHerm n {a, b}) (-1) := by
      unfold majoranaSwapWord
      rw [ite_eq_right hab]
      have h1 := congrArg (Complex.exp (-(Complex.I * (φ : ℂ))) • ·) hφ
      rw [smul_smul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_smul] at h1
      exact h1
    have hconj : evalCliffordTWord (majoranaSwapWord n a b) * majoranaMat n c *
          (evalCliffordTWord (majoranaSwapWord n a b))ᴴ =
        reversedShiftUnitary (majoranaWordHerm n {a, b}) (-1) * majoranaMat n c *
          (reversedShiftUnitary (majoranaWordHerm n {a, b}) (-1))ᴴ := by
      rw [hU, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        smul_smul, ← starRingEnd_apply, ← Complex.exp_conj]
      have hstar : starRingEnd ℂ (-(Complex.I * (φ : ℂ))) = Complex.I * (φ : ℂ) := by
        simp [mul_comm]
      rw [hstar, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]
    rw [hconj]
    have hinv_eq : reversedShiftUnitary (majoranaWordHerm n {a, b}) (-1) =
        (reversedShiftUnitary (majoranaWordHerm n {a, b}) 1)ᴴ := by
      unfold reversedShiftUnitary
      rw [unitaryEvol_involution _ (majoranaWord_sq_one n _),
        unitaryEvol_involution _ (majoranaWord_sq_one n _),
        Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, (majoranaWordHerm n {a, b}).H.eq]
      congr 1
      · congr 1
        simp [Real.cos_neg]
      · congr 1
        simp [Real.sin_neg]
    rw [hinv_eq, Matrix.conjTranspose_conjTranspose]
    -- Reduce `{a, b}` to ordered pair `u < v`
    have hpair : ∀ {u v : Fin (2 * n)} (huv : u < v),
        (reversedShiftUnitary (majoranaWordHerm n {u, v}) 1)ᴴ * majoranaMat n c *
          reversedShiftUnitary (majoranaWordHerm n {u, v}) 1 =
        (if c = u then (-1 : ℂ) • majoranaMat n v
         else if c = v then (1 : ℂ) • majoranaMat n u
         else majoranaMat n c) := by
      intro u v huv
      have huv_ne : u ≠ v := ne_of_lt huv
      have hP : (majoranaWordHerm n {u, v}).mat = Complex.I • (majoranaMat n u * majoranaMat n v) := by
        rw [majoranaWordHerm_mat]; exact majoranaWord_pair_eq n huv
      by_cases hcu : c = u
      · subst hcu
        have hanti : (majoranaWordHerm n {c, v}).mat * (pauliHerm (majoranaPauli n c)).mat =
            -((pauliHerm (majoranaPauli n c)).mat * (majoranaWordHerm n {c, v}).mat) := by
          change (majoranaWordHerm n {c, v}).mat * majoranaMat n c =
            -(majoranaMat n c * (majoranaWordHerm n {c, v}).mat)
          rw [hP, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc,
            majoranaMat_mul_anticomm huv_ne.symm, Matrix.mul_neg, ← Matrix.mul_assoc,
            majoranaMat_mul_self, Matrix.one_mul, smul_neg]
        have hheis := reversedShift_heis_anticomm (majoranaWordHerm n {c, v}) (majoranaWord_sq_one n _)
          (Or.inl rfl) (pauliHerm (majoranaPauli n c)) hanti
        change (reversedShiftUnitary (majoranaWordHerm n {c, v}) 1)ᴴ * (pauliHerm (majoranaPauli n c)).mat *
            reversedShiftUnitary (majoranaWordHerm n {c, v}) 1 = _
        rw [hheis]
        change (Complex.I * 1) • (majoranaMat n c * (majoranaWordHerm n {c, v}).mat) = _
        rw [hP, Matrix.mul_smul, ← Matrix.mul_assoc, majoranaMat_mul_self, Matrix.one_mul, smul_smul]
        simp
      · by_cases hcv : c = v
        · subst hcv
          have hanti : (majoranaWordHerm n {u, c}).mat * (pauliHerm (majoranaPauli n c)).mat =
              -((pauliHerm (majoranaPauli n c)).mat * (majoranaWordHerm n {u, c}).mat) := by
            change (majoranaWordHerm n {u, c}).mat * majoranaMat n c =
              -(majoranaMat n c * (majoranaWordHerm n {u, c}).mat)
            rw [hP, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc,
              majoranaMat_mul_self, Matrix.mul_one, ← Matrix.mul_assoc,
              majoranaMat_mul_anticomm huv_ne.symm, Matrix.neg_mul, Matrix.mul_assoc,
              majoranaMat_mul_self, Matrix.mul_one, smul_neg, neg_neg]
          have hheis := reversedShift_heis_anticomm (majoranaWordHerm n {u, c}) (majoranaWord_sq_one n _)
            (Or.inl rfl) (pauliHerm (majoranaPauli n c)) hanti
          change (reversedShiftUnitary (majoranaWordHerm n {u, c}) 1)ᴴ * (pauliHerm (majoranaPauli n c)).mat *
              reversedShiftUnitary (majoranaWordHerm n {u, c}) 1 = _
          rw [hheis]
          change (Complex.I * 1) • (majoranaMat n c * (majoranaWordHerm n {u, c}).mat) = _
          rw [hP, Matrix.mul_smul, ← Matrix.mul_assoc, majoranaMat_mul_anticomm huv_ne.symm,
            Matrix.neg_mul, Matrix.mul_assoc, majoranaMat_mul_self, Matrix.mul_one, smul_neg, smul_neg, smul_smul]
          simp [hcu]
        · have hcm : (majoranaWordHerm n {u, v}).mat * majoranaMat n c =
              majoranaMat n c * (majoranaWordHerm n {u, v}).mat := by
            rw [hP, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc,
              majoranaMat_mul_anticomm (Ne.symm hcv), Matrix.mul_neg, ← Matrix.mul_assoc,
              majoranaMat_mul_anticomm (Ne.symm hcu), Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
          have hsq : (majoranaWordHerm n {u, v}).mat * (majoranaWordHerm n {u, v}).mat = 1 := by
            rw [majoranaWordHerm_mat]; exact majoranaWord_sq_one n {u, v}
          have hR_comm : reversedShiftUnitary (majoranaWordHerm n {u, v}) 1 * majoranaMat n c =
              majoranaMat n c * reversedShiftUnitary (majoranaWordHerm n {u, v}) 1 := by
            unfold reversedShiftUnitary
            rw [unitaryEvol_involution (majoranaWordHerm n {u, v}) hsq]
            simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hcm]
          have hRU : (reversedShiftUnitary (majoranaWordHerm n {u, v}) 1)ᴴ *
              reversedShiftUnitary (majoranaWordHerm n {u, v}) 1 = 1 :=
            (Matrix.mem_unitaryGroup_iff').mp (unitaryEvol_unitary _ _)
          rw [Matrix.mul_assoc, ← hR_comm, ← Matrix.mul_assoc, hRU, Matrix.one_mul]
          simp [hcu, hcv]
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · rw [hpair hlt]
      unfold majoranaSwapSign
      rw [ite_eq_right hab]
      by_cases hca : c = a
      · subst hca; simp [hlt, Equiv.swap_apply_left]
      · by_cases hcb : c = b
        · subst hcb; simp [hca, hlt, Equiv.swap_apply_right]
        · simp [hca, hcb, Equiv.swap_apply_of_ne_of_ne hca hcb]
    · have hset : ({a, b} : Finset (Fin (2 * n))) = {b, a} := Finset.pair_comm a b
      rw [hset, hpair hgt]
      unfold majoranaSwapSign
      rw [ite_eq_right hab]
      have hnotlt : ¬ (a < b) := not_lt.mpr (le_of_lt hgt)
      by_cases hca : c = a
      · subst hca; simp [hab, hnotlt, Equiv.swap_apply_left]
      · by_cases hcb : c = b
        · subst hcb; simp [hca, hnotlt, Equiv.swap_apply_right]
        · simp [hca, hcb, Equiv.swap_apply_of_ne_of_ne hca hcb]

/-- Canonical `k = 0 .. n - 1` paired Majorana word `majoranaWord n {2j, 2j+1} = -Z_j`. -/
lemma majoranaWord_canonPair (n : ℕ) (j : Fin n) :
    majoranaWord n {⟨2 * j.val, by omega⟩, ⟨2 * j.val + 1, by omega⟩} =
      (-1 : ℂ) • diagZMat (fun k : Fin n => decide (k = j)) := by
  have hlt : (⟨2 * j.val, by omega⟩ : Fin (2 * n)) < ⟨2 * j.val + 1, by omega⟩ := by
    simp [Fin.lt_def]
  rw [majoranaWord_pair_eq n hlt]
  ext x y
  simp only [majoranaMat, Matrix.smul_apply, pauliMat_mul_apply, diagZMat, Matrix.diagonal_apply,
    smul_eq_mul]
  have hXY : pauli1Mat .X * pauli1Mat .Y = Complex.I • pauli1Mat .Z := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [pauli1Mat, Qubit.X, Qubit.Y, Qubit.Z, Matrix.mul_apply, Fin.sum_univ_two]
  have hZZ : pauli1Mat .Z * pauli1Mat .Z = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [pauli1Mat, Qubit.Z, Matrix.mul_apply, Fin.sum_univ_two]
  have hp_ev : ∀ k : Fin n, majoranaPauli n ⟨2 * j.val, by omega⟩ k =
      if k.val < j.val then .Z else if k = j then .X else .I := fun k => by
    unfold majoranaPauli
    have hdiv : (2 * j.val) / 2 = j.val := by omega
    have hmod : (2 * j.val) % 2 = 0 := by omega
    simp only [hdiv, hmod, ↓reduceIte]
    by_cases hlt' : k.val < j.val
    · simp [hlt']
    · by_cases heq : k = j
      · subst heq; simp
      · have hne : k.val ≠ j.val := fun h => heq (Fin.ext h)
        simp [hlt', heq, hne]
  have hp_od : ∀ k : Fin n, majoranaPauli n ⟨2 * j.val + 1, by omega⟩ k =
      if k.val < j.val then .Z else if k = j then .Y else .I := fun k => by
    unfold majoranaPauli
    have hdiv : (2 * j.val + 1) / 2 = j.val := by omega
    have hmod : (2 * j.val + 1) % 2 = 1 := by omega
    simp only [hdiv, hmod, one_ne_zero, ↓reduceIte]
    by_cases hlt' : k.val < j.val
    · simp [hlt']
    · by_cases heq : k = j
      · subst heq; simp
      · have hne : k.val ≠ j.val := fun h => heq (Fin.ext h)
        simp [hlt', heq, hne]
  have hfac : ∀ k : Fin n,
      (pauli1Mat (majoranaPauli n ⟨2 * j.val, by omega⟩ k) *
        pauli1Mat (majoranaPauli n ⟨2 * j.val + 1, by omega⟩ k)) (x k) (y k) =
      if k = j then Complex.I * (if x k = y k then (if x k = 1 then (-1 : ℂ) else 1) else 0)
      else if x k = y k then 1 else 0 := fun k => by
    rw [hp_ev k, hp_od k]
    by_cases hlt' : k.val < j.val
    · have hne : k ≠ j := fun h => by subst h; omega
      simp only [hlt', ↓reduceIte, hne, hZZ, Matrix.one_apply]
    · by_cases heq : k = j
      · subst heq
        simp only [hlt', ↓reduceIte, hXY, Matrix.smul_apply, smul_eq_mul]
        congr 1
        generalize x k = q1; generalize y k = q2
        fin_cases q1 <;> fin_cases q2 <;> simp [pauli1Mat, Qubit.Z]
      · simp only [hlt', heq, ↓reduceIte, pauli1Mat, Matrix.one_mul, Matrix.one_apply]
  simp_rw [hfac]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    have hrest : ∏ k ∈ Finset.univ.erase j,
        (if k = j then Complex.I * (if x k = 1 then (-1 : ℂ) else 1) else 1) = 1 :=
      Finset.prod_eq_one fun k hk => by simp [(Finset.mem_erase.mp hk).1]
    have hrest2 : ∏ k ∈ Finset.univ.erase j,
        (if decide (k = j) = true ∧ x k = 1 then (-1 : ℂ) else 1) = 1 :=
      Finset.prod_eq_one fun k hk => by simp [(Finset.mem_erase.mp hk).1]
    rw [hrest, hrest2, mul_one, mul_one]
    simp only [decide_true, true_and]
    have hII : Complex.I * Complex.I = -1 := by simp
    by_cases hxj : x j = 1 <;>
      simp only [hxj, ↓reduceIte, mul_one, mul_neg, neg_neg, hII]
  · simp only [hxy, ↓reduceIte, mul_zero]
    have ⟨k₀, hk₀⟩ : ∃ k : Fin n, x k ≠ y k := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
    simp [hk₀]

/-- Explicit list of `m` Fisher-Yates swap pairs `(k, k + tup k)` implementing `fisherYatesEquiv m tup`. -/
def fisherYatesSwaps : (m : ℕ) → FisherYatesTuple m → List (Fin m × Fin m)
  | 0, _ => []
  | m + 1, tup =>
      let j₀ : Fin (m + 1) := tup 0
      let rest : FisherYatesTuple m := fun k => ⟨(tup k.succ).val, by have := (tup k.succ).isLt; dsimp at this; omega⟩
      ((fisherYatesSwaps m rest).map fun p => (p.1.succ, p.2.succ)) ++ [(0, j₀)]

lemma fisherYatesSwaps_length (m : ℕ) (tup : FisherYatesTuple m) :
    (fisherYatesSwaps m tup).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [fisherYatesSwaps, ih]

/-- Product of a list of transpositions in `Equiv.Perm (Fin m)` (applied right-to-left: head last). -/
def swapListPerm {m : ℕ} : List (Fin m × Fin m) → Equiv.Perm (Fin m)
  | [] => 1
  | p :: rest => Equiv.swap p.1 p.2 * swapListPerm rest

lemma swapListPerm_append {m : ℕ} (l₁ l₂ : List (Fin m × Fin m)) :
    swapListPerm (l₁ ++ l₂) = swapListPerm l₁ * swapListPerm l₂ := by
  induction l₁ with
  | nil => simp [swapListPerm]
  | cons p rest ih => simp [swapListPerm, ih, mul_assoc]

/-- Exact equivalence: reversing `fisherYatesSwaps m tup` yields `(fisherYatesEquiv m tup)⁻¹`! -/
lemma swapListPerm_fisherYatesSwaps_eq_inv :
    ∀ (m : ℕ) (tup : FisherYatesTuple m),
      swapListPerm (fisherYatesSwaps m tup) = (fisherYatesEquiv m tup)⁻¹
  | 0, _ => by ext k; exact k.elim0
  | m + 1, tup => by
      let j₀ : Fin (m + 1) := tup 0
      let rest : FisherYatesTuple m := fun k => ⟨(tup k.succ).val, by have := (tup k.succ).isLt; dsimp at this; omega⟩
      have ih := swapListPerm_fisherYatesSwaps_eq_inv m rest
      have hsucc_perm : ∀ (l : List (Fin m × Fin m)) (x : Fin (m + 1)),
          swapListPerm (l.map fun p => (p.1.succ, p.2.succ)) x =
            Fin.cases (0 : Fin (m + 1)) (fun k => (swapListPerm l k).succ) x := by
        intro l
        induction l with
        | nil =>
            intro x; refine Fin.cases (by simp [swapListPerm]) (fun k => by simp [swapListPerm]) x
        | cons p ps ihp =>
            intro x
            simp only [List.map_cons, swapListPerm, Equiv.Perm.mul_apply]
            rw [ihp x]
            refine Fin.cases ?_ (fun k => ?_) x
            · simp [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm]
            · simp only [Fin.cases_succ]
              by_cases h1 : swapListPerm ps k = p.1
              · rw [h1, Equiv.swap_apply_left, Equiv.swap_apply_left]
              · by_cases h2 : swapListPerm ps k = p.2
                · rw [h2, Equiv.swap_apply_right, Equiv.swap_apply_right]
                · rw [Equiv.swap_apply_of_ne_of_ne h1 h2,
                    Equiv.swap_apply_of_ne_of_ne (fun h => h1 (Fin.succ_injective _ h))
                      (fun h => h2 (Fin.succ_injective _ h))]
      refine Equiv.Perm.ext fun x => ?_
      rw [fisherYatesSwaps, swapListPerm_append, Equiv.Perm.mul_apply, hsucc_perm, ih]
      simp only [swapListPerm, mul_one, fisherYatesEquiv, Equiv.trans_apply, Equiv.prodCongr_apply,
        Equiv.coe_fn_mk]
      apply (Equiv.Perm.decomposeFin.symm (j₀, fisherYatesEquiv m rest)).injective
      change (Equiv.Perm.decomposeFin.symm (j₀, fisherYatesEquiv m rest))
        (Fin.cases 0 (fun k => ((fisherYatesEquiv m rest)⁻¹ k).succ) (Equiv.swap 0 j₀ x)) =
        (Equiv.Perm.decomposeFin.symm (j₀, fisherYatesEquiv m rest))
          ((Equiv.Perm.decomposeFin.symm (j₀, fisherYatesEquiv m rest))⁻¹ x)
      simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      cases hx : Equiv.swap 0 j₀ x using Fin.cases with
      | zero =>
          simp only [Fin.cases_zero, Equiv.Perm.decomposeFin_symm_apply_zero]
          have h1 : x = j₀ := by
            have h := congrArg (Equiv.swap 0 j₀) hx
            simpa [Equiv.swap_apply_self, Equiv.swap_apply_left] using h
          exact h1.symm
      | succ k =>
          simp only [Fin.cases_succ, Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.apply_symm_apply]
          have h1 : x = Equiv.swap 0 j₀ k.succ := by
            have h := congrArg (Equiv.swap 0 j₀) hx
            simpa [Equiv.swap_apply_self] using h
          exact h1.symm

/-- Pure-Clifford Majorana-braid circuit from any swap list `l : List (Fin (2*n) × Fin (2*n))`
    (`IsPureClifford`, `length ≤ l.length * (8n + 2)`). -/
noncomputable def majoranaSwapListWord (n : ℕ) : List (Fin (2 * n) × Fin (2 * n)) → List (CliffordTGate n)
  | [] => []
  | p :: rest => majoranaSwapWord n p.1 p.2 ++ majoranaSwapListWord n rest

lemma majoranaSwapListWord_pureClifford (n : ℕ) (l : List (Fin (2 * n) × Fin (2 * n))) :
    IsPureClifford (majoranaSwapListWord n l) := by
  induction l with
  | nil => exact .nil
  | cons p rest ih => exact (majoranaSwapWord_pureClifford n p.1 p.2).append ih

lemma majoranaSwapListWord_length_le (n : ℕ) (l : List (Fin (2 * n) × Fin (2 * n))) :
    (majoranaSwapListWord n l).length ≤ l.length * (8 * n + 2) := by
  induction l with
  | nil => simp [majoranaSwapListWord]
  | cons p rest ih =>
      simp only [majoranaSwapListWord, List.length_append, List.length_cons]
      have h1 := majoranaSwapWord_length_le n p.1 p.2
      nlinarith

/-- Tracked `±1` sign of `majoranaSwapListWord n l` acting on Majorana operator `γ_c`. -/
def majoranaSwapListSign {n : ℕ} : List (Fin (2 * n) × Fin (2 * n)) → Fin (2 * n) → ℝ
  | [], _ => 1
  | p :: rest, c => majoranaSwapSign p.1 p.2 (swapListPerm rest c) * majoranaSwapListSign rest c

lemma majoranaSwapListSign_cases {n : ℕ} (l : List (Fin (2 * n) × Fin (2 * n))) (c : Fin (2 * n)) :
    majoranaSwapListSign l c = 1 ∨ majoranaSwapListSign l c = -1 := by
  induction l with
  | nil => exact Or.inl rfl
  | cons p rest ih =>
      dsimp only [majoranaSwapListSign]
      rcases majoranaSwapSign_cases p.1 p.2 (swapListPerm rest c) with h1 | h1 <;>
        rcases ih with h2 | h2 <;> simp [h1, h2]

theorem majoranaSwapListWord_conj (n : ℕ) (l : List (Fin (2 * n) × Fin (2 * n))) (c : Fin (2 * n)) :
    evalCliffordTWord (majoranaSwapListWord n l) * majoranaMat n c *
      (evalCliffordTWord (majoranaSwapListWord n l))ᴴ =
      (majoranaSwapListSign l c : ℂ) • majoranaMat n (swapListPerm l c) := by
  induction l with
  | nil => simp [majoranaSwapListWord, majoranaSwapListSign, swapListPerm, evalCliffordTWord]
  | cons p rest ih =>
      simp only [majoranaSwapListWord, evalCliffordTWord_append, Matrix.conjTranspose_mul,
        majoranaSwapListSign, swapListPerm, Equiv.Perm.mul_apply]
      calc evalCliffordTWord (majoranaSwapWord n p.1 p.2) * evalCliffordTWord (majoranaSwapListWord n rest) *
            majoranaMat n c *
            ((evalCliffordTWord (majoranaSwapListWord n rest))ᴴ *
              (evalCliffordTWord (majoranaSwapWord n p.1 p.2))ᴴ)
          = evalCliffordTWord (majoranaSwapWord n p.1 p.2) *
            (evalCliffordTWord (majoranaSwapListWord n rest) * majoranaMat n c *
              (evalCliffordTWord (majoranaSwapListWord n rest))ᴴ) *
            (evalCliffordTWord (majoranaSwapWord n p.1 p.2))ᴴ := by simp only [Matrix.mul_assoc]
        _ = (majoranaSwapListSign rest c : ℂ) •
            (evalCliffordTWord (majoranaSwapWord n p.1 p.2) * majoranaMat n (swapListPerm rest c) *
              (evalCliffordTWord (majoranaSwapWord n p.1 p.2))ᴴ) := by
            rw [ih, Matrix.mul_smul, Matrix.smul_mul]
        _ = (majoranaSwapListSign rest c : ℂ) •
            ((majoranaSwapSign p.1 p.2 (swapListPerm rest c) : ℂ) •
              majoranaMat n (Equiv.swap p.1 p.2 (swapListPerm rest c))) := by
            rw [majoranaSwapWord_conj]
        _ = _ := by rw [smul_smul]; push_cast; ring_nf

/-- **Exact `O(n²)`-Gate Pure-Clifford Majorana-Braid Diagonalizer for ANY Fisher-Yates Tuple (`majoranaBraidWord`):**
    Uses ONLY `2n` pure-Clifford Majorana swap words (`≤ 16n² + 4n` gates, ZERO `T` gates,
    ZERO ancillas, `O(n³)` swap table in RAM!) to diagonalize ALL `n` pairs `permPair (fisherYatesEquiv (2*n) tup)`
    directly onto the single-qubit computational `Z_0, ..., Z_{n-1}` basis! -/
noncomputable def majoranaBraidWord (n : ℕ) (tup : FisherYatesTuple (2 * n)) : List (CliffordTGate n) :=
  majoranaSwapListWord n (fisherYatesSwaps (2 * n) tup)

lemma majoranaBraidWord_pureClifford (n : ℕ) (tup : FisherYatesTuple (2 * n)) :
    IsPureClifford (majoranaBraidWord n tup) :=
  majoranaSwapListWord_pureClifford n _

lemma majoranaBraidWord_length_le (n : ℕ) (tup : FisherYatesTuple (2 * n)) :
    (majoranaBraidWord n tup).length ≤ 16 * n ^ 2 + 4 * n := by
  have h1 := majoranaSwapListWord_length_le n (fisherYatesSwaps (2 * n) tup)
  rw [fisherYatesSwaps_length] at h1
  calc (majoranaBraidWord n tup).length ≤ 2 * n * (8 * n + 2) := h1
    _ = 16 * n ^ 2 + 4 * n := by ring

/-- Explicit `±1` flip bit for pair `j : Fin n` after applying `majoranaBraidWord n tup`. -/
noncomputable def majoranaBraidPairFlip (n : ℕ) (tup : FisherYatesTuple (2 * n)) (j : Fin n) : Bool :=
  let π := fisherYatesEquiv (2 * n) tup
  let l := fisherYatesSwaps (2 * n) tup
  let a := π ⟨2 * j.val, by omega⟩
  let b := π ⟨2 * j.val + 1, by omega⟩
  let ordSgn : ℝ := if a < b then 1 else -1
  let totSgn : ℝ := -ordSgn * majoranaSwapListSign l a * majoranaSwapListSign l b
  decide (totSgn = -1)

/-- **Exact Diagonalization Theorem for `majoranaBraidWord`:**
    `majoranaBraidWord n tup` + `stdBasisPOVM (QubitVec n)` + 1-bit XOR readout
    `fun x j => xor (!majoranaBraidPairFlip n tup j) (decide (x j = 1))` reproduces
    `matchingPOVM n (fisherYatesEquiv (2 * n) tup)` with **ZERO** error! -/
theorem majoranaBraidWord_realizes_matchingPOVM (n : ℕ) (tup : FisherYatesTuple (2 * n))
    (σ : MState (QubitVec n)) (y : Fin n → Bool) :
    let w := majoranaBraidWord n tup
    let ro : QubitVec n → Fin n → Bool :=
      fun x j => maskParityReadout (majoranaBraidPairFlip n tup j) (fun k => decide (k = j)) x
    (probMap ro
      ((directUnitaryPOVM (evalCliffordTWord w) (evalCliffordTWord_mem_unitary w)
        (stdBasisPOVM (QubitVec n))).measure σ) y : ℝ) =
    ((matchingPOVM n (fisherYatesEquiv (2 * n) tup)).measure σ y : ℝ) := by
  intro w ro
  let π := fisherYatesEquiv (2 * n) tup
  let l := fisherYatesSwaps (2 * n) tup
  have hl_perm : swapListPerm l = π⁻¹ := swapListPerm_fisherYatesSwaps_eq_inv (2 * n) tup
  unfold matchingPOVM
  refine diagUnit_realizes_commutingInvolutionPOVM (evalCliffordTWord w)
    (evalCliffordTWord_mem_unitary w) (fun j => majoranaWordHerm n (permPair π j))
    (fun j => majoranaWord_sq_one n (permPair π j)) (permPair_words_comm π) ro ?_ σ y
  intro j
  set a := π ⟨2 * j.val, by omega⟩
  set b := π ⟨2 * j.val + 1, by omega⟩
  have hab_ne : a ≠ b := fun h => by
    have := π.injective h
    have hv := congrArg Fin.val this; dsimp at hv; omega
  have hpair_mat : majoranaWord n (permPair π j) =
      ((if a < b then (1 : ℝ) else -1 : ℝ) : ℂ) • (Complex.I • (majoranaMat n a * majoranaMat n b)) := by
    change majoranaWord n {a, b} = _
    rcases lt_or_gt_of_ne hab_ne with hlt | hgt
    · rw [ite_eq_left hlt, majoranaWord_pair_eq n hlt]; simp
    · have hnotlt : ¬ (a < b) := not_lt.mpr (le_of_lt hgt)
      rw [ite_eq_right hnotlt, Finset.pair_comm, majoranaWord_pair_eq n hgt,
        majoranaMat_mul_anticomm hab_ne]
      simp [smul_neg]
  have hU_mem : evalCliffordTWord w ∈ Matrix.unitaryGroup (QubitVec n) ℂ := evalCliffordTWord_mem_unitary w
  have hUL : (evalCliffordTWord w)ᴴ * evalCliffordTWord w = 1 := (Matrix.mem_unitaryGroup_iff').mp hU_mem
  have hca := majoranaSwapListWord_conj n l a
  have hcb := majoranaSwapListWord_conj n l b
  have hpa : swapListPerm l a = ⟨2 * j.val, by omega⟩ := by
    rw [hl_perm]; exact Equiv.symm_apply_apply π _
  have hpb : swapListPerm l b = ⟨2 * j.val + 1, by omega⟩ := by
    rw [hl_perm]; exact Equiv.symm_apply_apply π _
  rw [hpa] at hca; rw [hpb] at hcb
  have hconj_ab : evalCliffordTWord w * (majoranaMat n a * majoranaMat n b) * (evalCliffordTWord w)ᴴ =
      ((majoranaSwapListSign l a * majoranaSwapListSign l b : ℝ) : ℂ) •
        (majoranaMat n ⟨2 * j.val, by omega⟩ * majoranaMat n ⟨2 * j.val + 1, by omega⟩) := by
    calc evalCliffordTWord w * (majoranaMat n a * majoranaMat n b) * (evalCliffordTWord w)ᴴ
        = (evalCliffordTWord w * majoranaMat n a * (evalCliffordTWord w)ᴴ) *
          (evalCliffordTWord w * majoranaMat n b * (evalCliffordTWord w)ᴴ) := by
            calc _ = evalCliffordTWord w * majoranaMat n a * 1 * majoranaMat n b * (evalCliffordTWord w)ᴴ := by
                  simp only [Matrix.mul_one, Matrix.mul_assoc]
              _ = evalCliffordTWord w * majoranaMat n a * ((evalCliffordTWord w)ᴴ * evalCliffordTWord w) *
                    majoranaMat n b * (evalCliffordTWord w)ᴴ := by rw [hUL]
              _ = _ := by simp only [Matrix.mul_assoc]
      _ = ((majoranaSwapListSign l a : ℂ) • majoranaMat n ⟨2 * j.val, by omega⟩) *
          ((majoranaSwapListSign l b : ℂ) • majoranaMat n ⟨2 * j.val + 1, by omega⟩) := by
            dsimp only [w, majoranaBraidWord]; rw [hca, hcb]
      _ = _ := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; push_cast; rfl
  have hlt_j : (⟨2 * j.val, by omega⟩ : Fin (2 * n)) < ⟨2 * j.val + 1, by omega⟩ := by
    simp [Fin.lt_def]
  have hcanon := (majoranaWord_pair_eq n hlt_j).symm.trans (majoranaWord_canonPair n j)
  let ordSgn : ℝ := if a < b then 1 else -1
  let totSgn : ℝ := -ordSgn * majoranaSwapListSign l a * majoranaSwapListSign l b
  have htot_cases : totSgn = 1 ∨ totSgn = -1 := by
    have hord : ordSgn = 1 ∨ ordSgn = -1 := by dsimp [ordSgn]; split_ifs <;> simp
    rcases hord with h1 | h1 <;> rcases majoranaSwapListSign_cases l a with h2 | h2 <;>
      rcases majoranaSwapListSign_cases l b with h3 | h3 <;> simp [totSgn, h1, h2, h3]
  have hflip_val : (if majoranaBraidPairFlip n tup j then (-1 : ℝ) else 1) = totSgn := by
    change (if decide (totSgn = -1) then (-1 : ℝ) else 1) = totSgn
    rcases htot_cases with ht | ht <;> rw [ht] <;> norm_num
  rw [majoranaWordHerm_mat, hpair_mat, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    hconj_ab, smul_comm Complex.I, hcanon, smul_smul, smul_smul]
  have hsc : ((ordSgn : ℂ) * ((majoranaSwapListSign l a * majoranaSwapListSign l b : ℝ) : ℂ) * (-1 : ℂ)) =
      (totSgn : ℂ) := by
    dsimp only [totSgn]; push_cast; ring
  rw [hsc]
  ext x z
  simp only [Matrix.smul_apply, diagZMat, Matrix.diagonal_apply, smul_eq_mul]
  by_cases hxz : x = z
  · subst hxz
    simp only [↓reduceIte, ro, maskParityReadout_eq_decide, hflip_val]
    have hprod_eq : (∏ k : Fin n, if decide (k = j) = true ∧ x k = 1 then (-1 : ℝ) else 1) =
        if x j = 1 then (-1 : ℝ) else 1 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      have hrest : ∏ k ∈ Finset.univ.erase j,
          (if decide (k = j) = true ∧ x k = 1 then (-1 : ℝ) else 1) = 1 :=
        Finset.prod_eq_one fun k hk => by simp [(Finset.mem_erase.mp hk).1]
      rw [hrest, mul_one]; simp
    have hprod_eqC : (∏ k : Fin n, if decide (k = j) = true ∧ x k = 1 then (-1 : ℂ) else 1) =
        if x j = 1 then (-1 : ℂ) else 1 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      have hrest : ∏ k ∈ Finset.univ.erase j,
          (if decide (k = j) = true ∧ x k = 1 then (-1 : ℂ) else 1) = 1 :=
        Finset.prod_eq_one fun k hk => by simp [(Finset.mem_erase.mp hk).1]
      rw [hrest, mul_one]; simp
    rw [hprod_eq, hprod_eqC]
    rcases htot_cases with ht | ht <;> by_cases hxj : x j = 1 <;> norm_num [ht, hxj]
  · simp [hxz]

end MajoranaBraidPureClifford

end WUP.FermionicPool
