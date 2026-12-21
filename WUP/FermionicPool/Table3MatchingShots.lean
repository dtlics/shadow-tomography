import WUP.FermionicPool.Table3Braid
import WUP.FermionicPool.Table3MatchingQuantum

namespace WUP.FermionicPool

open BigOperators Matrix WUP.Foundations
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator


set_option maxHeartbeats 5500000
set_option maxRecDepth 8192
section PureCliffordRealizedShots

/-! ### 2.3 Zero-HOAS Pure-Clifford Single-Copy Random-Matching Shot (`realizedMatchShot_exists`) -/

private def matMaxSwap (n : ℕ) : ℕ := 8 * n + 2
private def matMaxLen (n : ℕ) : ℕ := 16 * n ^ 2 + 12 * n + 2
private def matFyC (n : ℕ) : ℕ := (2 * n) * (2 * n)
private def matFyOut (n : ℕ) : ℕ := matFyC n + 2 * n + 1
private def matTermW (n : ℕ) : ℕ := matFyOut n + 2 * n
private def matTermC (n D : ℕ) : ℕ := matTermW n + D
private def matSaveA (n D : ℕ) : ℕ := matTermC n D + D + 1
private def matSaveB (n D : ℕ) : ℕ := matSaveA n D + 1
private def matSwapLen (n D : ℕ) : ℕ := matSaveB n D + 1
private def matSwapTab (n D : ℕ) : ℕ := matSwapLen n D + (2 * n) * (2 * n)
private def matShiftLen (n D : ℕ) : ℕ := matSwapTab n D + (2 * n) * (2 * n) * matMaxSwap n
private def matShiftTab (n D : ℕ) : ℕ := matShiftLen n D + 2 * D
private def matGateBuf (n D : ℕ) : ℕ := matShiftTab n D + 2 * D * matMaxSwap n
private def matMeas (n D : ℕ) : ℕ := matGateBuf n D + matMaxLen n
private def matOut (n D : ℕ) : ℕ := matMeas n D + n
private def matMemSize (n D : ℕ) : ℕ := matOut n D + n + 1

private lemma matMemSize_le (n D : ℕ) :
    matMemSize n D ≤ 1024 * (D + n + n + 1) ^ 4 := by
  set B := D + n + n + 1
  have hS : matMaxSwap n ≤ 10 * B := by unfold matMaxSwap; dsimp [B]; omega
  have hL : matMaxLen n ≤ 30 * B ^ 2 := by unfold matMaxLen; dsimp [B]; ring_nf; omega
  have h4n2 : (2 * n) * (2 * n) ≤ 4 * B ^ 2 := by dsimp [B]; ring_nf; omega
  have hSwT : (2 * n) * (2 * n) * matMaxSwap n ≤ 40 * B ^ 3 :=
    (Nat.mul_le_mul h4n2 hS).trans_eq (by ring)
  have hShT : 2 * D * matMaxSwap n ≤ 20 * B ^ 2 :=
    (Nat.mul_le_mul (by dsimp [B]; omega : 2 * D ≤ 2 * B) hS).trans_eq (by ring)
  have hB1 : 1 ≤ B := by dsimp [B]; omega
  have hB12 : B ≤ B ^ 2 := by nlinarith
  have hB23 : B ^ 2 ≤ B ^ 3 := by nlinarith
  have hB34 : B ^ 3 ≤ B ^ 4 := by nlinarith
  have hn : n ≤ B := by dsimp [B]; omega
  have hd : D ≤ B := by dsimp [B]; omega
  unfold matMemSize matOut matMeas matGateBuf matShiftTab matShiftLen matSwapTab matSwapLen
    matSaveB matSaveA matTermC matTermW matFyOut matFyC
  omega

private lemma matWorstBitOps_le {n D pBits : ℕ}
    (hW1 : 1 ≤ shotW n D n pBits)
    (hM_lt : matMemSize n D < 2 ^ shotW n D n pBits) :
    let M_mem := matMemSize n D
    let W := shotW n D n pBits
    let pFY : SRamProg 24 M_mem W :=
      sramFisherYatesDraw (2 * n) 0 (matFyC n) (matFyOut n) pBits
        reg0 reg1 reg2 reg3 reg4 reg5 reg6 reg7 reg8 reg9 reg10
    let pCDF : SRamProg 24 M_mem W :=
      sramBuildAndSampleCDF D (matTermW n) (matTermC n D) pBits
        reg0 reg1 reg2 reg3 reg4 reg5 reg6 reg7 reg8 reg9 reg10
    let pTerm : SRamProg 24 M_mem W := SRamProg.seqList [
      pCDF, .instr (.loadConst reg2 (sramWrap W (matSaveA n D))), .instr (.storeMem reg2 reg7)]
    let pCoin : SRamProg 24 M_mem W := SRamProg.seqList [
      .instr (.drawCoin reg7),
      .instr (.loadConst reg2 (sramWrap W (matSaveB n D))),
      .instr (.storeMem reg2 reg7)]
    let pSwaps : SRamProg 24 M_mem W :=
      SRamProg.seqList ((List.finRange (2 * n)).reverse.map fun k : Fin (2 * n) =>
        SRamProg.seqList [
          .instr (.loadConst reg2 (sramWrap W (matFyOut n + k.val))),
          .instr (.loadMem reg1 reg2),
          .instr (.loadConst reg7 (sramWrap W (k.val * (2 * n) + k.val))),
          .instr (.addMod reg7 reg7 reg1),
          sramAppendIndexedGateSlot (matMaxSwap n) (matSwapTab n D) (matSwapLen n D) (matMaxSwap n)
            reg7 reg11 reg12 reg13 reg14 reg15 reg16 reg17 reg18
        ])
    let pSynth : SRamProg 24 M_mem W := SRamProg.seqList [
      .instr (.loadConst reg11 (sramWrap W (matGateBuf n D))),
      pSwaps,
      .instr (.loadConst reg2 (sramWrap W (matSaveA n D))),
      .instr (.loadMem reg7 reg2),
      .instr (.addMod reg7 reg7 reg7),
      .instr (.loadConst reg2 (sramWrap W (matSaveB n D))),
      .instr (.loadMem reg1 reg2),
      .instr (.addMod reg7 reg7 reg1),
      sramAppendIndexedGateSlot (matMaxSwap n) (matShiftTab n D) (matShiftLen n D) (matMaxSwap n)
        reg7 reg11 reg12 reg13 reg14 reg15 reg16 reg17 reg18,
      .instr (.loadConst reg12 (sramWrap W (matGateBuf n D))),
      .instr (.subMod reg19 reg11 reg12)
    ]
    let progPost : SRamProg 24 M_mem W :=
      sramBraidReadoutLoop n (matFyOut n) (matMeas n D) (matOut n D)
        reg0 reg1 reg2 reg3 reg4 reg5 reg6 reg7 reg8 reg9 reg10
    sramWorstBitOps (.seq pFY (.seq pTerm (.seq pCoin pSynth))) +
      (matMaxLen n + (1 * n + 0)) * sramMemOpCost M_mem W +
      sramWorstBitOps progPost ≤ realizedShotBitOpsCap n D n pBits := by
  intro M_mem W pFY pCDF pTerm pCoin pSwaps pSynth progPost
  set Bsz := D + n + n + 1
  set U := pBits + D + n + n + 48
  obtain ⟨hW_le, hM_le⟩ := shot_bitOps_arith_helper hW1 hM_lt (shotW_le n D n pBits)
  change sramWordWidth W ≤ 4 * U at hW_le
  change sramMemOpCost M_mem W ≤ 8 * U at hM_le
  have hclogD : Nat.clog 2 (max 2 D) ≤ D + 2 := by
    have := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr (le_of_lt (Nat.lt_two_pow_self (n := max 2 D)))
    omega
  have hclog2n : Nat.clog 2 (max 2 (2 * n)) ≤ 2 * n + 2 := by
    have := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr (le_of_lt (Nat.lt_two_pow_self (n := max 2 (2 * n))))
    omega
  have hB1 : 1 ≤ Bsz := by dsimp [Bsz]; omega
  have hU48 : 48 ≤ U := by dsimp [U]; omega
  have hB12 : Bsz ≤ Bsz ^ 2 := by nlinarith
  have hU12 : U ≤ U ^ 2 := by nlinarith
  have hsqW : (sramWordWidth W) ^ 2 ≤ (4 * U) ^ 2 := Nat.pow_le_pow_left hW_le 2
  have hS : matMaxSwap n ≤ 10 * Bsz := by unfold matMaxSwap; dsimp [Bsz]; omega
  have hL : matMaxLen n ≤ 30 * Bsz ^ 2 := by unfold matMaxLen; dsimp [Bsz]; ring_nf; omega
  have hBU : Bsz ≤ U := by dsimp [Bsz, U]; omega
  have hpU : pBits ≤ U := by dsimp [U]; omega
  have hu2 : U ^ 2 ≤ Bsz * U ^ 2 := Nat.le_mul_of_pos_left _ hB1
  have hb2u : Bsz * U ^ 2 ≤ Bsz ^ 2 * U ^ 2 := Nat.mul_le_mul_right _ hB12
  have hbu2 := Nat.mul_le_mul_right U hBU
  have hfy_bd : sramWorstBitOps pFY ≤ 1200 * Bsz ^ 2 * U ^ 2 := by
    have h1 := sramFisherYatesDraw_worstBitOps (M_mem := M_mem) (W := W) (2 * n) 0 (matFyC n) (matFyOut n) pBits
      reg0 reg1 reg2 reg3 reg4 reg5 reg6 reg7 reg8 reg9 reg10
    have ha : 24 * (2 * n) + 25 * Nat.clog 2 (max 2 (2 * n)) + 8 * pBits + 36 ≤ 100 * U := by dsimp [U]; omega
    have hb : 2 * (2 * n) + Nat.clog 2 (max 2 (2 * n)) + 2 ≤ 6 * Bsz := by dsimp [Bsz]; omega
    have h2nB : 2 * n ≤ Bsz := by dsimp [Bsz]; omega
    calc sramWorstBitOps pFY
        ≤ (2 * n) * ((100 * U) * (4 * U) + (6 * Bsz) * (8 * U) + U) :=
          h1.trans (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul ha hW_le) (Nat.mul_le_mul hb hM_le)) hpU))
      _ ≤ Bsz * ((100 * U) * (4 * U) + (6 * Bsz) * (8 * U) + U) := Nat.mul_le_mul_right _ h2nB
      _ ≤ Bsz * (1200 * U ^ 2) := Nat.mul_le_mul_left _ (by linarith only [hbu2, hU12])
      _ ≤ 1200 * Bsz ^ 2 * U ^ 2 := by linarith only [hb2u]
  have hcdf_bd : sramWorstBitOps pCDF ≤ 400 * Bsz * U ^ 2 := by
    have h1 := sramBuildAndSampleCDF_worstBitOps_le (M_mem := M_mem) (W := W) D (matTermW n) (matTermC n D) pBits
      reg0 reg1 reg2 reg3 reg4 reg5 reg6 reg7 reg8 reg9 reg10
    have ha : 24 * D + 25 * Nat.clog 2 (max 2 D) + 8 * pBits + 32 ≤ 60 * U := by dsimp [U]; omega
    have hb : 2 * D + Nat.clog 2 (max 2 D) + 1 ≤ 4 * Bsz := by dsimp [Bsz]; omega
    calc sramWorstBitOps pCDF
        ≤ (60 * U) * (4 * U) + (4 * Bsz) * (8 * U) + U :=
          h1.trans (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul ha hW_le) (Nat.mul_le_mul hb hM_le)) hpU)
      _ ≤ 400 * Bsz * U ^ 2 := by linarith only [hu2, hU12, hbu2]
  have hslot_bd : 16 * (sramWordWidth W) ^ 2 + (17 * matMaxSwap n + 28) * sramWordWidth W +
      (2 * matMaxSwap n + 1) * sramMemOpCost M_mem W + 12 * sramWordWidth W + sramMemOpCost M_mem W ≤
      2000 * Bsz * U ^ 2 := by
    have hw := Nat.mul_le_mul (show 17 * matMaxSwap n + 28 ≤ 198 * Bsz by omega) hW_le
    have hm := Nat.mul_le_mul (show 2 * matMaxSwap n + 1 ≤ 21 * Bsz by omega) hM_le
    linarith only [hsqW, hw, hm, hW_le, hM_le, hU12, hbu2, hu2, hU48]
  have hsw_step_bd : ∀ k : Fin (2 * n),
      sramWorstBitOps (SRamProg.seqList (M_mem := M_mem) (W := W) [
        .instr (.loadConst reg2 (sramWrap W (matFyOut n + k.val))),
        .instr (.loadMem reg1 reg2),
        .instr (.loadConst reg7 (sramWrap W (k.val * (2 * n) + k.val))),
        .instr (.addMod reg7 reg7 reg1),
        sramAppendIndexedGateSlot (matMaxSwap n) (matSwapTab n D) (matSwapLen n D) (matMaxSwap n)
          reg7 reg11 reg12 reg13 reg14 reg15 reg16 reg17 reg18]) ≤ 2000 * Bsz * U ^ 2 := fun k => by
    have happ := sramAppendIndexedGateSlot_worstBitOps (M_mem := M_mem) (W := W)
      (matMaxSwap n) (matSwapTab n D) (matSwapLen n D) (matMaxSwap n) reg7 reg11 reg12 reg13 reg14 reg15 reg16 reg17 reg18
    simp only [SRamProg.seqList, sramWorstBitOps, sramInstrCost, sramAluCost]
    linarith only [happ, hslot_bd]
  have hsw_bd : sramWorstBitOps pSwaps ≤ 2000 * Bsz ^ 2 * U ^ 2 := by
    dsimp only [pSwaps]
    rw [SRamProg.seqList_worstBitOps, List.map_map]
    have hle : ∀ x ∈ (List.finRange (2 * n)).reverse.map (sramWorstBitOps (M_mem := M_mem) (W := W) ∘ fun k : Fin (2 * n) =>
        SRamProg.seqList [
          .instr (.loadConst reg2 (sramWrap W (matFyOut n + k.val))),
          .instr (.loadMem reg1 reg2),
          .instr (.loadConst reg7 (sramWrap W (k.val * (2 * n) + k.val))),
          .instr (.addMod reg7 reg7 reg1),
          sramAppendIndexedGateSlot (matMaxSwap n) (matSwapTab n D) (matSwapLen n D) (matMaxSwap n)
            reg7 reg11 reg12 reg13 reg14 reg15 reg16 reg17 reg18]), x ≤ 2000 * Bsz * U ^ 2 := by
      intro x hx; rcases List.mem_map.mp hx with ⟨k, _, rfl⟩; exact hsw_step_bd k
    have hsum := List.sum_le_length_nsmul _ _ hle
    simp only [List.length_map, List.length_reverse, List.length_finRange, smul_eq_mul] at hsum
    have h2nB : 2 * n ≤ Bsz := by dsimp [Bsz]; omega
    exact hsum.trans (by calc (2 * n) * (2000 * Bsz * U ^ 2) ≤ Bsz * (2000 * Bsz * U ^ 2) := Nat.mul_le_mul_right _ h2nB
      _ = 2000 * Bsz ^ 2 * U ^ 2 := by ring)
  have hsh_bd : sramWorstBitOps (sramAppendIndexedGateSlot (M_mem := M_mem) (W := W)
      (matMaxSwap n) (matShiftTab n D) (matShiftLen n D) (matMaxSwap n)
      reg7 reg11 reg12 reg13 reg14 reg15 reg16 reg17 reg18) ≤ 2000 * Bsz * U ^ 2 := by
    have happ := sramAppendIndexedGateSlot_worstBitOps (M_mem := M_mem) (W := W)
      (matMaxSwap n) (matShiftTab n D) (matShiftLen n D) (matMaxSwap n) reg7 reg11 reg12 reg13 reg14 reg15 reg16 reg17 reg18
    exact happ.trans (by omega)
  have hpost_bd : sramWorstBitOps progPost ≤ 2000 * Bsz ^ 2 * U ^ 2 := by
    have h3 := sramBraidReadoutLoop_worstBitOps (M_mem := M_mem) (W := W) n (matFyOut n) (matMeas n D) (matOut n D)
      reg0 reg1 reg2 reg3 reg4 reg5 reg6 reg7 reg8 reg9 reg10
    have hnB : n ≤ Bsz := by dsimp [Bsz]; omega
    have hnn : n * n ≤ Bsz ^ 2 := by dsimp [Bsz]; ring_nf; omega
    calc sramWorstBitOps progPost
        ≤ n * ((200 * n + 64) * (4 * U) + (4 * n + 2) * (8 * U)) :=
          h3.trans (Nat.mul_le_mul_left n (Nat.add_le_add (Nat.mul_le_mul_left _ hW_le) (Nat.mul_le_mul_left _ hM_le)))
      _ = (832 * (n * n) + 272 * n) * U := by ring
      _ ≤ (832 * Bsz ^ 2 + 272 * Bsz ^ 2) * U := Nat.mul_le_mul_right _ (by omega)
      _ ≤ 2000 * Bsz ^ 2 * U ^ 2 := by linarith only [Nat.mul_le_mul_left (Bsz ^ 2) hU12, Nat.zero_le (Bsz ^ 2 * U)]
  have hmeas_bd : (matMaxLen n + (1 * n + 0)) * sramMemOpCost M_mem W ≤ 300 * Bsz ^ 2 * U ^ 2 := by
    have : matMaxLen n + (1 * n + 0) ≤ 32 * Bsz ^ 2 := by
      have hn : n ≤ Bsz := by dsimp [Bsz]; omega
      omega
    exact (Nat.mul_le_mul this hM_le).trans (by linarith only [Nat.mul_le_mul_left (Bsz ^ 2) hU12, Nat.zero_le (Bsz ^ 2 * U)])
  have hprep_le : sramWorstBitOps (.seq pFY (.seq pTerm (.seq pCoin pSynth))) ≤
      sramWorstBitOps pFY + sramWorstBitOps pCDF + sramWorstBitOps pSwaps +
      sramWorstBitOps (sramAppendIndexedGateSlot (M_mem := M_mem) (W := W)
        (matMaxSwap n) (matShiftTab n D) (matShiftLen n D) (matMaxSwap n)
        reg7 reg11 reg12 reg13 reg14 reg15 reg16 reg17 reg18) +
      40 * sramWordWidth W + 5 * sramMemOpCost M_mem W + 1 := by
    simp only [pTerm, pCoin, pSynth, SRamProg.seqList, sramWorstBitOps, sramInstrCost, sramAluCost]
    omega
  unfold realizedShotBitOpsCap
  refine le_trans ?_ (Nat.le_add_right _ _)
  change _ ≤ 20000 * Bsz ^ 2 * U ^ 2
  linarith only [hfy_bd, hcdf_bd, hsw_bd, hsh_bd, hpost_bd, hmeas_bd, hW_le, hM_le, hU48, hU12, hu2, hb2u, hprep_le]

private def matchGateCell {q : ℕ} (W : ℕ) (w : List (CliffordTGate q)) (j : ℕ) : Fin (2^W) :=
  if hj : j < w.length then encodeCliffordTGate W w[j] else sramZero W

private lemma matchGateCell_eq {q : ℕ} (W : ℕ) (w : List (CliffordTGate q)) (j : ℕ) (hj : j < w.length) :
    matchGateCell W w j = encodeCliffordTGate W w[j] := by
  exact dif_pos hj

private lemma match_save {M W a : ℕ} (ha : a < M) (hm : M < 2^W)
    (coins : ℕ → Bool) (s : SRamState 24 M W) :
    let s' := sramFinalState (.seq (.instr (.loadConst reg2 (sramWrap W a))) (.instr (.storeMem reg2 reg7))) coins s
    s'.mem = Function.update s.mem ⟨a,ha⟩ (s.regs reg7) ∧ s'.coinIdx = s.coinIdx := by
  have hM : 0 < M := by omega
  simp only [sramFinalState, execSRam_seq, execSRam_instr, execSRamInstr,
    SRamState.setReg, SRamState.writeMemNat, SRamState.setMem, hM, ↓reduceDIte,
    Function.update_self, Function.update_of_ne (by decide : reg7 ≠ reg2),
    sramWrap_val_of_lt (lt_trans ha hm), Nat.mod_eq_of_lt ha, and_self]

private lemma match_one_coin (f : BitWord 1 → ℝ) (g : Bool → ℝ)
    (h : ∀ b, f (fun _ => b) = g b) :
    probExpect (ramUnifBitWordDist 1) f = probExpect fairBoolDist g := by
  let e : Bool ≃ BitWord 1 :=
    { toFun := fun b _ => b
      invFun := fun c => c 0
      left_inv := fun _ => rfl
      right_inv := fun c => funext fun i => by
        have hi : i = 0 := Fin.ext (by omega)
        subst i
        rfl }
  unfold probExpect
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun b _ => ?_
  change (1 : ℝ) / 2 ^ 1 * f (fun _ => b) = (1 / 2 : ℝ) * g b
  rw [h, pow_one]

/-- **Zero-HOAS Pure-Clifford Single-Copy Random-Matching Shot (`B ≥ 1`, `k = 1`, `q_anc = 0`):**
    Samples `tup` via `sramFisherYatesDraw (2 * n)` (`O(n²)` weight table, ZERO `(2n)!` table!),
    samples `a` via `sramBuildAndSampleCDF` (`D6`), draws `b` via `drawCoin`, synthesizes
    `majoranaBraidWord n tup ++ majoranaShiftWord n (H.supp a) sgn` (`≤ 16n² + 12n + 2` pure-Clifford
    gates from an `O(n³ + |H.ι| * n)` table!), measures `qMeasureDynamic 1 h1 0` (`n` live qubits,
    `0` ancillas), and evaluates all `n` matching readouts via `sramBraidReadoutLoop`, achieving TV
    `≤ (|H.ι| + 4 * n²) * 2^{-pBits}` against `randomMatchingPOVM H hlam`! -/
theorem realizedMatchShot_exists {n B : ℕ} (h1 : 1 ≤ B) (H : FermionicObjective n)
    (hlam : 0 < H.lambdaH) {pBits : ℕ} (hp : 1 ≤ pBits) :
    ∃ (M_mem W : ℕ) (P : RealizedProtocol n B 24 M_mem W) (init : SRamState 24 M_mem W)
      (extract : SRamState 24 M_mem W →
        Fin (Fintype.card ((Equiv.Perm (Fin (2 * n)) × (H.ι × Bool)) × (Fin n → Bool)))),
      isPureCliffordStatic P ∧
      AllExecutedCircuitsPureClifford P init ∧
      P.worstCopies = 1 ∧
      P.worstPeakQubits = n ∧
      P.worstGates = 16 * n ^ 2 + 12 * n + 2 ∧
      2 * Fintype.card H.ι * sramMemOpCost M_mem W ≤ P.worstBitOps ∧
      P.worstBitOps ≤ realizedShotBitOpsCap n (Fintype.card H.ι) n pBits ∧
      ∀ ρ : MState (QubitVec n),
        tvDist
          (probMap (fun τ => extract (CostedBatchProtocol.transcriptOut τ))
            ((P.toCosted init).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)))
          ((randomMatchingPOVM H hlam).measure (ρ ⊗ᴹ^ 1)) ≤
          ((Fintype.card H.ι : ℝ) + 4 * (n : ℝ) ^ 2) * (2 : ℝ) ^ (-(pBits : ℝ)) := by
  classical
  have hne : Nonempty H.ι := (objectiveTermDist H hlam).nonempty
  set D := Fintype.card H.ι
  have hD_pos : 1 ≤ D := @Fintype.card_pos H.ι _ hne
  let eι : H.ι ≃ Fin D := Fintype.equivFin H.ι
  let qD : ProbDistribution (Fin D) := ProbDistribution.congr eι (objectiveTermDist H hlam)
  have h1n : n = 1 * n + 0 := by omega
  let wSwap : Fin (2 * n) → Fin (2 * n) → List (CliffordTGate (1 * n + 0)) := fun u v =>
    reindexCliffordTWord h1n (majoranaSwapWord n u v)
  let sgnOf : Fin D → Bool → ℝ := fun a b =>
    if b then FermionicObjective.coeffSign (H.coeff (eι.symm a))
    else -FermionicObjective.coeffSign (H.coeff (eι.symm a))
  let wShift : Fin D → Bool → List (CliffordTGate (1 * n + 0)) := fun a b =>
    reindexCliffordTWord h1n (majoranaShiftWord n (H.supp (eι.symm a)) (sgnOf a b))
  have hwSwap_len : ∀ u v : Fin (2 * n), (wSwap u v).length ≤ matMaxSwap n := fun u v => by
    dsimp only [wSwap]; unfold matMaxSwap; rw [reindexCliffordTWord_length]; exact majoranaSwapWord_length_le n u v
  have hwShift_len : ∀ (a : Fin D) (b : Bool), (wShift a b).length ≤ matMaxSwap n := fun a b => by
    dsimp only [wShift]; unfold matMaxSwap; rw [reindexCliffordTWord_length]; exact majoranaShiftWord_length_le n _ _
  set M_mem : ℕ := matMemSize n D
  set W : ℕ := shotW n D n pBits
  have hW24 : 24 ≤ W := shotW_ge_24 n D n pBits
  have hW1 : 1 ≤ W := by omega
  have hW2 : 2 ≤ W := by omega
  have hpW : pBits ≤ W := shotW_p_le n D n pBits
  have h2p_lt : 2 ^ pBits < 2 ^ W := shotW_two_pow_p_lt n D n pBits
  have hwb : 1 * n + 0 ≤ 2 ^ sramGateWireBits W := by
    have := shotW_wireBits_ge n D n pBits; dsimp only [W]; omega
  have hM_lt : M_mem < 2 ^ W := shot_mem_lt_two_pow_W (matMemSize_le n D)
  have hM_pos : 0 < M_mem := by dsimp [M_mem]; unfold matMemSize; omega
  have h1lt : 1 < 2 ^ W := lt_of_lt_of_le (by decide : 1 < 2 ^ 24) (Nat.pow_le_pow_right (by omega) hW24)
  -- Initial RAM memory holding FY weights, term weights, swap table, and shift table
  let initMem : Fin M_mem → Fin (2 ^ W) := fun addr =>
    if h1' : addr.val < (2 * n) * (2 * n) then
      if hn0 : 0 < 2 * n then
        let kIdx := addr.val / (2 * n)
        let jIdx := addr.val % (2 * n)
        if hk : kIdx < 2 * n then
          if hj : jIdx < 2 * n - kIdx then
            sramWrap W (roundCumProbWeightNat (unifFinDist (2 * n - kIdx) (by omega)) pBits ⟨jIdx, hj⟩)
          else sramZero W
        else sramZero W
      else sramZero W
    else if h2' : matTermW n ≤ addr.val ∧ addr.val < matTermW n + D then
      sramWrap W (roundCumProbWeightNat qD pBits ⟨addr.val - matTermW n, by omega⟩)
    else if h3' : matSwapLen n D ≤ addr.val ∧ addr.val < matSwapLen n D + (2 * n) * (2 * n) then
      if hn0 : 0 < 2 * n then
        let off := addr.val - matSwapLen n D
        let uIdx := off / (2 * n)
        let vIdx := off % (2 * n)
        if hu : uIdx < 2 * n then
          sramWrap W (wSwap ⟨uIdx, hu⟩ ⟨vIdx, Nat.mod_lt _ hn0⟩).length
        else sramZero W
      else sramZero W
    else if h4' : matSwapTab n D ≤ addr.val ∧ addr.val < matSwapTab n D + (2 * n) * (2 * n) * matMaxSwap n then
      if hn0 : 0 < 2 * n then
        let off := addr.val - matSwapTab n D
        let slot := off / matMaxSwap n
        let jIdx := off % matMaxSwap n
        let uIdx := slot / (2 * n)
        let vIdx := slot % (2 * n)
        if hu : uIdx < 2 * n then
          matchGateCell W (wSwap ⟨uIdx, hu⟩ ⟨vIdx, Nat.mod_lt _ hn0⟩) jIdx
        else sramZero W
      else sramZero W
    else if h5' : matShiftLen n D ≤ addr.val ∧ addr.val < matShiftLen n D + 2 * D then
      let off := addr.val - matShiftLen n D
      let aIdx := off / 2
      let bBit := decide (off % 2 = 1)
      if ha : aIdx < D then sramWrap W (wShift ⟨aIdx, ha⟩ bBit).length else sramZero W
    else if h6' : matShiftTab n D ≤ addr.val ∧ addr.val < matShiftTab n D + 2 * D * matMaxSwap n then
      let off := addr.val - matShiftTab n D
      let slot := off / matMaxSwap n
      let jIdx := off % matMaxSwap n
      let aIdx := slot / 2
      let bBit := decide (slot % 2 = 1)
      if ha : aIdx < D then
        matchGateCell W (wShift ⟨aIdx, ha⟩ bBit) jIdx
      else sramZero W
    else sramZero W
  let init : SRamState 24 M_mem W := ⟨fun _ => sramZero W, initMem, 0⟩
  let pFY : SRamProg 24 M_mem W :=
    sramFisherYatesDraw (2 * n) 0 (matFyC n) (matFyOut n) pBits
      reg0 reg1 reg2 reg3 reg4 reg5 reg6 reg7 reg8 reg9 reg10
  let pCDF : SRamProg 24 M_mem W :=
    sramBuildAndSampleCDF D (matTermW n) (matTermC n D) pBits
      reg0 reg1 reg2 reg3 reg4 reg5 reg6 reg7 reg8 reg9 reg10
  let pTerm : SRamProg 24 M_mem W := SRamProg.seqList [
    pCDF, .instr (.loadConst reg2 (sramWrap W (matSaveA n D))), .instr (.storeMem reg2 reg7)]
  let pCoin : SRamProg 24 M_mem W := SRamProg.seqList [
    .instr (.drawCoin reg7),
    .instr (.loadConst reg2 (sramWrap W (matSaveB n D))),
    .instr (.storeMem reg2 reg7)]
  let swapStep : Fin (2 * n) → SRamProg 24 M_mem W := fun k =>
    SRamProg.seqList [
      .instr (.loadConst reg2 (sramWrap W (matFyOut n + k.val))),
      .instr (.loadMem reg1 reg2),
      .instr (.loadConst reg7 (sramWrap W (k.val * (2 * n) + k.val))),
      .instr (.addMod reg7 reg7 reg1),
      sramAppendIndexedGateSlot (matMaxSwap n) (matSwapTab n D) (matSwapLen n D) (matMaxSwap n)
        reg7 reg11 reg12 reg13 reg14 reg15 reg16 reg17 reg18
    ]
  let pSwaps : SRamProg 24 M_mem W :=
    SRamProg.seqList ((List.finRange (2 * n)).reverse.map swapStep)
  let pSynth : SRamProg 24 M_mem W := SRamProg.seqList [
    .instr (.loadConst reg11 (sramWrap W (matGateBuf n D))),
    pSwaps,
    .instr (.loadConst reg2 (sramWrap W (matSaveA n D))),
    .instr (.loadMem reg7 reg2),
    .instr (.addMod reg7 reg7 reg7),
    .instr (.loadConst reg2 (sramWrap W (matSaveB n D))),
    .instr (.loadMem reg1 reg2),
    .instr (.addMod reg7 reg7 reg1),
    sramAppendIndexedGateSlot (matMaxSwap n) (matShiftTab n D) (matShiftLen n D) (matMaxSwap n)
      reg7 reg11 reg12 reg13 reg14 reg15 reg16 reg17 reg18,
    .instr (.loadConst reg12 (sramWrap W (matGateBuf n D))),
    .instr (.subMod reg19 reg11 reg12)
  ]
  let progPrep : SRamProg 24 M_mem W := .seq pFY (.seq pTerm (.seq pCoin pSynth))
  let progPost : SRamProg 24 M_mem W :=
    sramBraidReadoutLoop n (matFyOut n) (matMeas n D) (matOut n D)
      reg0 reg1 reg2 reg3 reg4 reg5 reg6 reg7 reg8 reg9 reg10
  let P : RealizedProtocol n B 24 M_mem W :=
    realizedDynShot 1 h1 progPrep (matGateBuf n D) reg19 (matMaxLen n) (matMeas n D) progPost
  have hsaveA_ltM : matSaveA n D < M_mem := by
    dsimp [M_mem]; unfold matMemSize matOut matMeas matGateBuf matShiftTab matShiftLen matSwapTab matSwapLen matSaveB matSaveA; omega
  have hsaveB_ltM : matSaveB n D < M_mem := by
    dsimp [M_mem]; unfold matMemSize matOut matMeas matGateBuf matShiftTab matShiftLen matSwapTab matSwapLen matSaveB; omega
  let extractTup : SRamState 24 M_mem W → FisherYatesTuple (2 * n) := fun st k =>
    ⟨(st.mem ⟨matFyOut n + k.val, by
      dsimp [M_mem]; unfold matMemSize matOut matMeas matGateBuf matShiftTab matShiftLen matSwapTab matSwapLen matSaveB matSaveA matTermC matTermW; omega⟩).val % (2 * n - k.val),
      Nat.mod_lt _ (by omega)⟩
  let extract : SRamState 24 M_mem W →
      Fin (Fintype.card ((Equiv.Perm (Fin (2 * n)) × (H.ι × Bool)) × (Fin n → Bool))) := fun st =>
    let π := fisherYatesEquiv (2 * n) (extractTup st)
    let aFin : Fin D := ⟨(st.mem ⟨matSaveA n D, hsaveA_ltM⟩).val % D, Nat.mod_lt _ hD_pos⟩
    let bBit : Bool := decide ((st.mem ⟨matSaveB n D, hsaveB_ltM⟩).val = 1)
    let yVec : Fin n → Bool := fun j =>
      decide ((st.mem ⟨matOut n D + j.val, by dsimp [M_mem]; unfold matMemSize; omega⟩).val = 1)
    Fintype.equivFin ((Equiv.Perm (Fin (2 * n)) × (H.ι × Bool)) × (Fin n → Bool))
      ((π, (eι.symm aFin, bBit)), yVec)
  -- Coin counts
  have hpFY_coins : sramMaxCoins pFY = 2 * n * pBits := sramFisherYatesDraw_maxCoins _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hpTerm_coins : sramMaxCoins pTerm = pBits := by
    simp [pTerm, pCDF, SRamProg.seqList, sramMaxCoins, sramInstrCoins, sramBuildAndSampleCDF_maxCoins]
  have hpCoin_coins : sramMaxCoins pCoin = 1 := by
    simp [pCoin, SRamProg.seqList, sramMaxCoins, sramInstrCoins]
  have hpSwaps_coins : sramMaxCoins pSwaps = 0 := by
    dsimp only [pSwaps]; rw [SRamProg.seqList_maxCoins, List.map_map]
    exact List.sum_eq_zero fun x hx => by
      rcases List.mem_map.mp hx with ⟨k, _, rfl⟩
      simp [swapStep, SRamProg.seqList, sramMaxCoins, sramInstrCoins, sramAppendIndexedGateSlot_maxCoins]
  have hpSynth_coins : sramMaxCoins pSynth = 0 := by
    simp [pSynth, SRamProg.seqList, sramMaxCoins, sramInstrCoins, hpSwaps_coins,
      sramAppendIndexedGateSlot_maxCoins]
  have hprep_coins : sramMaxCoins progPrep = 2 * n * pBits + (pBits + 1) := by
    simp [progPrep, sramMaxCoins, hpFY_coins, hpTerm_coins, hpCoin_coins, hpSynth_coins]
  have hprep_ne0 : sramMaxCoins progPrep ≠ 0 := by omega
  have hpost_coins : sramMaxCoins progPost = 0 := sramBraidReadoutLoop_maxCoins _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  -- Initial memory lemmas for FY weights and term weights
  have hfyW_init : ∀ (k : Fin (2 * n)) (j : Fin (2 * n - k.val)),
      (init.mem ⟨0 + k.val * (2 * n) + j.val, by
        have := fy_offset_lt_sq k.isLt j.isLt
        dsimp [M_mem]; unfold matMemSize matOut matMeas matGateBuf matShiftTab matShiftLen matSwapTab matSwapLen matSaveB matSaveA matTermC matTermW matFyOut matFyC; omega⟩).val =
      roundCumProbWeightNat (unifFinDist (2 * n - k.val) (by omega)) pBits j := fun k j => by
    have hn0 : 0 < 2 * n := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
    have hkj : k.val * (2 * n) + j.val < (2 * n) * (2 * n) := fy_offset_lt_sq k.isLt j.isLt
    have hjlt : j.val < 2 * n := by omega
    have hdiv : (k.val * (2 * n) + j.val) / (2 * n) = k.val := by
      rw [Nat.add_comm, Nat.mul_comm k.val (2 * n), Nat.add_mul_div_left _ _ hn0, Nat.div_eq_of_lt hjlt, zero_add]
    have hmod : (k.val * (2 * n) + j.val) % (2 * n) = j.val := by
      rw [Nat.add_comm, Nat.mul_comm k.val (2 * n), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hjlt]
    have hltW := lt_of_le_of_lt (roundCumProbWeightNat_le (unifFinDist (2 * n - k.val) (by omega)) pBits j) h2p_lt
    simp only [init, initMem, zero_add, hkj, hn0, hdiv, hmod, k.isLt, j.isLt, ↓reduceDIte, sramWrap_val_of_lt hltW]
    have aux : ∀ d (h : d = k.val) (h₁ : 0 < 2 * n - d) (h₂ : j.val < 2 * n - d),
        (sramWrap W (roundCumProbWeightNat (unifFinDist (2 * n - d) h₁) pBits ⟨j.val, h₂⟩)).val =
        roundCumProbWeightNat (unifFinDist (2 * n - k.val) (by omega)) pBits j := by
      intro d h h₁ h₂
      subst d
      exact sramWrap_val_of_lt hltW
    exact aux _ hdiv (by omega) (by omega)
  have hfyW_sum : ∀ k : Fin (2 * n),
      (∑ j : Fin (2 * n - k.val), (init.mem ⟨0 + k.val * (2 * n) + j.val, by
        have := fy_offset_lt_sq k.isLt j.isLt
        dsimp [M_mem]; unfold matMemSize matOut matMeas matGateBuf matShiftTab matShiftLen matSwapTab matSwapLen matSaveB matSaveA matTermC matTermW matFyOut matFyC; omega⟩).val) = 2 ^ pBits := fun k => by
    simp_rw [hfyW_init]; exact roundCumProbWeightNat_sum _ pBits
  have htermW_init : ∀ j : Fin D, (init.mem ⟨matTermW n + j.val, by
      dsimp [M_mem]; unfold matMemSize matOut matMeas matGateBuf matShiftTab matShiftLen matSwapTab matSwapLen matSaveB matSaveA matTermC; omega⟩).val = roundCumProbWeightNat qD pBits j := fun j => by
    have hnot1 : ¬ (matTermW n + j.val < (2 * n) * (2 * n)) := by unfold matTermW matFyOut matFyC; omega
    have h2' : matTermW n ≤ matTermW n + j.val ∧ matTermW n + j.val < matTermW n + D := by omega
    have hltW := lt_of_le_of_lt (roundCumProbWeightNat_le qD pBits j) h2p_lt
    simp only [init, initMem, hnot1, h2', and_self, ↓reduceDIte, Nat.add_sub_cancel_left, sramWrap_val_of_lt hltW]
  have htermW_sum : (∑ j : Fin D, (init.mem ⟨matTermW n + j.val, by
      dsimp [M_mem]; unfold matMemSize matOut matMeas matGateBuf matShiftTab matShiftLen matSwapTab matSwapLen matSaveB matSaveA matTermC; omega⟩).val) = 2 ^ pBits := by
    simp_rw [htermW_init]; exact roundCumProbWeightNat_sum qD pBits
  -- Frame specs for `pFY`, `pTerm`, `pCoin`
  have hpFY_spec : ∀ coins : ℕ → Bool,
      let s1 := sramFinalState pFY coins init
      (∀ k : Fin (2 * n), (s1.mem ⟨matFyOut n + k.val, by
        dsimp [M_mem]; unfold matMemSize matOut matMeas matGateBuf matShiftTab matShiftLen matSwapTab matSwapLen matSaveB matSaveA matTermC matTermW; omega⟩).val < 2 * n - k.val) ∧
      (∀ a : Fin M_mem, matTermW n ≤ a.val → s1.mem a = init.mem a) ∧
      s1.coinIdx = init.coinIdx + 2 * n * pBits := by
    intro coins
    have hfy := sramFisherYatesDraw_frame_and_coins (M_mem := M_mem) (m := 2 * n) (wBase := 0) (cBase := matFyC n) (outBase := matFyOut n) (rIdx := reg0) (rAcc := reg1) (rAddr := reg2) (rVal := reg3) (rOne := reg4) (rTarget := reg5) (rTmp := reg6) (rLo := reg7) (rHi := reg8) (rMid := reg9) (rCmp := reg10) hW1 hpW
      (by dsimp [M_mem]; unfold matMemSize matOut matMeas matGateBuf matShiftTab matShiftLen matSwapTab matSwapLen matSaveB matSaveA matTermC matTermW matFyOut matFyC; omega)
      (by dsimp [M_mem]; unfold matMemSize matOut matMeas matGateBuf matShiftTab matShiftLen matSwapTab matSwapLen matSaveB matSaveA matTermC matTermW matFyOut; omega)
      (by dsimp [M_mem]; unfold matMemSize matOut matMeas matGateBuf matShiftTab matShiftLen matSwapTab matSwapLen matSaveB matSaveA matTermC matTermW; omega)
      (by have : 2 * (2 * n) < M_mem := by
            dsimp [M_mem]; unfold matMemSize matOut matMeas matGateBuf matShiftTab matShiftLen matSwapTab matSwapLen matSaveB matSaveA matTermC matTermW matFyOut matFyC; omega
          omega)
      hM_lt h2p_lt (Or.inl (by unfold matFyC; omega)) (Or.inl (by unfold matFyOut matFyC; omega))
      (Or.inl (by unfold matFyOut; omega)) (by decide) coins init hfyW_sum
    exact ⟨hfy.1, fun a ha => hfy.2.1 a (Or.inr (by unfold matTermW matFyOut at ha; omega))
      (Or.inr (by unfold matTermW at ha; omega)), hfy.2.2⟩
  have hpTerm_spec : ∀ (s1 : SRamState 24 M_mem W) (coins : ℕ → Bool),
      (∀ a : Fin M_mem, matTermW n ≤ a.val → s1.mem a = init.mem a) →
      let s0 := sramFinalState pCDF coins s1
      let s2 := sramFinalState pTerm coins s1
      (s0.regs reg7).val < D ∧
      (s2.mem ⟨matSaveA n D, hsaveA_ltM⟩).val = (s0.regs reg7).val ∧
      (∀ a : Fin M_mem, (a.val < matTermC n D ∨ matSaveB n D ≤ a.val) → s2.mem a = s1.mem a) ∧
      s2.coinIdx = s1.coinIdx + pBits := by
    intro s1 coins hs1
    have hw_s1 : (∑ j : Fin D, (s1.mem ⟨matTermW n + j.val, by
        dsimp [M_mem]; unfold matMemSize matOut matMeas matGateBuf matShiftTab matShiftLen matSwapTab matSwapLen matSaveB matSaveA matTermC; omega⟩).val) = 2 ^ pBits := by
      rw [← htermW_sum]
      refine Finset.sum_congr rfl fun j _ => congrArg Fin.val (hs1 _ (by dsimp; omega))
    set s0 := sramFinalState pCDF coins s1
    have hcdf := sramBuildAndSampleCDF_frame_nodup (M_mem := M_mem) (wBase := matTermW n) (cBase := matTermC n D) (rIdx := reg0) (rAcc := reg1) (rAddr := reg2) (rVal := reg3) (rOne := reg4) (rTarget := reg5) (rTmp := reg6) (rLo := reg7) (rHi := reg8) (rMid := reg9) (rCmp := reg10) hW1 hD_pos hpW
      (by dsimp [M_mem]; unfold matMemSize matOut matMeas matGateBuf matShiftTab matShiftLen matSwapTab matSwapLen matSaveB matSaveA matTermC; omega)
      (by dsimp [M_mem]; unfold matMemSize matOut matMeas matGateBuf matShiftTab matShiftLen matSwapTab matSwapLen matSaveB matSaveA; omega)
      (by have : 2 * D < M_mem := by
            dsimp [M_mem]; unfold matMemSize matOut matMeas matGateBuf matShiftTab matShiftLen matSwapTab matSwapLen matSaveB matSaveA matTermC; omega
          omega)
      hM_lt (Or.inl (by unfold matTermC; omega)) (by decide) coins s1 hw_s1 h2p_lt
    have hs2_mem : (sramFinalState pTerm coins s1).mem =
        Function.update s0.mem ⟨matSaveA n D, hsaveA_ltM⟩ (s0.regs reg7) :=
      (match_save hsaveA_ltM hM_lt coins s0).1
    have hs2_cn : (sramFinalState pTerm coins s1).coinIdx = s0.coinIdx :=
      (match_save hsaveA_ltM hM_lt coins s0).2
    dsimp only
    refine ⟨hcdf.1, by rw [hs2_mem, Function.update_self], fun a ha => ?_, hs2_cn.trans hcdf.2.2⟩
    rw [hs2_mem, Function.update_of_ne (fun h => by have := congrArg Fin.val h; unfold matSaveB matSaveA at ha; dsimp only at this; unfold matSaveA at this; omega)]
    exact hcdf.2.1 a (by unfold matSaveB matSaveA at ha; rcases ha with h | h <;> [left; right] <;> omega)
  have hpCoin_spec : ∀ (s2 : SRamState 24 M_mem W) (coins : ℕ → Bool),
      let s3 := sramFinalState pCoin coins s2
      (s3.mem ⟨matSaveB n D, hsaveB_ltM⟩).val = (if coins s2.coinIdx then 1 else 0) ∧
      (∀ a : Fin M_mem, a.val ≠ matSaveB n D → s3.mem a = s2.mem a) ∧
      s3.coinIdx = s2.coinIdx + 1 := by
    intro s2 coins
    let sc := execSRamInstr (.drawCoin reg7) coins s2
    have hs3_mem : (sramFinalState pCoin coins s2).mem =
        Function.update s2.mem ⟨matSaveB n D, hsaveB_ltM⟩ (sramWrap W (if coins s2.coinIdx then 1 else 0)) := by
      have h := (match_save hsaveB_ltM hM_lt coins sc).1
      simp only [sc, execSRamInstr, Function.update_self] at h
      exact h
    have hs3_cn : (sramFinalState pCoin coins s2).coinIdx = s2.coinIdx + 1 :=
      (match_save hsaveB_ltM hM_lt coins sc).2
    dsimp only
    refine ⟨?_, fun a ha => by rw [hs3_mem, Function.update_of_ne (fun h => ha (by rw [h]))], hs3_cn⟩
    rw [hs3_mem, Function.update_self]; apply sramWrap_val_of_lt; split <;> omega
  -- Synthesis spec: given ANY state `s3` with `tup`, `aFin`, `bBit`, and static swap/shift tables intact,
  -- `pSynth` writes `reindexCliffordTWord h1n (majoranaBraidWord n tup ++ majoranaShiftWord ...)` into `matGateBuf n D`!
  have hpSynth_spec : ∀ (s3 : SRamState 24 M_mem W) (coins : ℕ → Bool)
      (tup : FisherYatesTuple (2 * n)) (aFin : Fin D) (bBit : Bool),
      (∀ k : Fin (2 * n), (s3.mem ⟨matFyOut n + k.val, by
        dsimp [M_mem]; unfold matMemSize matOut matMeas matGateBuf matShiftTab matShiftLen matSwapTab matSwapLen matSaveB matSaveA matTermC matTermW; omega⟩).val = (tup k).val) →
      (s3.mem ⟨matSaveA n D, hsaveA_ltM⟩).val = aFin.val →
      (s3.mem ⟨matSaveB n D, hsaveB_ltM⟩).val = (if bBit then 1 else 0) →
      (∀ a : Fin M_mem, matSwapLen n D ≤ a.val → s3.mem a = init.mem a) →
      let s4 := sramFinalState pSynth coins s3
      let wTot : List (CliffordTGate (1 * n + 0)) :=
        reindexCliffordTWord h1n (majoranaBraidWord n tup) ++ wShift aFin bBit
      (∀ k : Fin (2 * n), (s4.mem ⟨matFyOut n + k.val, by
        dsimp [M_mem]; unfold matMemSize matOut matMeas matGateBuf matShiftTab matShiftLen matSwapTab matSwapLen matSaveB matSaveA matTermC matTermW; omega⟩).val = (tup k).val) ∧
      (s4.mem ⟨matSaveA n D, hsaveA_ltM⟩).val = aFin.val ∧
      (s4.mem ⟨matSaveB n D, hsaveB_ltM⟩).val = (if bBit then 1 else 0) ∧
      readGateBuf s4 (matGateBuf n D) (min (s4.regs reg19).val (matMaxLen n)) (1 * n + 0) = wTot := by
    intro s3 coins tup aFin bBit htup hA hB hstat
    have hSwap_ltW : matMaxSwap n < 2 ^ W := lt_of_le_of_lt
      (by dsimp [M_mem]; unfold matMemSize matOut matMeas matGateBuf matMaxLen matMaxSwap; omega) hM_lt
    have hMax_ltW : matMaxLen n < 2 ^ W := lt_of_le_of_lt
      (by dsimp [M_mem]; unfold matMemSize matOut matMeas; omega) hM_lt
    have hgbuf_ltW : matGateBuf n D < 2 ^ W := lt_trans
      (by dsimp [M_mem]; unfold matMemSize matOut matMeas; omega) hM_lt
    let sStart := execSRamInstr (.loadConst reg11 (sramWrap W (matGateBuf n D))) coins s3
    have hsStart_r11 : (sStart.regs reg11).val = matGateBuf n D := by
      simp only [sStart, execSRamInstr, SRamState.setReg, Function.update_self, sramWrap_val_of_lt hgbuf_ltW]
    have hsStart_mem : sStart.mem = s3.mem := rfl
    -- Induction on arbitrary list `l : List (Fin (2 * n))` of length `≤ 2 * n`:
    -- executing `SRamProg.seqList (l.map swapStep)` appends `reindexCliffordTWord h1n (majoranaSwapListWord n (l.map swapPair))`!
    let swapPair : Fin (2 * n) → Fin (2 * n) × Fin (2 * n) := fun k =>
      (k, ⟨k.val + (tup k).val, by have := (tup k).isLt; omega⟩)
    have hsw_list : ∀ (l : List (Fin (2 * n))) (hl : l.length ≤ 2 * n),
        let wL := reindexCliffordTWord h1n (majoranaSwapListWord n (l.map swapPair))
        let sL := (execSRam (SRamProg.seqList (l.map swapStep)) coins sStart).1
        wL.length ≤ l.length * matMaxSwap n ∧
        (sL.regs reg11).val = matGateBuf n D + wL.length ∧
        (∀ (j : ℕ) (hj : j < wL.length) (haddr : matGateBuf n D + j < M_mem),
          sL.mem ⟨matGateBuf n D + j, haddr⟩ = encodeCliffordTGate W (wL[j])) ∧
        (∀ a : Fin M_mem, (a.val < matGateBuf n D ∨ matGateBuf n D + wL.length ≤ a.val) → sL.mem a = s3.mem a) := by
      intro l
      induction l using List.reverseRecOn with
      | nil =>
          intro _
          exact ⟨Nat.zero_le _, by simpa [SRamProg.seqList, majoranaSwapListWord, reindexCliffordTWord] using hsStart_r11,
            fun _ hj => by simp [majoranaSwapListWord, reindexCliffordTWord] at hj, fun _ _ => rfl⟩
      | append_singleton l k ih =>
          intro hl
          have prev := ih (by simp at hl; omega)
          dsimp only at prev
          set wP := reindexCliffordTWord h1n (majoranaSwapListWord n (l.map swapPair))
          set sP := (execSRam (SRamProg.seqList (l.map swapStep)) coins sStart).1
          rcases prev with ⟨hwP_le, hsP_r11, hsP_buf, hsP_fr⟩
          change wP.length ≤ l.length * matMaxSwap n at hwP_le
          change (sP.regs reg11).val = matGateBuf n D + wP.length at hsP_r11
          have hwL_eq : reindexCliffordTWord h1n (majoranaSwapListWord n ((l ++ [k]).map swapPair)) =
              wP ++ wSwap k (swapPair k).2 := by
            simp only [List.map_append, List.map_singleton, wP, wSwap]
            have hsw_app : ∀ (a b : List (Fin (2 * n) × Fin (2 * n))),
                majoranaSwapListWord n (a ++ b) = majoranaSwapListWord n a ++ majoranaSwapListWord n b := by
              intro a b; induction a with
              | nil => simp [majoranaSwapListWord]
              | cons p ps ihp => simp [majoranaSwapListWord, ihp, List.append_assoc]
            rw [hsw_app, reindexCliffordTWord_append]
            simp [majoranaSwapListWord, reindexCliffordTWord, swapPair]
          have hwP_max : wP.length + (wSwap k (swapPair k).2).length ≤ (2 * n) * matMaxSwap n := by
            have hlen_l : l.length + 1 ≤ 2 * n := by simp at hl; omega
            have h1' : (l.length + 1) * matMaxSwap n ≤ (2 * n) * matMaxSwap n := Nat.mul_le_mul_right _ hlen_l
            have h2' := hwSwap_len k (swapPair k).2
            rw [Nat.succ_mul] at h1'
            omega
          have h2nSwap_le : (2 * n) * matMaxSwap n ≤ matMaxLen n := by unfold matMaxSwap matMaxLen; ring_nf; omega
          have hsL_eq : (execSRam (SRamProg.seqList ((l ++ [k]).map swapStep)) coins sStart).1 =
              (execSRam (swapStep k) coins sP).1 := by
            rw [List.map_append, List.map_singleton, execSRam_seqList_append]; rfl
          -- Evaluate the 4-instruction prefix of `swapStep k`
          set vFin : Fin (2 * n) := (swapPair k).2
          set slotIdx : ℕ := k.val * (2 * n) + vFin.val
          have hn0 : 0 < 2 * n := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
          have hslot_lt : slotIdx < (2 * n) * (2 * n) := by
            have h1' : (k.val + 1) * (2 * n) ≤ (2 * n) * (2 * n) := Nat.mul_le_mul_right _ k.isLt
            rw [Nat.succ_mul] at h1'; dsimp [slotIdx]; omega
          have hslot_ltW : slotIdx < 2 ^ W := lt_of_lt_of_le hslot_lt (by
            have : (2 * n) * (2 * n) ≤ M_mem := by
              dsimp [M_mem]; unfold matMemSize matOut matMeas matGateBuf matShiftTab matShiftLen matSwapTab matSwapLen matSaveB matSaveA matTermC matTermW matFyOut matFyC; omega
            omega)
          let pPreK : SRamProg 24 M_mem W := SRamProg.seqList [
            .instr (.loadConst reg2 (sramWrap W (matFyOut n + k.val))),
            .instr (.loadMem reg1 reg2),
            .instr (.loadConst reg7 (sramWrap W (k.val * (2 * n) + k.val))),
            .instr (.addMod reg7 reg7 reg1)
          ]
          set sK0 := (execSRam pPreK coins sP).1
          have hsK0_mem : sK0.mem = sP.mem := rfl
          have hsK0_r11 : (sK0.regs reg11).val = matGateBuf n D + wP.length := by
            simp only [sK0, pPreK, SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr,
              SRamState.setReg, SRamState.readMemNat, Function.update_of_ne (by decide : reg11 ≠ reg7),
              Function.update_of_ne (by decide : reg11 ≠ reg1), Function.update_of_ne (by decide : reg11 ≠ reg2), hsP_r11]
          have hfyK_ltM : matFyOut n + k.val < M_mem := by
            dsimp [M_mem]; unfold matMemSize matOut matMeas matGateBuf matShiftTab matShiftLen matSwapTab matSwapLen matSaveB matSaveA matTermC matTermW; omega
          have hsK0_r7 : (sK0.regs reg7).val = slotIdx := by
            have hbase_ltW : k.val * (2 * n) + k.val < 2 ^ W := lt_of_le_of_lt (by dsimp [slotIdx, vFin, swapPair]; omega) hslot_ltW
            simp only [sK0, pPreK, SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr,
              SRamState.setReg, SRamState.readMemNat, hM_pos, ↓reduceDIte, Function.update_self,
              Function.update_of_ne (by decide : reg1 ≠ reg7),
              sramWrap_val_of_lt (lt_trans hfyK_ltM hM_lt), Nat.mod_eq_of_lt hfyK_ltM,
              sramWrap_val_of_lt hbase_ltW]
            rw [hsP_fr _ (Or.inl (by dsimp only; unfold matGateBuf matShiftTab matShiftLen matSwapTab matSwapLen matSaveB matSaveA matTermC matTermW; omega)), htup k]
            have heq : k.val * (2 * n) + k.val + (tup k).val = slotIdx := by dsimp [slotIdx, vFin, swapPair]; omega
            rw [heq, sramWrap_val_of_lt hslot_ltW]
          have hlen_slot : (sK0.mem ⟨matSwapLen n D + slotIdx, by
              dsimp [M_mem]; unfold matMemSize matOut matMeas matGateBuf matShiftTab matShiftLen matSwapTab; omega⟩).val =
              (wSwap k vFin).length := by
            rw [hsK0_mem, hsP_fr _ (Or.inl (by dsimp only; unfold matGateBuf matShiftTab matShiftLen matSwapTab; omega)),
              hstat _ (by dsimp; omega)]
            have hdiv : slotIdx / (2 * n) = k.val := by
              dsimp [slotIdx]; rw [Nat.add_comm, Nat.mul_comm k.val (2 * n), Nat.add_mul_div_left _ _ hn0, Nat.div_eq_of_lt vFin.isLt, zero_add]
            have hmod : slotIdx % (2 * n) = vFin.val := by
              dsimp [slotIdx]; rw [Nat.add_comm, Nat.mul_comm k.val (2 * n), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt vFin.isLt]
            have hltW : (wSwap k vFin).length < 2 ^ W := lt_of_le_of_lt (hwSwap_len k vFin) hSwap_ltW
            have hnot1 : ¬ (matSwapLen n D + slotIdx < (2 * n) * (2 * n)) := by
              unfold matSwapLen matSaveB matSaveA matTermC matTermW matFyOut matFyC; omega
            have hnot2 : ¬ (matTermW n ≤ matSwapLen n D + slotIdx ∧ matSwapLen n D + slotIdx < matTermW n + D) := by
              unfold matSwapLen matSaveB matSaveA matTermC; omega
            have h3' : matSwapLen n D ≤ matSwapLen n D + slotIdx ∧ matSwapLen n D + slotIdx < matSwapLen n D + (2 * n) * (2 * n) :=
              ⟨by omega, by omega⟩
            simp only [init, initMem, hnot1, hnot2, h3', and_self, hn0, ↓reduceDIte, Nat.add_sub_cancel_left, hdiv, hmod, k.isLt]
            exact sramWrap_val_of_lt hltW
          have hslot_tab_le : (slotIdx + 1) * matMaxSwap n ≤ (2 * n) * (2 * n) * matMaxSwap n :=
            Nat.mul_le_mul_right _ hslot_lt
          have hSp : 0 < matMaxSwap n := by unfold matMaxSwap; omega
          rw [Nat.succ_mul] at hslot_tab_le
          have happK := sramAppendIndexedGateSlot_spec (M_mem := M_mem)  (rIdx := reg7) (rDstPos := reg11) (rSlotLen := reg12) (rI := reg13) (rSrcBase := reg14) (rAddr := reg15) (rVal := reg16) (rCmp := reg17) (rOne := reg18) (tableBase := matSwapTab n D) (lenTableBase := matSwapLen n D) (idx := slotIdx) (dst0 := matGateBuf n D + wP.length) hW1 (hwSwap_len k vFin)
            (by dsimp [M_mem]; unfold matMemSize matOut matMeas matGateBuf matShiftTab matShiftLen matSwapTab; omega)
            (by dsimp [M_mem]; unfold matMemSize matOut matMeas matGateBuf matShiftTab matShiftLen; omega)
            (by have := hwSwap_len k vFin
                dsimp [M_mem]; unfold matMemSize matOut matMeas matGateBuf matShiftTab matShiftLen; omega)
            (by dsimp [M_mem]; unfold matMemSize matOut matMeas; omega)
            hM_lt hSwap_ltW hSwap_ltW
            (Or.inl (by have := hwSwap_len k vFin; unfold matGateBuf matShiftTab matShiftLen; omega))
            (by decide) coins sK0 hsK0_r7 hsK0_r11 hlen_slot
          have hsL_app : (execSRam (swapStep k) coins sP).1 =
              sramFinalState (sramAppendIndexedGateSlot (matMaxSwap n) (matSwapTab n D) (matSwapLen n D) (matMaxSwap n)
                reg7 reg11 reg12 reg13 reg14 reg15 reg16 reg17 reg18) coins sK0 := rfl
          dsimp only
          rw [hwL_eq, hsL_eq, hsL_app]
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [List.length_append, List.length_append, List.length_singleton, Nat.succ_mul l.length (matMaxSwap n)]; exact Nat.add_le_add hwP_le (hwSwap_len k vFin)
          · rw [happK.1, List.length_append, add_assoc]
          · intro j hj hfit
            rw [List.length_append] at hj
            by_cases hjP : j < wP.length
            · rw [happK.2.2.1 _ (Or.inl (by dsimp only; omega)), hsK0_mem, hsP_buf j hjP hfit, List.getElem_append_left hjP]
            · set j2 := j - wP.length
              have hj2 : j2 < (wSwap k vFin).length := by omega
              have haddr : (⟨matGateBuf n D + j, by dsimp [M_mem]; unfold matMemSize matOut matMeas; omega⟩ : Fin M_mem) =
                  ⟨matGateBuf n D + wP.length + j2, by dsimp [M_mem]; unfold matMemSize matOut matMeas; omega⟩ :=
                Fin.ext (by dsimp [j2]; omega)
              rw [haddr, happK.2.1 j2 hj2, hsK0_mem,
                hsP_fr _ (Or.inl (by dsimp only; have := hwSwap_len k vFin; unfold matGateBuf matShiftTab matShiftLen; omega)),
                hstat _ (by dsimp; unfold matSwapTab; omega)]
              have hj2S : j2 < matMaxSwap n := lt_of_lt_of_le hj2 (hwSwap_len k vFin)
              have hdivS : (slotIdx * matMaxSwap n + j2) / matMaxSwap n = slotIdx := by
                rw [Nat.add_comm, Nat.mul_comm _ (matMaxSwap n), Nat.add_mul_div_left _ _ hSp, Nat.div_eq_of_lt hj2S, zero_add]
              have hmodS : (slotIdx * matMaxSwap n + j2) % matMaxSwap n = j2 := by
                rw [Nat.add_comm, Nat.mul_comm _ (matMaxSwap n), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj2S]
              have hdivU : slotIdx / (2 * n) = k.val := by
                dsimp [slotIdx]; rw [Nat.add_comm, Nat.mul_comm k.val (2 * n), Nat.add_mul_div_left _ _ hn0, Nat.div_eq_of_lt vFin.isLt, zero_add]
              have hmodV : slotIdx % (2 * n) = vFin.val := by
                dsimp [slotIdx]; rw [Nat.add_comm, Nat.mul_comm k.val (2 * n), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt vFin.isLt]
              have hnot1 : ¬ (matSwapTab n D + slotIdx * matMaxSwap n + j2 < (2 * n) * (2 * n)) := by
                unfold matSwapTab matSwapLen matSaveB matSaveA matTermC matTermW matFyOut matFyC; omega
              have hnot2 : ¬ (matTermW n ≤ matSwapTab n D + slotIdx * matMaxSwap n + j2 ∧
                  matSwapTab n D + slotIdx * matMaxSwap n + j2 < matTermW n + D) := by
                unfold matSwapTab matSwapLen matSaveB matSaveA matTermC; omega
              have hnot3 : ¬ (matSwapLen n D ≤ matSwapTab n D + slotIdx * matMaxSwap n + j2 ∧
                  matSwapTab n D + slotIdx * matMaxSwap n + j2 < matSwapLen n D + (2 * n) * (2 * n)) := by
                unfold matSwapTab; omega
              have h4' : matSwapTab n D ≤ matSwapTab n D + slotIdx * matMaxSwap n + j2 ∧
                  matSwapTab n D + slotIdx * matMaxSwap n + j2 < matSwapTab n D + (2 * n) * (2 * n) * matMaxSwap n :=
                ⟨by omega, by omega⟩
              have hoff : matSwapTab n D + slotIdx * matMaxSwap n + j2 - matSwapTab n D = slotIdx * matMaxSwap n + j2 := by omega
              simp only [init, initMem, hnot1, hnot2, hnot3, h4', and_self, hn0, ↓reduceDIte, hoff, hdivS, hmodS, hdivU, hmodV, k.isLt, Fin.eta, List.getElem_append_right (Nat.le_of_not_lt hjP)]
              exact matchGateCell_eq W (wSwap k vFin) j2 hj2
          · intro a ha
            rw [List.length_append] at ha
            rw [happK.2.2.1 a (by rcases ha with h | h <;> [left; right] <;> omega), hsK0_mem,
              hsP_fr a (by rcases ha with h | h <;> [left; right] <;> omega)]
    -- Apply `hsw_list` to `(List.finRange (2 * n)).reverse`, then append `wShift aFin bBit`!
    have hbraid := hsw_list (List.finRange (2 * n)).reverse (by simp)
    have hbraid_word : reindexCliffordTWord h1n (majoranaSwapListWord n ((List.finRange (2 * n)).reverse.map swapPair)) =
        reindexCliffordTWord h1n (majoranaBraidWord n tup) := by
      unfold majoranaBraidWord
      rw [fisherYatesSwaps_eq_reverse_finRange]
    dsimp only at hbraid
    rw [hbraid_word] at hbraid
    set wBraid := reindexCliffordTWord h1n (majoranaBraidWord n tup)
    set sSw := (execSRam pSwaps coins sStart).1
    have hwBraid_le : wBraid.length ≤ 16 * n ^ 2 + 4 * n := by
      dsimp only [wBraid]; rw [reindexCliffordTWord_length]; exact majoranaBraidWord_length_le n tup
    have hsSw_r11 : (sSw.regs reg11).val = matGateBuf n D + wBraid.length := by
      exact hbraid.2.1
    have hsSw_buf : ∀ (j : ℕ) (hj : j < wBraid.length),
        sSw.mem ⟨matGateBuf n D + j, by dsimp [M_mem]; unfold matMemSize matOut matMeas matMaxLen; omega⟩ =
        encodeCliffordTGate W (wBraid[j]) := fun j hj => by
      exact hbraid.2.2.1 j hj (by dsimp [M_mem]; unfold matMemSize matOut matMeas matMaxLen; omega)
    have hsSw_fr : ∀ a : Fin M_mem, (a.val < matGateBuf n D ∨ matGateBuf n D + wBraid.length ≤ a.val) → sSw.mem a = s3.mem a :=
      fun a ha => hbraid.2.2.2 a ha
    -- Load `reg7 := 2 * aFin + bBit`
    let pLoadSh : SRamProg 24 M_mem W := SRamProg.seqList [
      .instr (.loadConst reg2 (sramWrap W (matSaveA n D))),
      .instr (.loadMem reg7 reg2),
      .instr (.addMod reg7 reg7 reg7),
      .instr (.loadConst reg2 (sramWrap W (matSaveB n D))),
      .instr (.loadMem reg1 reg2),
      .instr (.addMod reg7 reg7 reg1)
    ]
    set sLS := (execSRam pLoadSh coins sSw).1
    set shIdx : ℕ := 2 * aFin.val + (if bBit then 1 else 0)
    have hshIdx_lt : shIdx < 2 * D := by dsimp [shIdx]; split_ifs <;> omega
    have hshIdx_ltW : shIdx < 2 ^ W := lt_of_lt_of_le hshIdx_lt (by
      have : 2 * D ≤ M_mem := by dsimp [M_mem]; unfold matMemSize matOut matMeas matGateBuf matShiftTab matShiftLen; omega
      omega)
    have hsLS_mem : sLS.mem = sSw.mem := rfl
    have hsLS_r11 : (sLS.regs reg11).val = matGateBuf n D + wBraid.length := by
      simp only [sLS, pLoadSh, SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr,
        SRamState.setReg, SRamState.readMemNat, Function.update_of_ne (by decide : reg11 ≠ reg7),
        Function.update_of_ne (by decide : reg11 ≠ reg1), Function.update_of_ne (by decide : reg11 ≠ reg2), hsSw_r11]
    have hsLS_r7 : (sLS.regs reg7).val = shIdx := by
      have h2a_ltW : aFin.val + aFin.val < 2 ^ W := lt_of_le_of_lt (by dsimp [shIdx]; omega) hshIdx_ltW
      simp only [sLS, pLoadSh, SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr,
        SRamState.setReg, SRamState.readMemNat, hM_pos, ↓reduceDIte, Function.update_self,
        Function.update_of_ne (by decide : reg7 ≠ reg1), Function.update_of_ne (by decide : reg7 ≠ reg2),
        sramWrap_val_of_lt (lt_trans hsaveA_ltM hM_lt), Nat.mod_eq_of_lt hsaveA_ltM,
        sramWrap_val_of_lt (lt_trans hsaveB_ltM hM_lt), Nat.mod_eq_of_lt hsaveB_ltM]
      rw [hsSw_fr _ (Or.inl (by dsimp only; unfold matGateBuf matShiftTab matShiftLen matSwapTab matSwapLen matSaveB matSaveA; omega)), hA,
        hsSw_fr _ (Or.inl (by dsimp only; unfold matGateBuf matShiftTab matShiftLen matSwapTab matSwapLen matSaveB; omega)), hB,
        sramWrap_val_of_lt h2a_ltW]
      have heq : aFin.val + aFin.val + (if bBit then 1 else 0) = shIdx := by dsimp [shIdx]; omega
      rw [heq, sramWrap_val_of_lt hshIdx_ltW]
    have hdiv2 : shIdx / 2 = aFin.val := by dsimp [shIdx]; split_ifs <;> omega
    have hmod2 : decide (shIdx % 2 = 1) = bBit := by dsimp [shIdx]; cases bBit <;> simp <;> omega
    have hlen_sh : (sLS.mem ⟨matShiftLen n D + shIdx, by
        dsimp [M_mem]; unfold matMemSize matOut matMeas matGateBuf matShiftTab; omega⟩).val =
        (wShift aFin bBit).length := by
      rw [hsLS_mem, hsSw_fr _ (Or.inl (by dsimp only; unfold matGateBuf matShiftTab; omega)),
        hstat _ (by dsimp; unfold matShiftLen matSwapTab; omega)]
      have hnot1 : ¬ (matShiftLen n D + shIdx < (2 * n) * (2 * n)) := by
        unfold matShiftLen matSwapTab matSwapLen matSaveB matSaveA matTermC matTermW matFyOut matFyC; omega
      have hnot2 : ¬ (matTermW n ≤ matShiftLen n D + shIdx ∧ matShiftLen n D + shIdx < matTermW n + D) := by
        unfold matShiftLen matSwapTab matSwapLen matSaveB matSaveA matTermC; omega
      have hnot3 : ¬ (matSwapLen n D ≤ matShiftLen n D + shIdx ∧ matShiftLen n D + shIdx < matSwapLen n D + (2 * n) * (2 * n)) := by
        unfold matShiftLen matSwapTab; omega
      have hnot4 : ¬ (matSwapTab n D ≤ matShiftLen n D + shIdx ∧
          matShiftLen n D + shIdx < matSwapTab n D + (2 * n) * (2 * n) * matMaxSwap n) := by unfold matShiftLen; omega
      have h5' : matShiftLen n D ≤ matShiftLen n D + shIdx ∧ matShiftLen n D + shIdx < matShiftLen n D + 2 * D :=
        ⟨by omega, by omega⟩
      have hltW : (wShift aFin bBit).length < 2 ^ W := lt_of_le_of_lt (hwShift_len aFin bBit) hSwap_ltW
      simp only [init, initMem, hnot1, hnot2, hnot3, hnot4, h5', and_self, ↓reduceDIte, Nat.add_sub_cancel_left,
        hdiv2, hmod2, aFin.isLt, sramWrap_val_of_lt hltW]
    have hsh_tab_le : (shIdx + 1) * matMaxSwap n ≤ 2 * D * matMaxSwap n := Nat.mul_le_mul_right _ hshIdx_lt
    have hSp : 0 < matMaxSwap n := by unfold matMaxSwap; omega
    rw [Nat.succ_mul] at hsh_tab_le
    have happS := sramAppendIndexedGateSlot_spec (M_mem := M_mem)  (rIdx := reg7) (rDstPos := reg11) (rSlotLen := reg12) (rI := reg13) (rSrcBase := reg14) (rAddr := reg15) (rVal := reg16) (rCmp := reg17) (rOne := reg18) (tableBase := matShiftTab n D) (lenTableBase := matShiftLen n D) (idx := shIdx) (dst0 := matGateBuf n D + wBraid.length) hW1 (hwShift_len aFin bBit)
      (by dsimp [M_mem]; unfold matMemSize matOut matMeas matGateBuf matShiftTab; omega)
      (by dsimp [M_mem]; unfold matMemSize matOut matMeas matGateBuf; omega)
      (by have := hwShift_len aFin bBit; dsimp [M_mem]; unfold matMemSize matOut matMeas matGateBuf; omega)
      (by have hh := hwShift_len aFin bBit; unfold matMaxSwap at hh; dsimp [M_mem]; unfold matMemSize matOut matMeas matMaxLen; omega)
      hM_lt hSwap_ltW hSwap_ltW
      (Or.inl (by have := hwShift_len aFin bBit; unfold matGateBuf; omega))
      (by decide) coins sLS hsLS_r7 hsLS_r11 hlen_sh
    set sAS := sramFinalState (sramAppendIndexedGateSlot (matMaxSwap n) (matShiftTab n D) (matShiftLen n D) (matMaxSwap n)
      reg7 reg11 reg12 reg13 reg14 reg15 reg16 reg17 reg18) coins sLS
    have hs4_eq : sramFinalState pSynth coins s3 =
        (execSRam (SRamProg.seqList [
          .instr (.loadConst reg12 (sramWrap W (matGateBuf n D))),
          .instr (.subMod reg19 reg11 reg12)
        ]) coins sAS).1 := rfl
    dsimp only at happS
    have hs4_mem : (sramFinalState pSynth coins s3).mem = sAS.mem := by rw [hs4_eq]; rfl
    set wTot := wBraid ++ wShift aFin bBit
    have hwTot_le : wTot.length ≤ matMaxLen n := by
      dsimp only [wTot]; rw [List.length_append]
      have := hwShift_len aFin bBit; unfold matMaxSwap at this; unfold matMaxLen; omega
    have hs4_r19 : ((sramFinalState pSynth coins s3).regs reg19).val = wTot.length := by
      rw [hs4_eq]
      have hlen_ltW : wTot.length < 2 ^ W := lt_of_le_of_lt hwTot_le hMax_ltW
      simp only [SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr, SRamState.setReg,
        Function.update_self, Function.update_of_ne (by decide : reg11 ≠ reg12),
        happS.1, sramWrap_val_of_lt hgbuf_ltW]
      have heq : matGateBuf n D + wBraid.length + (wShift aFin bBit).length + 2 ^ W - matGateBuf n D =
          wTot.length + 2 ^ W := by dsimp [wTot]; rw [List.length_append]; omega
      rw [heq]; simp only [sramWrap, Nat.add_mod_right, Nat.mod_eq_of_lt hlen_ltW]
    have hmin_eq : min ((sramFinalState pSynth coins s3).regs reg19).val (matMaxLen n) = wTot.length := by
      rw [hs4_r19]; exact min_eq_left hwTot_le
    dsimp only
    refine ⟨fun k => ?_, ?_, ?_, ?_⟩
    · rw [hs4_mem, happS.2.2.1 _ (Or.inl (by dsimp only; unfold matGateBuf matShiftTab matShiftLen matSwapTab matSwapLen matSaveB matSaveA matTermC matTermW; omega)), hsLS_mem,
        hsSw_fr _ (Or.inl (by dsimp only; unfold matGateBuf matShiftTab matShiftLen matSwapTab matSwapLen matSaveB matSaveA matTermC matTermW; omega)), htup k]
    · rw [hs4_mem, happS.2.2.1 _ (Or.inl (by dsimp only; unfold matGateBuf matShiftTab matShiftLen matSwapTab matSwapLen matSaveB matSaveA; omega)), hsLS_mem,
        hsSw_fr _ (Or.inl (by dsimp only; unfold matGateBuf matShiftTab matShiftLen matSwapTab matSwapLen matSaveB matSaveA; omega)), hA]
    · rw [hs4_mem, happS.2.2.1 _ (Or.inl (by dsimp only; unfold matGateBuf matShiftTab matShiftLen matSwapTab matSwapLen matSaveB; omega)),
        hsLS_mem, hsSw_fr _ (Or.inl (by dsimp only; unfold matGateBuf matShiftTab matShiftLen matSwapTab matSwapLen matSaveB; omega)), hB]
    · rw [hmin_eq]
      refine readGateBuf_of_encoded hW2 hwb _ (matGateBuf n D) wTot
        (by dsimp [M_mem]; unfold matMemSize matOut matMeas; omega) fun j hj => ?_
      rw [hs4_mem]
      dsimp only [wTot] at hj hwTot_le ⊢
      rw [List.length_append] at hwTot_le
      rw [List.length_append] at hj
      by_cases hjB : j < wBraid.length
      · rw [happS.2.2.1 _ (Or.inl (by dsimp only; omega)), hsLS_mem, hsSw_buf j hjB, List.getElem_append_left hjB]
      · set j2 := j - wBraid.length
        have hj2 : j2 < (wShift aFin bBit).length := by omega
        have haddr : (⟨matGateBuf n D + j, by dsimp [M_mem]; unfold matMemSize matOut matMeas; omega⟩ : Fin M_mem) =
            ⟨matGateBuf n D + wBraid.length + j2, by dsimp [M_mem]; unfold matMemSize matOut matMeas; omega⟩ :=
          Fin.ext (by dsimp [j2]; omega)
        rw [haddr, happS.2.1 j2 hj2, hsLS_mem,
          hsSw_fr _ (Or.inl (by dsimp only; have := hwShift_len aFin bBit; unfold matGateBuf; omega)),
          hstat _ (by dsimp; unfold matShiftTab matShiftLen matSwapTab; omega)]
        have hj2S : j2 < matMaxSwap n := lt_of_lt_of_le hj2 (hwShift_len aFin bBit)
        have hdivS : (shIdx * matMaxSwap n + j2) / matMaxSwap n = shIdx := by
          rw [Nat.add_comm, Nat.mul_comm _ (matMaxSwap n), Nat.add_mul_div_left _ _ hSp, Nat.div_eq_of_lt hj2S, zero_add]
        have hmodS : (shIdx * matMaxSwap n + j2) % matMaxSwap n = j2 := by
          rw [Nat.add_comm, Nat.mul_comm _ (matMaxSwap n), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj2S]
        have hnot1 : ¬ (matShiftTab n D + shIdx * matMaxSwap n + j2 < (2 * n) * (2 * n)) := by
          unfold matShiftTab matShiftLen matSwapTab matSwapLen matSaveB matSaveA matTermC matTermW matFyOut matFyC; omega
        have hnot2 : ¬ (matTermW n ≤ matShiftTab n D + shIdx * matMaxSwap n + j2 ∧
            matShiftTab n D + shIdx * matMaxSwap n + j2 < matTermW n + D) := by
          unfold matShiftTab matShiftLen matSwapTab matSwapLen matSaveB matSaveA matTermC; omega
        have hnot3 : ¬ (matSwapLen n D ≤ matShiftTab n D + shIdx * matMaxSwap n + j2 ∧
            matShiftTab n D + shIdx * matMaxSwap n + j2 < matSwapLen n D + (2 * n) * (2 * n)) := by
          unfold matShiftTab matShiftLen matSwapTab; omega
        have hnot4 : ¬ (matSwapTab n D ≤ matShiftTab n D + shIdx * matMaxSwap n + j2 ∧
            matShiftTab n D + shIdx * matMaxSwap n + j2 < matSwapTab n D + (2 * n) * (2 * n) * matMaxSwap n) := by
          unfold matShiftTab matShiftLen; omega
        have hnot5 : ¬ (matShiftLen n D ≤ matShiftTab n D + shIdx * matMaxSwap n + j2 ∧
            matShiftLen n D + 2 * D > matShiftTab n D + shIdx * matMaxSwap n + j2) := by
          unfold matShiftTab; omega
        have h6' : matShiftTab n D ≤ matShiftTab n D + shIdx * matMaxSwap n + j2 ∧
            matShiftTab n D + shIdx * matMaxSwap n + j2 < matShiftTab n D + 2 * D * matMaxSwap n :=
          ⟨by omega, by omega⟩
        have hoff : matShiftTab n D + shIdx * matMaxSwap n + j2 - matShiftTab n D = shIdx * matMaxSwap n + j2 := by omega
        simp only [init, initMem, hnot1, hnot2, hnot3, hnot4, hnot5, h6', and_self, ↓reduceDIte, hoff,
          hdivS, hmodS, hdiv2, hmod2, aFin.isLt, Fin.eta, List.getElem_append_right (Nat.le_of_not_lt hjB)]
        exact matchGateCell_eq W (wShift aFin bBit) j2 hj2
  refine ⟨M_mem, W, P, init, extract,
    realizedDynShot_isPureCliffordStatic (n := n) 1 h1 progPrep (matGateBuf n D) reg19 (matMaxLen n) (matMeas n D) progPost, ?_,
    realizedDynShot_worstCopies (n := n) 1 h1 progPrep (matGateBuf n D) reg19 (matMaxLen n) (matMeas n D) progPost,
    by unfold P; rw [realizedDynShot_worstPeakQubits]; ring,
    realizedDynShot_worstGates (n := n) 1 h1 progPrep (matGateBuf n D) reg19 (matMaxLen n) (matMeas n D) progPost, ?_, ?_, ?_⟩
  · -- `AllExecutedCircuitsPureClifford`
    clear_value pSynth pTerm pCoin pCDF pFY progPost init
    refine realizedDynShot_allPureClifford (n := n) 1 h1 progPrep hprep_ne0 (matGateBuf n D) reg19 (matMaxLen n)
      (matMeas n D) progPost hpost_coins init fun cs => ?_
    set cStream := sramCoinStream init.coinIdx (sramMaxCoins progPrep) cs
    have h1s := hpFY_spec cStream
    set s1 := sramFinalState pFY cStream init
    have h2s := hpTerm_spec s1 cStream h1s.2.1
    set s2 := sramFinalState pTerm cStream s1
    have h3s := hpCoin_spec s2 cStream
    set s3 := sramFinalState pCoin cStream s2
    set tup : FisherYatesTuple (2 * n) := fun k => ⟨(s1.mem ⟨matFyOut n + k.val, by
      dsimp [M_mem]; unfold matMemSize matOut matMeas matGateBuf matShiftTab matShiftLen matSwapTab matSwapLen matSaveB matSaveA matTermC matTermW; omega⟩).val, h1s.1 k⟩
    set aFin : Fin D := ⟨(sramFinalState pCDF cStream s1).regs reg7 |>.val, h2s.1⟩
    set bBit : Bool := cStream s2.coinIdx
    have hsyn := hpSynth_spec s3 cStream tup aFin bBit
      (fun k => by
        rw [h3s.2.1 _ (by dsimp; unfold matSaveB matSaveA matTermC matTermW; omega),
          h2s.2.2.1 _ (Or.inl (by dsimp; unfold matTermC matTermW; omega))])
      (by rw [h3s.2.1 _ (by dsimp; unfold matSaveB; omega), h2s.2.1])
      h3s.1
      (fun a ha => by
        rw [h3s.2.1 a (by unfold matSwapLen at ha; omega),
          h2s.2.2.1 a (Or.inr (by unfold matSwapLen at ha; omega)),
          h1s.2.1 a (by unfold matSwapLen matSaveB matSaveA matTermC at ha; omega)])
    have hbuf : readGateBuf (sramFinalState progPrep cStream init) (matGateBuf n D)
        (min ((sramFinalState progPrep cStream init).regs reg19).val (matMaxLen n)) (1 * n + 0) =
        reindexCliffordTWord h1n (majoranaBraidWord n tup) ++ wShift aFin bBit := hsyn.2.2.2
    dsimp only
    rw [hbuf]
    exact (reindexCliffordTWord_pureClifford h1n (majoranaBraidWord_pureClifford n tup)).append
      (reindexCliffordTWord_pureClifford h1n (majoranaShiftWord_pureClifford n _ _))
  · -- `D6` explicit CDF lower bound
    dsimp only [P]
    rw [realizedDynShot_worstBitOps]
    have hge := sramBuildAndSampleCDF_worstBitOps_ge (M_mem := M_mem) (W := W) D (matTermW n) (matTermC n D) pBits
      reg0 reg1 reg2 reg3 reg4 reg5 reg6 reg7 reg8 reg9 reg10
    have : sramWorstBitOps pCDF ≤ sramWorstBitOps progPrep := by
      simp only [progPrep, pTerm, SRamProg.seqList, sramWorstBitOps]; omega
    exact hge.trans (this.trans (by omega))
  · -- Polynomial `worstBitOps` upper bound
    dsimp only [P]
    rw [realizedDynShot_worstBitOps]
    exact matWorstBitOps_le hW1 hM_lt
  · -- Exact distribution match to dyadic `(dyadicPermDist × dyadicRoundDist × fairBoolDist)` → TV `≤ (|H.ι| + 4n²) * 2^{-pBits}`!
    clear_value pSynth pTerm pCoin init
    intro ρ
    let pTermDyad := dyadicRoundDist (objectiveTermDist H hlam) pBits
    let pTermIdeal := objectiveTermDist H hlam
    let pJointDyad : ProbDistribution (Equiv.Perm (Fin (2 * n)) × (H.ι × Bool)) :=
      probBind (dyadicPermDist n pBits) fun _ => probBind pTermDyad fun _ => fairBoolDist
    let pJointIdeal : ProbDistribution (Equiv.Perm (Fin (2 * n)) × (H.ι × Bool)) :=
      probBind (uniformPermDist n) fun _ => probBind pTermIdeal fun _ => fairBoolDist
    let σOf : H.ι × Bool → MState (QubitVec n) := fun ab =>
      let sgn : ℝ := if ab.2 then FermionicObjective.coeffSign (H.coeff ab.1)
        else -FermionicObjective.coeffSign (H.coeff ab.1)
      reversedShiftState (majoranaWordHerm n (H.supp ab.1)) sgn ρ
    let νDyad : ProbDistribution (Fin (Fintype.card ((Equiv.Perm (Fin (2 * n)) × (H.ι × Bool)) × (Fin n → Bool)))) :=
      probMap (Fintype.equivFin _) (probBind pJointDyad fun cfg => (matchingPOVM n cfg.1).measure (σOf cfg.2))
    have hdist_eq :
        probMap (fun τ => extract (CostedBatchProtocol.transcriptOut τ))
          ((P.toCosted init).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) = νDyad := by
      refine tvDist_realizedDynShot_of_dist_eq P init extract ρ νDyad fun g => ?_
      dsimp only [P]
      rw [realizedDynShot_probExpect_out 1 h1 progPrep hprep_ne0 (matGateBuf n D) reg19 (matMaxLen n)
        (matMeas n D) progPost hpost_coins init ρ (fun st => g (extract st))]
      let qVal : FisherYatesTuple (2 * n) → Fin D → Bool → ℝ := fun tup aFin bBit =>
        probExpect ((matchingPOVM n (fisherYatesEquiv (2 * n) tup)).measure (σOf (eι.symm aFin, bBit)))
          (fun y => g (Fintype.equivFin _ ((fisherYatesEquiv (2 * n) tup, (eι.symm aFin, bBit)), y)))
      have hstep_val : ∀ (s3 : SRamState 24 M_mem W) (coins : ℕ → Bool)
          (tup : FisherYatesTuple (2 * n)) (aFin : Fin D) (bBit : Bool),
          (∀ k : Fin (2 * n), (s3.mem ⟨matFyOut n + k.val, by
            dsimp [M_mem]; unfold matMemSize matOut matMeas matGateBuf matShiftTab matShiftLen matSwapTab matSwapLen matSaveB matSaveA matTermC matTermW; omega⟩).val = (tup k).val) →
          (s3.mem ⟨matSaveA n D, hsaveA_ltM⟩).val = aFin.val →
          (s3.mem ⟨matSaveB n D, hsaveB_ltM⟩).val = (if bBit then 1 else 0) →
          (∀ a : Fin M_mem, matSwapLen n D ≤ a.val → s3.mem a = init.mem a) →
          let s4 := sramFinalState pSynth coins s3
          let step : RealizedQuantumStep n B :=
            ⟨1, h1, 0, readGateBuf s4 (matGateBuf n D) (min (s4.regs reg19).val (matMaxLen n)) (1 * n + 0)⟩
          probExpect (step.stepPOVM.measure (ρ ⊗ᴹ^ 1)) (fun y =>
            g (extract (sramFinalState progPost (fun _ => false) (writeMeasBits (matMeas n D) y s4)))) =
          qVal tup aFin bBit := by
        intro s3 coins tup aFin bBit htup hA hB hstat
        have hsyn := hpSynth_spec s3 coins tup aFin bBit htup hA hB hstat
        set s4 := sramFinalState pSynth coins s3
        set wTotN : List (CliffordTGate n) :=
          majoranaBraidWord n tup ++ majoranaShiftWord n (H.supp (eι.symm aFin)) (sgnOf aFin bBit)
        have hbuf_rew : readGateBuf s4 (matGateBuf n D) (min (s4.regs reg19).val (matMaxLen n)) (1 * n + 0) =
            reindexCliffordTWord h1n wTotN := by
          rw [hsyn.2.2.2, reindexCliffordTWord_append]
        set ro : QubitVec n → Fin n → Bool := fun x j =>
          maskParityReadout (majoranaBraidPairFlip n tup j) (fun k => decide (k = j)) x
        dsimp only
        rw [hbuf_rew]
        let gY : (Fin n → Bool) → ℝ := fun y =>
          g (Fintype.equivFin _ ((fisherYatesEquiv (2 * n) tup, (eι.symm aFin, bBit)), y))
        refine Eq.trans ?_ (matchingBraidStep_readout_expect H h1 ρ tup (eι.symm aFin) bBit gY)
        apply congrArg (probExpect _)
        funext y
        obtain ⟨x, rfl⟩ := (qubitVecCongr h1n).surjective y
        have hpost_extract : extract (sramFinalState progPost (fun _ => false)
            (writeMeasBits (matMeas n D) (qubitVecCongr h1n x) s4)) =
            Fintype.equivFin _ ((fisherYatesEquiv (2 * n) tup, (eι.symm aFin, bBit)), ro x) := by
          set sW := writeMeasBits (matMeas n D) (qubitVecCongr h1n x) s4
          have hwrites := writeMeasBits_mem hW1 (matMeas n D) (by dsimp [M_mem]; unfold matMemSize matOut; omega) (qubitVecCongr h1n x) s4
          have hW_meas : ∀ j : Fin n, (sW.mem ⟨matMeas n D + j.val, by dsimp [M_mem]; unfold matMemSize matOut; omega⟩).val = (x j).val := fun j => by
            have hj1 : j.val < 1 * n + 0 := by omega
            have hw_bit := hwrites.1 ⟨j.val, hj1⟩
            have hcast : (qubitVecCongr h1n x) ⟨j.val, hj1⟩ = x j := by simp [qubitVecCongr, Fin.cast]
            rw [hcast] at hw_bit; exact hw_bit
          have hW_tup : ∀ k : Fin (2 * n), (sW.mem ⟨matFyOut n + k.val, by
              dsimp [M_mem]; unfold matMemSize matOut matMeas matGateBuf matShiftTab matShiftLen matSwapTab matSwapLen matSaveB matSaveA matTermC matTermW; omega⟩).val = (tup k).val := fun k => by
            rw [hwrites.2.1 _
              (Or.inl (by dsimp only; unfold matMeas matGateBuf matShiftTab matShiftLen matSwapTab matSwapLen matSaveB matSaveA matTermC matTermW; omega)), hsyn.1 k]
          have hbr := sramBraidReadoutLoop_spec (M_mem := M_mem) (n := n) (fyBase := matFyOut n) (measBase := matMeas n D) (outBase := matOut n D) (rCurA := reg0) (rFlipA := reg1) (rCurB := reg2) (rFlipB := reg3) (rK := reg4) (rAddr := reg5) (rTup := reg6) (rV := reg7) (rCmp1 := reg8) (rCmp2 := reg9) (rOne := reg10) hW1
            (by dsimp [M_mem]; unfold matMemSize matOut matMeas matGateBuf matShiftTab matShiftLen matSwapTab matSwapLen matSaveB matSaveA matTermC matTermW; omega)
            (by dsimp [M_mem]; unfold matMemSize matOut; omega)
            (by dsimp [M_mem]; unfold matMemSize; omega) hM_lt
            (by have : 2 * n < M_mem := by
                  dsimp [M_mem]; unfold matMemSize matOut matMeas matGateBuf matShiftTab matShiftLen matSwapTab matSwapLen matSaveB matSaveA matTermC matTermW matFyOut; omega
                omega)
            (Or.inl (by unfold matOut matMeas matGateBuf matShiftTab matShiftLen matSwapTab matSwapLen matSaveB matSaveA matTermC matTermW; omega))
            (Or.inl (by unfold matOut; omega))
            (by decide) (fun _ => false) sW tup x hW_tup hW_meas
          have hex_eq : extract (sramFinalState progPost (fun _ => false) sW) =
              Fintype.equivFin _ ((fisherYatesEquiv (2 * n) tup, (eι.symm aFin, bBit)), ro x) := by
            dsimp only [extract]; apply congrArg (Fintype.equivFin _); apply Prod.ext
            · apply Prod.ext
              · apply congrArg (fisherYatesEquiv (2 * n)); funext k; dsimp only [extractTup]; apply Fin.ext
                rw [hbr.2.1 _ (Or.inl (by dsimp only; unfold matOut matMeas matGateBuf matShiftTab matShiftLen matSwapTab matSwapLen matSaveB matSaveA matTermC matTermW; omega)), hW_tup k]
                exact Nat.mod_eq_of_lt (tup k).isLt
              · apply Prod.ext
                · apply congrArg eι.symm; apply Fin.ext
                  rw [hbr.2.1 _ (Or.inl (by dsimp only; unfold matOut matMeas matGateBuf matShiftTab matShiftLen matSwapTab matSwapLen matSaveB matSaveA; omega)),
                    hwrites.2.1 _
                      (Or.inl (by dsimp only; unfold matMeas matGateBuf matShiftTab matShiftLen matSwapTab matSwapLen matSaveB matSaveA; omega)), hsyn.2.1]
                  exact Nat.mod_eq_of_lt aFin.isLt
                · dsimp only
                  rw [hbr.2.1 _ (Or.inl (by dsimp only; unfold matOut matMeas matGateBuf matShiftTab matShiftLen matSwapTab matSwapLen matSaveB; omega)),
                    hwrites.2.1 _
                      (Or.inl (by dsimp only; unfold matMeas matGateBuf matShiftTab matShiftLen matSwapTab matSwapLen matSaveB; omega)),
                    hsyn.2.2.1]
                  cases bBit <;> decide
            · dsimp only; funext j; rw [hbr.1 j]; dsimp [ro]; cases maskParityReadout (majoranaBraidPairFlip n tup j) (fun k => decide (k = j)) x <;> decide
          exact hex_eq
        rw [hpost_extract, Equiv.symm_apply_apply]
      -- Factor `2*n*pBits + (pBits + 1)` coins via `sramSeqCoins_probExpect` twice!
      let Fst : SRamState 24 M_mem W → ℝ := fun s4 =>
        let step : RealizedQuantumStep n B :=
          ⟨1, h1, 0, readGateBuf s4 (matGateBuf n D) (min (s4.regs reg19).val (matMaxLen n)) (1 * n + 0)⟩
        probExpect (step.stepPOVM.measure (ρ ⊗ᴹ^ 1)) fun y =>
          g (extract (sramFinalState progPost (fun _ => false) (writeMeasBits (matMeas n D) y s4)))
      have hcast_coins :
          probExpect (ramUnifBitWordDist (sramMaxCoins progPrep)) (fun cs =>
            Fst (sramFinalState progPrep (sramCoinStream init.coinIdx (sramMaxCoins progPrep) cs) init)) =
          probExpect (ramUnifBitWordDist (2 * n * pBits + (pBits + 1))) (fun cs =>
            Fst (sramFinalState (.seq pFY (.seq pTerm (.seq pCoin pSynth)))
              (sramCoinStream init.coinIdx (2 * n * pBits + (pBits + 1)) cs) init)) := by
        rw [hprep_coins]
      change probExpect (ramUnifBitWordDist (sramMaxCoins progPrep)) (fun cs =>
        Fst (sramFinalState progPrep (sramCoinStream init.coinIdx (sramMaxCoins progPrep) cs) init)) = _
      rw [hcast_coins, sramSeqCoins_probExpect pFY (.seq pTerm (.seq pCoin pSynth)) (2 * n * pBits) (pBits + 1)
        hpFY_coins (by simp [sramMaxCoins, hpTerm_coins, hpCoin_coins, hpSynth_coins]) init
        (fun cs₁ => (hpFY_spec _).2.2) Fst]
      -- Inner expectation over `(pBits + 1)` coins for `(a, b)`:
      have hinner_ab : ∀ cs₁ : BitWord (2 * n * pBits),
          let s1 := sramFinalState pFY (sramCoinStream init.coinIdx (2 * n * pBits) cs₁) init
          probExpect (ramUnifBitWordDist (pBits + 1)) (fun cs₂ =>
            Fst (sramFinalState (.seq pTerm (.seq pCoin pSynth))
              (sramCoinStream (init.coinIdx + 2 * n * pBits) (pBits + 1) cs₂) s1)) =
          probExpect (WUP.GeneralTomography.roundCumProbDist qD pBits) (fun aFin =>
            probExpect fairBoolDist (fun bBit => qVal (extractTup s1) aFin bBit)) := by
        intro cs₁ s1
        have h1s := hpFY_spec (sramCoinStream init.coinIdx (2 * n * pBits) cs₁)
        rw [← h1s.2.2]
        rw [sramSeqCoins_probExpect pTerm (.seq pCoin pSynth) pBits 1 hpTerm_coins
          (by simp [sramMaxCoins, hpCoin_coins, hpSynth_coins]) s1
          (fun csA => (hpTerm_spec s1 _ h1s.2.1).2.2.2) Fst]
        -- Innermost 1-coin expectation over `bBit`
        have hinner_b : ∀ csA : BitWord pBits,
            let s2 := sramFinalState pTerm (sramCoinStream s1.coinIdx pBits csA) s1
            let aIdx : Fin D := ⟨((sramFinalState pCDF (sramCoinStream s1.coinIdx pBits csA) s1).regs reg7).val % D,
              Nat.mod_lt _ hD_pos⟩
            probExpect (ramUnifBitWordDist 1) (fun csB =>
              Fst (sramFinalState (.seq pCoin pSynth) (sramCoinStream (s1.coinIdx + pBits) 1 csB) s2)) =
            probExpect fairBoolDist (fun bBit => qVal (extractTup s1) aIdx bBit) := by
          intro csA s2 aIdx
          have h2s := hpTerm_spec s1 (sramCoinStream s1.coinIdx pBits csA) h1s.2.1
          have haEq : aIdx = ⟨(sramFinalState pCDF (sramCoinStream s1.coinIdx pBits csA) s1).regs reg7 |>.val, h2s.1⟩ :=
            Fin.ext (Nat.mod_eq_of_lt h2s.1)
          rw [← h2s.2.2.2]
          refine match_one_coin _ _ fun b => ?_
          have h3s := hpCoin_spec s2 (sramCoinStream s2.coinIdx 1 (fun _ => b))
          have hcb : sramCoinStream s2.coinIdx 1 (fun _ => b) s2.coinIdx = b := by
            simp [sramCoinStream]
          exact hstep_val (sramFinalState pCoin (sramCoinStream s2.coinIdx 1 (fun _ => b)) s2)
            (sramCoinStream s2.coinIdx 1 (fun _ => b)) (extractTup s1) aIdx b
            (fun k => by
              rw [h3s.2.1 _ (by dsimp; unfold matSaveB matSaveA matTermC matTermW; omega),
                h2s.2.2.1 _ (Or.inl (by dsimp; unfold matTermC matTermW; omega))]
              dsimp [extractTup]; exact (Nat.mod_eq_of_lt (h1s.1 k)).symm)
            (by rw [h3s.2.1 _ (by dsimp; unfold matSaveB; omega), h2s.2.1, haEq])
            (by rw [h3s.1, hcb])
            (fun a ha => by
              rw [h3s.2.1 a (by unfold matSwapLen at ha; omega),
                h2s.2.2.1 a (Or.inr (by unfold matSwapLen at ha; omega)),
                h1s.2.1 a (by unfold matSwapLen matSaveB matSaveA matTermC at ha; omega)])
        simp_rw [hinner_b]
        rw [show probExpect (ramUnifBitWordDist pBits) (fun csA =>
              probExpect fairBoolDist (fun bBit =>
                qVal (extractTup s1) ⟨((sramFinalState pCDF (sramCoinStream s1.coinIdx pBits csA) s1).regs reg7).val % D,
                  Nat.mod_lt _ hD_pos⟩ bBit)) =
            probExpect (sramOutDistWith pBits pCDF s1
              (fun s => (⟨(s.regs reg7).val % D, Nat.mod_lt _ hD_pos⟩ : Fin D)))
              (fun aFin => probExpect fairBoolDist (fun bBit => qVal (extractTup s1) aFin bBit)) by
          rw [sramOutDistWith, probExpect_map]]
        have hdistA : sramOutDistWith pBits pCDF s1
            (fun s => (⟨(s.regs reg7).val % D, Nat.mod_lt _ hD_pos⟩ : Fin D)) =
            WUP.GeneralTomography.roundCumProbDist qD pBits := by
          have hw_s1 : (∑ j : Fin D, (s1.mem ⟨matTermW n + j.val, by
              dsimp [M_mem]; unfold matMemSize matOut matMeas matGateBuf matShiftTab matShiftLen matSwapTab matSwapLen matSaveB matSaveA matTermC; omega⟩).val) = 2 ^ pBits := by
            rw [← htermW_sum]
            refine Finset.sum_congr rfl fun j _ => congrArg Fin.val (h1s.2.1 _ (by dsimp; omega))
          ext j
          rw [sramBuildAndSampleCDF_dist_nodup (M_mem := M_mem) (wBase := matTermW n) (cBase := matTermC n D) (rIdx := reg0) (rAcc := reg1) (rAddr := reg2) (rVal := reg3) (rOne := reg4) (rTarget := reg5) (rTmp := reg6) (rLo := reg7) (rHi := reg8) (rMid := reg9) (rCmp := reg10) hW1 hD_pos hpW
            (by dsimp [M_mem]; unfold matMemSize matOut matMeas matGateBuf matShiftTab matShiftLen matSwapTab matSwapLen matSaveB matSaveA matTermC; omega)
            (by dsimp [M_mem]; unfold matMemSize matOut matMeas matGateBuf matShiftTab matShiftLen matSwapTab matSwapLen matSaveB matSaveA; omega)
            (by have : 2 * D < M_mem := by
                  dsimp [M_mem]; unfold matMemSize matOut matMeas matGateBuf matShiftTab matShiftLen matSwapTab matSwapLen matSaveB matSaveA matTermC; omega
                omega)
            hM_lt (Or.inl (by unfold matTermC; omega)) (by decide) s1 hw_s1 h2p_lt j,
            h1s.2.1 _ (by dsimp; omega), htermW_init j, roundCumProbWeightNat_div]
        rw [hdistA]
      simp_rw [hinner_ab]
      -- Outer expectation over `2 * n * pBits` coins via `sramFisherYatesDraw_probExpect`!
      rw [sramFisherYatesDraw_probExpect (M_mem := M_mem) (m := 2 * n) (wBase := 0) (cBase := matFyC n) (outBase := matFyOut n) (rIdx := reg0) (rAcc := reg1) (rAddr := reg2) (rVal := reg3) (rOne := reg4) (rTarget := reg5) (rTmp := reg6) (rLo := reg7) (rHi := reg8) (rMid := reg9) (rCmp := reg10) hW1 hpW
        (by dsimp [M_mem]; unfold matMemSize matOut matMeas matGateBuf matShiftTab matShiftLen matSwapTab matSwapLen matSaveB matSaveA matTermC matTermW matFyOut matFyC; omega)
        (by dsimp [M_mem]; unfold matMemSize matOut matMeas matGateBuf matShiftTab matShiftLen matSwapTab matSwapLen matSaveB matSaveA matTermC matTermW matFyOut; omega)
        (by dsimp [M_mem]; unfold matMemSize matOut matMeas matGateBuf matShiftTab matShiftLen matSwapTab matSwapLen matSaveB matSaveA matTermC matTermW; omega)
        (by have : 2 * (2 * n) < M_mem := by
              dsimp [M_mem]; unfold matMemSize matOut matMeas matGateBuf matShiftTab matShiftLen matSwapTab matSwapLen matSaveB matSaveA matTermC matTermW matFyOut matFyC; omega
            omega)
        hM_lt h2p_lt (Or.inl (by unfold matFyC; omega)) (Or.inl (by unfold matFyOut matFyC; omega))
        (Or.inl (by unfold matFyOut; omega)) (by decide) init
        (fun k j => by rw [hfyW_init k j, roundCumProbWeightNat_div])
        (fun tup => probExpect (WUP.GeneralTomography.roundCumProbDist qD pBits) (fun aFin =>
          probExpect fairBoolDist (fun bBit => qVal tup aFin bBit)))]
      exact matchingLaw_expect H hlam pBits ρ g
    rw [hdist_eq]
    exact matchingLaw_tv H hlam pBits ρ

end PureCliffordRealizedShots

end WUP.FermionicPool
