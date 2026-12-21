import WUP.FermionicPool.Table3BellLaw

namespace WUP.FermionicPool

open BigOperators Matrix WUP.Foundations
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator


set_option maxHeartbeats 2800000
set_option maxRecDepth 4096
section PureCliffordRealizedShots

/-! ### 2.2 Zero-HOAS Pure-Clifford Two-Copy Shifted-Bell Shot (`realizedBellShot_exists`) -/

private def bellMaxShift (n : ℕ) : ℕ := 8 * n + 2
private def bellMaxLen (n : ℕ) : ℕ := 18 * n + 4
private def bellSaveA (D : ℕ) : ℕ := 2 * D + 1
private def bellSaveB (D : ℕ) : ℕ := 2 * D + 2
private def bellStatBase (D : ℕ) : ℕ := 2 * D + 3
private def bellLenL (n D : ℕ) : ℕ := bellStatBase D + 2 * n
private def bellTabL (n D : ℕ) : ℕ := bellLenL n D + D
private def bellLenR (n D : ℕ) : ℕ := bellTabL n D + D * bellMaxShift n
private def bellTabR (n D : ℕ) : ℕ := bellLenR n D + D
private def bellGateBuf (n D : ℕ) : ℕ := bellTabR n D + D * bellMaxShift n
private def bellMeas (n D : ℕ) : ℕ := bellGateBuf n D + bellMaxLen n
private def bellFlip (n D : ℕ) : ℕ := bellMeas n D + 2 * n
private def bellMask (n D m : ℕ) : ℕ := bellFlip n D + m
private def bellOut (n D m : ℕ) : ℕ := bellMask n D m + m * (2 * n)
private def bellMemSize (n D m : ℕ) : ℕ := bellOut n D m + m + 1

private lemma bellMemSize_le (n D m : ℕ) :
    bellMemSize n D m ≤ 1024 * (D + m + n + 1) ^ 4 := by
  set B := D + m + n + 1
  have hS : bellMaxShift n ≤ 10 * B := by unfold bellMaxShift; dsimp [B]; omega
  have hL : bellMaxLen n ≤ 22 * B := by unfold bellMaxLen; dsimp [B]; omega
  have hDS : D * bellMaxShift n ≤ 10 * B ^ 2 :=
    (Nat.mul_le_mul (by dsimp [B]; omega : D ≤ B) hS).trans_eq (by ring)
  have hmn : m * (2 * n) ≤ 2 * B ^ 2 := by dsimp [B]; nlinarith
  have hB1 : 1 ≤ B := by dsimp [B]; omega
  have hB12 : B ≤ B ^ 2 := by nlinarith
  have hB23 : B ^ 2 ≤ B ^ 3 := by nlinarith
  have hB34 : B ^ 3 ≤ B ^ 4 := by nlinarith
  unfold bellMemSize bellOut bellMask bellFlip bellMeas bellGateBuf bellTabR bellLenR
    bellTabL bellLenL bellStatBase
  omega

private lemma bellWorstBitOps_le {n D m pBits : ℕ}
    (hW1 : 1 ≤ shotW n D m pBits)
    (hM_lt : bellMemSize n D m < 2 ^ shotW n D m pBits) :
    let M_mem := bellMemSize n D m
    let W := shotW n D m pBits
    let pCDF : SRamProg 24 M_mem W :=
      sramBuildAndSampleCDF D 0 D pBits reg0 reg1 reg2 reg3 reg4 reg5 reg6 reg7 reg8 reg9 reg10
    let pDraw1 : SRamProg 24 M_mem W := SRamProg.seqList [
      pCDF, .instr (.loadConst reg2 (sramWrap W (bellSaveA D))), .instr (.storeMem reg2 reg7)]
    let pDraw2 : SRamProg 24 M_mem W := SRamProg.seqList [
      pCDF, .instr (.loadConst reg2 (sramWrap W (bellSaveB D))), .instr (.storeMem reg2 reg7)]
    let pSynth : SRamProg 24 M_mem W := SRamProg.seqList [
      sramCopySlice (2 * n) (bellStatBase D) (bellGateBuf n D) reg0 reg1 reg2 reg3 reg4,
      .instr (.loadConst reg11 (sramWrap W (bellGateBuf n D + 2 * n))),
      .instr (.loadConst reg2 (sramWrap W (bellSaveA D))),
      .instr (.loadMem reg7 reg2),
      sramAppendIndexedGateSlot (bellMaxShift n) (bellTabL n D) (bellLenL n D) (bellMaxShift n)
        reg7 reg11 reg12 reg13 reg14 reg15 reg16 reg17 reg18,
      .instr (.loadConst reg2 (sramWrap W (bellSaveB D))),
      .instr (.loadMem reg7 reg2),
      sramAppendIndexedGateSlot (bellMaxShift n) (bellTabR n D) (bellLenR n D) (bellMaxShift n)
        reg7 reg11 reg12 reg13 reg14 reg15 reg16 reg17 reg18,
      .instr (.loadConst reg12 (sramWrap W (bellGateBuf n D))),
      .instr (.subMod reg19 reg11 reg12)
    ]
    let progPost : SRamProg 24 M_mem W :=
      sramMaskParityLoop m (2 * n) (bellFlip n D) (bellMask n D m) (bellMeas n D) (bellOut n D m)
        reg0 reg1 reg2 reg3 reg4 reg5
    sramWorstBitOps (.seq pDraw1 (.seq pDraw2 pSynth)) +
      (bellMaxLen n + (2 * n + 0)) * sramMemOpCost M_mem W +
      sramWorstBitOps progPost ≤ realizedShotBitOpsCap n D m pBits := by
  intro M_mem W pCDF pDraw1 pDraw2 pSynth progPost
  set Bsz := D + m + n + 1
  set U := pBits + D + m + n + 48
  obtain ⟨hW_le, hM_le⟩ := shot_bitOps_arith_helper hW1 hM_lt (shotW_le n D m pBits)
  change sramWordWidth W ≤ 4 * U at hW_le
  change sramMemOpCost M_mem W ≤ 8 * U at hM_le
  have hclogD : Nat.clog 2 (max 2 D) ≤ D + 2 := by
    have := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr (le_of_lt (Nat.lt_two_pow_self (n := max 2 D)))
    omega
  have h1 := sramBuildAndSampleCDF_worstBitOps_le (M_mem := M_mem) (W := W) D 0 D pBits
    reg0 reg1 reg2 reg3 reg4 reg5 reg6 reg7 reg8 reg9 reg10
  have hcp := sramCopySlice_worstBitOps (M_mem := M_mem) (W := W) (2 * n) (bellStatBase D) (bellGateBuf n D)
    reg0 reg1 reg2 reg3 reg4
  have h2L := sramAppendIndexedGateSlot_worstBitOps (M_mem := M_mem) (W := W)
    (bellMaxShift n) (bellTabL n D) (bellLenL n D) (bellMaxShift n) reg7 reg11 reg12 reg13 reg14 reg15 reg16 reg17 reg18
  have h2R := sramAppendIndexedGateSlot_worstBitOps (M_mem := M_mem) (W := W)
    (bellMaxShift n) (bellTabR n D) (bellLenR n D) (bellMaxShift n) reg7 reg11 reg12 reg13 reg14 reg15 reg16 reg17 reg18
  have h3 := sramMaskParityLoop_worstBitOps (M_mem := M_mem) (W := W)
    m (2 * n) (bellFlip n D) (bellMask n D m) (bellMeas n D) (bellOut n D m) reg0 reg1 reg2 reg3 reg4 reg5
  have hprep_le : sramWorstBitOps (.seq pDraw1 (.seq pDraw2 pSynth)) ≤
      2 * sramWorstBitOps pCDF +
      sramWorstBitOps (sramCopySlice (M_mem := M_mem) (W := W) (2 * n) (bellStatBase D) (bellGateBuf n D) reg0 reg1 reg2 reg3 reg4) +
      sramWorstBitOps (sramAppendIndexedGateSlot (M_mem := M_mem) (W := W)
        (bellMaxShift n) (bellTabL n D) (bellLenL n D) (bellMaxShift n) reg7 reg11 reg12 reg13 reg14 reg15 reg16 reg17 reg18) +
      sramWorstBitOps (sramAppendIndexedGateSlot (M_mem := M_mem) (W := W)
        (bellMaxShift n) (bellTabR n D) (bellLenR n D) (bellMaxShift n) reg7 reg11 reg12 reg13 reg14 reg15 reg16 reg17 reg18) +
      32 * sramWordWidth W + 4 * sramMemOpCost M_mem W := by
    simp only [pDraw1, pDraw2, pSynth, SRamProg.seqList, sramWorstBitOps, sramInstrCost, sramAluCost]
    omega
  have hB1 : 1 ≤ Bsz := by dsimp [Bsz]; omega
  have hU48 : 48 ≤ U := by dsimp [U]; omega
  have hB12 : Bsz ≤ Bsz ^ 2 := by nlinarith
  have hU12 : U ≤ U ^ 2 := by nlinarith
  have hmul1 : U ^ 2 ≤ Bsz * U ^ 2 := Nat.le_mul_of_pos_left _ hB1
  have hmul2 : Bsz * U ≤ Bsz * U ^ 2 := Nat.mul_le_mul_left _ hU12
  have hmul3 : Bsz * U ^ 2 ≤ Bsz ^ 2 * U ^ 2 := Nat.mul_le_mul_right _ hB12
  have hmul4 : Bsz ^ 2 * U ≤ Bsz ^ 2 * U ^ 2 := Nat.mul_le_mul_left _ hU12
  have hS : bellMaxShift n ≤ 10 * Bsz := by unfold bellMaxShift; dsimp [Bsz]; omega
  have hL : bellMaxLen n ≤ 22 * Bsz := by unfold bellMaxLen; dsimp [Bsz]; omega
  have hmn : m * n ≤ Bsz ^ 2 := by dsimp [Bsz]; nlinarith
  have hcdf_bd : sramWorstBitOps pCDF ≤ 400 * Bsz * U ^ 2 := by
    have ha : 24 * D + 25 * Nat.clog 2 (max 2 D) + 8 * pBits + 32 ≤ 60 * U := by dsimp [U]; omega
    have hb : 2 * D + Nat.clog 2 (max 2 D) + 1 ≤ 4 * Bsz := by dsimp [Bsz]; omega
    calc sramWorstBitOps pCDF
        ≤ (24 * D + 25 * Nat.clog 2 (max 2 D) + 8 * pBits + 32) * sramWordWidth W +
            (2 * D + Nat.clog 2 (max 2 D) + 1) * sramMemOpCost M_mem W + pBits := h1
      _ ≤ (60 * U) * (4 * U) + (4 * Bsz) * (8 * U) + U := by
        exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul ha hW_le)
          (Nat.mul_le_mul hb hM_le)) (by dsimp [U]; omega)
      _ ≤ 400 * Bsz * U ^ 2 := by linarith only [hU12, hmul1, hmul2, hmul4, Nat.zero_le U]
  have hcp_bd : sramWorstBitOps (sramCopySlice (M_mem := M_mem) (W := W) (2 * n) (bellStatBase D) (bellGateBuf n D)
      reg0 reg1 reg2 reg3 reg4) ≤ 500 * Bsz * U ^ 2 := by
    have hnB : n ≤ Bsz := by dsimp [Bsz]; omega
    calc _ ≤ (20 * (2 * n) + 8) * sramWordWidth W + 2 * (2 * n) * sramMemOpCost M_mem W := hcp
      _ ≤ (40 * Bsz + 8) * (4 * U) + (4 * Bsz) * (8 * U) := by
        exact Nat.add_le_add (Nat.mul_le_mul (by omega) hW_le) (Nat.mul_le_mul (by omega) hM_le)
      _ ≤ 500 * Bsz * U ^ 2 := by linarith only [hU12, hmul1, hmul2, hmul4, Nat.zero_le U]
  have hsqW : (sramWordWidth W) ^ 2 ≤ (4 * U) ^ 2 := Nat.pow_le_pow_left hW_le 2
  have happL_bd : sramWorstBitOps (sramAppendIndexedGateSlot (M_mem := M_mem) (W := W)
      (bellMaxShift n) (bellTabL n D) (bellLenL n D) (bellMaxShift n) reg7 reg11 reg12 reg13 reg14 reg15 reg16 reg17 reg18) ≤
      1500 * Bsz * U ^ 2 := by
    calc _ ≤ 16 * (sramWordWidth W) ^ 2 + (17 * bellMaxShift n + 28) * sramWordWidth W +
            (2 * bellMaxShift n + 1) * sramMemOpCost M_mem W := h2L
      _ ≤ 16 * (4 * U) ^ 2 + (17 * (10 * Bsz) + 28) * (4 * U) + (2 * (10 * Bsz) + 1) * (8 * U) := by gcongr
      _ ≤ 1500 * Bsz * U ^ 2 := by linarith only [hU12, hmul1, hmul2, hmul4, Nat.zero_le U]
  have happR_bd : sramWorstBitOps (sramAppendIndexedGateSlot (M_mem := M_mem) (W := W)
      (bellMaxShift n) (bellTabR n D) (bellLenR n D) (bellMaxShift n) reg7 reg11 reg12 reg13 reg14 reg15 reg16 reg17 reg18) ≤
      1500 * Bsz * U ^ 2 := by
    calc _ ≤ 16 * (sramWordWidth W) ^ 2 + (17 * bellMaxShift n + 28) * sramWordWidth W +
            (2 * bellMaxShift n + 1) * sramMemOpCost M_mem W := h2R
      _ ≤ 16 * (4 * U) ^ 2 + (17 * (10 * Bsz) + 28) * (4 * U) + (2 * (10 * Bsz) + 1) * (8 * U) := by gcongr
      _ ≤ 1500 * Bsz * U ^ 2 := by linarith only [hU12, hmul1, hmul2, hmul4, Nat.zero_le U]
  have hpost_bd : sramWorstBitOps progPost ≤ 1000 * Bsz ^ 2 * U ^ 2 := by
    calc sramWorstBitOps progPost
        ≤ m * ((28 * (2 * n) + 20) * sramWordWidth W + (2 * (2 * n) + 2) * sramMemOpCost M_mem W) := h3
      _ ≤ m * ((56 * n + 20) * (4 * U) + (4 * n + 2) * (8 * U)) := Nat.mul_le_mul_left m
        (Nat.add_le_add (Nat.mul_le_mul (by omega) hW_le) (Nat.mul_le_mul (by omega) hM_le))
      _ = (256 * (m * n) + 96 * m) * U := by ring
      _ ≤ (256 * Bsz ^ 2 + 96 * Bsz ^ 2) * U := by
        have : m ≤ Bsz := by dsimp [Bsz]; omega
        exact Nat.mul_le_mul_right U (by omega)
      _ ≤ 1000 * Bsz ^ 2 * U ^ 2 := by linarith only [hmul4, Nat.zero_le (Bsz ^ 2 * U)]
  have hmeas_bd : (bellMaxLen n + (2 * n + 0)) * sramMemOpCost M_mem W ≤ 300 * Bsz * U ^ 2 := by
    have : bellMaxLen n + (2 * n + 0) ≤ 24 * Bsz := by unfold bellMaxLen; dsimp [Bsz]; omega
    exact (Nat.mul_le_mul this hM_le).trans (by linarith only [hmul2, Nat.zero_le (Bsz * U)])
  unfold realizedShotBitOpsCap
  refine le_trans ?_ (Nat.le_add_right _ _)
  change _ ≤ 20000 * Bsz ^ 2 * U ^ 2
  linarith only [hprep_le, hcdf_bd, hcp_bd, happL_bd, happR_bd, hpost_bd, hmeas_bd,
    hW_le, hM_le, hU12, hmul1, hmul3, Nat.zero_le U]

private lemma bellStore {M W : ℕ} (p : SRamProg 24 M W) (coins : ℕ → Bool)
    (st : SRamState 24 M W) (addr : ℕ) (ha : addr < M) (hm : M < 2 ^ W) :
    let s0 := sramFinalState p coins st
    let s1 := sramFinalState (SRamProg.seqList [p, .instr (.loadConst reg2 (sramWrap W addr)),
      .instr (.storeMem reg2 reg7)]) coins st
    s1.mem = Function.update s0.mem ⟨addr, ha⟩ (s0.regs reg7) ∧ s1.coinIdx = s0.coinIdx := by
  have hM : 0 < M := by omega
  simp only [sramFinalState, SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr,
    SRamState.setReg, SRamState.writeMemNat, SRamState.setMem, hM, ↓reduceDIte,
    Function.update_self, Function.update_of_ne (by decide : reg7 ≠ reg2),
    sramWrap_val_of_lt (ha.trans hm), Nat.mod_eq_of_lt ha, and_self]

attribute [local irreducible] AllExecutedCircuitsPureClifford AllExecutedCircuitsPureCliffordK
  sramBuildAndSampleCDF sramAppendIndexedGateSlot sramMaskParityLoop sramCopySlice

set_option maxHeartbeats 2100000 in
/-- **Zero-HOAS Pure-Clifford Two-Copy Shifted-Bell Shot (`B ≥ 2`, `k = 2`, `q_anc = 0`):**
    Draws `a, b` via TWO independent `sramBuildAndSampleCDF` calls (`D6`), synthesizes
    `pureCliffordBellWord H a b` (`≤ 18n + 4` pure-Clifford gates, `0` ancillas, `2n` live qubits!)
    from an `O(|H.ι| * n)` shift table (ZERO `|H.ι|²` table!), measures `qMeasureDynamic 2 h2 0`,
    and evaluates all `m` Bell-parity readouts via `sramMaskParityLoop`, achieving TV
    `≤ 2 * |H.ι| * 2^{-pBits}` against `shiftedBellPOVM H i hi L`! -/
theorem realizedBellShot_exists {n B m : ℕ} (h2 : 2 ≤ B) (H : FermionicObjective n)
    (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    (L : Fin m → Finset (Fin (2 * n)))
    {pBits : ℕ} (hp : 1 ≤ pBits) :
    ∃ (M_mem W : ℕ) (P : RealizedProtocol n B 24 M_mem W) (init : SRamState 24 M_mem W)
      (extract : SRamState 24 M_mem W → Fin (Fintype.card ((H.ι × H.ι) × (Fin m → Bool)))),
      isPureCliffordStatic P ∧
      AllExecutedCircuitsPureClifford P init ∧
      P.worstCopies = 2 ∧
      P.worstPeakQubits = 2 * n ∧
      P.worstGates = 18 * n + 4 ∧
      2 * Fintype.card H.ι * sramMemOpCost M_mem W ≤ P.worstBitOps ∧
      P.worstBitOps ≤ realizedShotBitOpsCap n (Fintype.card H.ι) m pBits ∧
      ∀ ρ : MState (QubitVec n),
        tvDist
          (probMap (fun τ => extract (CostedBatchProtocol.transcriptOut τ))
            ((P.toCosted init).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)))
          ((shiftedBellPOVM H i hi L).measure (ρ ⊗ᴹ^ 2)) ≤
          2 * (Fintype.card H.ι : ℝ) * (2 : ℝ) ^ (-(pBits : ℝ)) := by
  classical
  have hne : Nonempty H.ι := (H.indexTermDist i hi).nonempty
  set D := Fintype.card H.ι
  have hD_pos : 1 ≤ D := @Fintype.card_pos H.ι _ hne
  let eι : H.ι ≃ Fin D := Fintype.equivFin H.ι
  let qD : ProbDistribution (Fin D) := ProbDistribution.congr eι (H.indexTermDist i hi)
  let wBell : List (CliffordTGate (2 * n)) := bellBasisCliffordT n
  let wL : Fin D → List (CliffordTGate (2 * n)) := fun a =>
    leftCliffordTWord (majoranaShiftWord n (H.supp (eι.symm a)) (FermionicObjective.coeffSign (H.coeff (eι.symm a))))
  let wR : Fin D → List (CliffordTGate (2 * n)) := fun b =>
    rightCliffordTWord (majoranaShiftWord n (H.supp (eι.symm b)) (FermionicObjective.coeffSign (H.coeff (eι.symm b))))
  have hwB_len : wBell.length = 2 * n := bellBasisCliffordT_length n
  have hwL_len : ∀ a : Fin D, (wL a).length ≤ bellMaxShift n := fun a => by
    dsimp only [wL]; unfold bellMaxShift leftCliffordTWord
    rw [embedCliffordTWord_length]; exact majoranaShiftWord_length_le n _ _
  have hwR_len : ∀ b : Fin D, (wR b).length ≤ bellMaxShift n := fun b => by
    dsimp only [wR]; unfold bellMaxShift rightCliffordTWord
    rw [embedCliffordTWord_length]; exact majoranaShiftWord_length_le n _ _
  let flip : Fin m → Bool := fun r => bellPauliFlip (majoranaWordPauli n (L r))
  let mask : Fin m → Fin (2 * n) → Bool := fun r => bellPauliMask (majoranaWordPauli n (L r))
  set M_mem : ℕ := bellMemSize n D m
  set W : ℕ := shotW n D m pBits
  have hW24 : 24 ≤ W := shotW_ge_24 n D m pBits
  have hW1 : 1 ≤ W := by omega
  have hW2 : 2 ≤ W := by omega
  have hpW : pBits ≤ W := shotW_p_le n D m pBits
  have h2p_lt : 2 ^ pBits < 2 ^ W := shotW_two_pow_p_lt n D m pBits
  have hwb : 2 * n ≤ 2 ^ sramGateWireBits W := by
    have := shotW_wireBits_ge n D m pBits; dsimp only [W]; omega
  have hM_lt : M_mem < 2 ^ W := shot_mem_lt_two_pow_W (bellMemSize_le n D m)
  have hM_pos : 0 < M_mem := by dsimp [M_mem]; unfold bellMemSize; omega
  have h1lt : 1 < 2 ^ W := lt_of_lt_of_le (by decide : 1 < 2 ^ 24) (Nat.pow_le_pow_right (by omega) hW24)
  -- Initial RAM memory holding weights, static `wBell`, left/right shift tables, flips, and masks
  let initMem : Fin M_mem → Fin (2 ^ W) := fun addr =>
    if h1' : addr.val < D then
      sramWrap W (roundCumProbWeightNat qD pBits ⟨addr.val, h1'⟩)
    else if h2' : bellStatBase D ≤ addr.val ∧ addr.val < bellStatBase D + 2 * n then
      encodeCliffordTGate W (wBell[addr.val - bellStatBase D]'(by rw [hwB_len]; omega))
    else if h3' : bellLenL n D ≤ addr.val ∧ addr.val < bellLenL n D + D then
      sramWrap W (wL ⟨addr.val - bellLenL n D, by omega⟩).length
    else if h4' : bellTabL n D ≤ addr.val ∧ addr.val < bellTabL n D + D * bellMaxShift n then
      let off := addr.val - bellTabL n D
      let aIdx := off / bellMaxShift n
      let jIdx := off % bellMaxShift n
      if ha : aIdx < D then
        if hj : jIdx < (wL ⟨aIdx, ha⟩).length then encodeCliffordTGate W ((wL ⟨aIdx, ha⟩)[jIdx]) else sramZero W
      else sramZero W
    else if h5' : bellLenR n D ≤ addr.val ∧ addr.val < bellLenR n D + D then
      sramWrap W (wR ⟨addr.val - bellLenR n D, by omega⟩).length
    else if h6' : bellTabR n D ≤ addr.val ∧ addr.val < bellTabR n D + D * bellMaxShift n then
      let off := addr.val - bellTabR n D
      let bIdx := off / bellMaxShift n
      let jIdx := off % bellMaxShift n
      if hb : bIdx < D then
        if hj : jIdx < (wR ⟨bIdx, hb⟩).length then encodeCliffordTGate W ((wR ⟨bIdx, hb⟩)[jIdx]) else sramZero W
      else sramZero W
    else if h7' : bellFlip n D ≤ addr.val ∧ addr.val < bellFlip n D + m then
      sramWrap W (if flip ⟨addr.val - bellFlip n D, by omega⟩ then 1 else 0)
    else if h8' : bellMask n D m ≤ addr.val ∧ addr.val < bellMask n D m + m * (2 * n) then
      let off := addr.val - bellMask n D m
      if hn0 : 0 < 2 * n then
        let rIdx := off / (2 * n)
        let jIdx := off % (2 * n)
        if hr : rIdx < m then
          sramWrap W (if mask ⟨rIdx, hr⟩ ⟨jIdx, Nat.mod_lt _ hn0⟩ then 1 else 0)
        else sramZero W
      else sramZero W
    else sramZero W
  let init : SRamState 24 M_mem W := ⟨fun _ => sramZero W, initMem, 0⟩
  let pCDF : SRamProg 24 M_mem W :=
    sramBuildAndSampleCDF D 0 D pBits reg0 reg1 reg2 reg3 reg4 reg5 reg6 reg7 reg8 reg9 reg10
  let pDraw1 : SRamProg 24 M_mem W := SRamProg.seqList [
    pCDF, .instr (.loadConst reg2 (sramWrap W (bellSaveA D))), .instr (.storeMem reg2 reg7)]
  let pDraw2 : SRamProg 24 M_mem W := SRamProg.seqList [
    pCDF, .instr (.loadConst reg2 (sramWrap W (bellSaveB D))), .instr (.storeMem reg2 reg7)]
  let pSynth : SRamProg 24 M_mem W := SRamProg.seqList [
    sramCopySlice (2 * n) (bellStatBase D) (bellGateBuf n D) reg0 reg1 reg2 reg3 reg4,
    .instr (.loadConst reg11 (sramWrap W (bellGateBuf n D + 2 * n))),
    .instr (.loadConst reg2 (sramWrap W (bellSaveA D))),
    .instr (.loadMem reg7 reg2),
    sramAppendIndexedGateSlot (bellMaxShift n) (bellTabL n D) (bellLenL n D) (bellMaxShift n)
      reg7 reg11 reg12 reg13 reg14 reg15 reg16 reg17 reg18,
    .instr (.loadConst reg2 (sramWrap W (bellSaveB D))),
    .instr (.loadMem reg7 reg2),
    sramAppendIndexedGateSlot (bellMaxShift n) (bellTabR n D) (bellLenR n D) (bellMaxShift n)
      reg7 reg11 reg12 reg13 reg14 reg15 reg16 reg17 reg18,
    .instr (.loadConst reg12 (sramWrap W (bellGateBuf n D))),
    .instr (.subMod reg19 reg11 reg12)
  ]
  let progPrep : SRamProg 24 M_mem W := .seq pDraw1 (.seq pDraw2 pSynth)
  let progPost : SRamProg 24 M_mem W :=
    sramMaskParityLoop m (2 * n) (bellFlip n D) (bellMask n D m) (bellMeas n D) (bellOut n D m)
      reg0 reg1 reg2 reg3 reg4 reg5
  let P : RealizedProtocol n B 24 M_mem W :=
    realizedDynShot 2 h2 progPrep (bellGateBuf n D) reg19 (bellMaxLen n) (bellMeas n D) progPost
  have hsaveA_ltM : bellSaveA D < M_mem := by
    dsimp [M_mem]; unfold bellMemSize bellOut bellMask bellFlip bellMeas bellGateBuf bellTabR bellLenR
      bellTabL bellLenL bellStatBase bellSaveA; omega
  have hsaveB_ltM : bellSaveB D < M_mem := by
    dsimp [M_mem]; unfold bellMemSize bellOut bellMask bellFlip bellMeas bellGateBuf bellTabR bellLenR
      bellTabL bellLenL bellStatBase bellSaveB; omega
  let extract : SRamState 24 M_mem W → Fin (Fintype.card ((H.ι × H.ι) × (Fin m → Bool))) := fun st =>
    let aFin : Fin D := ⟨(st.mem ⟨bellSaveA D, hsaveA_ltM⟩).val % D, Nat.mod_lt _ hD_pos⟩
    let bFin : Fin D := ⟨(st.mem ⟨bellSaveB D, hsaveB_ltM⟩).val % D, Nat.mod_lt _ hD_pos⟩
    let yVec : Fin m → Bool := fun r =>
      decide ((st.mem ⟨bellOut n D m + r.val, by dsimp [M_mem]; unfold bellMemSize; omega⟩).val = 1)
    Fintype.equivFin ((H.ι × H.ι) × (Fin m → Bool)) ((eι.symm aFin, eι.symm bFin), yVec)
  have hpD1_coins : sramMaxCoins pDraw1 = pBits := by
    simp [pDraw1, pCDF, SRamProg.seqList, sramMaxCoins, sramInstrCoins, sramBuildAndSampleCDF_maxCoins]
  have hpD2_coins : sramMaxCoins pDraw2 = pBits := by
    simp [pDraw2, pCDF, SRamProg.seqList, sramMaxCoins, sramInstrCoins, sramBuildAndSampleCDF_maxCoins]
  have hpSynth_coins : sramMaxCoins pSynth = 0 := by
    simp [pSynth, SRamProg.seqList, sramMaxCoins, sramInstrCoins, sramCopySlice_maxCoins,
      sramAppendIndexedGateSlot_maxCoins]
  have hprep_coins : sramMaxCoins progPrep = pBits + pBits := by
    simp [progPrep, sramMaxCoins, hpD1_coins, hpD2_coins, hpSynth_coins]
  have hprep_ne0 : sramMaxCoins progPrep ≠ 0 := by omega
  have hpost_coins : sramMaxCoins progPost = 0 := sramMaskParityLoop_maxCoins _ _ _ _ _ _ _ _ _ _ _ _
  have hw_init : ∀ j : Fin D, (init.mem ⟨0 + j.val, by
      dsimp [M_mem]; unfold bellMemSize bellOut bellMask bellFlip bellMeas bellGateBuf bellTabR bellLenR
        bellTabL bellLenL bellStatBase; omega⟩).val = roundCumProbWeightNat qD pBits j := fun j => by
    have hlt := lt_of_le_of_lt (roundCumProbWeightNat_le qD pBits j) h2p_lt
    simp [init, initMem, j.isLt, Nat.mod_eq_of_lt hlt]
  have hw_sum : (∑ j : Fin D, (init.mem ⟨0 + j.val, by
      dsimp [M_mem]; unfold bellMemSize bellOut bellMask bellFlip bellMeas bellGateBuf bellTabR bellLenR
        bellTabL bellLenL bellStatBase; omega⟩).val) = 2 ^ pBits := by
    simp_rw [hw_init]; exact roundCumProbWeightNat_sum qD pBits
  -- Frame + output specs for `pDraw1`, `pDraw2`, and `pSynth`
  have hpDraw1_spec : ∀ coins : ℕ → Bool,
      let s0 := sramFinalState pCDF coins init
      let s1 := sramFinalState pDraw1 coins init
      (s0.regs reg7).val < D ∧
      (s1.mem ⟨bellSaveA D, hsaveA_ltM⟩).val = (s0.regs reg7).val ∧
      (∀ a : Fin M_mem, (a.val < D ∨ bellSaveB D ≤ a.val) → s1.mem a = init.mem a) ∧
      s1.coinIdx = init.coinIdx + pBits := by
    intro coins
    dsimp only
    set s0 := sramFinalState pCDF coins init
    have hcdf := sramBuildAndSampleCDF_frame_nodup (wBase := 0) (cBase := D)
          (rIdx := reg0) (rAcc := reg1) (rAddr := reg2) (rVal := reg3) (rOne := reg4) (rTarget := reg5) (rTmp := reg6) (rLo := reg7) (rHi := reg8) (rMid := reg9) (rCmp := reg10) hW1 hD_pos hpW
      (by dsimp [M_mem]; unfold bellMemSize bellOut bellMask bellFlip bellMeas bellGateBuf bellTabR bellLenR
            bellTabL bellLenL bellStatBase; omega)
      (by dsimp [M_mem]; unfold bellMemSize bellOut bellMask bellFlip bellMeas bellGateBuf bellTabR bellLenR
            bellTabL bellLenL bellStatBase; omega)
      (by have : 2 * D < M_mem := by
            dsimp [M_mem]; unfold bellMemSize bellOut bellMask bellFlip bellMeas bellGateBuf bellTabR bellLenR
              bellTabL bellLenL bellStatBase; omega
          omega)
      hM_lt (by omega) (by decide) coins init hw_sum h2p_lt
    have hs1_mem := (bellStore pCDF coins init _ hsaveA_ltM hM_lt).1
    have hs1_cn := (bellStore pCDF coins init _ hsaveA_ltM hM_lt).2
    unfold pDraw1
    refine ⟨hcdf.1, by rw [hs1_mem, Function.update_self], fun a ha => ?_, hs1_cn.trans hcdf.2.2⟩
    rw [hs1_mem, Function.update_of_ne (fun h => by subst h; dsimp [bellSaveA, bellSaveB] at ha; omega)]
    exact hcdf.2.1 a (by unfold bellSaveB at ha; rcases ha with h | h <;> [left; right] <;> omega)
  have hpDraw2_spec : ∀ (s1 : SRamState 24 M_mem W) (coins : ℕ → Bool),
      (∀ a : Fin M_mem, (a.val < D ∨ bellSaveB D ≤ a.val) → s1.mem a = init.mem a) →
      let s0 := sramFinalState pCDF coins s1
      let s2 := sramFinalState pDraw2 coins s1
      (s0.regs reg7).val < D ∧
      (s2.mem ⟨bellSaveB D, hsaveB_ltM⟩).val = (s0.regs reg7).val ∧
      (s2.mem ⟨bellSaveA D, hsaveA_ltM⟩) = s1.mem ⟨bellSaveA D, hsaveA_ltM⟩ ∧
      (∀ a : Fin M_mem, bellStatBase D ≤ a.val → s2.mem a = init.mem a) := by
    intro s1 coins hs1
    dsimp only
    have hw_s1 : (∑ j : Fin D, (s1.mem ⟨0 + j.val, by
        dsimp [M_mem]; unfold bellMemSize bellOut bellMask bellFlip bellMeas bellGateBuf bellTabR bellLenR
          bellTabL bellLenL bellStatBase; omega⟩).val) = 2 ^ pBits := by
      rw [← hw_sum]
      refine Finset.sum_congr rfl fun j _ => congrArg Fin.val (hs1 _ (Or.inl (by dsimp; omega)))
    set s0 := sramFinalState pCDF coins s1
    have hcdf := sramBuildAndSampleCDF_frame_nodup (wBase := 0) (cBase := D)
          (rIdx := reg0) (rAcc := reg1) (rAddr := reg2) (rVal := reg3) (rOne := reg4) (rTarget := reg5) (rTmp := reg6) (rLo := reg7) (rHi := reg8) (rMid := reg9) (rCmp := reg10) hW1 hD_pos hpW
      (by dsimp [M_mem]; unfold bellMemSize bellOut bellMask bellFlip bellMeas bellGateBuf bellTabR bellLenR
            bellTabL bellLenL bellStatBase; omega)
      (by dsimp [M_mem]; unfold bellMemSize bellOut bellMask bellFlip bellMeas bellGateBuf bellTabR bellLenR
            bellTabL bellLenL bellStatBase; omega)
      (by have : 2 * D < M_mem := by
            dsimp [M_mem]; unfold bellMemSize bellOut bellMask bellFlip bellMeas bellGateBuf bellTabR bellLenR
              bellTabL bellLenL bellStatBase; omega
          omega)
      hM_lt (by omega) (by decide) coins s1 hw_s1 h2p_lt
    have hs2_mem := (bellStore pCDF coins s1 _ hsaveB_ltM hM_lt).1
    unfold pDraw2
    refine ⟨hcdf.1, by rw [hs2_mem, Function.update_self], ?_, fun a ha => ?_⟩
    · rw [hs2_mem, Function.update_of_ne (fun h => by
        have := congrArg Fin.val h; dsimp [bellSaveA, bellSaveB] at this; omega)]
      exact hcdf.2.1 _ (Or.inr (by dsimp [bellSaveA]; omega))
    · rw [hs2_mem, Function.update_of_ne (fun h => by subst h; dsimp [bellSaveB, bellStatBase] at ha; omega)]
      rw [hcdf.2.1 a (Or.inr (by unfold bellStatBase at ha; omega))]
      exact hs1 a (Or.inr (by unfold bellSaveB; unfold bellStatBase at ha; omega))
  -- Synthesis spec: given ANY state `s2` with `mem[bellSaveA] = aFin`, `mem[bellSaveB] = bFin`, and static tables intact,
  -- `pSynth` writes `pureCliffordBellWord H (eι.symm aFin) (eι.symm bFin)` into `bellGateBuf n D`!
  have hpSynth_spec : ∀ (s2 : SRamState 24 M_mem W) (coins : ℕ → Bool) (aFin bFin : Fin D),
      (s2.mem ⟨bellSaveA D, hsaveA_ltM⟩).val = aFin.val →
      (s2.mem ⟨bellSaveB D, hsaveB_ltM⟩).val = bFin.val →
      (∀ a : Fin M_mem, bellStatBase D ≤ a.val → s2.mem a = init.mem a) →
      let s3 := sramFinalState pSynth coins s2
      (s3.mem ⟨bellSaveA D, hsaveA_ltM⟩).val = aFin.val ∧
      (s3.mem ⟨bellSaveB D, hsaveB_ltM⟩).val = bFin.val ∧
      readGateBuf s3 (bellGateBuf n D) (min (s3.regs reg19).val (bellMaxLen n)) (2 * n + 0) =
        pureCliffordBellWord H (eι.symm aFin) (eι.symm bFin) ∧
      (∀ r : Fin m, (s3.mem ⟨bellFlip n D + r.val, by dsimp [M_mem]; unfold bellMemSize bellOut bellMask; omega⟩).val =
        if flip r then 1 else 0) ∧
      (∀ (r : Fin m) (j : Fin (2 * n)),
        (s3.mem ⟨bellMask n D m + r.val * (2 * n) + j.val, by
          have : (r.val + 1) * (2 * n) ≤ m * (2 * n) := Nat.mul_le_mul_right (2 * n) r.isLt
          dsimp [M_mem]; unfold bellMemSize bellOut; rw [Nat.add_mul, one_mul] at this; omega⟩).val = if mask r j then 1 else 0) := by
    intro s2 coins aFin bFin hA hB hstat
    dsimp only
    have hleft := hwL_len aFin
    have hright := hwR_len bFin
    have haBound := Nat.mul_le_mul_right (bellMaxShift n) (show aFin.val + 1 ≤ D from aFin.isLt)
    have hbBound := Nat.mul_le_mul_right (bellMaxShift n) (show bFin.val + 1 ≤ D from bFin.isLt)
    rw [Nat.add_mul, one_mul] at haBound hbBound
    have hShift_ltW : bellMaxShift n < 2 ^ W := lt_of_le_of_lt
      (by dsimp [M_mem]; unfold bellMemSize bellOut bellMask bellFlip bellMeas bellGateBuf bellMaxLen bellMaxShift; omega) hM_lt
    have hMax_ltW : bellMaxLen n < 2 ^ W := lt_of_le_of_lt
      (by dsimp [M_mem]; unfold bellMemSize bellOut bellMask bellFlip bellMeas; omega) hM_lt
    have hgbuf_ltW : bellGateBuf n D < 2 ^ W := lt_trans
      (by dsimp [M_mem]; unfold bellMemSize bellOut bellMask bellFlip bellMeas; omega) hM_lt
    have hgbuf2n_ltW : bellGateBuf n D + 2 * n < 2 ^ W := lt_trans
      (by dsimp [M_mem]; unfold bellMemSize bellOut bellMask bellFlip bellMeas bellMaxLen; omega) hM_lt
    -- Stage 1: copy `bellBasisCliffordT n` (`2 * n` gates)
    have hcp := sramCopySlice_spec (len := 2 * n) (srcBase := bellStatBase D) (dstBase := bellGateBuf n D)
      (rI := reg0) (rSrc := reg1) (rDst := reg2) (rVal := reg3) (rOne := reg4) hW1
      (by dsimp [M_mem]; unfold bellMemSize bellOut bellMask bellFlip bellMeas bellGateBuf bellTabR bellLenR bellTabL bellLenL; omega)
      (by dsimp [M_mem]; unfold bellMemSize bellOut bellMask bellFlip bellMeas bellMaxLen; omega)
      hM_lt (Or.inl (by unfold bellGateBuf bellTabR bellLenR bellTabL bellLenL; omega))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) coins s2
    set sC := sramFinalState (sramCopySlice (2 * n) (bellStatBase D) (bellGateBuf n D) reg0 reg1 reg2 reg3 reg4) coins s2
    -- Stage 2: load `reg11 := bellGateBuf + 2n`, `reg7 := aFin`, append `wL aFin`
    let pLoadA : SRamProg 24 M_mem W := SRamProg.seqList [
      .instr (.loadConst reg11 (sramWrap W (bellGateBuf n D + 2 * n))),
      .instr (.loadConst reg2 (sramWrap W (bellSaveA D))),
      .instr (.loadMem reg7 reg2)
    ]
    set sLA := sramFinalState pLoadA coins sC
    have hsLA_mem : sLA.mem = sC.mem := rfl
    have hsLA_r11 : (sLA.regs reg11).val = bellGateBuf n D + 2 * n := by
      simp [sLA, pLoadA, sramFinalState, SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr,
        SRamState.setReg, SRamState.readMemNat, Nat.mod_eq_of_lt hgbuf2n_ltW]
    have hsLA_r7 : (sLA.regs reg7).val = aFin.val := by
      simp only [sLA, pLoadA, sramFinalState, SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr,
        SRamState.setReg, SRamState.readMemNat, hM_pos, ↓reduceDIte, Function.update_self,
        sramWrap_val_of_lt (lt_trans hsaveA_ltM hM_lt), Nat.mod_eq_of_lt hsaveA_ltM]
      rw [hcp.2.1 _ (Or.inl (by dsimp only; unfold bellGateBuf bellTabR bellLenR bellTabL bellLenL bellStatBase bellSaveA; omega)), hA]
    have hlenL_val : (sLA.mem ⟨bellLenL n D + aFin.val, by
        dsimp [M_mem]; unfold bellMemSize bellOut bellMask bellFlip bellMeas bellGateBuf bellTabR bellLenR bellTabL; omega⟩).val =
        (wL aFin).length := by
      rw [hsLA_mem, hcp.2.1 _ (Or.inl (by dsimp only; unfold bellGateBuf bellTabR bellLenR bellTabL; omega)),
        hstat _ (by dsimp; unfold bellLenL; omega)]
      have h1' : ¬ (bellLenL n D + aFin.val < D) := by unfold bellLenL bellStatBase; omega
      have h2' : ¬ (bellStatBase D ≤ bellLenL n D + aFin.val ∧ bellLenL n D + aFin.val < bellStatBase D + 2 * n) := by
        unfold bellLenL; omega
      have h3' : bellLenL n D ≤ bellLenL n D + aFin.val ∧ bellLenL n D + aFin.val < bellLenL n D + D := by omega
      have hltW : (wL aFin).length < 2 ^ W := lt_of_le_of_lt (hwL_len aFin) hShift_ltW
      simp only [init, initMem, and_self, h1', h2', h3', ↓reduceDIte, Nat.add_sub_cancel_left, sramWrap_val_of_lt hltW]
    have happL := sramAppendIndexedGateSlot_spec (tableBase := bellTabL n D) (lenTableBase := bellLenL n D)
      (stride := bellMaxShift n) (idx := aFin.val) (dst0 := bellGateBuf n D + 2 * n)
      (rIdx := reg7) (rDstPos := reg11) (rSlotLen := reg12) (rI := reg13) (rSrcBase := reg14) (rAddr := reg15) (rVal := reg16) (rCmp := reg17) (rOne := reg18) hW1 (hwL_len aFin)
      (by dsimp [M_mem]; unfold bellMemSize bellOut bellMask bellFlip bellMeas bellGateBuf bellTabR bellLenR bellTabL; omega)
      (by dsimp [M_mem]; unfold bellMemSize bellOut bellMask bellFlip bellMeas bellGateBuf bellTabR bellLenR; omega)
      (by dsimp [M_mem]; unfold bellMemSize bellOut bellMask bellFlip bellMeas bellGateBuf bellTabR bellLenR; omega)
      (by have := hwL_len aFin; dsimp [M_mem]; unfold bellMemSize bellOut bellMask bellFlip bellMeas bellMaxLen; unfold bellMaxShift at hleft hright; omega)
      hM_lt hShift_ltW hShift_ltW
      (Or.inl (by unfold bellGateBuf bellTabR bellLenR; omega))
      (by decide) coins sLA hsLA_r7 hsLA_r11 hlenL_val
    set sAL := sramFinalState (sramAppendIndexedGateSlot (bellMaxShift n) (bellTabL n D) (bellLenL n D) (bellMaxShift n)
      reg7 reg11 reg12 reg13 reg14 reg15 reg16 reg17 reg18) coins sLA
    -- Stage 3: load `reg7 := bFin`, append `wR bFin`
    let pLoadB : SRamProg 24 M_mem W := SRamProg.seqList [
      .instr (.loadConst reg2 (sramWrap W (bellSaveB D))),
      .instr (.loadMem reg7 reg2)
    ]
    set sLB := sramFinalState pLoadB coins sAL
    have hsLB_mem : sLB.mem = sAL.mem := rfl
    have hsLB_r11 : (sLB.regs reg11).val = bellGateBuf n D + 2 * n + (wL aFin).length := by
      simp only [sLB, pLoadB, sramFinalState, SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr,
        SRamState.setReg, SRamState.readMemNat, Function.update_of_ne (by decide : reg11 ≠ reg7),
        Function.update_of_ne (by decide : reg11 ≠ reg2), happL.1]
    have hsLB_r7 : (sLB.regs reg7).val = bFin.val := by
      simp only [sLB, pLoadB, sramFinalState, SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr,
        SRamState.setReg, SRamState.readMemNat, hM_pos, ↓reduceDIte, Function.update_self,
        sramWrap_val_of_lt (lt_trans hsaveB_ltM hM_lt), Nat.mod_eq_of_lt hsaveB_ltM]
      rw [happL.2.2.1 _ (Or.inl (by dsimp only; unfold bellGateBuf bellTabR bellLenR bellTabL bellLenL bellStatBase bellSaveB; omega)),
        hsLA_mem, hcp.2.1 _ (Or.inl (by dsimp only; unfold bellGateBuf bellTabR bellLenR bellTabL bellLenL bellStatBase bellSaveB; omega)), hB]
    have hlenR_val : (sLB.mem ⟨bellLenR n D + bFin.val, by
        dsimp [M_mem]; unfold bellMemSize bellOut bellMask bellFlip bellMeas bellGateBuf bellTabR; omega⟩).val =
        (wR bFin).length := by
      rw [hsLB_mem, happL.2.2.1 _ (Or.inl (by dsimp only; unfold bellGateBuf bellTabR; omega)), hsLA_mem,
        hcp.2.1 _ (Or.inl (by dsimp only; unfold bellGateBuf bellTabR; omega)), hstat _ (by dsimp; unfold bellLenR bellTabL bellLenL; omega)]
      have h1' : ¬ (bellLenR n D + bFin.val < D) := by unfold bellLenR bellTabL bellLenL bellStatBase; omega
      have h2' : ¬ (bellStatBase D ≤ bellLenR n D + bFin.val ∧ bellLenR n D + bFin.val < bellStatBase D + 2 * n) := by
        unfold bellLenR bellTabL bellLenL; omega
      have h3' : ¬ (bellLenL n D ≤ bellLenR n D + bFin.val ∧ bellLenR n D + bFin.val < bellLenL n D + D) := by
        unfold bellLenR bellTabL; omega
      have h4' : ¬ (bellTabL n D ≤ bellLenR n D + bFin.val ∧ bellLenR n D + bFin.val < bellTabL n D + D * bellMaxShift n) := by
        unfold bellLenR; omega
      have h5' : bellLenR n D ≤ bellLenR n D + bFin.val ∧ bellLenR n D + bFin.val < bellLenR n D + D := by omega
      have hltW : (wR bFin).length < 2 ^ W := lt_of_le_of_lt (hwR_len bFin) hShift_ltW
      simp only [init, initMem, and_self, h1', h2', h3', h4', h5', ↓reduceDIte, Nat.add_sub_cancel_left, sramWrap_val_of_lt hltW]
    have happR := sramAppendIndexedGateSlot_spec (tableBase := bellTabR n D) (lenTableBase := bellLenR n D)
      (stride := bellMaxShift n) (idx := bFin.val) (dst0 := bellGateBuf n D + 2 * n + (wL aFin).length)
      (rIdx := reg7) (rDstPos := reg11) (rSlotLen := reg12) (rI := reg13) (rSrcBase := reg14) (rAddr := reg15) (rVal := reg16) (rCmp := reg17) (rOne := reg18) hW1 (hwR_len bFin)
      (by dsimp [M_mem]; unfold bellMemSize bellOut bellMask bellFlip bellMeas bellGateBuf bellTabR; omega)
      (by dsimp [M_mem]; unfold bellMemSize bellOut bellMask bellFlip bellMeas bellGateBuf; omega)
      (by dsimp [M_mem]; unfold bellMemSize bellOut bellMask bellFlip bellMeas bellGateBuf; omega)
      (by have := hwL_len aFin; have := hwR_len bFin
          dsimp [M_mem]; unfold bellMemSize bellOut bellMask bellFlip bellMeas bellMaxLen; unfold bellMaxShift at hleft hright; omega)
      hM_lt hShift_ltW hShift_ltW
      (Or.inl (by unfold bellGateBuf; omega))
      (by decide) coins sLB hsLB_r7 hsLB_r11 hlenR_val
    set sAR := sramFinalState (sramAppendIndexedGateSlot (bellMaxShift n) (bellTabR n D) (bellLenR n D) (bellMaxShift n)
      reg7 reg11 reg12 reg13 reg14 reg15 reg16 reg17 reg18) coins sLB
    have hs3_eq : sramFinalState pSynth coins s2 =
        (execSRam (SRamProg.seqList [
          .instr (.loadConst reg12 (sramWrap W (bellGateBuf n D))),
          .instr (.subMod reg19 reg11 reg12)
        ]) coins sAR).1 := by
      simp only [pSynth, sAR, sLB, sAL, sLA, sC, pLoadA, pLoadB, sramFinalState,
        SRamProg.seqList, execSRam_seq]
    have hs3_mem : (sramFinalState pSynth coins s2).mem = sAR.mem := by rw [hs3_eq]; rfl
    set wTot := pureCliffordBellWord H (eι.symm aFin) (eι.symm bFin)
    have hwTot_eq : wTot = wBell ++ wL aFin ++ wR bFin := rfl
    have hwTot_len : wTot.length = 2 * n + (wL aFin).length + (wR bFin).length := by
      rw [hwTot_eq, List.length_append, List.length_append, hwB_len]
    have hwTot_le : wTot.length ≤ bellMaxLen n := pureCliffordBellWord_length_le H _ _
    have hs3_r19 : ((sramFinalState pSynth coins s2).regs reg19).val = wTot.length := by
      rw [hs3_eq]
      have hlen_ltW : wTot.length < 2 ^ W := lt_of_le_of_lt hwTot_le hMax_ltW
      simp only [SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr, SRamState.setReg,
        Function.update_self, Function.update_of_ne (by decide : reg11 ≠ reg12),
        happR.1, sramWrap_val_of_lt hgbuf_ltW]
      have heq : bellGateBuf n D + 2 * n + (wL aFin).length + (wR bFin).length + 2 ^ W - bellGateBuf n D =
          wTot.length + 2 ^ W := by omega
      rw [sramWrap_val, heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlen_ltW]
    have hmin_eq : min ((sramFinalState pSynth coins s2).regs reg19).val (bellMaxLen n) = wTot.length := by
      rw [hs3_r19]; exact min_eq_left hwTot_le
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hs3_mem, happR.2.2.1 _ (Or.inl (by dsimp only; unfold bellGateBuf bellTabR bellLenR bellTabL bellLenL bellStatBase bellSaveA; omega)),
        hsLB_mem, happL.2.2.1 _ (Or.inl (by dsimp only; unfold bellGateBuf bellTabR bellLenR bellTabL bellLenL bellStatBase bellSaveA; omega)),
        hsLA_mem, hcp.2.1 _ (Or.inl (by dsimp only; unfold bellGateBuf bellTabR bellLenR bellTabL bellLenL bellStatBase bellSaveA; omega)), hA]
    · rw [hs3_mem, happR.2.2.1 _ (Or.inl (by dsimp only; unfold bellGateBuf bellTabR bellLenR bellTabL bellLenL bellStatBase bellSaveB; omega)),
        hsLB_mem, happL.2.2.1 _ (Or.inl (by dsimp only; unfold bellGateBuf bellTabR bellLenR bellTabL bellLenL bellStatBase bellSaveB; omega)),
        hsLA_mem, hcp.2.1 _ (Or.inl (by dsimp only; unfold bellGateBuf bellTabR bellLenR bellTabL bellLenL bellStatBase bellSaveB; omega)), hB]
    · rw [hmin_eq]
      refine readGateBuf_of_encoded hW2 hwb _ (bellGateBuf n D) wTot
        (by dsimp [M_mem]; unfold bellMemSize bellOut bellMask bellFlip bellMeas; omega) fun j hj => ?_
      rw [hs3_mem]
      by_cases hj1 : j < 2 * n
      · rw [happR.2.2.1 _ (Or.inl (by dsimp only; omega)), hsLB_mem, happL.2.2.1 _ (Or.inl (by dsimp only; omega)), hsLA_mem,
          hcp.1 ⟨j, hj1⟩, hstat _ (by dsimp; omega)]
        have hnot1 : ¬ (bellStatBase D + j < D) := by unfold bellStatBase; omega
        have h2' : bellStatBase D ≤ bellStatBase D + j ∧ bellStatBase D + j < bellStatBase D + 2 * n := by omega
        simp only [init, initMem, and_self, hnot1, h2', ↓reduceDIte, Nat.add_sub_cancel_left]
        simp only [hwTot_eq]
        rw [List.getElem_append_left (by rw [List.length_append, hwB_len]; omega),
          List.getElem_append_left (by rw [hwB_len]; omega)]
      · by_cases hj2 : j < 2 * n + (wL aFin).length
        · set jL := j - 2 * n
          have hjL : jL < (wL aFin).length := by omega
          have haddr : (⟨bellGateBuf n D + j, by dsimp [M_mem]; unfold bellMemSize bellOut bellMask bellFlip bellMeas; omega⟩ : Fin M_mem) =
              ⟨bellGateBuf n D + 2 * n + jL, by dsimp [M_mem]; unfold bellMemSize bellOut bellMask bellFlip bellMeas; omega⟩ :=
            Fin.ext (by dsimp [jL]; omega)
          rw [happR.2.2.1 _ (Or.inl (by dsimp only; omega)), hsLB_mem, haddr, happL.2.1 jL hjL, hsLA_mem,
            hcp.2.1 _ (Or.inl (by dsimp only; unfold bellGateBuf bellTabR bellLenR; omega)),
            hstat _ (by dsimp; unfold bellTabL bellLenL; omega)]
          have hSp : 0 < bellMaxShift n := by unfold bellMaxShift; omega
          have hjLS : jL < bellMaxShift n := lt_of_lt_of_le hjL (hwL_len aFin)
          have haS : (aFin.val + 1) * bellMaxShift n ≤ D * bellMaxShift n := Nat.mul_le_mul_right _ aFin.isLt
          have hnot1 : ¬ (bellTabL n D + aFin.val * bellMaxShift n + jL < D) := by unfold bellTabL bellLenL bellStatBase; omega
          have hnot2 : ¬ (bellStatBase D ≤ bellTabL n D + aFin.val * bellMaxShift n + jL ∧
              bellTabL n D + aFin.val * bellMaxShift n + jL < bellStatBase D + 2 * n) := by unfold bellTabL bellLenL; omega
          have hnot3 : ¬ (bellLenL n D ≤ bellTabL n D + aFin.val * bellMaxShift n + jL ∧
              bellLenL n D + D > bellTabL n D + aFin.val * bellMaxShift n + jL) := by unfold bellTabL; omega
          have h4' : bellTabL n D ≤ bellTabL n D + aFin.val * bellMaxShift n + jL ∧
              bellTabL n D + aFin.val * bellMaxShift n + jL < bellTabL n D + D * bellMaxShift n := ⟨by omega, by omega⟩
          have hoff : bellTabL n D + aFin.val * bellMaxShift n + jL - bellTabL n D = aFin.val * bellMaxShift n + jL := by omega
          have hdiv : (aFin.val * bellMaxShift n + jL) / bellMaxShift n = aFin.val := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hSp, Nat.div_eq_of_lt hjLS, zero_add]
          have hmod : (aFin.val * bellMaxShift n + jL) % bellMaxShift n = jL := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hjLS]
          simp only [init, initMem, and_self, hnot1, hnot2, hnot3, h4', ↓reduceDIte, hoff, hdiv, hmod, aFin.isLt, hjL]
          simp only [hwTot_eq]
          rw [List.getElem_append_left (by rw [List.length_append, hwB_len]; omega),
            List.getElem_append_right (by rw [hwB_len]; omega)]
          simp only [hwB_len, jL]
        · set jR := j - (2 * n + (wL aFin).length)
          have hjR : jR < (wR bFin).length := by omega
          have haddr : (⟨bellGateBuf n D + j, by dsimp [M_mem]; unfold bellMemSize bellOut bellMask bellFlip bellMeas; omega⟩ : Fin M_mem) =
              ⟨bellGateBuf n D + 2 * n + (wL aFin).length + jR, by dsimp [M_mem]; unfold bellMemSize bellOut bellMask bellFlip bellMeas; omega⟩ :=
            Fin.ext (by dsimp [jR]; omega)
          have hbS : (bFin.val + 1) * bellMaxShift n ≤ D * bellMaxShift n := Nat.mul_le_mul_right _ bFin.isLt
          have hjRS : jR < bellMaxShift n := lt_of_lt_of_le hjR (hwR_len bFin)
          rw [haddr, happR.2.1 jR hjR, hsLB_mem,
            happL.2.2.1 _ (Or.inl (by dsimp only; unfold bellGateBuf; omega)), hsLA_mem,
            hcp.2.1 _ (Or.inl (by dsimp only; unfold bellGateBuf; omega)),
            hstat _ (by dsimp; unfold bellTabR bellLenR bellTabL bellLenL; omega)]
          have hSp : 0 < bellMaxShift n := by unfold bellMaxShift; omega
          have hnot1 : ¬ (bellTabR n D + bFin.val * bellMaxShift n + jR < D) := by unfold bellTabR bellLenR bellTabL bellLenL bellStatBase; omega
          have hnot2 : ¬ (bellStatBase D ≤ bellTabR n D + bFin.val * bellMaxShift n + jR ∧
              bellTabR n D + bFin.val * bellMaxShift n + jR < bellStatBase D + 2 * n) := by unfold bellTabR bellLenR bellTabL bellLenL; omega
          have hnot3 : ¬ (bellLenL n D ≤ bellTabR n D + bFin.val * bellMaxShift n + jR ∧
              bellTabR n D + bFin.val * bellMaxShift n + jR < bellLenL n D + D) := by unfold bellTabR bellLenR bellTabL; omega
          have hnot4 : ¬ (bellTabL n D ≤ bellTabR n D + bFin.val * bellMaxShift n + jR ∧
              bellTabR n D + bFin.val * bellMaxShift n + jR < bellTabL n D + D * bellMaxShift n) := by unfold bellTabR bellLenR; omega
          have hnot5 : ¬ (bellLenR n D ≤ bellTabR n D + bFin.val * bellMaxShift n + jR ∧
              bellTabR n D + bFin.val * bellMaxShift n + jR < bellLenR n D + D) := by unfold bellTabR; omega
          have h6' : bellTabR n D ≤ bellTabR n D + bFin.val * bellMaxShift n + jR ∧
              bellTabR n D + bFin.val * bellMaxShift n + jR < bellTabR n D + D * bellMaxShift n := ⟨by omega, by omega⟩
          have hoff : bellTabR n D + bFin.val * bellMaxShift n + jR - bellTabR n D = bFin.val * bellMaxShift n + jR := by omega
          have hdiv : (bFin.val * bellMaxShift n + jR) / bellMaxShift n = bFin.val := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hSp, Nat.div_eq_of_lt hjRS, zero_add]
          have hmod : (bFin.val * bellMaxShift n + jR) % bellMaxShift n = jR := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hjRS]
          simp only [init, initMem, and_self, hnot1, hnot2, hnot3, hnot4, hnot5, h6', ↓reduceDIte, hoff, hdiv, hmod, bFin.isLt, hjR]
          simp only [hwTot_eq]
          rw [List.getElem_append_right (by rw [List.length_append, hwB_len]; omega)]
          simp only [List.length_append, hwB_len, jR]
    · intro r
      have hge : bellGateBuf n D + 2 * n + (wL aFin).length + (wR bFin).length ≤ bellFlip n D + r.val := by
        unfold bellFlip bellMeas; omega
      rw [hs3_mem, happR.2.2.1 _ (Or.inr hge), hsLB_mem,
        happL.2.2.1 _ (Or.inr (by dsimp only; omega)), hsLA_mem, hcp.2.1 _ (Or.inr (by dsimp only; omega)),
        hstat _ (by dsimp; unfold bellFlip bellMeas bellGateBuf bellTabR bellLenR bellTabL bellLenL; omega)]
      have hnot1 : ¬ (bellFlip n D + r.val < D) := by unfold bellFlip bellMeas bellGateBuf bellTabR bellLenR bellTabL bellLenL bellStatBase; omega
      have hnot2 : ¬ (bellStatBase D ≤ bellFlip n D + r.val ∧ bellFlip n D + r.val < bellStatBase D + 2 * n) := by
        unfold bellFlip bellMeas bellGateBuf bellTabR bellLenR bellTabL bellLenL; omega
      have hnot3 : ¬ (bellLenL n D ≤ bellFlip n D + r.val ∧ bellFlip n D + r.val < bellLenL n D + D) := by
        unfold bellFlip bellMeas bellGateBuf bellTabR bellLenR bellTabL; omega
      have hnot4 : ¬ (bellTabL n D ≤ bellFlip n D + r.val ∧ bellFlip n D + r.val < bellTabL n D + D * bellMaxShift n) := by
        unfold bellFlip bellMeas bellGateBuf bellTabR bellLenR; omega
      have hnot5 : ¬ (bellLenR n D ≤ bellFlip n D + r.val ∧ bellFlip n D + r.val < bellLenR n D + D) := by
        unfold bellFlip bellMeas bellGateBuf bellTabR; omega
      have hnot6 : ¬ (bellTabR n D ≤ bellFlip n D + r.val ∧ bellFlip n D + r.val < bellTabR n D + D * bellMaxShift n) := by
        unfold bellFlip bellMeas bellGateBuf; omega
      have h7' : bellFlip n D ≤ bellFlip n D + r.val ∧ bellFlip n D + r.val < bellFlip n D + m := by omega
      simp only [init, initMem, and_self, hnot1, hnot2, hnot3, hnot4, hnot5, hnot6, h7', ↓reduceDIte, Nat.add_sub_cancel_left]
      split_ifs <;> simp [Nat.mod_eq_of_lt h1lt]
    · intro r j
      have hge : bellGateBuf n D + 2 * n + (wL aFin).length + (wR bFin).length ≤ bellMask n D m + r.val * (2 * n) + j.val := by
        unfold bellMask bellFlip bellMeas; omega
      rw [hs3_mem, happR.2.2.1 _ (Or.inr hge), hsLB_mem,
        happL.2.2.1 _ (Or.inr (by dsimp only; omega)), hsLA_mem, hcp.2.1 _ (Or.inr (by dsimp only; omega)),
        hstat _ (by dsimp; unfold bellMask bellFlip bellMeas bellGateBuf bellTabR bellLenR bellTabL bellLenL; omega)]
      have hn0 : 0 < 2 * n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
      have hrn : (r.val + 1) * (2 * n) ≤ m * (2 * n) := Nat.mul_le_mul_right (2 * n) r.isLt
      have hnot1 : ¬ (bellMask n D m + r.val * (2 * n) + j.val < D) := by
        unfold bellMask bellFlip bellMeas bellGateBuf bellTabR bellLenR bellTabL bellLenL bellStatBase; omega
      have hnot2 : ¬ (bellStatBase D ≤ bellMask n D m + r.val * (2 * n) + j.val ∧
          bellMask n D m + r.val * (2 * n) + j.val < bellStatBase D + 2 * n) := by
        unfold bellMask bellFlip bellMeas bellGateBuf bellTabR bellLenR bellTabL bellLenL; omega
      have hnot3 : ¬ (bellLenL n D ≤ bellMask n D m + r.val * (2 * n) + j.val ∧
          bellMask n D m + r.val * (2 * n) + j.val < bellLenL n D + D) := by
        unfold bellMask bellFlip bellMeas bellGateBuf bellTabR bellLenR bellTabL; omega
      have hnot4 : ¬ (bellTabL n D ≤ bellMask n D m + r.val * (2 * n) + j.val ∧
          bellMask n D m + r.val * (2 * n) + j.val < bellTabL n D + D * bellMaxShift n) := by
        unfold bellMask bellFlip bellMeas bellGateBuf bellTabR bellLenR; omega
      have hnot5 : ¬ (bellLenR n D ≤ bellMask n D m + r.val * (2 * n) + j.val ∧
          bellMask n D m + r.val * (2 * n) + j.val < bellLenR n D + D) := by
        unfold bellMask bellFlip bellMeas bellGateBuf bellTabR; omega
      have hnot6 : ¬ (bellTabR n D ≤ bellMask n D m + r.val * (2 * n) + j.val ∧
          bellMask n D m + r.val * (2 * n) + j.val < bellTabR n D + D * bellMaxShift n) := by
        unfold bellMask bellFlip bellMeas bellGateBuf; omega
      have hnot7 : ¬ (bellFlip n D ≤ bellMask n D m + r.val * (2 * n) + j.val ∧
          bellMask n D m + r.val * (2 * n) + j.val < bellFlip n D + m) := by unfold bellMask; omega
      have h8' : bellMask n D m ≤ bellMask n D m + r.val * (2 * n) + j.val ∧
          bellMask n D m + r.val * (2 * n) + j.val < bellMask n D m + m * (2 * n) := ⟨by omega, by rw [Nat.add_mul, one_mul] at hrn; omega⟩
      have hoff : bellMask n D m + r.val * (2 * n) + j.val - bellMask n D m = r.val * (2 * n) + j.val := by omega
      have hdiv : (r.val * (2 * n) + j.val) / (2 * n) = r.val := by
        rw [Nat.add_comm, Nat.mul_comm r.val (2 * n), Nat.add_mul_div_left _ _ hn0, Nat.div_eq_of_lt j.isLt, zero_add]
      have hmod : (r.val * (2 * n) + j.val) % (2 * n) = j.val := by
        rw [Nat.add_comm, Nat.mul_comm r.val (2 * n), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
      simp only [init, initMem, and_self, hnot1, hnot2, hnot3, hnot4, hnot5, hnot6, hnot7, h8', hn0,
        ↓reduceDIte, hoff, hdiv, hmod, r.isLt]
      split_ifs <;> simp [Nat.mod_eq_of_lt h1lt]
  refine ⟨M_mem, W, P, init, extract,
    realizedDynShot_isPureCliffordStatic (n := n) 2 h2 progPrep (bellGateBuf n D) reg19 (bellMaxLen n) (bellMeas n D) progPost, ?_,
    realizedDynShot_worstCopies (n := n) 2 h2 progPrep (bellGateBuf n D) reg19 (bellMaxLen n) (bellMeas n D) progPost,
    by unfold P; rw [realizedDynShot_worstPeakQubits],
    realizedDynShot_worstGates (n := n) 2 h2 progPrep (bellGateBuf n D) reg19 (bellMaxLen n) (bellMeas n D) progPost, ?_, ?_, ?_⟩
  · clear_value pDraw1 pDraw2 pSynth pCDF
    have hpure : ∀ cs : BitWord (sramMaxCoins progPrep),
        let s := sramFinalState progPrep (sramCoinStream init.coinIdx (sramMaxCoins progPrep) cs) init
        IsPureClifford (readGateBuf s (bellGateBuf n D) (min (s.regs reg19).val (bellMaxLen n)) (2 * n + 0)) := by
      intro cs
      dsimp only
      set cStream := sramCoinStream init.coinIdx (sramMaxCoins progPrep) cs
      have hd1 := hpDraw1_spec cStream
      set s1 := sramFinalState pDraw1 cStream init
      have hd2 := hpDraw2_spec s1 cStream hd1.2.2.1
      set s2 := sramFinalState pDraw2 cStream s1
      have hsyn := hpSynth_spec s2 cStream ⟨_, hd1.1⟩ ⟨_, hd2.1⟩
        ((congrArg Fin.val hd2.2.2.1).trans hd1.2.1) hd2.2.1 hd2.2.2.2
      have hbuf : readGateBuf (sramFinalState progPrep cStream init) (bellGateBuf n D)
          (min ((sramFinalState progPrep cStream init).regs reg19).val (bellMaxLen n)) (2 * n + 0) =
          pureCliffordBellWord H (eι.symm ⟨_, hd1.1⟩) (eι.symm ⟨_, hd2.1⟩) := hsyn.2.2.1
      rw [hbuf]; exact pureCliffordBellWord_pureClifford H _ _
    clear_value progPrep
    exact realizedDynShot_allPureClifford (n := n) 2 h2 progPrep hprep_ne0
      (bellGateBuf n D) reg19 (bellMaxLen n) (bellMeas n D) progPost hpost_coins init hpure
  · unfold P; rw [realizedDynShot_worstBitOps]
    have hge := sramBuildAndSampleCDF_worstBitOps_ge (M_mem := M_mem) (W := W) D 0 D pBits
      reg0 reg1 reg2 reg3 reg4 reg5 reg6 reg7 reg8 reg9 reg10
    have : sramWorstBitOps pCDF ≤ sramWorstBitOps progPrep := by
      simp only [progPrep, pDraw1, SRamProg.seqList, sramWorstBitOps]; omega
    exact hge.trans (this.trans (by omega))
  · unfold P; rw [realizedDynShot_worstBitOps]
    exact bellWorstBitOps_le hW1 hM_lt
  · have hprog : progPrep = .seq pDraw1 (.seq pDraw2 pSynth) := rfl
    clear_value progPrep pDraw1 pDraw2 pSynth
    intro ρ
    have hdist_eq :
        probMap (fun τ => extract (CostedBatchProtocol.transcriptOut τ))
          ((P.toCosted init).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) =
        probMap (compiledShiftedBellDecode H L)
          ((compiledShiftedBellRawPOVM H i hi pBits).measure (ρ ⊗ᴹ^ 2)) := by
      refine tvDist_realizedDynShot_of_dist_eq P init extract ρ
        (probMap (compiledShiftedBellDecode H L)
          ((compiledShiftedBellRawPOVM H i hi pBits).measure (ρ ⊗ᴹ^ 2))) ?_
      intro g
      unfold P
      rw [realizedDynShot_probExpect_out 2 h2 progPrep hprep_ne0 (bellGateBuf n D) reg19 (bellMaxLen n)
        (bellMeas n D) progPost hpost_coins init ρ (fun st => g (extract st))]
      -- Define quantum+postprocessing value as a function of `(a, b)`
      let qVal : Fin D → Fin D → ℝ := fun aFin bFin =>
        probExpect
          ((directUnitaryPOVM (evalCliffordTWord (pureCliffordBellWord H (eι.symm aFin) (eι.symm bFin)))
            (evalCliffordTWord_mem_unitary _) (stdBasisPOVM (QubitVec (2 * n)))).measure
            ((ρ ⊗ᴹ ρ).relabel (splitTwoCopiesEquiv n)))
          (fun x => g (Fintype.equivFin ((H.ι × H.ι) × (Fin m → Bool))
            ((eι.symm aFin, eι.symm bFin), bellMajoranaReadout L x)))
      have hstep_val : ∀ (s2 : SRamState 24 M_mem W) (coins : ℕ → Bool) (aFin bFin : Fin D),
          (s2.mem ⟨bellSaveA D, hsaveA_ltM⟩).val = aFin.val →
          (s2.mem ⟨bellSaveB D, hsaveB_ltM⟩).val = bFin.val →
          (∀ a : Fin M_mem, bellStatBase D ≤ a.val → s2.mem a = init.mem a) →
          let s3 := sramFinalState pSynth coins s2
          let step : RealizedQuantumStep n B :=
            ⟨2, h2, 0, readGateBuf s3 (bellGateBuf n D) (min (s3.regs reg19).val (bellMaxLen n)) (2 * n + 0)⟩
          probExpect (step.stepPOVM.measure (ρ ⊗ᴹ^ 2)) (fun y =>
            g (extract (sramFinalState progPost (fun _ => false) (writeMeasBits (bellMeas n D) y s3)))) =
          qVal aFin bFin := by
        intro s2 coins aFin bFin hA hB hstat
        dsimp only
        have hsyn := hpSynth_spec s2 coins aFin bFin hA hB hstat
        set s3 := sramFinalState pSynth coins s2
        unfold probExpect qVal
        refine Finset.sum_congr rfl fun x _ => ?_
        have hmeas_eq :
            ((({ k := 2, hk := h2, q_anc := 0,
                 circuit := readGateBuf s3 (bellGateBuf n D) (min (s3.regs reg19).val (bellMaxLen n)) (2 * n + 0) } :
               RealizedQuantumStep n B).stepPOVM.measure (ρ ⊗ᴹ^ 2)) x : ℝ) =
            ((directUnitaryPOVM (evalCliffordTWord (pureCliffordBellWord H (eι.symm aFin) (eι.symm bFin)))
              (evalCliffordTWord_mem_unitary _) (stdBasisPOVM (QubitVec (2 * n)))).measure
              ((ρ ⊗ᴹ ρ).relabel (splitTwoCopiesEquiv n)) x : ℝ) := by
          simp only [RealizedQuantumStep.stepPOVM, hsyn.2.2.1]
          exact realizedUnitaryCompPOVM_two_zero_measure _ _ ρ x
        rw [hmeas_eq]
        refine congrArg (fun v : ℝ => _ * v) ?_
        set sW := writeMeasBits (bellMeas n D) x s3
        have hwrit := writeMeasBits_mem hW1 (bellMeas n D)
          (by dsimp [M_mem]; unfold bellMemSize bellOut bellMask bellFlip; omega) x s3
        have hW_meas : ∀ j : Fin (2 * n), (sW.mem ⟨bellMeas n D + j.val, by
            dsimp [M_mem]; unfold bellMemSize bellOut bellMask bellFlip; omega⟩).val = (x j).val := fun j =>
          hwrit.1 j
        have hW_fl : ∀ r : Fin m, (sW.mem ⟨bellFlip n D + r.val, by
            dsimp [M_mem]; unfold bellMemSize bellOut bellMask; omega⟩).val = if flip r then 1 else 0 := fun r => by
          have hfr := hwrit.2.1 ⟨bellFlip n D + r.val, by dsimp [M_mem]; unfold bellMemSize bellOut bellMask; omega⟩
            (Or.inr (by dsimp only; unfold bellFlip; omega))
          simpa only [sW, hfr] using hsyn.2.2.2.1 r
        have hW_mk : ∀ (r : Fin m) (j : Fin (2 * n)),
            (sW.mem ⟨bellMask n D m + r.val * (2 * n) + j.val, by
              have : (r.val + 1) * (2 * n) ≤ m * (2 * n) := Nat.mul_le_mul_right (2 * n) r.isLt
              dsimp [M_mem]; unfold bellMemSize bellOut; rw [Nat.add_mul, one_mul] at this; omega⟩).val = if mask r j then 1 else 0 := fun r j => by
          have hfr := hwrit.2.1 ⟨bellMask n D m + r.val * (2 * n) + j.val, by
              have : (r.val + 1) * (2 * n) ≤ m * (2 * n) := Nat.mul_le_mul_right (2 * n) r.isLt
              dsimp [M_mem]; unfold bellMemSize bellOut; rw [Nat.add_mul, one_mul] at this; omega⟩
            (Or.inr (by dsimp only; unfold bellMask bellFlip; omega))
          simpa only [sW, hfr] using hsyn.2.2.2.2 r j
        have hloop := sramMaskParityLoop_spec (m := m) (q := 2 * n) (flipBase := bellFlip n D)
          (maskBase := bellMask n D m) (measBase := bellMeas n D) (outBase := bellOut n D m)
          (rOut := reg0) (rI := reg1) (rAddr := reg2) (rM := reg3) (rX := reg4) (rOne := reg5) hW1
          (by dsimp [M_mem]; unfold bellMemSize bellOut bellMask; omega)
          (by dsimp [M_mem]; unfold bellMemSize bellOut; omega)
          (by dsimp [M_mem]; unfold bellMemSize bellOut bellMask bellFlip; omega)
          (by dsimp [M_mem]; unfold bellMemSize; omega) hM_lt
          (Or.inl (by unfold bellOut bellMask; omega))
          (Or.inl (by unfold bellOut; omega))
          (Or.inl (by unfold bellOut bellMask bellFlip; omega))
          (by decide) (fun _ => false) sW flip mask x hW_fl hW_mk hW_meas
        have hex_eq : extract (sramFinalState progPost (fun _ => false) sW) =
            Fintype.equivFin ((H.ι × H.ι) × (Fin m → Bool)) ((eι.symm aFin, eι.symm bFin), bellMajoranaReadout L x) := by
          dsimp only [extract]
          apply congrArg (Fintype.equivFin ((H.ι × H.ι) × (Fin m → Bool)))
          apply Prod.ext
          · apply Prod.ext
            · apply congrArg eι.symm; apply Fin.ext
              rw [hloop.2.1 _ (Or.inl (by dsimp only; unfold bellOut bellMask bellFlip bellMeas bellGateBuf bellTabR bellLenR bellTabL bellLenL bellStatBase bellSaveA; omega)),
                hwrit.2.1 _
                  (Or.inl (by dsimp only; unfold bellMeas bellGateBuf bellTabR bellLenR bellTabL bellLenL bellStatBase bellSaveA; omega)),
                hsyn.1]
              exact Nat.mod_eq_of_lt aFin.isLt
            · apply congrArg eι.symm; apply Fin.ext
              rw [hloop.2.1 _ (Or.inl (by dsimp only; unfold bellOut bellMask bellFlip bellMeas bellGateBuf bellTabR bellLenR bellTabL bellLenL bellStatBase bellSaveB; omega)),
                hwrit.2.1 _
                  (Or.inl (by dsimp only; unfold bellMeas bellGateBuf bellTabR bellLenR bellTabL bellLenL bellStatBase bellSaveB; omega)),
                hsyn.2.1]
              exact Nat.mod_eq_of_lt bFin.isLt
          · funext r
            dsimp only
            have hread : maskParityReadout (flip r) (mask r) x = bellMajoranaReadout L x r :=
              (bellMajoranaReadout_eq_maskParityReadout L x r).symm
            rw [hloop.1 r, hread]
            cases bellMajoranaReadout L x r <;> decide
        exact congrArg g hex_eq
      -- Factor `2 * pBits` fair coins via `sramSeqCoins_probExpect`
      let Fst : SRamState 24 M_mem W → ℝ := fun s3 =>
        let step : RealizedQuantumStep n B :=
          ⟨2, h2, 0, readGateBuf s3 (bellGateBuf n D) (min (s3.regs reg19).val (bellMaxLen n)) (2 * n + 0)⟩
        probExpect (step.stepPOVM.measure (ρ ⊗ᴹ^ 2)) fun y =>
          g (extract (sramFinalState progPost (fun _ => false) (writeMeasBits (bellMeas n D) y s3)))
      have hcast_coins :
          probExpect (ramUnifBitWordDist (sramMaxCoins progPrep)) (fun cs =>
            Fst (sramFinalState progPrep (sramCoinStream init.coinIdx (sramMaxCoins progPrep) cs) init)) =
          probExpect (ramUnifBitWordDist (pBits + pBits)) (fun cs =>
            Fst (sramFinalState (.seq pDraw1 (.seq pDraw2 pSynth)) (sramCoinStream init.coinIdx (pBits + pBits) cs) init)) := by
        rw [hprep_coins, hprog]
      change probExpect (ramUnifBitWordDist (sramMaxCoins progPrep)) (fun cs =>
        Fst (sramFinalState progPrep (sramCoinStream init.coinIdx (sramMaxCoins progPrep) cs) init)) = _
      rw [hcast_coins, sramSeqCoins_probExpect pDraw1 (.seq pDraw2 pSynth) pBits pBits hpD1_coins
        (by simp [sramMaxCoins, hpD2_coins, hpSynth_coins]) init (fun cs₁ => (hpDraw1_spec (sramCoinStream init.coinIdx pBits cs₁)).2.2.2) Fst]
      -- Inner expectation over `cs₂`: exact `roundCumProbDist qD pBits` on `bFin`!
      have hinner2 : ∀ cs₁ : BitWord pBits,
          let s1 := sramFinalState pDraw1 (sramCoinStream init.coinIdx pBits cs₁) init
          let aIdx : Fin D := ⟨((sramFinalState pCDF (sramCoinStream init.coinIdx pBits cs₁) init).regs reg7).val % D,
            Nat.mod_lt _ hD_pos⟩
          probExpect (ramUnifBitWordDist pBits) (fun cs₂ =>
            Fst (sramFinalState (.seq pDraw2 pSynth) (sramCoinStream (init.coinIdx + pBits) pBits cs₂) s1)) =
          probExpect (WUP.GeneralTomography.roundCumProbDist qD pBits) (fun bFin => qVal aIdx bFin) := by
        intro cs₁ s1 aIdx
        have hd1 := hpDraw1_spec (sramCoinStream init.coinIdx pBits cs₁)
        have haEq : aIdx = ⟨(sramFinalState pCDF (sramCoinStream init.coinIdx pBits cs₁) init).regs reg7 |>.val, hd1.1⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hd1.1)
        rw [← hd1.2.2.2]
        change probExpect (ramUnifBitWordDist pBits) (fun cs₂ =>
          Fst (sramFinalState (.seq pDraw2 pSynth) (sramCoinStream s1.coinIdx pBits cs₂) s1)) = _
        have hpt : ∀ cs₂ : BitWord pBits,
            Fst (sramFinalState (.seq pDraw2 pSynth) (sramCoinStream s1.coinIdx pBits cs₂) s1) =
            qVal aIdx ⟨((sramFinalState pCDF (sramCoinStream s1.coinIdx pBits cs₂) s1).regs reg7).val % D,
              Nat.mod_lt _ hD_pos⟩ := fun cs₂ => by
          have hd2 := hpDraw2_spec s1 (sramCoinStream s1.coinIdx pBits cs₂) hd1.2.2.1
          have hbEq : (⟨((sramFinalState pCDF (sramCoinStream s1.coinIdx pBits cs₂) s1).regs reg7).val % D,
              Nat.mod_lt _ hD_pos⟩ : Fin D) = ⟨_, hd2.1⟩ := Fin.ext (Nat.mod_eq_of_lt hd2.1)
          rw [hbEq]
          exact hstep_val (sramFinalState pDraw2 (sramCoinStream s1.coinIdx pBits cs₂) s1)
            (sramCoinStream s1.coinIdx pBits cs₂) aIdx ⟨_, hd2.1⟩
            (by rw [hd2.2.2.1, hd1.2.1, haEq]) hd2.2.1 hd2.2.2.2
        simp_rw [hpt]
        rw [show probExpect (ramUnifBitWordDist pBits) (fun cs₂ =>
              qVal aIdx ⟨((sramFinalState pCDF (sramCoinStream s1.coinIdx pBits cs₂) s1).regs reg7).val % D,
                Nat.mod_lt _ hD_pos⟩) =
            probExpect (sramOutDistWith pBits pCDF s1
              (fun s => (⟨(s.regs reg7).val % D, Nat.mod_lt _ hD_pos⟩ : Fin D))) (fun bFin => qVal aIdx bFin) by
          rw [sramOutDistWith, probExpect_map]]
        have hdist2 : sramOutDistWith pBits pCDF s1
            (fun s => (⟨(s.regs reg7).val % D, Nat.mod_lt _ hD_pos⟩ : Fin D)) =
            WUP.GeneralTomography.roundCumProbDist qD pBits := by
          have hw_s1 : (∑ j : Fin D, (s1.mem ⟨0 + j.val, by
              dsimp [M_mem]; unfold bellMemSize bellOut bellMask bellFlip bellMeas bellGateBuf bellTabR bellLenR
                bellTabL bellLenL bellStatBase; omega⟩).val) = 2 ^ pBits := by
            rw [← hw_sum]
            refine Finset.sum_congr rfl fun j _ => congrArg Fin.val (hd1.2.2.1 _ (Or.inl (by dsimp; omega)))
          ext j
          rw [sramBuildAndSampleCDF_dist_nodup (wBase := 0) (cBase := D)
          (rIdx := reg0) (rAcc := reg1) (rAddr := reg2) (rVal := reg3) (rOne := reg4) (rTarget := reg5) (rTmp := reg6) (rLo := reg7) (rHi := reg8) (rMid := reg9) (rCmp := reg10) hW1 hD_pos hpW
            (by dsimp [M_mem]; unfold bellMemSize bellOut bellMask bellFlip bellMeas bellGateBuf bellTabR bellLenR
                  bellTabL bellLenL bellStatBase; omega)
            (by dsimp [M_mem]; unfold bellMemSize bellOut bellMask bellFlip bellMeas bellGateBuf bellTabR bellLenR
                  bellTabL bellLenL bellStatBase; omega)
            (by have : 2 * D < M_mem := by
                  dsimp [M_mem]; unfold bellMemSize bellOut bellMask bellFlip bellMeas bellGateBuf bellTabR bellLenR
                    bellTabL bellLenL bellStatBase; omega
                omega)
            hM_lt (by omega) (by decide) s1 hw_s1 h2p_lt j,
            hd1.2.2.1 _ (Or.inl (by dsimp; omega)), hw_init j, roundCumProbWeightNat_div]
        rw [hdist2]
      simp_rw [hinner2]
      -- Outer expectation over `cs₁`: exact `roundCumProbDist qD pBits` on `aFin`!
      rw [show probExpect (ramUnifBitWordDist pBits) (fun cs₁ =>
            probExpect (WUP.GeneralTomography.roundCumProbDist qD pBits) (fun bFin =>
              qVal ⟨((sramFinalState pCDF (sramCoinStream init.coinIdx pBits cs₁) init).regs reg7).val % D,
                Nat.mod_lt _ hD_pos⟩ bFin)) =
          probExpect (sramOutDistWith pBits pCDF init
            (fun s => (⟨(s.regs reg7).val % D, Nat.mod_lt _ hD_pos⟩ : Fin D)))
            (fun aFin => probExpect (WUP.GeneralTomography.roundCumProbDist qD pBits) (fun bFin => qVal aFin bFin)) by
        rw [sramOutDistWith, probExpect_map]]
      have hdist1 : sramOutDistWith pBits pCDF init
          (fun s => (⟨(s.regs reg7).val % D, Nat.mod_lt _ hD_pos⟩ : Fin D)) =
          WUP.GeneralTomography.roundCumProbDist qD pBits := by
        ext j
        rw [sramBuildAndSampleCDF_dist_nodup (wBase := 0) (cBase := D)
          (rIdx := reg0) (rAcc := reg1) (rAddr := reg2) (rVal := reg3) (rOne := reg4) (rTarget := reg5) (rTmp := reg6) (rLo := reg7) (rHi := reg8) (rMid := reg9) (rCmp := reg10) hW1 hD_pos hpW
          (by dsimp [M_mem]; unfold bellMemSize bellOut bellMask bellFlip bellMeas bellGateBuf bellTabR bellLenR
                bellTabL bellLenL bellStatBase; omega)
          (by dsimp [M_mem]; unfold bellMemSize bellOut bellMask bellFlip bellMeas bellGateBuf bellTabR bellLenR
                bellTabL bellLenL bellStatBase; omega)
          (by have : 2 * D < M_mem := by
                dsimp [M_mem]; unfold bellMemSize bellOut bellMask bellFlip bellMeas bellGateBuf bellTabR bellLenR
                  bellTabL bellLenL bellStatBase; omega
              omega)
          hM_lt (by omega) (by decide) init hw_sum h2p_lt j,
          hw_init j, roundCumProbWeightNat_div]
      rw [hdist1]
      exact bellLaw_expect H i hi L pBits ρ g
    rw [hdist_eq]
    exact compiledShiftedBell_tvDist_le H i hi L pBits ρ

end PureCliffordRealizedShots

end WUP.FermionicPool
