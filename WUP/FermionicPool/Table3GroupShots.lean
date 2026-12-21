import WUP.FermionicPool.Table3GroupInit

namespace WUP.FermionicPool

open BigOperators Matrix WUP.Foundations
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator


set_option maxHeartbeats 1700000
set_option maxRecDepth 4096
section PureCliffordRealizedShots

/-! ### 2.1 Zero-HOAS Pure-Clifford Single-Copy Shifted-Group Shot (`realizedGroupShot_exists`) -/

private lemma grpWorstBitOps_le {n D k pBits : ℕ}
    (hW1 : 1 ≤ shotW n D k pBits)
    (hM_lt : grpMemSize n D k < 2 ^ shotW n D k pBits) :
    let M_mem := grpMemSize n D k
    let W := shotW n D k pBits
    let pCDF : SRamProg 24 M_mem W :=
      sramBuildAndSampleCDF D 0 D pBits reg0 reg1 reg2 reg3 reg4 reg5 reg6 reg7 reg8 reg9 reg10
    let pTail : SRamProg 24 M_mem W := SRamProg.seqList [
      .instr (.loadConst reg2 (sramWrap W (grpSaveA D))),
      .instr (.storeMem reg2 reg7),
      .instr (.loadConst reg11 (sramWrap W (grpGateBuf n D))),
      sramAppendIndexedGateSlot (grpSg n) (grpGateTab D) (grpLenTab D) (grpSg n)
        reg7 reg11 reg12 reg13 reg14 reg15 reg16 reg17 reg18,
      .instr (.loadConst reg12 (sramWrap W (grpGateBuf n D))),
      .instr (.subMod reg19 reg11 reg12)
    ]
    let progPost : SRamProg 24 M_mem W :=
      sramMaskParityLoop k n (grpFlip n D) (grpMask n D k) (grpMeas n D) (grpOut n D k)
        reg0 reg1 reg2 reg3 reg4 reg5
    sramWorstBitOps (.seq pCDF pTail) + (grpSg n + (1 * n + 0)) * sramMemOpCost M_mem W +
      sramWorstBitOps progPost ≤ 20000 * (D + k + n + 1)^2 * (pBits + D + k + n + 48)^2 := by
  intro M_mem W pCDF pTail progPost
  set Bsz := D + k + n + 1
  set U := pBits + D + k + n + 48
  obtain ⟨hW_le, hM_le⟩ := shot_bitOps_arith_helper hW1 hM_lt (shotW_le n D k pBits)
  change sramWordWidth W ≤ 4 * U at hW_le
  change sramMemOpCost M_mem W ≤ 8 * U at hM_le
  have hclogD : Nat.clog 2 (max 2 D) ≤ D + 2 := by
    have := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr (le_of_lt (Nat.lt_two_pow_self (n := max 2 D)))
    omega
  have h1 := sramBuildAndSampleCDF_worstBitOps_le (M_mem := M_mem) (W := W) D 0 D pBits
    reg0 reg1 reg2 reg3 reg4 reg5 reg6 reg7 reg8 reg9 reg10
  have h2 := sramAppendIndexedGateSlot_worstBitOps (M_mem := M_mem) (W := W)
    (grpSg n) (grpGateTab D) (grpLenTab D) (grpSg n) reg7 reg11 reg12 reg13 reg14 reg15 reg16 reg17 reg18
  have h3 := sramMaskParityLoop_worstBitOps (M_mem := M_mem) (W := W)
    k n (grpFlip n D) (grpMask n D k) (grpMeas n D) (grpOut n D k) reg0 reg1 reg2 reg3 reg4 reg5
  have hprep_le : sramWorstBitOps (.seq pCDF pTail) ≤
      sramWorstBitOps pCDF + sramWorstBitOps (sramAppendIndexedGateSlot (M_mem := M_mem) (W := W)
        (grpSg n) (grpGateTab D) (grpLenTab D) (grpSg n) reg7 reg11 reg12 reg13 reg14 reg15 reg16 reg17 reg18) +
      16 * sramWordWidth W + sramMemOpCost M_mem W := by
    simp only [pTail, SRamProg.seqList, sramWorstBitOps, sramInstrCost, sramAluCost]
    omega
  have hB1 : 1 ≤ Bsz := by dsimp [Bsz]; omega
  have hU1 : 1 ≤ U := by dsimp [U]; omega
  have hn : n ≤ Bsz := by dsimp [Bsz]; omega
  have hk : k ≤ Bsz := by dsimp [Bsz]; omega
  have hSg : grpSg n ≤ 14 * Bsz ^ 2 := grpSg_le hn hB1
  have hkn : k * n ≤ Bsz ^ 2 := by rw [sq]; exact Nat.mul_le_mul hk hn
  have hB12 : Bsz ≤ Bsz ^ 2 := by nlinarith only [hB1]
  have hU12 : U ≤ U ^ 2 := by nlinarith only [hU1]
  have hBU := Nat.mul_le_mul_right U hB12
  have hu := Nat.mul_le_mul_right U (hB1.trans hB12)
  have hu2 := Nat.mul_le_mul_right (U ^ 2) (hB1.trans hB12)
  have hu3 := Nat.mul_le_mul_left (Bsz ^ 2) hU12
  have hu4 : 0 ≤ Bsz ^ 2 * U ^ 2 := Nat.zero_le _
  have hcdf_bd : sramWorstBitOps pCDF ≤ 400 * Bsz ^ 2 * U ^ 2 := by
    have ha : 24 * D + 25 * Nat.clog 2 (max 2 D) + 8 * pBits + 32 ≤ 60 * U := by dsimp [U]; omega
    have hb : 2 * D + Nat.clog 2 (max 2 D) + 1 ≤ 4 * Bsz := by dsimp [Bsz]; omega
    calc sramWorstBitOps pCDF
        ≤ (24 * D + 25 * Nat.clog 2 (max 2 D) + 8 * pBits + 32) * sramWordWidth W +
            (2 * D + Nat.clog 2 (max 2 D) + 1) * sramMemOpCost M_mem W + pBits := h1
      _ ≤ (60 * U) * (4 * U) + (4 * Bsz) * (8 * U) + U := by
        have hp : pBits ≤ U := by dsimp [U]; omega
        gcongr
      _ ≤ 400 * Bsz ^ 2 * U ^ 2 := by linarith only [hu, hu2, hu3, hBU, hu4]
  have happ_bd : sramWorstBitOps (sramAppendIndexedGateSlot (M_mem := M_mem) (W := W)
      (grpSg n) (grpGateTab D) (grpLenTab D) (grpSg n) reg7 reg11 reg12 reg13 reg14 reg15 reg16 reg17 reg18) ≤
      2500 * Bsz ^ 2 * U ^ 2 := by
    have hsq : (sramWordWidth W) ^ 2 ≤ (4 * U) ^ 2 := Nat.pow_le_pow_left hW_le 2
    calc _ ≤ 16 * (sramWordWidth W) ^ 2 + (17 * grpSg n + 28) * sramWordWidth W +
            (2 * grpSg n + 1) * sramMemOpCost M_mem W := h2
      _ ≤ 16 * (4 * U) ^ 2 + (17 * (14 * Bsz ^ 2) + 28) * (4 * U) +
            (2 * (14 * Bsz ^ 2) + 1) * (8 * U) := by gcongr
      _ ≤ 2500 * Bsz ^ 2 * U ^ 2 := by linarith only [hu, hu2, hu3, hu4]
  have hpost_bd : sramWorstBitOps progPost ≤ 500 * Bsz ^ 2 * U ^ 2 := by
    calc sramWorstBitOps progPost
        ≤ k * ((28 * n + 20) * sramWordWidth W + (2 * n + 2) * sramMemOpCost M_mem W) := h3
      _ ≤ k * ((28 * n + 20) * (4 * U) + (2 * n + 2) * (8 * U)) := by gcongr
      _ = (128 * (k * n) + 96 * k) * U := by ring
      _ ≤ (128 * Bsz ^ 2 + 96 * Bsz ^ 2) * U := by
        have := hk.trans hB12
        gcongr
      _ ≤ 500 * Bsz ^ 2 * U ^ 2 := by linarith only [hu3, hu4]
  have hmeas_bd : (grpSg n + (1 * n + 0)) * sramMemOpCost M_mem W ≤ 200 * Bsz ^ 2 * U ^ 2 := by
    have : grpSg n + (1 * n + 0) ≤ 15 * Bsz ^ 2 := by omega
    exact (Nat.mul_le_mul this hM_le).trans (by linarith only [hu3, hu4])
  change _ ≤ 20000 * Bsz ^ 2 * U ^ 2
  linarith only [hprep_le, hcdf_bd, happ_bd, hpost_bd, hmeas_bd, hW_le, hM_le, hu, hu3, hu4]

/-- **Zero-HOAS Pure-Clifford Shifted-Group Shot (`B ≥ 1`, `k = 1`, `q_anc = 0`):**
    Executes `sramBuildAndSampleCDF` (`D6` lower bound `≥ 2 |H.ι| memOpCost`), appends the
    encoded pure-Clifford group circuit via `sramAppendIndexedGateSlot`, measures `qMeasureDynamic 1 h1 0`
    (`≤ n` live qubits, `0` ancillas, `IsPureClifford` on EVERY branch!), and evaluates all `k`
    XOR-parity readouts via `sramMaskParityLoop`, achieving TV `≤ |H.ι| * 2^{-pBits}` against
    `shiftedGroupPOVM H i hi G hcomm`! -/
theorem realizedGroupShot_slack {n B k : ℕ} (h1 : 1 ≤ B) (H : FermionicObjective n)
    (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    (G : Fin k → Finset (Fin (2 * n)))
    (hcomm : ∀ r s : Fin k, majoranaWord n (G r) * majoranaWord n (G s) =
      majoranaWord n (G s) * majoranaWord n (G r))
    {pBits : ℕ} (hp : 1 ≤ pBits) :
    let M_mem := grpMemSize n (Fintype.card H.ι) k
    let W := shotW n (Fintype.card H.ι) k pBits
    let init := (groupInit H i hi G pBits).val
    ∃ (P : RealizedProtocol n B 24 M_mem W)
      (extract : SRamState 24 M_mem W → Fin (Fintype.card (H.ι × (Fin k → Bool)))),
      isPureCliffordStatic P ∧
      AllExecutedCircuitsPureClifford P init ∧
      P.worstCopies = 1 ∧
      P.worstPeakQubits = n ∧
      P.worstGates = 4 * n ^ 2 + 8 * n + 2 ∧
      2 * Fintype.card H.ι * sramMemOpCost M_mem W ≤ P.worstBitOps ∧
      P.worstBitOps + (groupInit H i hi G pBits).steps +
        10^8 * (pBits + Fintype.card H.ι + k + n + 48)^8 ≤ realizedShotBitOpsCap n (Fintype.card H.ι) k pBits ∧
      ∀ ρ : MState (QubitVec n),
        tvDist
          (probMap (fun τ => extract (CostedBatchProtocol.transcriptOut τ))
            ((P.toCosted init).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)))
          ((shiftedGroupPOVM H i hi G hcomm).measure (ρ ⊗ᴹ^ 1)) ≤
          (Fintype.card H.ι : ℝ) * (2 : ℝ) ^ (-(pBits : ℝ)) := by
  classical
  have hne : Nonempty H.ι := (H.indexTermDist i hi).nonempty
  set D := Fintype.card H.ι
  have hD_pos : 1 ≤ D := @Fintype.card_pos H.ι _ hne
  let eι : H.ι ≃ Fin D := Fintype.equivFin H.ι
  let qD : ProbDistribution (Fin D) := ProbDistribution.congr eι (H.indexTermDist i hi)
  let flip : Fin k → Bool := (groupTableau G).val.2.1
  let mask : Fin k → Fin n → Bool := (groupTableau G).val.2.2
  have h1n : n = 1 * n + 0 := by omega
  let wOf : Fin D → List (CliffordTGate (1 * n + 0)) := fun a =>
    reindexCliffordTWord h1n (pureCliffordGroupWord H G hcomm (eι.symm a))
  have hw_len : ∀ a : Fin D, (wOf a).length ≤ grpSg n := fun a => by
    dsimp only [wOf]; unfold grpSg; rw [reindexCliffordTWord_length]; exact pureCliffordGroupWord_length_le H G hcomm _
  have hw_pure : ∀ a : Fin D, IsPureClifford (wOf a) := fun a =>
    reindexCliffordTWord_pureClifford h1n (pureCliffordGroupWord_pureClifford H G hcomm _)
  set M_mem : ℕ := grpMemSize n D k
  set W : ℕ := shotW n D k pBits
  have hW24 : 24 ≤ W := shotW_ge_24 n D k pBits
  have hW1 : 1 ≤ W := by omega
  have hW2 : 2 ≤ W := by omega
  have hpW : pBits ≤ W := shotW_p_le n D k pBits
  have h2p_lt : 2 ^ pBits < 2 ^ W := shotW_two_pow_p_lt n D k pBits
  have hwb : 1 * n + 0 ≤ 2 ^ sramGateWireBits W := by
    have := shotW_wireBits_ge n D k pBits
    dsimp only [W]; omega
  have hM_lt : M_mem < 2 ^ W := shot_mem_lt_two_pow_W (grpMemSize_le n D k)
  have hM_pos : 0 < M_mem := by dsimp [M_mem]; unfold grpMemSize; omega
  have h1lt : 1 < 2 ^ W := lt_of_lt_of_le (by decide : 1 < 2 ^ 24) (Nat.pow_le_pow_right (by omega) hW24)
  -- Initial RAM memory
  let initMem := GroupLoad.layout n k W (roundCumProbWeightNat qD pBits) wOf flip mask
  let init : SRamState 24 M_mem W := ⟨fun _ => sramZero W, initMem, 0⟩
  have hinit : (groupInit H i hi G pBits).val = init := by
    simp only [groupInit, BitComp.bind_val, ObjectiveSource.shifts_val]
    rw [GroupLoad.load_val _ _ _ _ _ (groupTableau_diag G hcomm).2.1 hM_lt]
    rfl
  let pCDF : SRamProg 24 M_mem W :=
    sramBuildAndSampleCDF D 0 D pBits reg0 reg1 reg2 reg3 reg4 reg5 reg6 reg7 reg8 reg9 reg10
  let pTail : SRamProg 24 M_mem W := SRamProg.seqList [
    .instr (.loadConst reg2 (sramWrap W (grpSaveA D))),
    .instr (.storeMem reg2 reg7),
    .instr (.loadConst reg11 (sramWrap W (grpGateBuf n D))),
    sramAppendIndexedGateSlot (grpSg n) (grpGateTab D) (grpLenTab D) (grpSg n)
      reg7 reg11 reg12 reg13 reg14 reg15 reg16 reg17 reg18,
    .instr (.loadConst reg12 (sramWrap W (grpGateBuf n D))),
    .instr (.subMod reg19 reg11 reg12)
  ]
  let progPrep : SRamProg 24 M_mem W := .seq pCDF pTail
  let progPost : SRamProg 24 M_mem W :=
    sramMaskParityLoop k n (grpFlip n D) (grpMask n D k) (grpMeas n D) (grpOut n D k)
      reg0 reg1 reg2 reg3 reg4 reg5
  let P : RealizedProtocol n B 24 M_mem W :=
    realizedDynShot 1 h1 progPrep (grpGateBuf n D) reg19 (grpSg n) (grpMeas n D) progPost
  have hsave_ltM : grpSaveA D < M_mem := by
    dsimp [M_mem]; unfold grpMemSize grpOut grpMask grpFlip grpMeas grpGateBuf grpSaveA; omega
  let extract : SRamState 24 M_mem W → Fin (Fintype.card (H.ι × (Fin k → Bool))) := fun st =>
    let aFin : Fin D := ⟨(st.mem ⟨grpSaveA D, hsave_ltM⟩).val % D, Nat.mod_lt _ hD_pos⟩
    let yVec : Fin k → Bool := fun r =>
      decide ((st.mem ⟨grpOut n D k + r.val, by dsimp [M_mem]; unfold grpMemSize; omega⟩).val = 1)
    Fintype.equivFin (H.ι × (Fin k → Bool)) (eι.symm aFin, yVec)
  have hpTail_coins : sramMaxCoins pTail = 0 := by
    simp [pTail, SRamProg.seqList, sramMaxCoins, sramInstrCoins, sramAppendIndexedGateSlot_maxCoins]
  have hprep_coins : sramMaxCoins progPrep = pBits := by
    simp [progPrep, pCDF, sramMaxCoins, sramBuildAndSampleCDF_maxCoins, hpTail_coins]
  have hprep_ne0 : sramMaxCoins progPrep ≠ 0 := by omega
  have hpost_coins : sramMaxCoins progPost = 0 := sramMaskParityLoop_maxCoins _ _ _ _ _ _ _ _ _ _ _ _
  have hw_init : ∀ j : Fin D, (init.mem ⟨0 + j.val, by
      dsimp [M_mem]; unfold grpMemSize grpOut grpMask grpFlip grpMeas grpGateBuf; omega⟩).val =
      roundCumProbWeightNat qD pBits j := fun j => by
    have hlt := lt_of_le_of_lt (roundCumProbWeightNat_le qD pBits j) h2p_lt
    simp [init, initMem, GroupLoad.layout, j.isLt, Nat.mod_eq_of_lt hlt]
  have hw_sum : (∑ j : Fin D, (init.mem ⟨0 + j.val, by
      dsimp [M_mem]; unfold grpMemSize grpOut grpMask grpFlip grpMeas grpGateBuf; omega⟩).val) = 2 ^ pBits := by
    simp_rw [hw_init]; exact roundCumProbWeightNat_sum qD pBits
  have hlen_init : ∀ a : Fin D,
      (init.mem ⟨grpLenTab D + a.val, by
        dsimp [M_mem]; unfold grpMemSize grpOut grpMask grpFlip grpMeas grpGateBuf grpLenTab; omega⟩).val =
        (wOf a).length := fun a => by
    have hltW : (wOf a).length < 2 ^ W := by
      have := hw_len a
      have hle : grpSg n ≤ M_mem := by dsimp [M_mem]; unfold grpMemSize grpOut grpMask grpFlip grpMeas; omega
      omega
    have h1' : ¬ (grpLenTab D + a.val < D) := by unfold grpLenTab; omega
    have h2' : grpLenTab D ≤ grpLenTab D + a.val ∧ grpLenTab D + a.val < grpLenTab D + D := by omega
    simp only [init, initMem, GroupLoad.layout, h1', h2', and_self, ↓reduceDIte, Nat.add_sub_cancel_left, sramWrap_val_of_lt hltW]
  have hgate_init : ∀ (a : Fin D) (j : ℕ) (hj : j < (wOf a).length),
      init.mem ⟨grpGateTab D + a.val * grpSg n + j, by
        have h1' : (a.val + 1) * grpSg n ≤ D * grpSg n := Nat.mul_le_mul_right (grpSg n) a.isLt
        have h2' := hw_len a
        dsimp [M_mem]; unfold grpMemSize grpOut grpMask grpFlip grpMeas grpGateBuf grpGateTab; rw [Nat.add_mul, one_mul] at h1'; omega⟩ =
        encodeCliffordTGate W ((wOf a)[j]) := fun a j hj => by
    have hjSg : j < grpSg n := lt_of_lt_of_le hj (hw_len a)
    have h1' : (a.val + 1) * grpSg n ≤ D * grpSg n := Nat.mul_le_mul_right (grpSg n) a.isLt
    have hnot1 : ¬ (grpGateTab D + a.val * grpSg n + j < D) := by unfold grpGateTab; omega
    have hnot2 : ¬ (grpLenTab D ≤ grpGateTab D + a.val * grpSg n + j ∧
        grpGateTab D + a.val * grpSg n + j < grpLenTab D + D) := by unfold grpLenTab grpGateTab; omega
    have h3' : grpGateTab D ≤ grpGateTab D + a.val * grpSg n + j ∧
        grpGateTab D + a.val * grpSg n + j < grpGateTab D + D * grpSg n := ⟨by omega, by rw [Nat.add_mul, one_mul] at h1'; omega⟩
    have hoff : grpGateTab D + a.val * grpSg n + j - grpGateTab D = a.val * grpSg n + j := by omega
    have hSg_pos : 0 < grpSg n := by unfold grpSg; omega
    have hdiv : (a.val * grpSg n + j) / grpSg n = a.val := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hSg_pos, Nat.div_eq_of_lt hjSg, zero_add]
    have hmod : (a.val * grpSg n + j) % grpSg n = j := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hjSg]
    simp only [init, initMem, GroupLoad.layout, hnot1, hnot2, h3', and_self, ↓reduceDIte, hoff, hdiv, hmod, a.isLt, hj]
  have hprep_spec : ∀ coins : ℕ → Bool,
      let s0 := sramFinalState pCDF coins init
      let s1 := sramFinalState progPrep coins init
      ∃ ha : (s0.regs reg7).val < D,
        let aFin : Fin D := ⟨(s0.regs reg7).val, ha⟩
        (s1.mem ⟨grpSaveA D, hsave_ltM⟩).val = aFin.val ∧
        readGateBuf s1 (grpGateBuf n D) (min (s1.regs reg19).val (grpSg n)) (1 * n + 0) = wOf aFin ∧
        (∀ r : Fin k, (s1.mem ⟨grpFlip n D + r.val, by dsimp [M_mem]; unfold grpMemSize grpOut grpMask; omega⟩).val =
          if flip r then 1 else 0) ∧
        (∀ (r : Fin k) (j : Fin n),
          (s1.mem ⟨grpMask n D k + r.val * n + j.val, by
            have : (r.val + 1) * n ≤ k * n := Nat.mul_le_mul_right n r.isLt
            dsimp [M_mem]; unfold grpMemSize grpOut; rw [Nat.add_mul, one_mul] at this; omega⟩).val = if mask r j then 1 else 0) := by
    intro coins
    set s0 := sramFinalState pCDF coins init
    have hcdf := sramBuildAndSampleCDF_frame_nodup
            (wBase := 0) (cBase := D)
            (rIdx := reg0) (rAcc := reg1) (rAddr := reg2) (rVal := reg3) (rOne := reg4) (rTarget := reg5) (rTmp := reg6) (rLo := reg7) (rHi := reg8) (rMid := reg9) (rCmp := reg10) hW1 hD_pos hpW
      (by dsimp [M_mem]; unfold grpMemSize grpOut grpMask grpFlip grpMeas grpGateBuf; omega)
      (by dsimp [M_mem]; unfold grpMemSize grpOut grpMask grpFlip grpMeas grpGateBuf; omega)
      (by have : 2 * D < M_mem := by dsimp [M_mem]; unfold grpMemSize grpOut grpMask grpFlip grpMeas grpGateBuf; omega
          omega)
      hM_lt (by omega) (by decide) coins init hw_sum h2p_lt
    refine ⟨hcdf.1, ?_⟩
    set aFin : Fin D := ⟨(s0.regs reg7).val, hcdf.1⟩
    have hsave_ltW : grpSaveA D < 2 ^ W := lt_trans hsave_ltM hM_lt
    have hgbuf_ltW : grpGateBuf n D < 2 ^ W := lt_trans
      (by dsimp [M_mem]; unfold grpMemSize grpOut grpMask grpFlip grpMeas; omega) hM_lt
    let pPre : SRamProg 24 M_mem W := SRamProg.seqList [
      .instr (.loadConst reg2 (sramWrap W (grpSaveA D))),
      .instr (.storeMem reg2 reg7),
      .instr (.loadConst reg11 (sramWrap W (grpGateBuf n D)))
    ]
    set sA := sramFinalState pPre coins s0
    have hsA_r7 : (sA.regs reg7).val = aFin.val := by
      simp only [sA, pPre, sramFinalState, SRamProg.seqList, execSRam_seq, execSRam_instr,
        execSRamInstr, SRamState.setReg, SRamState.writeMemNat, SRamState.setMem, hM_pos,
        ↓reduceDIte, Function.update_self, Function.update_of_ne (by decide : reg7 ≠ reg11),
        Function.update_of_ne (by decide : reg7 ≠ reg2), aFin]
    have hsA_r11 : (sA.regs reg11).val = grpGateBuf n D := by
      simp only [sA, pPre, sramFinalState, SRamProg.seqList, execSRam_seq, execSRam_instr,
        execSRamInstr, SRamState.setReg, Function.update_self, sramWrap_val_of_lt hgbuf_ltW]
    have hsA_mem : sA.mem = Function.update s0.mem ⟨grpSaveA D, hsave_ltM⟩ (s0.regs reg7) := by
      simp only [sA, pPre, sramFinalState, SRamProg.seqList, execSRam_seq, execSRam_instr,
        execSRamInstr, SRamState.setReg, SRamState.writeMemNat, SRamState.setMem, hM_pos,
        ↓reduceDIte, Function.update_self, Function.update_of_ne (by decide : reg7 ≠ reg2),
        sramWrap_val_of_lt hsave_ltW, Nat.mod_eq_of_lt hsave_ltM]
    have hsA_pres_ge : ∀ a : Fin M_mem, grpLenTab D ≤ a.val → sA.mem a = init.mem a := fun a ha => by
      have hne' : a ≠ ⟨grpSaveA D, hsave_ltM⟩ := by
        intro he
        have hval : a.val = grpSaveA D := congrArg Fin.val he
        unfold grpLenTab at ha
        unfold grpSaveA at hval
        omega
      rw [hsA_mem, Function.update_of_ne hne']
      exact hcdf.2.1 a (Or.inr (by unfold grpLenTab at ha; omega))
    have hlen_sA : (sA.mem ⟨grpLenTab D + aFin.val, by
        dsimp [M_mem]; unfold grpMemSize grpOut grpMask grpFlip grpMeas grpGateBuf grpLenTab; omega⟩).val =
        (wOf aFin).length := by
      rw [hsA_pres_ge _ (by dsimp; omega)]; exact hlen_init aFin
    have hslot_le : aFin.val * grpSg n + (wOf aFin).length ≤ D * grpSg n := by
      have h1' : (aFin.val + 1) * grpSg n ≤ D * grpSg n := Nat.mul_le_mul_right (grpSg n) aFin.isLt
      have h2' := hw_len aFin
      rw [Nat.add_mul, one_mul] at h1'; omega
    have hSg_ltW : grpSg n < 2 ^ W := lt_of_le_of_lt
      (by dsimp [M_mem]; unfold grpMemSize grpOut grpMask grpFlip grpMeas; omega) hM_lt
    have happ := sramAppendIndexedGateSlot_spec
            (tableBase := grpGateTab D) (lenTableBase := grpLenTab D) (stride := grpSg n) (idx := aFin.val) (dst0 := grpGateBuf n D)
            (rIdx := reg7) (rDstPos := reg11) (rSlotLen := reg12) (rI := reg13) (rSrcBase := reg14) (rAddr := reg15) (rVal := reg16) (rCmp := reg17) (rOne := reg18) hW1 (hw_len aFin)
      (by dsimp [M_mem]; unfold grpMemSize grpOut grpMask grpFlip grpMeas grpGateBuf grpLenTab; omega)
      (by have h1' : (aFin.val + 1) * grpSg n ≤ D * grpSg n := Nat.mul_le_mul_right (grpSg n) aFin.isLt
          have hSpos : 0 < grpSg n := by unfold grpSg; omega
          dsimp [M_mem]; unfold grpMemSize grpOut grpMask grpFlip grpMeas grpGateBuf grpGateTab; rw [Nat.add_mul, one_mul] at h1'; omega)
      (by dsimp [M_mem]; unfold grpMemSize grpOut grpMask grpFlip grpMeas grpGateBuf grpGateTab; omega)
      (by have := hw_len aFin; dsimp [M_mem]; unfold grpMemSize grpOut grpMask grpFlip grpMeas; omega)
      hM_lt hSg_ltW hSg_ltW (Or.inl (by unfold grpGateBuf grpGateTab; omega))
      (by decide) coins sA hsA_r7 hsA_r11 hlen_sA
    set sB := sramFinalState (sramAppendIndexedGateSlot (grpSg n) (grpGateTab D) (grpLenTab D) (grpSg n)
      reg7 reg11 reg12 reg13 reg14 reg15 reg16 reg17 reg18) coins sA
    have hs1_eq : sramFinalState progPrep coins init =
        (execSRam (SRamProg.seqList [
          .instr (.loadConst reg12 (sramWrap W (grpGateBuf n D))),
          .instr (.subMod reg19 reg11 reg12)
        ]) coins sB).1 := rfl
    have hs1_mem : (sramFinalState progPrep coins init).mem = sB.mem := by rw [hs1_eq]; rfl
    have hs1_r19 : ((sramFinalState progPrep coins init).regs reg19).val = (wOf aFin).length := by
      rw [hs1_eq]
      have hlen_ltW : (wOf aFin).length < 2 ^ W := lt_of_le_of_lt (hw_len aFin) hSg_ltW
      simp only [SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr, SRamState.setReg,
        Function.update_self, Function.update_of_ne (by decide : reg11 ≠ reg12),
        show (sB.regs reg11).val = _ from happ.1, sramWrap_val, Nat.mod_eq_of_lt hgbuf_ltW]
      have heq : grpGateBuf n D + (wOf aFin).length + 2 ^ W - grpGateBuf n D = (wOf aFin).length + 2 ^ W := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlen_ltW]
    have hmin_eq : min ((sramFinalState progPrep coins init).regs reg19).val (grpSg n) = (wOf aFin).length := by
      rw [hs1_r19]; exact min_eq_left (hw_len aFin)
    dsimp only at happ ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hs1_mem, happ.2.2.1 ⟨grpSaveA D, hsave_ltM⟩ (Or.inl (by dsimp only; unfold grpGateBuf grpSaveA; omega)), hsA_mem]; simp [aFin]
    · rw [hmin_eq]
      refine readGateBuf_of_encoded hW2 hwb _ (grpGateBuf n D) (wOf aFin)
        (by have := hw_len aFin; dsimp [M_mem]; unfold grpMemSize grpOut grpMask grpFlip grpMeas; omega) fun j hj => ?_
      rw [hs1_mem, happ.2.1 j hj, hsA_pres_ge _ (by dsimp; unfold grpLenTab grpGateTab; omega)]
      exact hgate_init aFin j hj
    · intro r
      have hge_buf : grpGateBuf n D + (wOf aFin).length ≤ grpFlip n D + r.val := by
        have := hw_len aFin; unfold grpFlip grpMeas; omega
      rw [hs1_mem, happ.2.2.1 _ (Or.inr hge_buf),
        hsA_pres_ge _ (by dsimp; unfold grpLenTab grpFlip grpMeas grpGateBuf; omega)]
      have hnot1 : ¬ (grpFlip n D + r.val < D) := by unfold grpFlip grpMeas grpGateBuf; omega
      have hnot2 : ¬ (grpLenTab D ≤ grpFlip n D + r.val ∧ grpFlip n D + r.val < grpLenTab D + D) := by
        unfold grpLenTab grpFlip grpMeas grpGateBuf; omega
      have hnot3 : ¬ (grpGateTab D ≤ grpFlip n D + r.val ∧ grpFlip n D + r.val < grpGateTab D + D * grpSg n) := by
        unfold grpGateTab grpFlip grpMeas grpGateBuf; omega
      have h4' : grpFlip n D ≤ grpFlip n D + r.val ∧ grpFlip n D + r.val < grpFlip n D + k := by omega
      simp only [init, initMem, GroupLoad.layout, hnot1, hnot2, hnot3, h4', and_self, ↓reduceDIte, Nat.add_sub_cancel_left]
      split_ifs <;> simp [Nat.mod_eq_of_lt h1lt]
    · intro r j
      have hge_buf : grpGateBuf n D + (wOf aFin).length ≤ grpMask n D k + r.val * n + j.val := by
        have := hw_len aFin; unfold grpMask grpFlip grpMeas; omega
      rw [hs1_mem, happ.2.2.1 _ (Or.inr hge_buf),
        hsA_pres_ge _ (by dsimp; unfold grpLenTab grpMask grpFlip grpMeas grpGateBuf; omega)]
      have hn0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
      have hrn : (r.val + 1) * n ≤ k * n := Nat.mul_le_mul_right n r.isLt
      have hnot1 : ¬ (grpMask n D k + r.val * n + j.val < D) := by unfold grpMask grpFlip grpMeas grpGateBuf; omega
      have hnot2 : ¬ (grpLenTab D ≤ grpMask n D k + r.val * n + j.val ∧
          grpMask n D k + r.val * n + j.val < grpLenTab D + D) := by unfold grpLenTab grpMask grpFlip grpMeas grpGateBuf; omega
      have hnot3 : ¬ (grpGateTab D ≤ grpMask n D k + r.val * n + j.val ∧
          grpMask n D k + r.val * n + j.val < grpGateTab D + D * grpSg n) := by
        unfold grpGateTab grpMask grpFlip grpMeas grpGateBuf; omega
      have hnot4 : ¬ (grpFlip n D ≤ grpMask n D k + r.val * n + j.val ∧
          grpMask n D k + r.val * n + j.val < grpFlip n D + k) := by unfold grpMask; omega
      have h5' : grpMask n D k ≤ grpMask n D k + r.val * n + j.val ∧
          grpMask n D k + r.val * n + j.val < grpMask n D k + k * n := ⟨by omega, by rw [Nat.add_mul, one_mul] at hrn; omega⟩
      have hoff : grpMask n D k + r.val * n + j.val - grpMask n D k = r.val * n + j.val := by omega
      have hdiv : (r.val * n + j.val) / n = r.val := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hn0, Nat.div_eq_of_lt j.isLt, zero_add]
      have hmod : (r.val * n + j.val) % n = j.val := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
      simp only [init, initMem, GroupLoad.layout, hnot1, hnot2, hnot3, hnot4, h5', hn0, and_self, ↓reduceDIte, hoff, hdiv, hmod, r.isLt]
      split_ifs <;> simp [Nat.mod_eq_of_lt h1lt]
  dsimp only
  rw [hinit]
  refine ⟨P, extract,
    realizedDynShot_isPureCliffordStatic (n := n) 1 h1 progPrep (grpGateBuf n D) reg19 (grpSg n) (grpMeas n D) progPost, ?_,
    realizedDynShot_worstCopies (n := n) 1 h1 progPrep (grpGateBuf n D) reg19 (grpSg n) (grpMeas n D) progPost,
    by unfold P; rw [realizedDynShot_worstPeakQubits]; ring,
    realizedDynShot_worstGates (n := n) 1 h1 progPrep (grpGateBuf n D) reg19 (grpSg n) (grpMeas n D) progPost, ?_, ?_, ?_⟩
  · clear_value progPrep
    have hpure : ∀ cs : BitWord (sramMaxCoins progPrep),
        let s1 := sramFinalState progPrep (sramCoinStream init.coinIdx (sramMaxCoins progPrep) cs) init
        IsPureClifford (readGateBuf s1 (grpGateBuf n D) (min (s1.regs reg19).val (grpSg n)) (1 * n + 0)) := by
      intro cs
      dsimp only
      rcases hprep_spec (sramCoinStream init.coinIdx (sramMaxCoins progPrep) cs) with ⟨ha, _, hbuf, _, _⟩
      rw [hbuf]
      exact hw_pure ⟨_, ha⟩
    have hproof := realizedDynShot_allPureClifford (n := n) 1 h1 progPrep hprep_ne0
      (grpGateBuf n D) reg19 (grpSg n) (grpMeas n D) progPost hpost_coins init hpure
    exact hproof
  · unfold P; rw [realizedDynShot_worstBitOps]
    have hge := sramBuildAndSampleCDF_worstBitOps_ge (M_mem := M_mem) (W := W) D 0 D pBits
      reg0 reg1 reg2 reg3 reg4 reg5 reg6 reg7 reg8 reg9 reg10
    have : sramWorstBitOps pCDF ≤ sramWorstBitOps progPrep := by simp only [progPrep, sramWorstBitOps]; omega
    exact hge.trans (this.trans (by omega))
  · unfold P; rw [realizedDynShot_worstBitOps]
    rw [Nat.add_assoc]
    exact Nat.add_le_add (grpWorstBitOps_le hW1 hM_lt) (groupInit_steps_reserved H i hi G pBits)
  · clear_value progPrep
    intro ρ
    have hdist_eq :
        probMap (fun τ => extract (CostedBatchProtocol.transcriptOut τ))
          ((P.toCosted init).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) =
        probMap (pureCliffordShiftedGroupDecode H G hcomm)
          ((pureCliffordShiftedGroupRawPOVM H i hi G hcomm pBits).measure (ρ ⊗ᴹ^ 1)) := by
      refine tvDist_realizedDynShot_of_dist_eq P init extract ρ _ fun g => ?_
      unfold P
      rw [realizedDynShot_probExpect_out 1 h1 progPrep hprep_ne0 (grpGateBuf n D) reg19 (grpSg n) (grpMeas n D)
        progPost hpost_coins init ρ (fun st => g (extract st))]
      have hinner_eq : ∀ cs : BitWord (sramMaxCoins progPrep),
          let s1 := sramFinalState progPrep (sramCoinStream init.coinIdx (sramMaxCoins progPrep) cs) init
          let step : RealizedQuantumStep n B :=
            ⟨1, h1, 0, readGateBuf s1 (grpGateBuf n D) (min (s1.regs reg19).val (grpSg n)) (1 * n + 0)⟩
          (probExpect (step.stepPOVM.measure (ρ ⊗ᴹ^ 1)) fun y =>
            g (extract (sramFinalState progPost (fun _ => false) (writeMeasBits (grpMeas n D) y s1)))) =
          (let aIdx : Fin D := ⟨((sramFinalState pCDF (sramCoinStream init.coinIdx (sramMaxCoins progPrep) cs) init).regs reg7).val % D,
              Nat.mod_lt _ hD_pos⟩
           probExpect
             ((directUnitaryPOVM (evalCliffordTWord (pureCliffordGroupWord H G hcomm (eι.symm aIdx)))
               (evalCliffordTWord_mem_unitary _) (stdBasisPOVM (QubitVec n))).measure ρ)
             (fun x => g (Fintype.equivFin (H.ι × (Fin k → Bool))
               (eι.symm aIdx, fun r => maskParityReadout (flip r) (mask r) x)))) := by
        intro cs
        rcases hprep_spec (sramCoinStream init.coinIdx (sramMaxCoins progPrep) cs) with ⟨ha, hsave, hbuf, hfl, hmk⟩
        set s0 := sramFinalState pCDF (sramCoinStream init.coinIdx (sramMaxCoins progPrep) cs) init
        set s1 := sramFinalState progPrep (sramCoinStream init.coinIdx (sramMaxCoins progPrep) cs) init
        set aFin : Fin D := ⟨(s0.regs reg7).val, ha⟩
        have haIdx_eq : (⟨(s0.regs reg7).val % D, Nat.mod_lt _ hD_pos⟩ : Fin D) = aFin :=
          Fin.ext (Nat.mod_eq_of_lt ha)
        dsimp only; rw [haIdx_eq]
        unfold probExpect
        rw [← Equiv.sum_comp (qubitVecCongr h1n)]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hmeas_eq :
            ((({ k := 1, hk := h1, q_anc := 0,
                 circuit := readGateBuf s1 (grpGateBuf n D) (min (s1.regs reg19).val (grpSg n)) (1 * n + 0) } :
               RealizedQuantumStep n B).stepPOVM.measure (ρ ⊗ᴹ^ 1)) (qubitVecCongr h1n x) : ℝ) =
            ((directUnitaryPOVM (evalCliffordTWord (pureCliffordGroupWord H G hcomm (eι.symm aFin)))
              (evalCliffordTWord_mem_unitary _) (stdBasisPOVM (QubitVec n))).measure ρ x : ℝ) := by
          unfold RealizedQuantumStep.stepPOVM; dsimp only; simp only [hbuf]
          have h1m := realizedUnitaryCompPOVM_one_zero_measure
            (pureCliffordGroupWord H G hcomm (eι.symm aFin)) ρ (qubitVecCongr h1n x)
          simpa [wOf, Equiv.symm_apply_apply] using h1m
        rw [hmeas_eq]
        refine congrArg (fun v : ℝ => _ * v) ?_
        set sW := writeMeasBits (grpMeas n D) (qubitVecCongr h1n x) s1
        have hwrites := writeMeasBits_mem hW1 (grpMeas n D)
          (by dsimp [M_mem]; unfold grpMemSize grpOut grpMask grpFlip; omega)
          (qubitVecCongr h1n x) s1
        have hW_meas : ∀ j : Fin n, (sW.mem ⟨grpMeas n D + j.val, by dsimp [M_mem]; unfold grpMemSize grpOut grpMask grpFlip; omega⟩).val = (x j).val := fun j => by
          have hj1 : j.val < 1 * n + 0 := by omega
          have hw_bit := hwrites.1 ⟨j.val, hj1⟩
          have hcast : (qubitVecCongr h1n x) ⟨j.val, hj1⟩ = x j := by simp [qubitVecCongr, Fin.cast]
          simpa [sW, hcast] using hw_bit
        have hW_fl : ∀ r : Fin k, (sW.mem ⟨grpFlip n D + r.val, by dsimp [M_mem]; unfold grpMemSize grpOut grpMask; omega⟩).val =
            if flip r then 1 else 0 := fun r => by
          have hfr := hwrites.2.1 ⟨grpFlip n D + r.val, by dsimp [M_mem]; unfold grpMemSize grpOut grpMask; omega⟩
            (Or.inr (by dsimp only; unfold grpFlip; omega))
          simpa [sW, hfr] using hfl r
        have hW_mk : ∀ (r : Fin k) (j : Fin n),
            (sW.mem ⟨grpMask n D k + r.val * n + j.val, by
              have : (r.val + 1) * n ≤ k * n := Nat.mul_le_mul_right n r.isLt
              dsimp [M_mem]; unfold grpMemSize grpOut; rw [Nat.add_mul, one_mul] at this; omega⟩).val = if mask r j then 1 else 0 := fun r j => by
          have hfr := hwrites.2.1 ⟨grpMask n D k + r.val * n + j.val, by
              have : (r.val + 1) * n ≤ k * n := Nat.mul_le_mul_right n r.isLt
              dsimp [M_mem]; unfold grpMemSize grpOut; rw [Nat.add_mul, one_mul] at this; omega⟩
            (Or.inr (by dsimp only; unfold grpMask grpFlip; omega))
          simpa [sW, hfr] using hmk r j
        have hW_save : (sW.mem ⟨grpSaveA D, hsave_ltM⟩).val = aFin.val := by
          have hfr := hwrites.2.1 ⟨grpSaveA D, hsave_ltM⟩
            (Or.inl (by dsimp only; unfold grpMeas grpGateBuf grpSaveA; omega))
          simpa [sW, hfr] using hsave
        have hloop := sramMaskParityLoop_spec
            (outBase := grpOut n D k) (flipBase := grpFlip n D) (maskBase := grpMask n D k) (measBase := grpMeas n D)
            (rOut := reg0) (rI := reg1) (rAddr := reg2) (rM := reg3) (rX := reg4) (rOne := reg5) hW1
          (by dsimp [M_mem]; unfold grpMemSize grpOut grpMask; omega)
          (by dsimp [M_mem]; unfold grpMemSize grpOut; omega)
          (by dsimp [M_mem]; unfold grpMemSize grpOut grpMask grpFlip; omega)
          (by dsimp [M_mem]; unfold grpMemSize; omega) hM_lt
          (Or.inl (by unfold grpOut grpMask; omega))
          (Or.inl (by unfold grpOut; omega))
          (Or.inl (by unfold grpOut grpMask grpFlip; omega))
          (by decide) (fun _ => false) sW flip mask x hW_fl hW_mk hW_meas
        have hex_eq : extract (sramFinalState progPost (fun _ => false) sW) =
            Fintype.equivFin (H.ι × (Fin k → Bool)) (eι.symm aFin, fun r => maskParityReadout (flip r) (mask r) x) := by
          dsimp only [extract]
          refine congrArg (Fintype.equivFin (H.ι × (Fin k → Bool))) (Prod.ext ?_ ?_)
          all_goals dsimp only
          · refine congrArg eι.symm (Fin.ext ?_)
            dsimp only
            rw [hloop.2.1 ⟨grpSaveA D, hsave_ltM⟩ (Or.inl (by dsimp only; unfold grpOut grpMask grpFlip grpMeas grpGateBuf grpSaveA; omega)),
              hW_save, Nat.mod_eq_of_lt aFin.isLt]
          · funext r; rw [hloop.1 r]; cases maskParityReadout (flip r) (mask r) x <;> decide
        exact congrArg g hex_eq
      simp_rw [hinner_eq]
      let fA : Fin D → ℝ := fun aIdx =>
        probExpect
          ((directUnitaryPOVM (evalCliffordTWord (pureCliffordGroupWord H G hcomm (eι.symm aIdx)))
            (evalCliffordTWord_mem_unitary _) (stdBasisPOVM (QubitVec n))).measure ρ)
          (fun x => g (Fintype.equivFin (H.ι × (Fin k → Bool))
            (eι.symm aIdx, fun r => maskParityReadout (flip r) (mask r) x)))
      have hcoin_rew :
          probExpect (ramUnifBitWordDist (sramMaxCoins progPrep)) (fun cs =>
            fA ⟨((sramFinalState pCDF (sramCoinStream init.coinIdx (sramMaxCoins progPrep) cs) init).regs reg7).val % D,
              Nat.mod_lt _ hD_pos⟩) =
          probExpect (sramOutDistWith pBits pCDF init
            (fun s => (⟨(s.regs reg7).val % D, Nat.mod_lt _ hD_pos⟩ : Fin D))) fA := by
        rw [sramOutDistWith, probExpect_map]
        rw [hprep_coins]
      rw [hcoin_rew]
      have hcdf_dist : sramOutDistWith pBits pCDF init
          (fun s => (⟨(s.regs reg7).val % D, Nat.mod_lt _ hD_pos⟩ : Fin D)) =
          WUP.GeneralTomography.roundCumProbDist qD pBits := by
        ext j
        rw [sramBuildAndSampleCDF_dist_nodup
            (wBase := 0) (cBase := D)
            (rIdx := reg0) (rAcc := reg1) (rAddr := reg2) (rVal := reg3) (rOne := reg4) (rTarget := reg5) (rTmp := reg6) (rLo := reg7) (rHi := reg8) (rMid := reg9) (rCmp := reg10) hW1 hD_pos hpW
          (by dsimp [M_mem]; unfold grpMemSize grpOut grpMask grpFlip grpMeas grpGateBuf; omega)
          (by dsimp [M_mem]; unfold grpMemSize grpOut grpMask grpFlip grpMeas grpGateBuf; omega)
          (by have : 2 * D < M_mem := by dsimp [M_mem]; unfold grpMemSize grpOut grpMask grpFlip grpMeas grpGateBuf; omega
              omega)
          hM_lt (by omega) (by decide) init hw_sum h2p_lt j,
          hw_init j, roundCumProbWeightNat_div]
      rw [hcdf_dist, probExpect_map]
      unfold fA probExpect
      rw [← Equiv.sum_comp (Fintype.equivFin (H.ι × QubitVec n)), Fintype.sum_prod_type]
      rw [← Equiv.sum_comp eι]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hdp : (WUP.GeneralTomography.roundCumProbDist qD pBits (eι a) : ℝ) =
          (dyadicRoundDist (H.indexTermDist i hi) pBits a : ℝ) := by
        simpa [qD, eι] using dyadicRoundDist_fin_eq (H.indexTermDist i hi) pBits (eι a)
      have hraw : ((pureCliffordShiftedGroupRawPOVM H i hi G hcomm pBits).measure (ρ ⊗ᴹ^ 1)
            (Fintype.equivFin (H.ι × QubitVec n) (a, x)) : ℝ) =
          (dyadicRoundDist (H.indexTermDist i hi) pBits a : ℝ) *
            ((directUnitaryPOVM (evalCliffordTWord (pureCliffordGroupWord H G hcomm a))
              (evalCliffordTWord_mem_unitary _) (stdBasisPOVM (QubitVec n))).measure ρ x : ℝ) := by
        unfold pureCliffordShiftedGroupRawPOVM
        rw [randomizedSinglePOVM_measure_eq, directUnitaryPOVM_measure_eq]
        simp only [Equiv.symm_apply_apply, probBind_apply]
        rfl
      have hdec : pureCliffordShiftedGroupDecode H G hcomm (Fintype.equivFin (H.ι × QubitVec n) (a, x)) =
          Fintype.equivFin (H.ι × (Fin k → Bool)) (a, fun r => maskParityReadout (flip r) (mask r) x) := by
        unfold pureCliffordShiftedGroupDecode
        simp only [Equiv.symm_apply_apply]
        rfl
      dsimp only
      rw [hdp, hraw, hdec, Equiv.symm_apply_apply, mul_assoc]
    rw [hdist_eq]
    exact pureCliffordShiftedGroup_tvDist_le H i hi G hcomm pBits ρ

/-- The standard group-shot interface, forgetting the reserve for
repacking an ambient support mask. -/
theorem realizedGroupShot_exists {n B k : ℕ} (h1 : 1 ≤ B) (H : FermionicObjective n)
    (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    (G : Fin k → Finset (Fin (2 * n)))
    (hcomm : ∀ r s : Fin k, majoranaWord n (G r) * majoranaWord n (G s) =
      majoranaWord n (G s) * majoranaWord n (G r))
    {pBits : ℕ} (hp : 1 ≤ pBits) :
    let M_mem := grpMemSize n (Fintype.card H.ι) k
    let W := shotW n (Fintype.card H.ι) k pBits
    let init := (groupInit H i hi G pBits).val
    ∃ (P : RealizedProtocol n B 24 M_mem W)
      (extract : SRamState 24 M_mem W → Fin (Fintype.card (H.ι × (Fin k → Bool)))),
      isPureCliffordStatic P ∧
      AllExecutedCircuitsPureClifford P init ∧
      P.worstCopies = 1 ∧
      P.worstPeakQubits = n ∧
      P.worstGates = 4 * n ^ 2 + 8 * n + 2 ∧
      2 * Fintype.card H.ι * sramMemOpCost M_mem W ≤ P.worstBitOps ∧
      P.worstBitOps + (groupInit H i hi G pBits).steps ≤ realizedShotBitOpsCap n (Fintype.card H.ι) k pBits ∧
      ∀ ρ : MState (QubitVec n),
        tvDist
          (probMap (fun τ => extract (CostedBatchProtocol.transcriptOut τ))
            ((P.toCosted init).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)))
          ((shiftedGroupPOVM H i hi G hcomm).measure (ρ ⊗ᴹ^ 1)) ≤
          (Fintype.card H.ι : ℝ) * (2 : ℝ) ^ (-(pBits : ℝ)) := by
  obtain ⟨P,extract,hs,hd,hc,hq,hg,hl,hb,ht⟩ := realizedGroupShot_slack h1 H i hi G hcomm hp
  exact ⟨P,extract,hs,hd,hc,hq,hg,hl,(Nat.le_add_right _ _).trans hb,ht⟩

end PureCliffordRealizedShots

end WUP.FermionicPool
