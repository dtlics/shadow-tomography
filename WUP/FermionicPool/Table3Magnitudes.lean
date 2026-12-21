import WUP.FermionicPool.Table3Preload

namespace WUP.FermionicPool
open WUP.Foundations
variable {K M W : ℕ}

private def unpackMag (K i : ℕ) : SRamProg 11 M W :=
  SRamProg.seqList [
    .instr (.loadConst 0 (sramWrap W i)), .instr (.loadMem 1 0),
    .instr (.shr 1 1 1), .instr (.storeMem 0 1),
    .instr (.loadConst 1 (sramWrap W (K+i))), .instr (.storeMem 1 0)]

private lemma unpackMag_spec (hm : 3*K ≤ M) (hW : M < 2^W) (hw : 2 < 2^W)
    (i : Fin K) (coins : ℕ → Bool) (s : SRamState 11 M W)
    (z : ℤ) (hz : 32*z.natAbs < 2^W)
    (h : s.mem ⟨i.val, by omega⟩ = signedRecord W z) :
    (sramFinalState (unpackMag K i.val) coins s).mem =
      Function.update (Function.update s.mem ⟨i.val, by omega⟩ (sramWrap W z.natAbs))
        ⟨K+i.val, by omega⟩ (sramWrap W i.val) := by
  have hi := i.isLt
  have hm0 : 0 < M := by omega
  have h1 : 1 ≤ W := by by_contra! h'; interval_cases W; simp at hw
  have hfit : 2*z.natAbs + (if z < 0 then 1 else 0) < 2^W := by split <;> omega
  have hs : (2*z.natAbs + (if z < 0 then 1 else 0)) / 2 = z.natAbs := by split <;> omega
  simp only [unpackMag, SRamProg.seqList, sramFinalState, execSRam_seq, execSRam_instr,
    execSRamInstr, SRamState.setReg, SRamState.writeMemNat, SRamState.readMemNat,
    SRamState.setMem, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 11) ≠ 1),
    sramWrap_val_of_lt (show i.val < 2^W by omega),
    sramWrap_val_of_lt (show K+i.val < 2^W by omega),
    dite_eq_left hm0, Nat.mod_eq_of_lt (show i.val < M by omega),
    Nat.mod_eq_of_lt (show K+i.val < M by omega), h, signedRecord, sramWrap_val_of_lt hfit,
    min_eq_right h1, pow_one, hs]

private def loadMags (K : ℕ) : ℕ → SRamProg 11 M W
  | 0 => .nop
  | l+1 => .seq (loadMags K l) (unpackMag K l)

private lemma loadMags_cost (hW : M < 2^W) (K l : ℕ) :
    sramMaxCoins (loadMags (M := M) (W := W) K l) = 0 ∧
    sramWorstBitOps (loadMags (M := M) (W := W) K l) ≤ l * preloadCellCost M W := by
  induction l with
  | zero => simp [loadMags,sramMaxCoins,sramWorstBitOps]
  | succ l ih =>
    have haddr : sramAddrWidth M ≤ sramWordWidth W :=
      max_le_max le_rfl ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hW.le)
    constructor
    · simp [loadMags,unpackMag,SRamProg.seqList,sramMaxCoins,sramInstrCoins,ih.1]
    rw [loadMags, sramWorstBitOps, Nat.succ_mul]
    refine Nat.add_le_add ih.2 ?_
    simp only [unpackMag, SRamProg.seqList, sramWorstBitOps, sramInstrCost,
      preloadCellCost, sramMemOpCost, sramAluCost]
    omega


theorem loadSignedMagnitudes (hm : 3*K ≤ M) (hW : M < 2^W) (hw : 2 < 2^W) :
    ∃ p : SRamProg 11 M W, sramMaxCoins p = 0 ∧
      sramWorstBitOps p ≤ K * preloadCellCost M W ∧
      ∀ (z : Fin K → ℤ), (∀ i, 32*(z i).natAbs < 2^W) →
      ∀ coins (s : SRamState 11 M W),
      (∀ i : Fin K, s.mem ⟨i.val,by omega⟩ = signedRecord W (z i)) →
      let t := sramFinalState p coins s
      ∀ i : Fin K, (t.mem ⟨i.val,by omega⟩).val = (z i).natAbs ∧
        (t.mem ⟨K+i.val,by omega⟩).val = i.val := by
  refine ⟨loadMags K K,(loadMags_cost hW K K).1,(loadMags_cost hW K K).2,?_⟩
  intro z hz coins s hs
  let t := fun l => sramFinalState (loadMags K l) coins s
  have inv (l : ℕ) (hl : l ≤ K) : ∀ i : Fin K,
      (i.val < l → (t l).mem ⟨i.val,by omega⟩ = sramWrap W (z i).natAbs ∧
        (t l).mem ⟨K+i.val,by omega⟩ = sramWrap W i.val) ∧
      (l ≤ i.val → (t l).mem ⟨i.val,by omega⟩ = signedRecord W (z i)) := by
    induction l with
    | zero => exact fun i => ⟨fun h => by omega, fun _ => hs i⟩
    | succ l ih =>
      specialize ih (by omega)
      let j : Fin K := ⟨l,hl⟩
      have he : (t (l+1)).mem =
          Function.update (Function.update (t l).mem ⟨l,by omega⟩ (sramWrap W (z j).natAbs))
            ⟨K+l,by omega⟩ (sramWrap W l) :=
        unpackMag_spec hm hW hw j coins (t l) (z j) (hz j) ((ih j).2 le_rfl)
      intro i
      rw [he]
      have hne : (⟨i.val,by omega⟩ : Fin M) ≠ ⟨K+l,by omega⟩ := by simp; omega
      rw [Function.update_of_ne hne]
      by_cases hi : i.val = l
      · have hij : i = j := Fin.ext hi
        subst i
        simp [j]

      simp only [Function.update_of_ne (show (⟨i.val,by omega⟩ : Fin M) ≠ ⟨l,by omega⟩ by simp; omega),
        Function.update_of_ne (show (⟨K+i.val,by omega⟩ : Fin M) ≠ ⟨K+l,by omega⟩ by simp; omega),
        Function.update_of_ne (show (⟨K+i.val,by omega⟩ : Fin M) ≠ ⟨l,by omega⟩ by simp; omega)]
      exact ⟨fun h => (ih i).1 (by omega),fun h => (ih i).2 (by omega)⟩
  intro _ i
  obtain ⟨ha,hb⟩ := (inv K le_rfl i).1 i.isLt
  have := hz i
  change ((t K).mem _).val = _ ∧ ((t K).mem _).val = _
  rw [ha,hb,sramWrap_val_of_lt (show (z i).natAbs < 2^W by omega),
    sramWrap_val_of_lt (show i.val < 2^W by omega)]
  exact ⟨rfl,rfl⟩

end WUP.FermionicPool
