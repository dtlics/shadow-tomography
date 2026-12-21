import WUP.StructuralMedian

/-! Common-denominator encoding and row emission at terminal branches of a run. -/
namespace WUP.PauliTomography
open WUP.Foundations WUP.Foundations.MedianRows
variable {M W D R N base : ℕ}

noncomputable def rowDecode (D : ℕ) (w : Fin (2^W)) : ℝ :=
  ((w.val : ℝ) - D) / D

noncomputable def rowEncode (W D : ℕ) (x : Fin M → ℝ) (i : Fin M) : Fin (2^W) :=
  sramWrap W ⌊x i * (D : ℝ) + D⌋₊

theorem rowDecode_strictMono (W : ℕ) (hD : 0 < D) :
    StrictMono (rowDecode (W := W) D) := by
  intro a b hab
  apply div_lt_div_of_pos_right _ (by positivity)
  exact sub_lt_sub_right (Nat.cast_lt.mpr hab) _

theorem rowDecode_encode (hD : 0 < D) (hw : 2*D < 2^W) (x : Fin M → ℝ)
    (hx : ∀ i, ∃ z : ℤ, z.natAbs ≤ D ∧ x i = (z:ℝ) / (D:ℝ)) (i : Fin M) :
    rowDecode D (rowEncode W D x i) = x i := by
  obtain ⟨z,hz,he⟩ := hx i
  let n := (z + (D : ℤ)).toNat
  have hn : (n : ℤ) = z + D := Int.toNat_of_nonneg (by omega)
  have hnr : (n : ℝ) = z + D := by exact_mod_cast hn
  have hd : (D : ℝ) ≠ 0 := by positivity
  unfold rowDecode rowEncode
  rw [he,div_mul_cancel₀ _ hd,← hnr,Nat.floor_natCast,
    sramWrap_val_of_lt (show n < 2^W by omega),hnr,add_sub_cancel_right]

private def cell (base : ℕ) (hR : 8 ≤ R) (v : Fin M → Fin (2^W)) (i : Fin M) :
    SRamProg R N W :=
  .seq (.instr (.loadConst (reg hR 0) (sramWrap W (base+i.val)))) <|
  .seq (.instr (.loadConst (reg hR 1) (v i))) (.instr (.storeMem (reg hR 0) (reg hR 1)))

def writeOutputRow (base : ℕ) (hR : 8 ≤ R) (v : Fin M → Fin (2^W)) : SRamProg R N W :=
  loop (cell base hR v) (List.finRange M)

variable (hR : 8 ≤ R) (v : Fin M → Fin (2^W))

private theorem cell_read (hb : base+M ≤ N) (hn : N ≤ 2^W)
    (coins : ℕ → Bool) (st : SRamState R N W) (i : Fin M) (j : ℕ) (hj : j < N) :
    (sramFinalState (cell base hR v i) coins st).readMemNat j =
      if j = base+i.val then v i else st.readMemNat j := by
  have h : base+i.val < N := by omega
  have hne : reg hR 1 ≠ reg hR 0 := by simp [reg, Fin.ext_iff]
  simp [cell,sramFinalState,execSRam,execSRamInstr,SRamState.setReg,
    SRamState.readMemNat, SRamState.writeMemNat,SRamState.setMem,show 0 < N by omega,
    hne.symm,Function.update_apply,Nat.mod_eq_of_lt (lt_of_lt_of_le h hn),
    Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt hj,Fin.ext_iff]

private theorem row_read (hb : base+M ≤ N) (hn : N ≤ 2^W)
    (coins : ℕ → Bool) (st : SRamState R N W) (l : List (Fin M)) (j : ℕ) (hj : j < N) :
    let t := sramFinalState (loop (cell base hR v) l) coins st
    (∀ i ∈ l, j = base+i.val → t.readMemNat j = v i) ∧
      ((∀ i ∈ l, j ≠ base+i.val) → t.readMemNat j = st.readMemNat j) := by
  induction l with
  | nil => exact ⟨by simp,fun _ => rfl⟩
  | cons a l ih =>
    let u := sramFinalState (loop (cell base hR v) l) coins st
    have h := cell_read hR v hb hn coins u a j hj
    change (sramFinalState (loop (cell base hR v) (a::l)) coins st).readMemNat j = _ at h
    dsimp only
    rw [h]
    constructor
    · intro i hi he
      split
      · have : a = i := Fin.ext (by omega)
        rw [this]
      · exact ih.1 i ((List.mem_cons.mp hi).resolve_left (by rintro rfl; contradiction)) he
    · intro ha
      rw [ite_eq_right (ha a (by simp))]
      exact ih.2 (fun i hi => ha i (List.mem_cons_of_mem _ hi))

theorem writeOutputRow_correct (hb : base+M ≤ N) (hn : N ≤ 2^W)
    (coins : ℕ → Bool) (st : SRamState R N W) (i : Fin M) :
    (sramFinalState (writeOutputRow base hR v) coins st).readMemNat (base+i.val) = v i :=
  (row_read hR v hb hn coins st (List.finRange M) (base+i.val) (by omega)).1 i (by simp) rfl

theorem writeOutputRow_preserve (hb : base+M ≤ N) (hn : N ≤ 2^W)
    (coins : ℕ → Bool) (st : SRamState R N W) {j : ℕ} (hj : j < base) :
    (sramFinalState (writeOutputRow base hR v) coins st).readMemNat j = st.readMemNat j :=
  (row_read hR v hb hn coins st (List.finRange M) j (by omega)).2 (by intros; omega)

theorem writeOutputRow_maxCoins (base : ℕ) (hR : 8 ≤ R) (v : Fin M → Fin (2^W)) :
    sramMaxCoins (writeOutputRow (N := N) base hR v) = 0 := by
  unfold writeOutputRow
  induction List.finRange M with
  | nil => rfl
  | cons a l ih => simp [loop,sramMaxCoins,cell,sramInstrCoins,ih]

theorem writeOutputRow_cost (base : ℕ) (hR : 8 ≤ R) (v : Fin M → Fin (2^W)) :
    sramWorstBitOps (writeOutputRow (N := N) base hR v) ≤ M*(9*sramMemOpCost N W) := by
  suffices ∀ l : List (Fin M), sramWorstBitOps (loop (cell (N := N) base hR v) l) ≤
      l.length*(9*sramMemOpCost N W) by simpa [writeOutputRow] using this (List.finRange M)
  intro l
  induction l with
  | nil => simp [loop,sramWorstBitOps]
  | cons a l ih =>
    rw [loop,sramWorstBitOps,List.length_cons,Nat.add_mul,one_mul]
    apply Nat.add_le_add ih
    simp [cell,sramWorstBitOps,sramInstrCost,sramAluCost,sramMemOpCost]
    omega

end WUP.PauliTomography


