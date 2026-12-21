import WUP.FermionicPool.Table3ShotsBase

/-! A finite RAM dispatch for the reverse-shift preparation word. The index
comes from the CDF draw. The table and the program are independent of that
draw. The output buffer starts at address zero and register 11 holds its length. -/
noncomputable section
namespace WUP.FermionicPool.RetainedRow
open WUP.Foundations
set_option maxHeartbeats 1200000

def slot (n : ℕ) := 8*n+5
def mem (n D : ℕ) := slot n + D + D*slot n
def bits (n D : ℕ) := mem n D + 2*n + 4

def dispatch (n D : ℕ) : SRamProg 24 (mem n D) (bits n D) :=
  sramAppendIndexedGateSlot (slot n) (slot n+D) (slot n) (slot n)
    reg7 reg11 reg12 reg13 reg14 reg15 reg16 reg17 reg18

def gateTable {n D : ℕ} (word : Fin D → List (CliffordTGate (n+1)))
    (a : Fin (mem n D)) : Fin (2 ^ bits n D) :=
  if h : slot n ≤ a.val ∧ a.val < slot n + D then
    sramWrap _ (word ⟨a.val - slot n, by omega⟩).length
  else
    let u := a.val - (slot n + D)
    if hi : u / slot n < D then
      let i : Fin D := ⟨u / slot n, hi⟩
      if hj : u % slot n < (word i).length then
        encodeCliffordTGate (bits n D) ((word i)[u % slot n])
      else sramZero _
    else sramZero _

def dispatchInput {n D : ℕ} (word : Fin D → List (CliffordTGate (n+1)))
    (i : Fin D) : SRamState 24 (mem n D) (bits n D) :=
  ⟨fun r => if r = reg7 then sramWrap _ i.val else sramZero _, gateTable word, 0⟩

theorem dispatch_spec {n D : ℕ} (word : Fin D → List (CliffordTGate (n+1)))
    (hw : ∀ i, (word i).length ≤ slot n) (i : Fin D) (coins : ℕ → Bool) :
    let st := sramFinalState (dispatch n D) coins (dispatchInput word i)
    (st.regs reg11).val = (word i).length ∧
    readGateBuf st 0 (st.regs reg11).val (n+1) = word i := by
  intro st
  have hs : 0 < slot n := by unfold slot; omega
  have hm : mem n D < 2 ^ bits n D :=
    lt_trans (by unfold bits; omega : mem n D < bits n D) Nat.lt_two_pow_self
  have hs' : slot n < 2 ^ bits n D := lt_of_le_of_lt (by unfold mem; omega) hm
  have hw2 : 2 ≤ bits n D := by unfold bits; omega
  have hq : n + 1 ≤ 2 ^ sramGateWireBits (bits n D) :=
    le_trans (by unfold sramGateWireBits bits; omega : n + 1 ≤ sramGateWireBits (bits n D))
      Nat.lt_two_pow_self.le
  have hi : i.val < 2 ^ bits n D := lt_of_le_of_lt (by unfold mem; omega) hm
  have hi' := Nat.mul_le_mul_right (slot n) (show i.val + 1 ≤ D from i.isLt)
  rw [Nat.add_mul, one_mul] at hi'
  have hlen := hw i
  have hlen' := hlen.trans_lt hs'
  have hm0 : slot n + i.val < mem n D := by unfold mem; omega
  have hm1 : slot n + D + i.val * slot n < mem n D := by unfold mem; omega
  have hm2 : slot n + D + i.val * slot n + (word i).length ≤ mem n D := by unfold mem; omega
  have hm3 : 0 + (word i).length ≤ mem n D := by unfold mem; omega
  have he : ((dispatchInput word i).mem ⟨slot n + i.val, hm0⟩).val = (word i).length := by
    have h : slot n ≤ slot n + i.val ∧ slot n + i.val < slot n + D := by omega
    simp only [dispatchInput, gateTable, h, and_self, ↓reduceDIte, Nat.add_sub_cancel_left, sramWrap_val_of_lt hlen']
  have h := sramAppendIndexedGateSlot_spec (rIdx := reg7) (rDstPos := reg11)
    (rSlotLen := reg12) (rI := reg13) (rSrcBase := reg14) (rAddr := reg15)
    (rVal := reg16) (rCmp := reg17) (rOne := reg18) (lenTableBase := slot n)
    (tableBase := slot n + D) (stride := slot n) (idx := i.val) (dst0 := 0)
    (by omega : 1 ≤ bits n D) hlen hm0 hm1 hm2 hm3 hm hs' hs' (Or.inr (by omega))
    (by decide) coins (dispatchInput word i) (by simp [dispatchInput, Nat.mod_eq_of_lt hi]) (by rfl) he
  have hl : (st.regs reg11).val = (word i).length := h.1.trans (Nat.zero_add _)
  refine ⟨hl, ?_⟩
  rw [hl]
  refine readGateBuf_of_encoded hw2 hq st 0 (word i) hm3 fun j hj => ?_
  unfold st dispatch
  rw [h.2.1 j hj]
  have hjs := hj.trans_le hlen
  have hnot : ¬(slot n ≤ slot n+D+i.val*slot n+j ∧ slot n+D+i.val*slot n+j < slot n+D) := by omega
  have hoff : slot n+D+i.val*slot n+j-(slot n+D) = i.val*slot n+j := by omega
  have hd : (i.val*slot n+j)/slot n = i.val := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt hjs, zero_add]
  have hr : (i.val*slot n+j)%slot n = j := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hjs]
  simp only [dispatchInput, gateTable, hnot, ↓reduceDIte, hoff, hd, hr, i.isLt, hj]


lemma dispatch_cost (n D : ℕ) :
    sramMaxCoins (dispatch n D) = 0 ∧
    sramWorstBitOps (dispatch n D) ≤ 128 * bits n D ^ 2 := by
  unfold dispatch
  refine ⟨sramAppendIndexedGateSlot_maxCoins .., ?_⟩
  apply (sramAppendIndexedGateSlot_worstBitOps ..).trans
  have hw : 1 ≤ bits n D := by unfold bits; omega
  have hs : slot n ≤ bits n D := by unfold bits mem; omega
  have hm : sramMemOpCost (mem n D) (bits n D) ≤ 2 * bits n D := by
    have h : Nat.clog 2 (mem n D) ≤ mem n D :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
    unfold sramMemOpCost sramAddrWidth sramWordWidth bits
    omega
  rw [sramWordWidth, max_eq_right hw]
  calc
    _ ≤ 16 * bits n D ^ 2 + (17 * bits n D + 28) * bits n D +
        (2 * bits n D + 1) * (2 * bits n D) := by gcongr
    _ ≤ _ := by nlinarith

lemma dispatch_poly {n D : ℕ} {X : ℝ} (hx : 1 ≤ X) (hn : (n : ℝ) ≤ X) (hd : (D : ℝ) ≤ 2*X) :
    (sramWorstBitOps (dispatch n D) : ℝ) ≤ 300000 * X^4 := by
  have hs : (slot n : ℝ) ≤ 13*X := by unfold slot; push_cast; linarith
  have h := mul_le_mul hd hs (Nat.cast_nonneg _) (by linarith)
  have hw : (bits n D : ℝ) ≤ 47*X^2 := by
    unfold bits mem
    push_cast
    nlinarith only [hx, h, hs, hd, hn]
  have ha := (Nat.cast_le (α := ℝ)).mpr (dispatch_cost n D).2
  push_cast at ha
  nlinarith only [ha, pow_le_pow_left₀ (Nat.cast_nonneg _) hw 2, pow_nonneg (show 0 ≤ X by linarith) 4]

end WUP.FermionicPool.RetainedRow

