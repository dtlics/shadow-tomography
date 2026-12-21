import WUP.GeneralTomography.StructuralFreshH5Execution
import WUP.GeneralTomography.Peeling

/-! # Packed sign trajectories

Sign (j,i) occupies bit j*M+i of the first register, least significant bit
first. The remaining bits are zero. Reading a coordinate uses a right shift
into the second register, leaving the entire packed trajectory intact.
-/
noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations

variable {J M W : ℕ}

def signPosition (j : Fin J) (i : Fin M) : Fin (J * M) :=
  finProdFinEquiv (j,i)

lemma signPosition_val (j : Fin J) (i : Fin M) :
    (signPosition j i).val = j.val * M + i.val := by
  simp [signPosition, Nat.mul_comm, Nat.add_comm]

def packSigns (_h : J * M ≤ W) (σ : Fin J → PeelingSigns M) : Fin (2 ^ W) :=
  bitWordToFinWord fun k : Fin W =>
    if hk : k.val < J * M then
      let ji := (finProdFinEquiv : Fin J × Fin M ≃ Fin (J*M)).symm ⟨k.val,hk⟩
      σ ji.1 ji.2
    else false

def readSigns (h : J * M ≤ W) (w : Fin (2 ^ W)) : Fin J → PeelingSigns M :=
  fun j i => finWordToBitWord w (Fin.castLE h (signPosition j i))

theorem readSigns_packSigns (h : J * M ≤ W) :
    Function.LeftInverse (readSigns h) (packSigns h) := by
  intro σ
  funext j i
  simp only [readSigns,packSigns,finWordToBitWord_bitWordToFinWord,Fin.val_castLE,Fin.isLt,dite_true,Fin.eta]
  unfold signPosition
  rw [Equiv.symm_apply_apply]

private lemma nat_bit_at (W z : ℕ) (k : Fin W) :
    natToWord W z k = decide (z / 2 ^ k.val % 2 = 1) := by
  induction W generalizing z with
  | zero => exact Fin.elim0 k
  | succ W ih =>
    cases k using Fin.cases with
    | zero => simp [natToWord,consBit]
    | succ k =>
      simpa [natToWord,consBit,Nat.div_div_eq_div_mul,pow_succ',Nat.mul_comm] using ih (z/2) k

def signShift {D : ℕ} (j : Fin J) (i : Fin M) : SRamProg 2 D W :=
  .instr (.shr 1 0 (j.val * M + i.val))

theorem signShift_spec {D : ℕ} (h : J * M ≤ W) (j : Fin J) (i : Fin M)
    (st : SRamState 2 D W) (coins : ℕ → Bool) :
    let r := execSRam (signShift j i) coins st
    r.2 = 4 * W ∧ r.1.regs 0 = st.regs 0 ∧
      decide ((r.1.regs 1).val % 2 = 1) = readSigns h (st.regs 0) j i := by
  have hk := (Fin.castLE h (signPosition j i)).isLt
  change (signPosition j i).val < W at hk
  rw [signPosition_val] at hk
  have hw : 1 ≤ W := by omega
  simp [signShift,execSRamInstr,sramInstrCost,sramAluCost,sramWordWidth,
    max_eq_right hw,SRamState.setReg,min_eq_right hk.le,show 0 < W by omega,
    readSigns,finWordToBitWord,nat_bit_at,signPosition_val]

theorem FreshTree.executePacked {n B C G Q D : ℕ}
    (T : FreshTree n B (Fin J → PeelingSigns M)) (hb : T.Bounds C G Q D) :
    let W := D + M * J + 1
    have h : J * M ≤ W := by rw [Nat.mul_comm]; omega
    let P := T.lower (M := D) (packSigns h)
    P.worstCopies ≤ C ∧ P.worstGates ≤ G ∧ P.worstPeakQubits ≤ Q ∧
      (P.worstBitOps : ℝ) ≤ 16 * (D+1 : ℝ) * (W : ℝ) ∧
      ∀ st ρ, (P.toCostedK st (FreshTree.decodeK (readSigns h))).protocolLaw ρ = T.law ρ := by
  intro W h P
  have hs := FreshTree.lower_bounds (M := D) T (packSigns h) hb
  refine ⟨hs.1, hs.2.1, hs.2.2.1, ?_, ?_⟩
  · have hx := (Nat.cast_le (α := ℝ)).mpr hs.2.2.2
    refine hx.trans ?_
    dsimp only [W]
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_one]
    exact FreshTree.bitBound_le D (M*J)
  intro st ρ
  have hm : D ≤ 2 ^ W := le_trans (by omega : D ≤ W) Nat.lt_two_pow_self.le
  dsimp only [P]
  rw [FreshTree.lower_spec (packSigns h) _ (readSigns_packSigns h) hm (by omega) T hb le_rfl,
    FreshTree.costed_law]

end WUP.GeneralTomography



