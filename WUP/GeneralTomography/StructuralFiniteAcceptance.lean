import WUP.GeneralTomography.StructuralFiniteSamplerZ
import WUP.GeneralTomography.StructuralFiniteAccCore

open WUP.Foundations WUP.PauliTomography WUP.BlockEncoding
namespace WUP.GeneralTomography

set_option maxHeartbeats 3000000

def accStages (M k_q l : ℕ) := (12 + 3 * Nat.clog 2 M + l + k_q - 1) / k_q

def accCeilRatio (x y : ℕ) := (x+y-1)/y

lemma accCeilRatio_spec (x y : ℕ) (hy : 0 < y) :
    ⌈(x : ℝ) / y⌉₊ = accCeilRatio x y := by
  suffices h : ∀ t : ℕ, ⌈(x : ℝ) / y⌉₊ ≤ t ↔ accCeilRatio x y ≤ t from
    le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)
  intro t
  rw [Nat.ceil_le, div_le_iff₀ (by positivity : 0 < (y : ℝ)), ← Nat.cast_mul, Nat.cast_le]
  unfold accCeilRatio
  conv_rhs => rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hy, Nat.succ_mul]
  omega

def accCopies (M k_q j l : ℕ) :=
  2 ^ max 1 (Nat.clog 2 (accCeilRatio
    (256*k_q*(2*(accStages M k_q l+1)*4^j)^2) ((3^j)^2)))

lemma accCopies_eq (M k_q j l : ℕ) : accCopies M k_q j l = peelingK M k_q j l := by
  unfold accCopies peelingK peelingKExp
  rw [← accCeilRatio_spec _ _ (by positivity)]
  have he : peelingDelta M k_q j l =
      (3:ℝ)^j / (2*((accStages M k_q l:ℝ)+1)*4^j) := by
    unfold peelingDelta peelingWidth
    change 2 * (3 / 4 : ℝ)^j / (4 * ((accStages M k_q l:ℝ)+1)) = _
    rw [div_pow]; field_simp; norm_num
  rw [he]
  push_cast
  rw [div_pow,div_div_eq_mul_div,mul_assoc]

def finiteAccExpr (M k_q j l k : ℕ) (i : Fin M) {D : ℕ} (y : Fin D) : NatExpr :=
  let K := accCopies M k_q j l
  AccRAM.expr M i.val j (accStages M k_q l) k (phaseU K y) (phaseV K y) (phaseDen K D)

private lemma finitePhaseBits {D K R : ℕ} (y : Fin D) (hr : 1000 ≤ R)
    (hK : 0 < K) (hk : K ≤ R) (hd : D ≤ R) :
    phaseU K y < 2^(R^2) ∧ phaseV K y < 2^(R^2) ∧ phaseDen K D < 2^(R^2) := by
  have h : 2*65536*(16*R)^2*R < 2^(R^2) := by
    calc _ = 2^25*R^3 := by ring
         _ ≤ 2^25*(2^R)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
         _ = 2^(25+R*3) := by rw [pow_add,pow_mul]
         _ < _ := Nat.pow_lt_pow_right (by decide) (by nlinarith)
  have hn := (piNum_le_sq (16*K) (by positivity)).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left 16 hk) 2))
  have hb := (piDen_le_sq (16*K) (by positivity)).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left 16 hk) 2))
  have ho : phaseOffset y ≤ R := by unfold phaseOffset; split <;> omega
  have hc : 2*piNum (16*K) ≤ 2*65536*(16*R)^2 := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hn
  exact ⟨(Nat.mul_le_mul hc (y.isLt.le.trans hd)).trans_lt h,
    (Nat.mul_le_mul hc ho).trans_lt h, (Nat.mul_le_mul (hb.trans
      (Nat.mul_le_mul_right _ (by decide : 16384 ≤ 2*65536))) hd).trans_lt h⟩

namespace IsFiniteSamplerWithZ

variable {n M a S k_q : ℕ} {ε : ℝ}
    {C : Fin M → LocalGateCircuitDesc a n S} {O : Fin M → HermitianMat (QubitVec n) ℂ}
    {j : Fin (peelingLevels ε)}
    {s : FreshLevelSampler (ε := ε) unconditionalFiniteSynthSpec C O k_q j.val (peelingLevels ε - 1 - j.val)}

theorem stageAccTable_eq (hs : IsFiniteSamplerWithZ j s)
    (hist : Fin j.val → PeelingSigns M) (k : ℕ) (σ : PeelingSigns M)
    (i : Fin M) (y : Fin (2^s.base.q_D)) (mem : ℕ → ℕ) (hin : AccRAM.input hist σ mem) :
    let l := peelingLevels ε - 1 - j.val
    stageAccTable s.base.z (peelingMidAt j.val hist) (peelingDelta M k_q j.val l) k σ i y =
      (finiteAccExpr M k_q j.val l k i y).eval mem := by
  intro l
  let K := peelingK M k_q j.val l
  have hk : 0 < K := Nat.two_pow_pos _
  rw [hs.2.2,finiteAccExpr,accCopies_eq]
  exact (AccRAM.expr_spec hist σ mem hin k_q l k i _ y (phaseU K y) (phaseV K y)
    (phaseDen K _) (Nat.mul_pos (piDen_pos _ (by positivity)) (Nat.two_pow_pos _)) rfl).symm

theorem work_le (hs : IsFiniteSamplerWithZ j s)
    (hM : 1 ≤ M) (hS : 1 ≤ S) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hMeps2 : 2 ≤ (M : ℝ) / ε) (hkq : 1 ≤ k_q) (hkq_le : 2^k_q ≤ max 2 M) :
    finiteAccWork M (2^s.base.q_D) j.val ((finiteAccR M n S ε)^2) ≤ (finiteAccR M n S ε)^16 := by
  obtain ⟨hr,hm,hd,hj,_⟩ := finiteAccScales (n := n) hM hS hε0 hε1 hMeps2 hkq hkq_le j
  rw [hs.2.1]
  exact finiteAccWork_le hr hm hd hj

theorem stageAccTable_run (hs : IsFiniteSamplerWithZ j s)
    (hM : 1 ≤ M) (hS : 1 ≤ S) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hMeps2 : 2 ≤ (M : ℝ) / ε) (hkq : 1 ≤ k_q) (hkq_le : 2^k_q ≤ max 2 M)
    (hist : Fin j.val → PeelingSigns M) (k : Fin (peelingStages M k_q (peelingLevels ε - 1 - j.val)))
    (σ : PeelingSigns M) (i : Fin M) (y : Fin (2^s.base.q_D)) :
    let l := peelingLevels ε - 1 - j.val
    let B := (j.val+1)*M+1
    let W := finiteAccWidth M j.val ((finiteAccR M n S ε)^2)
    let R := 64*(j.val+1)
    let prog := (finiteAccExpr M k_q j.val l k.val i y).store R B W ((j.val+1)*M)
    sramMaxCoins prog = 0 ∧ sramWorstBitOps prog ≤ finiteAccCost j.val B W ∧
    ∀ (st : SRamState (R+1) B W) (cs : ℕ → Bool),
      AccRAM.input hist σ (fun t => (st.readMemNat t).val) →
      ∀ t, t < B → ((sramFinalState prog cs st).readMemNat t).val =
        if t = (j.val+1)*M then
          stageAccTable s.base.z (peelingMidAt j.val hist) (peelingDelta M k_q j.val l) k.val σ i y
        else (st.readMemNat t).val := by
  intro l B W R
  rw [finiteAccExpr,accCopies_eq]
  intro prog
  let A := finiteAccR M n S ε
  let K := peelingK M k_q j.val l
  have hK : 0 < K := Nat.two_pow_pos _
  obtain ⟨hr,_,hd,_,hL,hj,hk⟩ := finiteAccScales (n := n) hM hS hε0 hε1 hMeps2 hkq hkq_le j
  rw [← hs.2.1] at hd
  obtain ⟨hu,hv,hd'⟩ := finitePhaseBits y hr hK hk hd
  have ha : 2*A ≤ A^2 := by change 1000 ≤ A at hr; nlinarith
  have hB : 2*A < 2^(A^2) := ha.trans_lt Nat.lt_two_pow_self
  exact AccRAM.run hist σ k_q l k.val i s.base.z y (phaseU K y) (phaseV K y) (phaseDen K _) (A^2)
    (Nat.mul_pos (piDen_pos _ (by positivity)) (Nat.two_pow_pos _)) (by rw [hs.2.2]; rfl)
    (hj.trans ((by omega : A ≤ 2*A).trans ha))
    ((Nat.mul_le_mul_left 2 hL).trans_lt hB)
    (k.isLt.trans_le ((Nat.le_succ _).trans (hL.trans ((by omega : A ≤ 2*A).trans hB.le))))
    hu hv hd'

end IsFiniteSamplerWithZ
end WUP.GeneralTomography

