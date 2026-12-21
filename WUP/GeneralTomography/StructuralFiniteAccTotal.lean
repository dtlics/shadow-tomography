import WUP.GeneralTomography.StructuralFiniteAcceptance

open WUP.Foundations WUP.PauliTomography WUP.BlockEncoding
namespace WUP.GeneralTomography

def finiteAccTotal (M D k_q j l b : ℕ) :=
  (piApproxRAM (16 * accCopies M k_q j l)).cost.totalOps + finiteAccWork M D j b

lemma finiteAccPiCost {K R : ℕ} (hr : 1000 ≤ R) (hk : K ≤ R) :
    (piApproxRAM (16*K)).cost.totalOps ≤ R^16 := by
  have h : Nat.clog 2 (16*K) ≤ 16*R := le_trans
    ((Nat.clog_le_iff_le_pow one_lt_two).mpr Nat.lt_two_pow_self.le) (by omega)
  refine (piApprox_totalOps_le _).trans ?_
  calc _ ≤ 210 * (33*R) * (97*R)^2 := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega))
          (Nat.pow_le_pow_left (by omega) _)
       _ = 65204370 * R^3 := by ring
       _ ≤ R^13 * R^3 := Nat.mul_le_mul_right _ (le_trans (by decide : 65204370 ≤ 1000^13)
          (Nat.pow_le_pow_left hr _))
       _ = _ := by rw [← pow_add]

namespace IsFiniteSamplerWithZ
variable {n M a S k_q : ℕ} {ε : ℝ}
    {C : Fin M → LocalGateCircuitDesc a n S} {O : Fin M → HermitianMat (QubitVec n) ℂ}
    {j : Fin (peelingLevels ε)}
    {s : FreshLevelSampler (ε := ε) unconditionalFiniteSynthSpec C O k_q j.val (peelingLevels ε - 1 - j.val)}

theorem total_le (hs : IsFiniteSamplerWithZ j s)
    (hM : 1 ≤ M) (hS : 1 ≤ S) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hMeps2 : 2 ≤ (M : ℝ) / ε) (hkq : 1 ≤ k_q) (hkq_le : 2^k_q ≤ max 2 M) :
    finiteAccTotal M (2^s.base.q_D) k_q j.val (peelingLevels ε - 1 - j.val)
      ((finiteAccR M n S ε)^2) ≤ (finiteAccR M n S ε)^17 := by
  obtain ⟨hr,_,_,_,_,_,hk⟩ := finiteAccScales (n := n) hM hS hε0 hε1 hMeps2 hkq hkq_le j
  unfold finiteAccTotal
  rw [accCopies_eq]
  refine (Nat.add_le_add (finiteAccPiCost hr hk) (hs.work_le hM hS hε0 hε1 hMeps2 hkq hkq_le)).trans ?_
  rw [← Nat.mul_two, pow_succ _ 16]
  exact Nat.mul_le_mul_left _ (by omega)

end IsFiniteSamplerWithZ
end WUP.GeneralTomography

