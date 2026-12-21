import WUP.FermionicPool.Table3ObjectiveSource
import WUP.FermionicPool.Table3GroupRAM
import WUP.FermionicPool.Table3TableauCore

/-! # From the group's support masks to an initialized quantum shot -/
namespace WUP.FermionicPool
open WUP.Foundations

variable {n k : ℕ} (H : FermionicObjective n) (i : Fin (2*n))
    (hi : 0 < H.commonWeight i) (G : Fin k → Finset (Fin (2*n))) (pBits : ℕ)

/-- The objective signs, pivot masks and rounded sampling weights are fixed
across groups at the same index and precision. Even the objective shift
words are regenerated and charged before every adaptive measurement. -/
noncomputable def groupInit : BitComp (SRamState 24
    (grpMemSize n (Fintype.card H.ι) k) (shotW n (Fintype.card H.ι) k pBits)) :=
  let D := Fintype.card H.ι
  let e := Fintype.equivFin H.ι
  let q := ProbDistribution.congr e (H.indexTermDist i hi)
  (ObjectiveSource.shifts H).bind fun shifts =>
    GroupLoad.load (n := n) (shotW n D k pBits) (.H ⟨0, by have := i.isLt; omega⟩)
      (roundCumProbWeightNat q pBits) shifts (groupTableau G)

theorem groupInit_steps_reserved :
    (groupInit H i hi G pBits).steps + 10^8 * (pBits + Fintype.card H.ι + k + n + 48)^8 ≤
      10^9 * (pBits + Fintype.card H.ι + k + n + 48)^8 :=
  by
    let U := pBits + Fintype.card H.ι + k + n + 48
    have hu : 0 < U := by unfold U; omega
    have hm : (ObjectiveSource.shifts H).steps ≤ 1000001*U^8 := by
      refine (ObjectiveSource.shifts_steps H).trans ?_
      calc
        _ ≤ U * (1000001*U^5) := Nat.mul_le_mul (by unfold U; omega)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold U; omega) _))
        _ = 1000001*U^6 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hu (by decide))
    simp only [groupInit, BitComp.bind_steps]
    refine (Nat.add_le_add_right (Nat.add_le_add hm (GroupLoad.load_steps pBits _ _ _ _ (groupTableau_steps G))) _).trans ?_
    change 1000001*U^8 + 10^8*U^8 + 10^8*U^8 ≤ 10^9*U^8
    omega

theorem groupInit_steps :
    (groupInit H i hi G pBits).steps ≤ 10^9 * (pBits + Fintype.card H.ι + k + n + 48)^8 :=
  (Nat.le_add_right _ _).trans (groupInit_steps_reserved H i hi G pBits)

end WUP.FermionicPool
