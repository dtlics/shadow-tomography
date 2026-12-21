import WUP.GeneralTomography.StructuralSpaceScheduleBridge
import WUP.GeneralTomography.StructuralSpaceSlotParams

namespace WUP.GeneralTomography.PublicSchedule
open WUP.Foundations WUP.FeedbackInfo FeedbackWords WUP.WeakMeasurement

set_option maxHeartbeats 2600000

/-- Exact integer formulas for every history-independent parameter consumed
by a shot. The only observation needed here is the decoded pilot index. -/
def ShotData {n K M q X : ℕ} (hM : 1 ≤ M) (hq : 2 ≤ q)
    (hX : 2^12*M^3 ≤ X) (jt : Fin X)
    (R D : Fin M → HermitianMat (Fin K → QubitVec n) ℂ) (hD : ∀ i, R i ^ 2 ≤ D i)
    (ξ : ℝ) (den : ℕ) : Prop :=
  let W := (M:ℝ)/((jt.val+1:ℕ):ℝ)
  let hp := mkHashedParams n K M q X W
  let S := hashedFeedbackSpec (W:=W) hM hq hX R D hD
  let v := cap M q X
  let p := precision v den
  ξ = 1/(den:ℝ) ∧ dynamicPrec v ξ = p ∧
  hashedBTotal n K M q X W = total q X ∧
  hashedRSlot M q X = rSlot M q X ∧
  hashedMSlot n K M q X W ((ξ/4)/4) = mSlot M q X (den*16) ∧
  hashedPCoin n K M q X W ((ξ/4)/4) = pCoin M q X (den*16) ∧
  hashedPCell n K M q X W ξ = pCell M q X den ∧
  hp.g = g X ∧ hp.r = r q X ∧ hp.s = s q X ∧ hp.B = batch q X ∧
  ∀ k : ℕ, S.B_nat k = b q X k ∧
    hashedStepBins n K M q X W k = bins n K q X k ∧
    hashedStepSlots n K M q X W k = slots n K M q X jt.val k ∧
    publicLayout hp.r hp.g hp.s k v p S.B_nat S.N_cnt S.M_cell =
      layout n K M q X jt.val k v p ∧
    publicLam hp.r (publicExp hp.g hp.s k) (hashedStepSlots n K M q X W k) (frac v p) =
      lamWord n K M q X jt.val k v p ∧
    ∀ i, S.N_cnt k i = slots n K M q X jt.val k ∧
      S.M_cell k i = cells n K M q X jt.val k

theorem shotData {n K M q X : ℕ} (hM : 1 ≤ M) (hq : 2 ≤ q)
    (hX : 2^12*M^3 ≤ X) (jt : Fin X)
    (R D : Fin M → HermitianMat (Fin K → QubitVec n) ℂ) (hD : ∀ i, R i ^ 2 ≤ D i)
    {ξ : ℝ} {den : ℕ} (hd : ξ = 1/(den:ℝ)) : ShotData hM hq hX jt R D hD ξ den := by
  unfold ShotData
  intro W hp S v p
  have hd' : ξ/4/4 = 1/((den*16:ℕ):ℝ) := by rw [hd]; push_cast; ring
  obtain ⟨hg,hr,hs,hb,hh⟩ := schedule_eq hM hq hX jt R D hD
  refine ⟨hd,by rw [hd]; exact precision_spec ..,total_eq ..,rSlot_eq ..,
    by rw [hd']; exact mSlot_eq ..,by rw [hd']; exact pCoin_eq ..,
    by rw [hd]; exact pCell_eq ..,hg,hr,hs,hb,?_⟩
  intro k
  obtain ⟨hk,hn,_,hi⟩ := hh k
  obtain ⟨hl,hlam⟩ := generated hM hq hX jt R D hD k v p
  exact ⟨hk,hn,(hi ⟨0,hM⟩).1,hl,hlam,hi⟩

end WUP.GeneralTomography.PublicSchedule
