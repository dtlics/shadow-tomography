import WUP.PauliTomography.UniformKernelWork
import WUP.PauliTomography.UniformTransitionAssembly

/-! Bound each reset execution, replay and extraction at the largest
coefficient width used by the transition. The constants are only used
in estimates, never as program inputs. -/
noncomputable section
namespace WUP.PauliTomography.UniformKernel
open WUP.Foundations WUP.InfoGain WUP.FeedbackInfo UniformPair

def childBudget (U : ℕ) :=
  cost_poly.choose * (childWidth U + 1)^cost_poly.choose_spec.choose + extractionBudget U

theorem childBudget_poly : UniformPair.Poly childBudget :=
  ((UniformPair.Poly.const cost_poly.choose).mul
    ((childWidth_poly.add (UniformPair.Poly.const 1)).pow cost_poly.choose_spec.choose)).add
      extraction_poly

theorem fullTransition_poly : UniformPair.Poly (fun U => transitionCost U (childBudget U)) :=
  transitionCost_poly childBudget_poly

variable {n m U R q b : ℕ}

theorem cost_le_child (C : DetPauliSavedCircuit n m)
    (hn : n ≤ U) (hm : m ≤ U) (hr : C.rRot ≤ U) (hk : C.k ≤ U) (hL : C.L ≤ U)
    (hR : R ≤ U) (hq : q ≤ U) (hb : b ≤ U) :
    readoutCost C R q b (childWidth U) + compareCost C R q b (childWidth U) +
      extractionBudget U ≤ childBudget U := by
  have hw : U ≤ childWidth U := (show U ≤ 4*U+8 by omega).trans (childWidth_ge U)
  have ht : C.slotExp ≤ U := (show C.slotExp < 2^C.slotExp from Nat.lt_two_pow_self).le.trans
    ((Nat.pow_le_pow_left (show 2 ≤ 4 by decide) _).trans hL)
  exact Nat.add_le_add_right (cost_poly.choose_spec.choose_spec (childWidth U) C R q b _
    (hn.trans hw) (hm.trans hw) (hr.trans hw) (ht.trans hw) (hk.trans hw) (hL.trans hw)
    (hR.trans hw) (hq.trans hw) (hb.trans hw) le_rfl) _

end WUP.PauliTomography.UniformKernel
