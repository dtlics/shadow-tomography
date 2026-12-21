import WUP.GeneralTomography.StructuralRetainedControl
import WUP.GeneralTomography.StructuralRetainedRotation

noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations Matrix
set_option maxHeartbeats 2000000

/-- Coherent binary combination, allowing independent phases on both branches. -/
theorem RetainedBE.lcu {a b d G H : ℕ} {δ ε : ℝ}
    {A B : Matrix (QubitVec d) (QubitVec d) ℂ}
    (h : RetainedBE a G δ A) (h' : RetainedBE b H ε B)
    (fsk : FiniteSynthSpec) (p : ℕ) (hp : 1 ≤ p)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (z₀ z₁ : ℂ) (hz₀ : ‖z₀‖ = 1) (hz₁ : ‖z₁‖ = 1) :
    RetainedBE ((1+a)+(1+b)+1) (retainedLCUCost fsk p G H) (retainedLCUErr p δ ε)
      (((t : ℂ) * z₀) • A + (((1-t : ℝ) : ℂ) * z₁) • B) := by
  have hrot := RetainedBE.of_ctrl (retainedTop_ctrl fsk p hp d
    (realRot2_mem_unitary (c := Real.sqrt t) (s := Real.sqrt (1-t))
      (by rw [Real.sq_sqrt ht, Real.sq_sqrt (sub_nonneg.mpr ht')]; ring)))
  have hx := RetainedBE.of_ctrl (retainedTop_ctrl fsk p hp d pauliX1Mat_mem_unitary)
  have hout := RetainedBE.of_ctrl (retainedTop_ctrl fsk p hp d
    (retainedOutRot_unitary t ht ht' z₀ z₁ hz₀ hz₁))
  have hs := (hout.mul (h.control.mul (hx.mul (h'.control.mul hrot)))).drop (b := 1) (d := d)
  simp only [Nat.zero_add, Nat.add_zero] at hs
  have he := funext (fun x => funext fun y => retainedSelector_entry t ht ht' z₀ z₁ A B x y)
  rw [← he]
  exact hs

end WUP.GeneralTomography
