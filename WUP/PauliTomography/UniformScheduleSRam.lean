import WUP.PauliTomography.UniformScheduleProgram

/-! Concrete fixed-layout implementation. Words 0 through 5 contain the public
parameters. The selector writes all 24 results to the following words. -/
namespace WUP.PauliTomography.Schedule
open WUP.Foundations

def machine (W : ℕ) :=
  NatProgram.compile (W^degree) 30 (W^degree+5) (program Fin.val 6 W)

private lemma machine_width (b : ℕ) : 30 < 2^(b+5) ∧ 2^b < 2^(b+5) := by
  have h := Nat.one_le_pow b 2 (by decide)
  rw [pow_add]
  norm_num
  omega

theorem machine_spec {p : Public} {W : ℕ} (v : Valid p W)
    (cs : ℕ → Bool) (st : SRamState (W^degree+1) 30 (W^degree+5))
    (init : ∀ i : Fin 6, (st.readMemNat i.val).val = p.read i) :
    let final := sramFinalState (machine W) cs st
    (∀ i : Fin 24, (final.readMemNat (6+i.val)).val = output p i) ∧
    (∀ i : Fin 6, (final.readMemNat i.val).val = p.read i) ∧
    sramMaxCoins (machine W) = 0 ∧ NatExpr.syntaxNodes (machine W) ≤ 7*W^degree+1 ∧
    sramWorstBitOps (machine W) ≤ W^degree * (40 * (sramAddrWidth 30 + (W^degree+5) + 1)^2) := by
  let mem := fun i => (st.readMemNat i).val
  let pr := program Fin.val 6 W
  have hm : ∀ i < 6, mem i ≤ W := by
    intro i hi
    exact (init ⟨i,hi⟩).trans_le (v.small _)
  have hp := program_spec (N := 30) (out := 6) Fin.val mem v (fun i => i.isLt)
    init hm (by decide)
  have hc := program_cost Fin.val 6 W v.big
  have hw := machine_width (W^degree)
  have he := NatProgram.compile_spec pr mem cs st (fun _ _ => rfl) hp.1 hc hw.1 hw.2
  have hcost := NatProgram.compile_cost pr (W^degree) 30 (W^degree+5)
  refine ⟨fun i => (he (6+i.val) (by omega)).trans (hp.2.2 i), ?_, hcost.1, ?_, ?_⟩
  · intro i
    exact (he i.val (by omega)).trans ((hp.2.1 _ i.isLt).trans (init i))
  · exact (NatProgram.compile_nodes pr _ _ _).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 7 hc) 1)
  · exact hcost.2.trans (Nat.mul_le_mul hc (NatExpr.unitCost_le _ _))

end WUP.PauliTomography.Schedule
