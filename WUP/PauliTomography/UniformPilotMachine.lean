import WUP.PauliTomography.UniformPilotProgram
import WUP.PauliTomography.UniformNatProgramCompiler

/-! # Pilot computation on the structural word machine -/
namespace WUP.PauliTomography.UniformPilot
open WUP.Foundations

def regs (n M V : ℕ) := 3*M*(12 + V*(3 + 25*n))
def width (N e V : ℕ) := N + 2*e + V + 5

def machine (n M e V labels bell out N : ℕ) :
    SRamProg (regs n M V + 1) N (width N e V) :=
  NatProgram.compile (regs n M V) N (width N e V) (program n M e V labels bell out)

theorem machine_cost (n M e V labels bell out N : ℕ) :
    let a := machine n M e V labels bell out N
    sramMaxCoins a = 0 ∧ NatExpr.syntaxNodes a ≤ 7 * regs n M V + 1 ∧
    sramWorstBitOps a ≤ regs n M V * (40 * (N + width N e V + 2)^2) := by
  let p := program n M e V labels bell out
  have hc : NatProgram.cost p ≤ regs n M V := program_cost ..
  have ha : sramAddrWidth N ≤ N + 1 := by
    have : Nat.clog 2 N ≤ N := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    unfold sramAddrWidth; omega
  have hr := NatProgram.compile_cost p (regs n M V) N (width N e V)
  refine ⟨hr.1, (NatProgram.compile_nodes p _ _ _).trans (by omega),hr.2.trans ?_⟩
  apply Nat.mul_le_mul hc
  refine (NatExpr.unitCost_le _ _).trans ?_
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem machine_spec {n M e V labels bell out N : ℕ}
    {P : Fin M → PauliString n} {outs : Fin V → Fin n → Qubit × Qubit}
    (st : SRamState (regs n M V + 1) N (width N e V)) (cs : ℕ → Bool)
    (hV : 0 < V) (hl : pauliMemSpec P labels (fun i => (st.readMemNat i).val))
    (hb : BellRows (fun i => (st.readMemNat i).val) bell outs)
    (hlb : labels + M*n ≤ out) (hbb : bell + V*(2*n) ≤ out) (ho : out + 3*M ≤ N) :
    let t := sramFinalState (machine n M e V labels bell out N) cs st
    (∀ j < out, t.readMemNat j = st.readMemNat j) ∧
    ∀ i : Fin M, ∀ j : Fin 3, (t.readMemNat (out+(j.val*M+i.val))).val =
      target e hV (P i) outs j := by
  obtain ⟨hf,hu,hv⟩ := program_spec (e := e) hV hl hb hlb hbb ho
  have hn : N < 2^width N e V := Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold width; omega))
  have hh : pilotPeak e V < 2^width N e V := (pilotPeak_lt e V).trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold width; omega))
  have h := NatProgram.compile_spec (R := regs n M V) _ _ cs st (fun _ _ => rfl) hf
    (program_cost ..) hn hh
  refine ⟨fun j hj => Fin.ext ((h j (by omega)).trans (hu j (.inl hj))),fun i j => ?_⟩
  have hj := Nat.mul_le_mul_right M j.isLt
  rw [Nat.succ_mul] at hj
  exact (h _ (by omega)).trans (hv i j)

end WUP.PauliTomography.UniformPilot
