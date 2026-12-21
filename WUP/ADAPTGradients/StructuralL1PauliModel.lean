import WUP.ADAPTGradients.StructuralL1Core
import WUP.ADAPTGradients.StructuralL1PauliGate
import WUP.GeneralTomography.StructuralGatePoly

/-! The entry evaluator and wire list are uniform in the tomography instance. -/
namespace WUP.ADAPTGradients.L1
open WUP.Foundations WUP.BlockEncoding WUP.GeneralTomography
open PauliTape
set_option maxHeartbeats 1500000

def pauliSource {n : ℕ} (P : PauliString n) : SourceCircuit 0 n n where
  gates := (List.finRange n).map fun i => .one ⟨i.val, by omega⟩ (code false (P i))
  hlen := by simp
  haS := Nat.zero_le n

private lemma supplied_one {N L : ℕ} {i : Fin N} {c : List Bool} {U hU f ha}
    (hl : (GateRecipe.one i c).bits ≤ L)
    (hf : machine.entries 1 c = f) :
    GateRecipe.Supplies machine L (.one i c) (.one i U hU f ha) := by
  subst f
  exact .one hl

lemma pauliSource_supplies {n L : ℕ} (P : PauliString n) (hl : n + 4 ≤ L) :
    (pauliSource P).Supplies machine L (pauliToLocalGateCircuit P) := by
  unfold SourceCircuit.Supplies
  simp only [pauliSource, pauliToLocalGateCircuit]
  induction List.finRange n with
  | nil => exact .nil
  | cons i xs ih =>
    refine .cons (supplied_one ?_ ?_) ih
    · rw [GateRecipe.bits, code_length, zero_add]
      have hc : Nat.clog 2 n ≤ n :=
        (Nat.clog_le_iff_le_pow one_lt_two).mpr Nat.lt_two_pow_self.le
      omega
    · exact entries_eq false (P i)

def pauliGateModel : InputModel := ⟨machine,3,1⟩

theorem pauliGateModel_supplies {n M : ℕ} (hn : 1 ≤ n) (hM : 2 ≤ M) (η : ℝ)
    (hη : 0 < η) (hη₂ : η ≤ 1/2) (L : Fin M → PauliString n) :
    pauliGateModel.Supplies (a := fun _ => 0) (fun i => pauliSource (L i))
      (fun i => pauliToLocalGateCircuit (L i)) η := by
  intro i
  apply pauliSource_supplies
  have hb := (h3PublicBound (n := n) (M := M) (by omega) hn hη (by linarith)).hn
  simp only [pauliGateModel, InputModel.limit, pow_one]
  omega

/-- A fixed linear clock and a fixed linear description bound suffice for
all Pauli lists in the gradient reduction. -/
theorem pauliInputModel :
    ∃ model : InputModel, ∀ {n M : ℕ} (_hn : 1 ≤ n) (_hM : 2 ≤ M) (η : ℝ),
      0 < η → η ≤ 1/2 → ∀ L : Fin M → PauliString n,
        ∃ c : Fin M → SourceCircuit 0 n n,
          model.Supplies (a := fun _ => 0) c (fun i => pauliToLocalGateCircuit (L i)) η := by
  refine ⟨pauliGateModel, ?_⟩
  intro n M hn hM η hη hη₂ L
  exact ⟨_, pauliGateModel_supplies hn hM η hη hη₂ L⟩

end WUP.ADAPTGradients.L1

