import WUP.GeneralTomography.StructuralSpaceFiniteSlotWord

noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations WUP.BlockEncoding SynthesisWork

/-- Selector and Taylor preparations are reusable within one slot. Charge a full
controlled one-qubit synthesis for every Hamiltonian instruction, including the
CNOTs that use an exact Toffoli decomposition. -/
def finiteSlotWork {M : ℕ} (p_sel p_ctrl p_g r_sim m_sim q_M G_ham : ℕ)
    (weights : Fin M → ℤ) (l f : ℕ) : ℕ :=
  prepWork p_sel (finiteSlotMass q_M weights l) + G_ham * structuralSKBitOps 2 p_ctrl +
  prepWork p_g (taylorPrepWeight m_sim (∑ i, ((weights i).natAbs + l)) (2 * 2^f * r_sim))

end WUP.GeneralTomography
