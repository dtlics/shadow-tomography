import WUP.GeneralTomography.StructuralSpaceSimAdj
import WUP.GeneralTomography.StructuralSpaceFiniteSelector


/-! Finite-weight slot simulation and sequential reset with rounded coefficients. -/
noncomputable section
namespace WUP.GeneralTomography
open BigOperators Matrix WUP.Foundations WUP.BlockEncoding WUP.WeakMeasurement SynthesisWork
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4000

def finiteCompiledSlotCleanSimWord {M a_qeq q_M k d : ℕ}
    (p_sel p_ctrl p_g r_sim m_sim : ℕ)
    (hqM : M ≤ 2 ^ q_M)
    (weights : Fin M → ℤ) (l J : ℕ) (b : Fin M → Fin (4 * k)) (g : QubitVec M)
    (w_qeq : List (CliffordTGate (a_qeq + (q_M + d)))) :
    List (CliffordTGate (h7AncCount m_sim (slotHamAncWidth a_qeq q_M) + (4 * k + d))) :=
  let a_ham := slotHamAncWidth a_qeq q_M
  let w_ham := finiteCompiledSlotHamEncWord p_sel hqM weights l b g w_qeq
  let w_ctrl := compiledCtrlCliffordTWord unconditionalFiniteSynthSpec p_ctrl
    (h6En (h7QLen m_sim) m_sim a_ham (4 * k + d))
    (h6ShDataEmb (h7QLen m_sim) m_sim a_ham (4 * k + d))
    (h6En_ne_shData (h7QLen m_sim) m_sim a_ham (4 * k + d))
    w_ham
  let w_raw := adjointCliffordTWord (finiteSim p_g (∑ i, ((weights i).natAbs + l)) (2*J) r_sim w_ctrl)
  embedCliffordTWord (h7CanonWireEquiv m_sim a_ham (4 * k + d)).symm.toEmbedding w_raw

/-- **Full Slot-Wrapped Hashed-Slot Clifford+T Circuit** on
    `h7AncCount m_sim (slotHamAncWidth a_qeq q_M) + (4 * k + d)` qubits:
    applies `H^{⊗ 4k}`, `finiteCompiledSlotCleanSimWord`, and `binBasisCliffordTWord k`! -/
def finiteCompiledSlotWrappedWord {M a_qeq q_M k d : ℕ}
    (p_sel p_ctrl p_g r_sim m_sim : ℕ)
    (hqM : M ≤ 2 ^ q_M)
    (weights : Fin M → ℤ) (l J : ℕ) (b : Fin M → Fin (4 * k)) (g : QubitVec M)
    (w_qeq : List (CliffordTGate (a_qeq + (q_M + d)))) :
    List (CliffordTGate (h7AncCount m_sim (slotHamAncWidth a_qeq q_M) + (4 * k + d))) :=
  slotWrapCliffordTWord (finiteCompiledSlotCleanSimWord p_sel p_ctrl p_g r_sim m_sim hqM weights l J b g w_qeq)


end WUP.GeneralTomography
