import WUP.ADAPTGradients.StructuralSweepPhaseRun
import WUP.ADAPTGradients.StructuralSweepPhaseCompile
import WUP.ADAPTGradients.StructuralSweepIdeal

noncomputable section

namespace WUP.ADAPTGradients

open BigOperators Matrix WUP.Foundations WUP.GeneralTomography WUP.FermionicPool WUP.BlockEncoding
open WUP.Foundations.CostedBatchProtocol
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

/-- The indexed sweep uses a single reusable work register, including
the label, equality flags, and all clean wires of the source layers. -/
lemma phaseSweepSpace {R m n a : ℕ} (L : Fin R → List (LocalGate (n+a)))
    (Q : Fin m → PauliString n) :
    sweepTotalQubits m n a ≤ n + phaseSweepSize L Q := by
  have hk : Nat.clog 2 m ≤ m :=
    (Nat.clog_le_iff_le_pow one_lt_two).mpr (Nat.lt_two_pow_self.le)
  have hs : m ≤ ∑ l, (5 * pauliWeight (Q l) + 108 * Nat.clog 2 m + 12) := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] using
      (Finset.sum_le_sum (s := Finset.univ) (fun l (_ : l ∈ (Finset.univ : Finset (Fin m))) =>
        show 1 ≤ 5 * pauliWeight (Q l) + 108 * Nat.clog 2 m + 12 by omega))
  unfold phaseSweepSize sweepTotalQubits
  omega

/-- One physical run at the requested precision, with universal constants
for the additional synthesis overhead. -/
theorem structuralSweepPhaseRun :
    ∃ (C : ℝ) (d : ℕ), 1 ≤ C ∧
    ∀ {R m n a : ℕ} (_hm : 2 ≤ m)
      (L : Fin R → List (LocalGate (n+a)))
      (G_mat : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ)
      (_hG_u : ∀ r : Fin R, G_mat r ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
      (_hG_impl : ∀ r, LayerMatrixImplements ((L r).map evalLocalGate).prod (G_mat r))
      (gap : Fin m → Fin R) (Q : Fin m → PauliString n) (η : ℝ), 0 < η → η ≤ 1 →
    let Ξ := phaseSweepSize L Q
    let W : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ := fun r => ((List.ofFn G_mat).take r.val).prod
    ∃ S : ℕ, (S:ℝ) ≤ Ξ*C*(paperLog (max 2 ((m:ℝ) * (n+2) * Ξ / η)))^d ∧
    (∀ l, ‖(liftFlagHerm (negYFlagOp (unitaryConjHerm (W (gap l)) (pauliHerm (Q l))))).mat‖ ≤ 1) ∧
    RetainedOneBounds unconditionalFiniteSynthSpec S (fun l => liftFlagHerm (negYFlagOp
      (unitaryConjHerm (W (gap l)) (pauliHerm (Q l))))) η
      (fun _ P => StructuralRetainedRun (ε := η) P ∧
        ∀ τ : P.Transcript, (transcriptWork τ : ℝ) ≤ sweepRunWork unconditionalFiniteSynthSpec (n+1) m S η ∧
          (transcriptGates τ : ℝ) ≤ sweepRunWork unconditionalFiniteSynthSpec (n+1) m S η) := by
  obtain ⟨C,d,hC,hcompile⟩ := phaseSweepCompile
  refine ⟨C,d,hC,?_⟩
  intro R m n a hm L G_mat hG_u hG_impl gap Q η he he1 Ξ W
  obtain ⟨w,φ,e,p,hw,herr,hp,hs⟩ := hcompile L gap Q η (by omega) he he1
  have hu : ∀ r, ((L r).map evalLocalGate).prod ∈ Matrix.unitaryGroup _ ℂ := by
    intro r
    generalize L r = l
    induction l with
    | nil => exact one_mem _
    | cons g gs ih => exact mul_mem (evalLocalGate_mem_unitary g) ih
  obtain ⟨U,hU,hact,hclose⟩ := idealSweep w G_mat hG_u _ hu hG_impl φ e hw gap Q
  exact ⟨_,hs,approximateSweep hm w G_mat hG_u gap Q U hU hact p (hclose.trans herr) η he he1 hp⟩

/-- Shared suffix gradients for efficiently specified local gates on data
and clean work wires. Approximate layers may leak outside the clean subspace. -/
theorem structuralSweepPhase :
    ∃ (C : ℝ) (d : ℕ), 1 ≤ C ∧
    ∀ {R m n a T_H B_tied : ℕ} (_hm : 2 ≤ m)
      (L : Fin R → List (LocalGate (n+a)))
      (G_mat : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ)
      (_hG_u : ∀ r : Fin R, G_mat r ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
      (_hG_impl : ∀ r, LayerMatrixImplements ((L r).map evalLocalGate).prod (G_mat r))
      (gap : Fin m → Fin R) (Q : Fin m → PauliString n)
    (h0 : ℝ) (c : Fin T_H → ℝ) (P_H : Fin T_H → PauliString n)
    (hlam : 0 < ∑ l : Fin T_H, |c l|)
    (β_mat : Fin B_tied → Fin m → ℝ) {β : ℝ} (_hβ : 1 ≤ β)
    (_hβ_row : ∀ b : Fin B_tied, ∑ l : Fin m, |β_mat b l| ≤ β)
    {ε δ : ℝ} (_hε : 0 < ε) (_hδ0 : 0 < δ) (_hδ1 : δ < 1 / 2),
    let η := min 1 (1 / (2 * β * ((∑ l : Fin T_H, |c l|) / ε)))
    let Ξ := phaseSweepSize L Q
    let W : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ := fun r => ((List.ofFn G_mat).take r.val).prod
    ∃ S : ℕ, (S:ℝ) ≤ Ξ*C*(paperLog (max 2 ((m:ℝ) * (n+2) * Ξ / η)))^d ∧
    SweepGradientResult unconditionalFiniteSynthSpec S W gap Q h0 c P_H hlam β_mat β ε δ := by
  obtain ⟨C,d,hC,hrun⟩ := structuralSweepPhaseRun
  refine ⟨C,d,hC,?_⟩
  intro R m n a T_H B_tied hm L G_mat hG_u hG_impl gap Q h0 c P_H hlam β_mat β hβ hβ_row ε δ hε hδ0 hδ1 η Ξ W
  obtain ⟨S,hs,_,h⟩ := hrun hm L G_mat hG_u hG_impl gap Q η
    (lt_min zero_lt_one (by positivity)) (min_le_left _ _)
  exact ⟨S,hs,sweepGradientResult_of_run unconditionalFiniteSynthSpec S hm W gap Q h0 c P_H
    hlam β_mat hβ hβ_row hε hδ0 hδ1 h⟩

end WUP.ADAPTGradients
end
