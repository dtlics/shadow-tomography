import WUP.ADAPTGradients.UnifiedPropL2
import WUP.LowerBounds.FullScopeClosuresCore

/-! Table 3 lower bounds for the two tasks as stated in the table.
The reduction acts on the stopped output only. -/

noncomputable section
namespace WUP.LowerBounds
open MeasureTheory WUP.Foundations WUP.FermionicPool

def IsPoolSignedListProtocolMeasurable (n B : ℕ) (lamH ε δ N : ℝ)
    (Fam : Set (Ket (HalfFilled n)))
    (P : MeasurableAdaptiveProtocol (QubitVec n) (PoolGate n → ℝ) B) : Prop :=
  ∀ ψ : Ket (HalfFilled n), ψ ∈ Fam →
    let ρ := MState.pure (embedHalfFilledKet ψ)
    P.terminatesAS (AdaptiveBatchProtocol.iidSupply ρ) ∧
    P.hasFiniteCopies (AdaptiveBatchProtocol.iidSupply ρ) ∧
    P.expectedCopies ρ ≤ N ∧
    1 - δ ≤ P.eventProb (AdaptiveBatchProtocol.iidSupply ρ)
      {v | ∀ g : PoolGate n, |v g - poolDeriv n lamH g ρ| ≤ ε}

/-- Measurable-protocol unpromised gate selection task on half-filled pure states (`prop:pool-batches`). -/
def IsPoolSelectProtocolMeasurable (n B : ℕ) (lamH ε δ N : ℝ)
    [MeasurableSpace (PoolGate n)]
    (Fam : Set (Ket (HalfFilled n)))
    (P : MeasurableAdaptiveProtocol (QubitVec n) (PoolGate n) B) : Prop :=
  ∀ ψ : Ket (HalfFilled n), ψ ∈ Fam →
    let ρ := MState.pure (embedHalfFilledKet ψ)
    P.terminatesAS (AdaptiveBatchProtocol.iidSupply ρ) ∧
    P.hasFiniteCopies (AdaptiveBatchProtocol.iidSupply ρ) ∧
    P.expectedCopies ρ ≤ N ∧
    1 - δ ≤ P.eventProb (AdaptiveBatchProtocol.iidSupply ρ)
      {out | ∀ g : PoolGate n, |poolDeriv n lamH g ρ| - ε ≤ |poolDeriv n lamH out ρ|}

/-- Taking magnitudes after stopping preserves the copy bound and the error radius. -/
theorem IsPoolSignedListProtocolMeasurable.toMagnitude {n B : ℕ} {lamH ε δ N : ℝ}
    {Fam : Set (Ket (HalfFilled n))}
    {P : MeasurableAdaptiveProtocol (QubitVec n) (PoolGate n → ℝ) B}
    (h : IsPoolSignedListProtocolMeasurable n B lamH ε δ N Fam P) :
    ∃ Q, IsPoolListMagProtocolMeasurable n B lamH ε δ N Fam Q := by
  let f : (PoolGate n → ℝ) → PoolGate n → ℝ := fun v g => |v g|
  have hf : Measurable f := by unfold f; fun_prop
  refine ⟨P.mapOut f hf, ?_⟩
  intro ψ hψ
  obtain ⟨ht, hfin, hN, hs⟩ := h ψ hψ
  obtain ⟨_, ht', hfin', _, hc, he⟩ := P.mapOut_props f hf
    (AdaptiveBatchProtocol.iidSupply (MState.pure (embedHalfFilledKet ψ)))
  refine ⟨ht'.mpr ht, hfin'.mpr hfin, hc.le.trans hN, ?_⟩
  rw [he]
  refine hs.trans ?_
  unfold MeasurableAdaptiveProtocol.eventProb
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω ⟨h1,h2⟩ =>
    ⟨h1, fun g => (abs_abs_sub_abs_le_abs_sub _ _).trans (h2 g)⟩)

/-- All six copy lower bounds hold for signed estimates and ordinary additive
selection on the very same elementary short-preparation family. -/
theorem table3_signed_and_selection_short_measurable (C_poly : ℝ) (hC : 0 ≤ C_poly) :
    ∃ (n₀ C_circ K_circ : ℕ) (c_pool : ℝ), 0 < c_pool ∧
      ∀ {n B : ℕ}, n₀ ≤ n → Even n → 1 ≤ B →
        ∀ {lamH ε δ N : ℝ},
          0 < lamH → 0 < ε → 192 ≤ lamH / ε → 0 < δ → δ ≤ 1 / 3 →
          lamH / ε ≤ (n : ℝ) ^ C_poly → δ⁻¹ ≤ (n : ℝ) ^ C_poly → 0 ≤ N →
          let L := lamH / ε
          let s := min (n : ℝ) L
          let ElemFam := ElemShortCircuitUniformHF n (C_circ * n ^ K_circ)
          (∀ P : MeasurableAdaptiveProtocol (QubitVec n) (PoolGate n → ℝ) B,
            IsPoolSignedListProtocolMeasurable n B lamH ε δ N ElemFam P →
            c_pool * L ^ 2 * Real.log ((n : ℝ) / δ) ≤ N ∧
            (B = 1 → c_pool * (n : ℝ) ^ 2 * L ^ 2 * Real.log (s / δ) ≤ N) ∧
            c_pool * (L ^ 2 * Real.log ((n : ℝ) / δ) + s ^ 2 * L ^ 2 * Real.log ((n : ℝ) / δ) / (B : ℝ)) ≤ N) ∧
          (∀ [MeasurableSpace (PoolGate n)] [MeasurableSingletonClass (PoolGate n)]
              (P : MeasurableAdaptiveProtocol (QubitVec n) (PoolGate n) B),
            IsPoolSelectProtocolMeasurable n B lamH ε δ N ElemFam P →
            c_pool * L ^ 2 * Real.log ((n : ℝ) / δ) ≤ N ∧
            (B = 1 → c_pool * (n : ℝ) ^ 2 * L ^ 2 * Real.log (1 / δ) ≤ N) ∧
            c_pool * (L ^ 2 * Real.log ((n : ℝ) / δ) + s ^ 2 * L ^ 2 * Real.log ((n : ℝ) / (s * δ)) / (B : ℝ)) ≤ N) := by
  obtain ⟨n₀, C, K, c, hc, h⟩ := prop_pool_batches_short_elem_measurable C_poly hC
  refine ⟨n₀, C, K, c, hc, ?_⟩
  intro n B hn heven hB lamH ε δ N hlam hε hL hd hd' hp hq hN
  obtain ⟨hl, hs⟩ := h hn heven hB hlam hε hL hd hd' hp hq hN
  constructor
  · intro P hP
    obtain ⟨Q, hQ⟩ := hP.toMagnitude
    exact hl Q hQ
  · intro inst single P hP
    exact hs P fun ψ hψ _ => hP ψ hψ

end WUP.LowerBounds

namespace WUP.FermionicPool
open WUP.Foundations WUP.ADAPTGradients

def halfOccupied (n : ℕ) (i : Fin n) := decide (i.val < n / 2)

/-- The half-filled reference used for the converse enumerates exactly the
candidates of the upper-bound algorithm, including their ordering convention. -/
def poolGateEquiv (n : ℕ) : PoolGate n ≃ ExcitationCandidate n (halfOccupied n) where
  toFun
    | .single i p hi hp => .single i p (by simp [halfOccupied, hi]) (by simp [halfOccupied, hp])
    | .double i j p q hij hj hp hpq =>
      .double i j p q hij hpq (by simp [halfOccupied, lt_trans hij hj])
        (by simp [halfOccupied, hj]) (by simp [halfOccupied, hp])
        (by simp [halfOccupied, hp.trans hpq.le])
  invFun
    | .single i p hi hp => .single i p (by simpa [halfOccupied] using hi)
        (by simpa [halfOccupied] using hp)
    | .double i j p q hij hpq _ hj hp _ =>
      .double i j p q hij (by simpa [halfOccupied] using hj)
        (by simpa [halfOccupied] using hp) hpq
  left_inv g := by cases g <;> rfl
  right_inv c := by cases c <;> rfl

theorem poolGateEquiv_op {n : ℕ} (g : PoolGate n) :
    (poolGateEquiv n g).op = poolGen n g := by
  suffices h : excitationOp n (poolGateEquiv n g).rank (poolGateEquiv n g).modesFun
      (poolGateEquiv n g).isCreFun = poolF n g by
    rw [ExcitationCandidate.op, h, poolGen]
  cases g with
  | single i p hi hp =>
    change fermiCre n p * (fermiAnn n i * 1) = fermiCre n p * fermiAnn n i
    rw [mul_one]
  | double i j p q hij hj hp hpq =>
    change fermiCre n p * (fermiCre n q * (fermiAnn n j * (fermiAnn n i * 1))) =
      fermiCre n p * fermiCre n q * fermiAnn n j * fermiAnn n i
    simp only [mul_one, mul_assoc]

/-- The lower-bound objective is a legal one-term upper-bound input at the
same norm. Its signed derivative coincides on every state. -/
theorem poolGateEquiv_grad {n : ℕ} (hn : 0 < n) {lamH : ℝ} (h : 0 ≤ lamH) :
    let H := oneBodyZ0Objective n hn lamH
    H.lambdaH = lamH ∧ H.mat = H_Z0 n lamH ∧
    ∀ (g : PoolGate n) (ρ : MState (QubitVec n)),
      (poolGateEquiv n g).grad H ρ = poolDeriv n lamH g ρ := by
  intro H
  have hm : H.mat = H_Z0 n lamH := by
    rw [show H = oneBodyZ0Objective n hn lamH from rfl, oneBodyZ0Objective_mat_eq, H_Z0]
    have he : WUP.ADAPTGradients.singleQubitPauli ⟨0, hn⟩ .Z = pauliZ0 n := by
      funext i
      simp [WUP.ADAPTGradients.singleQubitPauli, pauliZ0, Fin.ext_iff]
    rw [he]
  refine ⟨oneBodyZ0Objective_lambdaH_eq n hn h, hm, ?_⟩
  intro g ρ
  rw [ExcitationCandidate.grad, hm, poolGateEquiv_op, poolDeriv, MState.exp_val,
    HermitianMat.inner_eq_re_trace]
  rfl

end WUP.FermionicPool
