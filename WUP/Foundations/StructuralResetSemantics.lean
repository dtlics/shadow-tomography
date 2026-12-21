import WUP.Foundations.StructuralResetModel

/-!
# Forward execution of reset certificates

The tree contains only physical operations and finite branching. Its evaluation
passes unnormalised matrices down the branches, so zero-weight branches never
require conditioning. A single tree works simultaneously for every input state.
-/

noncomputable section
open scoped Classical
namespace WUP.Foundations
open Matrix

/-- The peak includes all input qubits, even when an immediate readout follows. -/
theorem ResetEffects.live_ge_data {Y d : Type} [Fintype Y] [Fintype d] [DecidableEq d]
    {q G Q D : ℕ} {e : d ≃ QubitVec q} {P : Y → Matrix d d ℂ}
    (h : ResetEffects e P G Q D) : q ≤ Q := by
  induction h with
  | readout => exact le_rfl
  | mono _ _ hq _ ih => exact ih.trans hq
  | coin _ _ _ ih => exact ih (fun _ => false)
  | pullback _ _ _ _ _ hi _ _ _ _ _ _ =>
    obtain ⟨σ, _, _⟩ := hi
    have hw := Fintype.card_congr σ
    simp only [Fintype.card_sum, Fintype.card_fin] at hw
    omega

theorem RealizedResetStep.stepLiveQubits_ge_data {n B : ℕ} (step : RealizedResetStep n B) :
    step.k * n ≤ step.stepLiveQubits :=
  ResetEffects.live_ge_data step.cert

/-- The indices bound gates, live qubits and branch bits respectively. -/
inductive ResetExecution (Y : Type) :
    {d : Type} → [Fintype d] → [DecidableEq d] → {q : ℕ} →
    (d ≃ QubitVec q) → ℕ → ℕ → ℕ → Type 1 where
  | readout {d : Type} [Fintype d] [DecidableEq d] {q : ℕ} (e : d ≃ QubitVec q)
      (g : d → Y) : ResetExecution Y e 0 q q
  | mono {d : Type} [Fintype d] [DecidableEq d] {q : ℕ} {e : d ≃ QubitVec q}
      {G Q D G' Q' D' : ℕ} (p : ResetExecution Y e G Q D)
      (hg : G ≤ G') (hq : Q ≤ Q') (hd : D ≤ D') : ResetExecution Y e G' Q' D'
  | coin {d : Type} [Fintype d] [DecidableEq d] {q : ℕ} {e : d ≃ QubitVec q}
      {G Q D c : ℕ} (next : BitWord c → ResetExecution Y e G Q D) :
      ResetExecution Y e G Q (c + D)
  | circuit {d A d' A' : Type} [Fintype d] [DecidableEq d] [Zero A]
      [Fintype d'] [DecidableEq d'] [Fintype A'] {q a q' a' w G Q D : ℕ}
      {e : d ≃ QubitVec q} {e' : d' ≃ QubitVec q'}
      (input : d × A ≃ QubitVec w) (output : d' × A' ≃ QubitVec w)
      (eA : A ≃ QubitVec a) (eA' : A' ≃ QubitVec a')
      (hz : eA 0 = 0) (hi : ResetLayout e eA input) (ho : ResetLayout e' eA' output)
      (word : List (CliffordTGate w)) (next : A' → ResetExecution Y e' G Q D) :
      ResetExecution Y e (word.length + G) (max w Q) (a' + D)

variable {Y d : Type} [Fintype d] [DecidableEq d] {q G Q D : ℕ} {e : d ≃ QubitVec q}

/-- Run a circuit, read its ancillas, and propagate each branch's subnormalised state. -/
def ResetExecution.run (t : ResetExecution Y e G Q D) : Matrix d d ℂ → Y → ℂ := by
  induction t with
  | readout e g => exact fun ρ y => ∑ x, if g x = y then ρ x x else 0
  | mono _ _ _ _ ih => exact ih
  | @coin _ _ _ _ _ _ _ _ c _ ih => exact fun ρ y => ((2 : ℂ) ^ c)⁻¹ * ∑ b, ih b ρ y
  | circuit input output _ _ _ _ _ word _ ih =>
    exact fun ρ y => ∑ o, let K := resetKraus input output word o
                          ih o (K * ρ * Kᴴ) y

variable [Fintype Y]

theorem ResetEffects.forward {P : Y → Matrix d d ℂ} (h : ResetEffects e P G Q D) :
    ∃ t : ResetExecution Y e G Q D, ∀ ρ y, t.run ρ y = (P y * ρ).trace := by
  induction h with
  | readout e P g h =>
    refine ⟨.readout e g, fun ρ y => ?_⟩
    change (∑ x, if g x = y then ρ x x else 0) = _
    rw [Matrix.trace]
    apply Finset.sum_congr rfl
    intro x _
    simp only [diag_apply, Matrix.mul_apply, h]
    rw [Finset.sum_eq_single x]
    · simp [ite_mul]
    · intro z _ hz
      simp [Ne.symm hz]
    · simp
  | mono _ hg hq hd ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨.mono t hg hq hd, fun ρ y => ?_⟩
    exact ht ρ y
  | @coin _ _ _ _ _ _ _ _ _ c child _ h ih =>
    choose t ht using ih
    refine ⟨.coin t, fun ρ y => ?_⟩
    change ((2 : ℂ) ^ c)⁻¹ * ∑ b, (t b).run ρ y = _
    simp only [ht, h, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul, Matrix.sum_mul, Matrix.trace_sum]
  | pullback input output eA eA' hz hi ho word child _ h ih =>
    choose t ht using ih
    refine ⟨.circuit input output eA eA' hz hi ho word t, fun ρ y => ?_⟩
    change (∑ o, (t o).run (resetKraus input output word o * ρ *
      (resetKraus input output word o)ᴴ) y) = _
    rw [h, Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [ht]
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm (resetKraus input output word o)ᴴ]
    simp only [Matrix.mul_assoc]

theorem RealizedResetStep.forward {n B : ℕ} (s : RealizedResetStep n B) :
    ∃ t : ResetExecution (QubitVec s.stepBits) s.layout s.stepGateCount s.stepLiveQubits s.stepBitOps,
      ∀ (ρ : MState (Fin s.k → QubitVec n)) y,
        (t.run ρ.m y).re = (s.stepPOVM.measure ρ y : ℝ) := by
  obtain ⟨t, ht⟩ := ResetEffects.forward s.cert
  exact ⟨t, fun ρ y => congrArg Complex.re (ht ρ.m y)⟩

end WUP.Foundations
