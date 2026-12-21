import WUP.FermionicPool.Table3AdaptiveRows
import WUP.FermionicPool.Table3TraceComplete
import WUP.FermionicPool.Table3DedicatedEnd

/-! Table 3 rows one and two. Each row supplies both the signed list with
    its maximizing candidate and a dedicated selection controller. Their
    copy and work bounds apply to every transcript, including failures. -/
noncomputable section
namespace WUP.FermionicPool
open WUP.Foundations CostedBatchProtocol

def ControllerGuarantee {n B : ℕ} {A : Type}
    (P : Table3Controller n B A) (copies work δ : ℝ)
    (E : MState (QubitVec n) → A → Prop) : Prop :=
  Rows12Spec P.erase copies work δ E ∧
  (∀ τ : P.erase.Transcript, P.Run (transcriptOut τ) (transcriptCopies τ)
    (transcriptGates τ) (transcriptBitOps τ) (transcriptOracleCalls τ) (transcriptPeakQubits τ)) ∧
  ∀ x c g r o q, P.Run x c g r o q →
    (c : ℝ) ≤ copies ∧ q ≤ B*n ∧ o = 0 ∧ (g : ℝ) + o + r ≤ work

def Rows12Controllers {n : ℕ} (B : ℕ) (isOcc : Fin n → Bool)
    (H : FermionicObjective n) (ε δ listCopies selectionCopies : ℝ)
    (post : ℕ → ℕ) (selectionWork : ℝ) : Prop :=
  let L := H.lambdaH/ε
  let D := Fintype.card H.ι
  ∃ (P : Table3Controller n B (Rows12Answer isOcc))
    (Q : Table3Controller n B (ExcitationCandidate n isOcc)),
    ControllerGuarantee P listCopies
      (adaptiveWork n D L δ listCopies post + jointDecisionWork n L listCopies)
      δ (Rows12Good H ε) ∧
    ControllerGuarantee Q selectionCopies selectionWork δ (Dedicated.winnerGood H ε)

theorem table3_row1_controllers {n : ℕ} (hn : 2 ≤ n) {isOcc : Fin n → Bool}
    (hne : (Finset.univ : Finset (ExcitationCandidate n isOcc)).Nonempty)
    (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε) (hd : 0 < δ) (hd' : δ < 1) :
    let L := H.lambdaH / ε
    let s := min (n : ℝ) L
    let D := Fintype.card H.ι
    Rows12Controllers 1 isOcc H ε δ
      ((32768 * 10 ^ 9) * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((2 + s) / δ))
      (2 * 10 ^ 14 * (n : ℝ)^2 * L^2 * paperLog (1 / δ))
      (fun N => 2*n*row1FixedPost n D N + matchingPost n D N)
      (Tournament.row1Work H ε δ) := by
  obtain ⟨P,hP⟩ := (table3_row1_adaptive hn hne H hlam hε hL hd hd').output
  obtain ⟨Q,hQ⟩ := realizedRow1Selection_controller hn hne H hlam hε hd hd'
  exact ⟨P,Q,⟨hP.1,hP.2,fun _ _ _ _ _ _ h => h.resources hP.1⟩,
    hQ,Q.run_exact,fun _ _ _ _ _ _ h => h.resources hQ⟩

theorem table3_row2_controllers {n : ℕ} (hn : 2 ≤ n) {isOcc : Fin n → Bool}
    (hne : (Finset.univ : Finset (ExcitationCandidate n isOcc)).Nonempty)
    (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε) (hd : 0 < δ) (hd' : δ < 1) :
    let L := H.lambdaH / ε
    let s := min (n : ℝ) L
    let D := Fintype.card H.ι
    Rows12Controllers 2 isOcc H ε δ
      ((32768 * (3 * 10 ^ 8)) * s ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ))
      (10^15 * s^2 * L^2 * paperLog ((n:ℝ)/(s*δ)))
      (fun N => 2*n*row2FixedPost n D N + matchingPost n D N)
      (Dedicated.row2Work isOcc H ε δ) := by
  obtain ⟨P,hP⟩ := (table3_row2_adaptive hn hne H hlam hε hL hd hd').output
  obtain ⟨Q,hQ⟩ := realizedRow2Selection_controller hn hne H hlam hε hL hd hd'
  exact ⟨P,Q,⟨hP.1,hP.2,fun _ _ _ _ _ _ h => h.resources hP.1⟩,
    hQ,Q.run_exact,fun _ _ _ _ _ _ h => h.resources hQ⟩

end WUP.FermionicPool
