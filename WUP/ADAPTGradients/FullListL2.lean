import WUP.ADAPTGradients.UnifiedPropL2
import WUP.ADAPTGradients.Interior
import WUP.UnconditionalMain

/-! Proposition L.2 for full lists, with a common protocol type on both sides.
Copy budgets bound every transcript and query budgets count ordinary forward
and inverse calls. No average over states or oracle completions is assumed. -/

noncomputable section
namespace WUP.ADAPTGradients
open Matrix WUP.Foundations WUP.FermionicPool WUP.GeneralTomography
open AdaptiveBatchProtocol
open scoped Classical Matrix.Norms.L2Operator

/-- Replace the labels of an arbitrary finite protocol tree by finite codes.
Each reachable label is represented by a transcript producing it. -/
theorem l2_finite_decoder {D A : Type} [Fintype D] [DecidableEq D] [Inhabited A]
    {B : ℕ} (P : AdaptiveBatchProtocol D A B) :
    ∃ (Q : AdaptiveBatchProtocol D (Option P.Transcript) B)
      (dec : Option P.Transcript → A),
      (∀ N, (∀ t : P.Transcript, transcriptCopies t ≤ N) →
        ∀ t : Q.Transcript, transcriptCopies t ≤ N) ∧
      ∀ (ρ : MState D) (E : A → Prop) [DecidablePred E],
        probEvent (Q.protocolLaw ρ) (fun x => E (dec x)) =
          probEvent (P.transcriptLaw (iidSupply ρ)) (fun t => E (transcriptOut t)) := by
  let enc : A → Option P.Transcript := fun a =>
    if h : ∃ t : P.Transcript, transcriptOut t = a then some h.choose else none
  let dec : Option P.Transcript → A := fun x => x.elim default transcriptOut
  have inv (t : P.Transcript) : dec (enc (transcriptOut t)) = transcriptOut t := by
    have h : ∃ u : P.Transcript, transcriptOut u = transcriptOut t := ⟨t, rfl⟩
    unfold enc
    rw [dite_eq_left h]
    exact h.choose_spec
  refine ⟨mapProtocolOut enc P, dec, ?_, ?_⟩
  · intro N hN t
    obtain ⟨u, rfl⟩ := (mapProtocolOutTranscriptEquiv enc P).surjective t
    rw [mapProtocolOut_copies]
    exact hN u
  · intro ρ E _
    unfold protocolLaw outputLaw
    rw [probEvent_map, (mapProtocolOut_event_and_copies enc P ρ).1 (fun x => E (dec x))]
    simp only [inv]

abbrev L2List (n : ℕ) := FullExcPool n → ℝ

def l2Residual {n : ℕ} (H : FermionicObjective n) (ψ : Ket (QubitVec n)) : ℝ :=
  vecNorm ((H.mat.mat - ((MState.pure ψ).exp_val H.mat : ℂ) • 1) *ᵥ ψ.vec)

abbrev l2Accurate {n : ℕ} (H : FermionicObjective n) (ψ : Ket (QubitVec n))
    (ε : ℝ) (a : L2List n) : Prop :=
  ∀ e, |a e - (MState.pure ψ).exp_val (poolCommOp H.mat e)| ≤ ε

/-- Includes λ = 0 since then 0 ≤ d ≤ λ forces d = 0. -/
theorem l2_zero {n : ℕ} {d ε : ℝ} (h : d ≤ ε / 2)
    (H : FermionicObjective n) (ψ : Ket (QubitVec n)) (hp : l2Residual H ψ ≤ d) :
    l2Accurate H ψ ε (fun _ => 0) := by
  intro e
  rw [zero_sub, abs_neg]
  unfold l2Residual at hp
  have := poolCommOp_pure_abs_le_two_Delta H.mat ψ e
  linarith

theorem l2_zero_norm {n : ℕ} {d ε : ℝ} (H : FermionicObjective n)
    (hH : H.lambdaH = 0) (hd : d ≤ H.lambdaH) (he : 0 < ε)
    (ψ : Ket (QubitVec n)) (hp : l2Residual H ψ ≤ d) :
    l2Accurate H ψ ε (fun _ => 0) :=
  l2_zero (by linarith : d ≤ ε / 2) H ψ hp


/-- Predicate R chooses the promised residuals. Upper bounds use R = (· ≤ d)
and lower bounds already hold with R = (· = d). -/
def L2CopySuccess {n B : ℕ} (H : FermionicObjective n) (ε : ℝ)
    (R : ℝ → Prop) (P : AdaptiveBatchProtocol (QubitVec n) (L2List n) B) : Prop :=
  ∀ ψ, R (l2Residual H ψ) →
    (2 / 3 : ℝ) ≤ probEvent (P.transcriptLaw (iidSupply (MState.pure ψ)))
      (fun t => l2Accurate H ψ ε (transcriptOut t))

def L2QuerySuccess {n : ℕ} (H : FermionicObjective n) (ε : ℝ)
    (R : ℝ → Prop) (p : UncontrolledStatePrepProgram n (L2List n)) : Prop :=
  ∀ (U : Matrix (QubitVec n) (QubitVec n) ℂ) (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ),
    let ψ := unitaryMulKet U hU (stdBasisKet (QubitVec n) 0)
    R (l2Residual H ψ) → (2 / 3 : ℝ) ≤ probEvent (p.runLaw U hU)
      (fun z => l2Accurate H ψ ε (p.decode z))

def L2Achievable {n : ℕ} (H : FermionicObjective n) (d ε copies queries : ℝ) : Prop :=
  (∃ (B : ℕ) (P : AdaptiveBatchProtocol (QubitVec n) (L2List n) B),
    (∀ t : P.Transcript, (transcriptCopies t : ℝ) ≤ copies) ∧
    L2CopySuccess H ε (· ≤ d) P) ∧
  (∃ p : UncontrolledStatePrepProgram n (L2List n),
    (p.queryCount : ℝ) ≤ queries ∧ L2QuerySuccess H ε (· ≤ d) p)

theorem l2_zero_cost {n : ℕ} (H : FermionicObjective n) {d ε : ℝ} (hd : d ≤ ε / 2) :
    L2Achievable H d ε 0 0 := by
  let a : L2List n := fun _ => 0
  refine ⟨⟨0, .halt a, ?_, ?_⟩, ⟨.constOut n a, ?_, ?_⟩⟩
  · intro t
    change ((0 : ℕ) : ℝ) ≤ 0
    simp
  · intro ψ hp
    have h : l2Accurate H ψ ε a := l2_zero hd H ψ hp
    rw [probEvent_eq_expect]
    refine le_trans (by norm_num : (2 / 3 : ℝ) ≤ 1) ?_
    refine le_trans (probExpect_const _ 1).ge (probExpect_mono _ fun t => ?_)
    split
    · exact le_rfl
    · exact absurd h (by assumption)
  · rw [UncontrolledStatePrepProgram.constOut_queryCount]
    simp
  · intro U hU ψ hp
    have h := UncontrolledStatePrepProgram.constOut_probEvent_eq_one n a U hU
      (l2Accurate H ψ ε) (l2_zero hd H ψ hp)
    exact le_trans (by norm_num : (2 / 3 : ℝ) ≤ 1) h.ge

def l2CopyBound (n : ℕ) (L : ℝ) : ℝ :=
  (268912 * generalTomoOracle.constC) * L ^ 2 * (paperLog (n : ℝ)) ^ 4 *
    paperLog (3 * (n : ℝ))

def L2Necessary {n : ℕ} (H : FermionicObjective n) (d ε copies queries : ℝ) : Prop :=
  (∀ {B N : ℕ} (P : AdaptiveBatchProtocol (QubitVec n) (L2List n) B),
    (∀ t : P.Transcript, transcriptCopies t ≤ N) →
    L2CopySuccess H ε (· = d) P → copies ≤ (N : ℝ)) ∧
  (∀ p : UncontrolledStatePrepProgram n (L2List n),
    L2QuerySuccess H ε (· = d) p → queries ≤ (p.queryCount : ℝ))

theorem l2_full_lower (n : ℕ) (hn : 6 ≤ n) {lamH d ε : ℝ} (hl : 0 < lamH)
    (hd : d ≤ lamH) (he : 0 < ε) (hg : ε / 2 < d) :
    let H := oneBodyZ0Objective n (by omega) lamH
    let L := lamH / ε
    L2Necessary H d ε (L ^ 2 / 36)
      (((1 - Real.sqrt (8 / 9)) / (40 * Real.sqrt 2)) * L *
        min (d / ε) ((n : ℝ) * Real.sqrt (n : ℝ))) := by
  intro H L
  let proj : L2List n → OccVirtDoubleIdx n → ℝ :=
    fun a e => a (occVirtPoolToFull n (occVirtDoubleToPool n e))
  constructor
  · intro B N P cap succ
    obtain ⟨Q, dec, cost, law⟩ := l2_finite_decoder P
    obtain ⟨_, _, hvar, hard⟩ :=
      (prop_gradient_cost_copy_lb_occVirtDoubles n hn hl hd he hg).2
    refine hard (fun x => proj (dec x)) Q (cost N cap) fun s => ?_
    have hs := succ _ (hvar s)
    rw [← law _ (l2Accurate H _ ε)] at hs
    exact hs.trans (probEvent_mono _ fun _ hx => hx _)
  · intro p succ
    obtain ⟨_, _, hU, prep, hvar, _, hard⟩ :=
      (prop_gradient_cost_query_lb_occVirtDoubles n hn hl hd he hg).2
    refine hard (p.mapDecode proj) fun s => ?_
    have hv := hvar s
    rw [← prep s] at hv
    have hs := succ _ (hU s) hv
    rw [prep s] at hs
    exact hs.trans (probEvent_mono _ fun _ hx e => hx (occVirtPoolToFull n (occVirtDoubleToPool n e)))

/-- Full signed list, Proposition L.2. The nontrivial regime is uniform for
all n ≥ 6, with the polylogarithms spelled out in the two budget functions.
The zero-cost regime needs no size restriction (see l2_zero_cost). -/
theorem prop_gradient_cost_full_list (n : ℕ) (hn : 6 ≤ n) {lamH d ε : ℝ}
    (hd0 : 0 ≤ d) (hd : d ≤ lamH) (he : 0 < ε) :
    let L := lamH / ε
    let H₀ := oneBodyZ0Objective n (by omega) lamH
    (d ≤ ε / 2 → ∀ H : FermionicObjective n, H.lambdaH = lamH →
      L2Achievable H d ε 0 0) ∧
    (ε / 2 < d →
      (∀ H : FermionicObjective n, H.lambdaH = lamH →
        L2Achievable H d ε (l2CopyBound n L) (unifiedPropL2QueryBound n L d ε)) ∧
      H₀.lambdaH = lamH ∧ Fintype.card H₀.ι = 1 ∧ (∀ a, (H₀.supp a).card = 2) ∧
      L2Necessary H₀ d ε (L ^ 2 / 36)
        (((1 - Real.sqrt (8 / 9)) / (40 * Real.sqrt 2)) * L *
          min (d / ε) ((n : ℝ) * Real.sqrt (n : ℝ)))) := by
  intro L H₀
  refine ⟨fun h H _ => l2_zero_cost H h, fun hg => ?_⟩
  have hl : 0 < lamH := by linarith
  have u := prop_gradient_cost_unified_complete n hn hl hd0 hd he
  refine ⟨?_, u.1.2.1, u.1.2.2.1, u.1.2.2.2, l2_full_lower n hn hl hd he hg⟩
  intro H hH
  obtain ⟨B, P, cap, _, success⟩ :=
    ((WUP.prop_gradient_cost_fully_unconditional n hn hl hd0 hd he).2 hg).2.1 H hH
  obtain ⟨p, _, qcap, qsucc⟩ := u.2.1 H hH
  exact ⟨⟨B, P, cap, fun ψ _ => success (MState.pure ψ)⟩, ⟨p, qcap hg, qsucc⟩⟩

end WUP.ADAPTGradients
end
