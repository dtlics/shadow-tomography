import WUP.ADAPTGradients.StructuralTrialTrees
import WUP.PauliTomography.StructuralMain1AndE4

/-! The Pauli RAM median compiler accepts the very same shifted tree that
    estimates observables on an unflagged mixture. -/
namespace WUP.ADAPTGradients.Trial
noncomputable section
open BigOperators Matrix WUP.Foundations WUP.PauliTomography
open AdaptiveBatchProtocol

set_option maxHeartbeats 1200000
variable {n T c : ℕ} {X Y : Type} (words : Fin T → List (CliffordTGate n))
    (hw : ∀ i, (words i).length ≤ 8*n+2)
    (p : ProbDistribution (Fin T))
    (hf : ∃ f : BitWord c → Fin T, probMap f (ramUnifBitWordDist c) = p)

abbrev shift (P : AdaptiveBatchProtocol (QubitVec n) X 2) :=
  pullbackProtocol p (fun i => evalCliffordTWord (words i)) (unitary words) id P

abbrev shifted (ρ : MState (QubitVec n)) :=
  isoMixtureState p (fun i => evalCliffordTWord (words i)) (unitary words) ρ

lemma shift_expect (P : AdaptiveBatchProtocol (QubitVec n) X 2)
    (ρ : MState (QubitVec n)) (g : X → ℝ) :
    probExpect ((shift words p P).transcriptLaw (iidSupply ρ)) (fun τ => g (transcriptOut τ)) =
    probExpect (P.transcriptLaw (iidSupply (shifted words p ρ))) (fun τ => g (transcriptOut τ)) := by
  unfold shift shifted
  induction P with
  | halt x => rfl
  | step k hk m hm Λ next ih =>
    rw [pullbackProtocol, WUP.FermionicPool.probExpect_step, WUP.FermionicPool.probExpect_step]
    simp only [iidSupply, pullbackPOVM_measure]
    exact Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (ih i)

include hw hf in
theorem shift_cert {P : AdaptiveBatchProtocol (QubitVec n) X 2} {C G Q D : ℕ}
    (hp : ResetTreeCert P C G Q D) :
    ResetTreeCert (shift words p P) C (C*(8*n+2)+G) Q (C*c+2*D) := by
  obtain ⟨t,hb,he⟩ := hp
  refine ⟨shiftTree words hw p hf t,shiftTree_bounds words hw p hf t hb,fun ρ f => ?_⟩
  rw [shiftTree_expect, shift_expect, he]

lemma shift_out (P : AdaptiveBatchProtocol (QubitVec n) X 2) :
    ∀ τ : (shift words p P).Transcript, ∃ t : P.Transcript, transcriptOut τ = transcriptOut t := by
  induction P with
  | halt x => exact fun _ => ⟨PUnit.unit,rfl⟩
  | step k hk m hm Λ next ih =>
    rintro ⟨y,t⟩
    obtain ⟨u,h⟩ := ih y t
    exact ⟨⟨y,u⟩,h⟩

lemma shift_bind (P : AdaptiveBatchProtocol (QubitVec n) X 2)
    (F : X → AdaptiveBatchProtocol (QubitVec n) Y 2) :
    shift words p (protoBind P F) = protoBind (shift words p P) (fun x => shift words p (F x)) := by
  unfold shift
  induction P with
  | halt x => rfl
  | step k hk m hm Λ next ih =>
    simp only [protoBind, pullbackProtocol, ih]

lemma shift_map (F : X → Y) (P : AdaptiveBatchProtocol (QubitVec n) X 2) :
    shift words p (protoMap F P) = protoMap F (shift words p P) :=
  shift_bind words p P (fun x => .halt (F x))

lemma shift_seq (N : ℕ) (P : Fin N → AdaptiveBatchProtocol (QubitVec n) X 2) :
    shift words p (protoSeq N P) = protoSeq N (fun i => shift words p (P i)) := by
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [protoSeq, protoSeq, shift_bind, ih]
    simp_rw [shift_map]

variable {M N W C G L D den k : ℕ} {ε δ : ℝ}

include hw hf in
theorem shiftedMedian (P : Fin M → PauliString n)
    (Q : AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) 2)
    (cert : ResetTreeCert Q C G L D) (hd : 0 < den) (hdw : 2*den < 2^W)
    (hrat : ∀ τ : Q.Transcript, ∀ i, ∃ z : ℤ, z.natAbs ≤ den ∧
      transcriptOut τ i = (z:ℝ) / (den:ℝ))
    (hb : C*c+2*D+(2*k+1)*M ≤ N) (hN : N ≤ 2^W) (hwidth : 2*k+1 < 2^W)
    (hacc : let ideal := protoMap (fun (xs : Fin (2*k+1) → Fin M → ℝ) i =>
          realMedian (fun r => xs r i)) (protoRepeat (2*k+1) Q)
      ∀ ρ : MState (QubitVec n), 1 - δ ≤ probEvent (ideal.transcriptLaw (iidSupply ρ))
        (fun τ => ∀ i : Fin M, |transcriptOut τ i - ρ.exp_val (pauliHerm (P i))| ≤ ε)) :
    ∃ q : RealizedResetProtocol n 2 8 N W,
      q.worstCopies ≤ (2*k+1)*C ∧ q.worstPeakQubits ≤ L ∧
      q.worstGates + q.worstBitOps + W ≤
        (2*k+1)*(C*(8*n+2)+G) +
          ((2*k+1)*detRowBits M (C*c+2*D) N W + M*(2*k+1)^2*(64*sramMemOpCost N W)) + W ∧
      ∀ ρ : MState (QubitVec n), 1 - δ ≤ probEvent
        ((q.toAdaptive (sramInitState 8 N W (fun _ => sramZero W))).transcriptLaw
          (iidSupply ρ)) (fun τ =>
          ∀ i : Fin M, |readPauliEstimate M (C*c+2*D) den (transcriptOut τ) i -
            (shifted words p ρ).exp_val (pauliHerm (P i))| ≤ ε) := by
  have hrat' : ∀ τ : (shift words p Q).Transcript, ∀ i, ∃ z : ℤ, z.natAbs ≤ den ∧
      transcriptOut τ i = (z:ℝ) / (den:ℝ) := by
    intro τ
    obtain ⟨t,ht⟩ := shift_out words p Q τ
    rw [ht]
    exact hrat t
  obtain ⟨q, ⟨hc,hg,hl,ha⟩, htv⟩ := detTreeMedian _ (shift_cert words hw p hf cert)
    hd hdw hrat' hb hN hwidth
  refine ⟨q,hc,hl,Nat.add_le_add_right (Nat.add_le_add hg ha) _, ?_⟩
  intro ρ
  let s := sramInitState 8 N W (fun _ => sramZero W)
  let E := fun x : Fin M → ℝ => ∀ i : Fin M, |x i - (shifted words p ρ).exp_val (pauliHerm (P i))| ≤ ε
  have h := htv s ρ (fun x => if E x then (1:ℝ) else 0)
    (fun _ => by split <;> norm_num) (fun _ => by split <;> norm_num)
  rw [abs_nonpos_iff, sub_eq_zero] at h
  have hrep : protoRepeat (2*k+1) (shift words p Q) = shift words p (protoRepeat (2*k+1) Q) :=
    (shift_seq words p _ (fun _ => Q)).symm
  rw [hrep, ← shift_map, shift_expect words p _ ρ (fun x => if E x then (1:ℝ) else 0), ← probEvent_eq_expect, ← probEvent_eq_expect] at h
  refine (hacc (shifted words p ρ)).trans (h.symm.le.trans ?_)
  exact probEvent_mono _ fun τ hτ i => (detClippedEstimate hd P (shifted words p ρ) _ i).trans (hτ i)

end
end WUP.ADAPTGradients.Trial
