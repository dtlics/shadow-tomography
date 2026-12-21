import WUP.GeneralTomography.StructuralGateCompiler
import WUP.Foundations.SKTraceBudget

/-! Bit traces of the complete two-control SELECT cache, indexed by occurrences.
The finite response fixes the matrix, including the two identity extensions,
before the trace is evaluated. -/
namespace WUP.GeneralTomography.SynthesisWork
open WUP.Foundations WUP.BlockEncoding WUP.Foundations.SKTrace
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {N M a n S L p : ℕ} {P : GateMachine}

def gateReply (p : ℕ) : LocalGate N → GateResponse N
  | .one i _ _ f _ => .one i (f (finiteEntryBits 3 p))
  | .two i j h _ _ f _ => .two i j h (f (finiteEntryBits 4 p))

def replyArity : GateResponse N → ℕ
  | .one .. => 3
  | .two .. => 4

def replyData (p : ℕ) (r : GateResponse N) :
    FiniteEntryMat (replyArity r) (finiteEntryBits (replyArity r) p) :=
  match r with
  | .one _ U => ctrl1DyadicMat (finiteEntryBits 3 p) (ctrl1DyadicMat (finiteEntryBits 3 p) U)
  | .two _ _ _ U => ctrl1DyadicMat (finiteEntryBits 4 p) (ctrl1DyadicMat (finiteEntryBits 4 p) U)

def assemblyVolume (p : ℕ) := 65536 * (p+1)
def assemblyCap (p : ℕ) := 8192 * (assemblyVolume p + 16)^3

def replyBits (p : ℕ) (r : GateResponse N) :=
  assemblyCap p + tracedBits (replyArity r) p (replyData p r)

def replyCertified (p : ℕ) (r : GateResponse N) :=
  Certified (replyArity r) p (replyData p r)

private lemma fit_of_decoded {q b : ℕ} {V : DyadicMat q} {U : Matrix (QubitVec q) (QubitVec q) ℂ}
    (hu : U ∈ Matrix.unitaryGroup _ ℂ)
    (h : ∀ x y, ‖decodeDyadicMat b V x y - U x y‖ ≤ (2 : ℝ)^(-(b:ℝ))) :
    MFit (b+2) V := by
  rw [← decodeFiniteMat_eq_decodeDyadicMat] at h
  exact MFit.of_unitary hu h

theorem gateReply_fit (p : ℕ) (g : LocalGate N) :
    MFit (finiteEntryBits (replyArity (gateReply p g)) p + 2) (replyData p (gateReply p g)) := by
  cases g with
  | one i U hU f hf =>
    exact fit_of_decoded (ctrl1Mat_mem_unitary (ctrl1Mat_mem_unitary hU))
      (decodeDyadicMat_ctrl1_err (by positivity) (decodeDyadicMat_ctrl1_err (by positivity)
        (hf (finiteEntryBits 3 p))))
  | two i j h U hU f hf =>
    exact fit_of_decoded (ctrl1Mat_mem_unitary (ctrl1Mat_mem_unitary hU))
      (decodeDyadicMat_ctrl1_err (by positivity) (decodeDyadicMat_ctrl1_err (by positivity)
        (hf (finiteEntryBits 4 p))))

theorem gateReply_certified (hp : 1 ≤ p) (g : LocalGate N) :
    replyCertified p (gateReply p g) :=
  certify hp (gateReply_fit p g)

lemma replySteps_ge (p : ℕ) (r : GateResponse N) : p ≤ r.steps p := by
  have h (q : ℕ) (hq : 1 ≤ q) (U : DyadicMat q) :
      p ≤ unconditionalFiniteSynthSpec.synthSteps q p U := steps_ge_p (p := p) hq U
  cases r <;> rw [GateResponse.steps] <;> apply h <;> decide

def selectReplies (p : ℕ) (C : Fin M → LocalGateCircuitDesc a n S) :=
  (List.finRange M).flatMap fun i => (C i).gates.map (gateReply p)

def selectExtra (p : ℕ) (C : Fin M → LocalGateCircuitDesc a n S) : ℕ :=
  ((selectReplies p C).map (replyBits p)).sum

lemma selectReplies_certified (hp : 1 ≤ p) (C : Fin M → LocalGateCircuitDesc a n S)
    (r) (hr : r ∈ selectReplies p C) : replyCertified p r := by
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hr
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp hi
  exact gateReply_certified hp g

lemma selectReplies_steps (p : ℕ) (C : Fin M → LocalGateCircuitDesc a n S) :
    ((selectReplies p C).map (GateResponse.steps p)).sum =
      ctrlSelectCircuitSteps unconditionalFiniteSynthSpec p C := by
  have he : GateResponse.steps p ∘ (gateReply (N := a+n) p) =
      compiledCtrl2LocalGateSteps unconditionalFiniteSynthSpec p := by
    funext g
    cases g <;> rfl
  unfold selectReplies ctrlSelectCircuitSteps
  induction List.finRange M with
  | nil => rfl
  | cons i xs ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_map,he]
    rfl

theorem selectExtra_le : ∃ A d : ℕ, ∀ {M a n S p T : ℕ} (C : Fin M → LocalGateCircuitDesc a n S),
    1 ≤ p → skSramOverhead * ctrlSelectCircuitSteps unconditionalFiniteSynthSpec p C ≤ T →
    selectExtra p C ≤ skSramOverhead * ctrlSelectCircuitSteps unconditionalFiniteSynthSpec p C *
      (A * (T+1)^d) := by
  obtain ⟨A,d,h⟩ := bitCap_uniform 4
  refine ⟨8192 * (65536 + 16)^3 + A,3+d,?_⟩
  intro M a n S p T C hp hT
  have hs := (selectReplies_steps p C).le.trans
    (Nat.le_mul_of_pos_left _ (show 0 < skSramOverhead by decide))
  have hl (xs : List (GateResponse (a+n))) :
      xs.length * p ≤ (xs.map (GateResponse.steps p)).sum := by
    induction xs with
    | nil => simp
    | cons r rs ih =>
      rw [List.length_cons,Nat.succ_mul,Nat.add_comm,List.map_cons,List.sum_cons]
      exact Nat.add_le_add (replySteps_ge _ _) ih
  have ht := (hl _).trans hs
  have hn := (Nat.le_mul_of_pos_right _ hp).trans ht
  refine (GateMachine.sum_le_count _ _ _ ?_).trans (Nat.mul_le_mul_right _ hn)
  intro r hr
  have hpT := (Nat.le_mul_of_pos_left p (List.length_pos_of_mem hr)).trans (ht.trans hT)
  have hq : replyArity r ≤ 4 := by cases r <;> simp [replyArity]
  rw [add_mul]
  have ha : assemblyCap p ≤ 8192 * (65536 + 16)^3 * (p+1)^(1*3) :=
    bound_cubic (A := 65536) (d := 1) (by rw [pow_one]; exact le_rfl)
  have hm (e f : ℕ) (h : e ≤ f) : (p+1)^e ≤ (T+1)^f :=
    (Nat.pow_le_pow_left (Nat.succ_le_succ hpT) _).trans (Nat.pow_le_pow_right (by omega) h)
  exact Nat.add_le_add (ha.trans (Nat.mul_le_mul_left _ (hm _ _ (by omega))))
    ((selectReplies_certified hp C r hr).charged.trans ((h _ _ hq).trans
      (Nat.mul_le_mul_left _ (hm _ _ (by omega)))))

end
end WUP.GeneralTomography.SynthesisWork
