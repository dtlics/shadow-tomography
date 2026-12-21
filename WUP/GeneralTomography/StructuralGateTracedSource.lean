import WUP.GeneralTomography.StructuralGateTraced

namespace WUP.GeneralTomography.SynthesisWork
open WUP.Foundations WUP.BlockEncoding WUP.Foundations.SKTrace
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
variable {N M a n S L p : ℕ} {P : GateMachine}

/- The two tests and diagonal fallback are fused, so the compiler writes
only the final matrix. Each cell charges for testing control bits, checking
equality and routing the tail (at most four wires), forming the shifted
identity entry, and reading and writing both signed components. -/
private def cell {q : ℕ} (p : ℕ) (V : DyadicMat q) (x y : QubitVec q) : Calc FPC :=
  let z := V x y
  Calc.atom (SynthComp.pure z) (32 + finiteEntryBits q p + 2*z.1.natAbs.size + 2*z.2.natAbs.size)

private def row {q : ℕ} (p : ℕ) (V : DyadicMat q) (x : QubitVec q) :
    Calc (QubitVec q → FPC) :=
  ⟨SynthComp.pure (fun y => (cell p V x y).raw.val),
    Calc.scan (List.ofFn (finQubitEquiv q)) (cell p V x)⟩

def assemble {q : ℕ} (p : ℕ) (V : DyadicMat q) : Calc (DyadicMat q) :=
  ⟨SynthComp.pure (Matrix.of fun x => (row p V x).raw.val),
    Calc.scan (List.ofFn (finQubitEquiv q)) (row p V)⟩

lemma assemble_le {q : ℕ} (hp : 1 ≤ p) (hq : q ≤ 4) {V : DyadicMat q}
    (hv : MFit (finiteEntryBits q p + 2) V) :
    (assemble p V).price ≤ assemblyVolume p := by
  have hc (x y : QubitVec q) : (cell p V x y).price ≤ 256 * (p+1) := by
    have hr := Nat.size_le.mpr (hv x y).1
    have hi := Nat.size_le.mpr (hv x y).2
    simp only [cell, Calc.atom_price, finiteEntryBits] at *
    omega
  have hn : 2^q ≤ 16 := Nat.pow_le_pow_right (by decide) hq
  have hr (x : QubitVec q) : (row p V x).price ≤ 16 * (256 * (p+1)) := by
    have h := Calc.scan_bound (List.ofFn (finQubitEquiv q)) (cell p V x) (hc x)
    rw [List.length_ofFn] at h
    exact h.trans (Nat.mul_le_mul_right _ hn)
  have h := Calc.scan_bound (List.ofFn (finQubitEquiv q)) (row p V) hr
  rw [List.length_ofFn] at h
  exact h.trans ((Nat.mul_le_mul_right _ hn).trans (by unfold assemblyVolume; omega))


def sourceReplies (P : GateMachine) (p : ℕ) (c : Fin M → SourceCircuit a n S) :=
  (List.finRange M).flatMap fun i => ((c i).read P p).gates

lemma sourceReplies_eq {c : Fin M → SourceCircuit a n S} {C : Fin M → LocalGateCircuitDesc a n S}
    (h : ∀ i, (c i).Supplies P L (C i)) (p : ℕ) :
    sourceReplies P p c = selectReplies p C := by
  refine congrArg₂ List.flatMap ?_ rfl
  funext i
  have hi := h i
  unfold SourceCircuit.Supplies at hi
  simp only [SourceCircuit.read]
  generalize (c i).gates = xs, (C i).gates = ys at hi ⊢
  induction hi with
  | nil => rfl
  | cons hg _ ih =>
    rw [List.map_cons,List.map_cons,ih]
    cases hg <;> rfl

def actualReplyBits (p : ℕ) (r : GateResponse N) :=
  (assemble p (replyData p r)).bitWork (assemblyVolume p) +
    tracedBits (replyArity r) p (replyData p r)

theorem supplied_run {c : Fin M → SourceCircuit a n S} {C : Fin M → LocalGateCircuitDesc a n S}
    (h : ∀ i, (c i).Supplies P L (C i)) (hp : 1 ≤ p)
    (r) (hr : r ∈ sourceReplies P p c) :
    (assemble p (replyData p r)).raw.val = replyData p r ∧
    Executed (assemblyVolume p) (assemble p (replyData p r)) ∧
    replyCertified p r ∧ actualReplyBits p r ≤ replyBits p r := by
  rw [sourceReplies_eq h] at hr
  have hs := selectReplies_certified hp C r hr
  have hq : replyArity r ≤ 4 := by cases r <;> simp [replyArity]
  have hv : MFit (finiteEntryBits (replyArity r) p + 2) (replyData p r) := by
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hr
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hi
    exact gateReply_fit p g
  have hx := Calc.execute (assemble_le hp hq hv)
  exact ⟨rfl,hx,hs,Nat.add_le_add hx.bill le_rfl⟩

private lemma bill_mono {α : Type} (xs : List α) (f g : α → ℕ)
    (h : ∀ r ∈ xs, f r ≤ g r) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons r xs ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    exact Nat.add_le_add (h r (by simp)) (ih fun t ht => h t (List.mem_cons_of_mem _ ht))

theorem supplied_total {c : Fin M → SourceCircuit a n S} {C : Fin M → LocalGateCircuitDesc a n S}
    (h : ∀ i, (c i).Supplies P L (C i)) (hp : 1 ≤ p) :
    ((sourceReplies P p c).map (actualReplyBits p)).sum ≤ selectExtra p C := by
  unfold selectExtra
  rw [← sourceReplies_eq h]
  exact bill_mono _ (actualReplyBits p) (replyBits p) fun r hr => (supplied_run h hp r hr).2.2.2

/-- The very word routed by the cache is the trace output on the assembled payload. -/
lemma reply_word (p : ℕ) (r : GateResponse N) :
    (tFiniteSynthComp (replyArity r) p (assemble p (replyData p r)).raw.val).raw.val =
      unconditionalFiniteSynthSpec.synth (replyArity r) p (replyData p r) := by
  rw [tFiniteSynthComp_raw]
  rfl

private lemma sum_occurrences {α : Type} (xs : List α) (f : α → ℕ) :
    (xs.map f).sum = ∑ i : Fin xs.length, f (xs.get i) := by
  have h := Fin.sum_ofFn (fun i : Fin xs.length => f (xs.get i))
  rw [← h]
  exact congrArg List.sum (by rw [← Function.comp_def, ← List.map_ofFn, List.ofFn_get])

def sourceAssembly (P : GateMachine) (p : ℕ) (c : Fin M → SourceCircuit a n S) :=
  (sourceReplies P p c).length * assemblyCap p

theorem source_upgrade : ∃ A d : ℕ, ∀ {M a n S L p : ℕ} {P : GateMachine}
    {c : Fin M → SourceCircuit a n S} {C : Fin M → LocalGateCircuitDesc a n S},
    (∀ i, (c i).Supplies P L (C i)) → 1 ≤ p → ∀ u : ℕ,
    u + ctrlSelectCircuitSteps unconditionalFiniteSynthSpec p C +
      ((sourceReplies P p c).map (actualReplyBits p)).sum ≤
    A * (u + sourceAssembly P p c + ctrlSelectCircuitSteps unconditionalFiniteSynthSpec p C + 1)^d := by
  obtain ⟨A,d,H⟩ := upgrade_budget 4
  refine ⟨A,d,?_⟩
  intro M a n S L p P c C h hp u
  rw [← selectReplies_steps, ← sourceReplies_eq h, sum_occurrences, sum_occurrences]
  let xs := sourceReplies P p c
  have hq (i : Fin xs.length) : replyArity (xs.get i) ≤ 4 := by
    cases xs.get i <;> simp [replyArity]
  have hx := H Finset.univ (fun i => replyArity (xs.get i)) (fun _ => p)
    (fun i => (xs.get i).steps p) (u + sourceAssembly P p c) (fun i _ => hq i) (fun _ _ => hp)
    (fun i _ => replySteps_ge p (xs.get i))
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    (supplied_run h hp (xs.get i) (List.get_mem xs i)).2.2.2)
  simp only [replyBits,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul] at hsum
  refine le_trans ?_ hx
  refine (Nat.add_le_add_left hsum _).trans ?_
  unfold sourceAssembly
  dsimp only [xs]
  rw [← Nat.add_assoc, Nat.add_right_comm u]
  exact Nat.add_le_add_left (Finset.sum_le_sum (fun i _ =>
    (supplied_run h hp (xs.get i) (List.get_mem xs i)).2.2.1.charged)) _

end
end WUP.GeneralTomography.SynthesisWork
