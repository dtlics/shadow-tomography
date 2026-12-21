import WUP.FermionicPool.Table3TournamentRow1

/-! # Controller witnesses for the complete selection tree

The finite sign routers, signed-record circuits, and coin-free RAM programs
in the tournament history compose by controller bind. Their erasure is the
same costed protocol, preserving all transcript-wise bounds exactly.
-/

namespace WUP.FermionicPool
open WUP.Foundations CostedBatchProtocol
open scoped Classical
noncomputable section
variable {n B : ℕ} {isOcc : Fin n → Bool}

namespace Tournament

variable {A X : Type}

def Runs (P : CostedBatchProtocol (QubitVec n) A B) : Prop :=
  ∃ Q : Table3Controller n B A, Q.erase = P

lemma Runs.halt (a : A) : Runs (n := n) (B := B) (.halt a 0 0) :=
  ⟨.bits (.pure a),rfl⟩

lemma Runs.bind {P : CostedBatchProtocol (QubitVec n) A B}
    {K : A → CostedBatchProtocol (QubitVec n) X B}
    (h : Runs P) (hk : ∀ a, Runs (K a)) : Runs (costedBind P K) := by
  obtain ⟨Q,rfl⟩ := h
  unfold Runs at hk
  choose L hL using hk
  exact ⟨.bind Q L,congrArg (costedBind Q.erase) (funext hL)⟩

lemma Runs.wire {P : CostedBatchProtocol (QubitVec n) A B}
    (h : Runs P) (f : A → X) : Runs (costedMap f 0 0 P) :=
  h.bind (fun a => .halt (f a))

lemma Runs.compute {P : CostedBatchProtocol (QubitVec n) A B}
    (h : Runs P) (f : A → BitComp X) : Runs (appendBitComputation P f) :=
  h.bind (fun a => ⟨.bits (f a),rfl⟩)

lemma Runs.finish {R M W : ℕ} {P : CostedBatchProtocol (QubitVec n) A B}
    (h : Runs P) {q : SRamProg R M W} (hq : sramMaxCoins q = 0)
    (init : A → SRamState R M W) (decode : SRamState R M W → X) :
    Runs (finishDecision P q init decode) :=
  h.bind (fun a => ⟨.bind (.ram q hq (init a)) (fun t => .bits (.pure (decode t))),rfl⟩)

lemma Runs.seq {k : ℕ} {Ps : Fin k → CostedBatchProtocol (QubitVec n) A B}
    (h : ∀ i, Runs (Ps i)) : Runs (costedSeq k Ps) := by
  induction k with
  | zero => rw [costedSeq]; exact .halt _
  | succ k ih =>
    rw [costedSeq]
    exact (ih (fun i => h i.castSucc)).bind (fun _ => (h (Fin.last k)).wire _)

variable {hn : 1 ≤ n} {H : FermionicObjective n} {I : Finset (Fin (2*n))}
    {C₀ C : Pool isOcc} {ε δ : ℝ} {r : ℕ}

lemma Stage.runs {P : CostedBatchProtocol (QubitVec n) (Pool isOcc) 1}
    (h : Stage hn H I C₀ C ε δ r P) : Runs P := by
  unfold Stage at h
  split_ifs at h
  · obtain ⟨Q,q,_,hq,_,_,rfl⟩ := h
    exact ((show Runs Q.erase from ⟨Q,rfl⟩).compute _).finish hq id _
  · subst P; exact .halt _

lemma History.runs {P : CostedBatchProtocol (QubitVec n) (Pool isOcc) 1}
    (h : History hn H I C₀ ε δ r P) : Runs P := by
  induction h with
  | start => exact .halt _
  | next _ _ hk ih => exact ih.bind (fun c => (hk c).runs)

lemma WinnerHistory.runs {P : WinnerTree isOcc} (h : WinnerHistory hn H I C ε δ P) :
    Runs P := by
  unfold WinnerHistory at h
  split_ifs at h
  · obtain ⟨Q,hQ,rfl⟩ := h
    exact hQ.runs.wire _
  · obtain ⟨c,rfl⟩ := h
    exact .halt _

lemma Row1History.runs {P : WinnerTree isOcc} (h : Row1History hn H ε δ P) : Runs P := by
  obtain ⟨index,Ps,K,_,hp,hk,rfl⟩ := h
  exact (Runs.seq (fun j => (hp j).runs)).bind (fun w => (hk w).runs)

end Tournament
open Tournament

theorem realizedTournament_controller (hn : 1 ≤ n) (H : FermionicObjective n)
    (hl : 0 < H.lambdaH) (I : Finset (Fin (2*n))) (C₀ : Pool isOcc)
    (hne : C₀.Nonempty) (hi : ∀ c ∈ C₀, c.majoranaIndices ⊆ I)
    {ε δ : ℝ} (hε : 0 < ε) (hd : 0 < δ) (hd' : δ < 1) :
    let r := Nat.clog 2 C₀.card
    ∃ P : Table3Controller n 1 (ExcitationCandidate n isOcc),
      Rows12Spec P.erase
        (8 * 10 ^ 11 * Real.sqrt ((n : ℝ) * C₀.card) * paperLog (1/δ) *
          ∑ i ∈ I, (H.commonWeight i / ε)^2)
        (∑ b ∈ Finset.range r, (workCap H I C₀.card ε δ b : ℝ)) δ
        (fun ρ out => out ∈ C₀ ∧ ∀ c ∈ C₀, |c.grad H ρ| ≤ |out.grad H ρ| + ε/2) := by
  intro r
  obtain ⟨Q,hQ,h⟩ := realizedTournament_exists hn H hl I C₀ hne hi hε hd hd'
  obtain ⟨P,hP⟩ := hQ.runs.wire (winner hne.choose)
  exact ⟨P,by rw [hP]; exact h⟩

theorem realizedRow1Selection_controller {n : ℕ} (hn : 2 ≤ n) {isOcc : Fin n → Bool}
    (hne : (Finset.univ : Finset (ExcitationCandidate n isOcc)).Nonempty)
    (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ P : Table3Controller n 1 (ExcitationCandidate n isOcc),
      Rows12Spec P.erase (2 * 10 ^ 14 * (n : ℝ) ^ 2 * (H.lambdaH / ε) ^ 2 * paperLog (1 / δ))
        (row1Work H ε δ) δ (fun ρ out => ∀ c : ExcitationCandidate n isOcc,
          |c.grad H ρ| ≤ |out.grad H ρ| + ε) := by
  obtain ⟨Q,hQ,h⟩ := realizedRow1Selection_history hn hne H hlam hε hδ0 hδ1
  obtain ⟨P,rfl⟩ := hQ.runs
  exact ⟨P,h⟩

end
end WUP.FermionicPool

