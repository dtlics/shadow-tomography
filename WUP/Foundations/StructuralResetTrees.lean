import WUP.Foundations.StructuralResetModel

/-! Finite adaptive measurement trees for fresh shots. The depth parameter counts
all measurement bits, including discarded work wires, and all random bits. -/
noncomputable section

namespace WUP.Foundations
open AdaptiveBatchProtocol

inductive ResetFreshTree (n B : ℕ) (Out : Type) where
  | halt (x : Out)
  | measure (s : RealizedQuantumStep n B) (next : QubitVec s.stepLiveQubits → ResetFreshTree n B Out)
  | reset (s : RealizedResetStep n B) (next : QubitVec s.stepBits → ResetFreshTree n B Out)
  | coin (q : ℕ) (next : BitWord (q + 1) → ResetFreshTree n B Out)

namespace ResetFreshTree
variable {n B : ℕ} {Out : Type}

def law [Fintype Out] [DecidableEq Out] :
    ResetFreshTree n B Out → MState (QubitVec n) → ProbDistribution Out
  | .halt x, _ => ProbDistribution.constant x
  | .measure s next, ρ =>
      probMap Prod.snd (probBind (s.stepPOVM.measure (ρ ⊗ᴹ^ s.k)) (fun y => law (next y) ρ))
  | .reset s next, ρ =>
      probMap Prod.snd (probBind (s.stepPOVM.measure (ρ ⊗ᴹ^ s.k)) (fun y => law (next y) ρ))
  | .coin q next, ρ =>
      probMap Prod.snd (probBind (ramUnifBitWordDist (q+1)) (fun y => law (next y) ρ))

def Bounds : ResetFreshTree n B Out → ℕ → ℕ → ℕ → ℕ → Prop
  | .halt _, _, _, _, _ => True
  | .measure s next, C, G, Q, D =>
      s.k ≤ C ∧ s.stepGateCount ≤ G ∧ s.stepLiveQubits ≤ Q ∧ s.stepLiveQubits ≤ D ∧
        ∀ y, Bounds (next y) (C - s.k) (G - s.stepGateCount) Q (D - s.stepLiveQubits)
  | .reset s next, C, G, Q, D =>
      s.k ≤ C ∧ s.stepGateCount ≤ G ∧ s.stepLiveQubits ≤ Q ∧ s.stepBits + s.stepBitOps ≤ D ∧
        ∀ y, Bounds (next y) (C - s.k) (G - s.stepGateCount) Q (D - (s.stepBits + s.stepBitOps))
  | .coin q next, C, G, Q, D =>
      q + 1 ≤ D ∧ ∀ y, Bounds (next y) C G Q (D - (q + 1))


def expect : ResetFreshTree n B Out → MState (QubitVec n) → (Out → ℝ) → ℝ
  | .halt x, _, f => f x
  | .measure s next, ρ, f =>
      probExpect (s.stepPOVM.measure (ρ ⊗ᴹ^ s.k)) (fun y => expect (next y) ρ f)
  | .reset s next, ρ, f =>
      probExpect (s.stepPOVM.measure (ρ ⊗ᴹ^ s.k)) (fun y => expect (next y) ρ f)
  | .coin q next, ρ, f =>
      probExpect (ramUnifBitWordDist (q+1)) (fun y => expect (next y) ρ f)

theorem probExpect_law [Fintype Out] [DecidableEq Out] (T : ResetFreshTree n B Out)
    (ρ : MState (QubitVec n)) (f : Out → ℝ) : probExpect (T.law ρ) f = T.expect ρ f := by
  induction T with
  | halt x =>
    simp only [law, expect, probExpect]
    rw [Finset.sum_eq_single x]
    · simp [ProbDistribution.constant]
    · intro y _ hy
      simp [ProbDistribution.constant, Ne.symm hy]
    · simp
  | measure s next ih | reset s next ih | coin s next ih =>
    simp only [law, expect, probExpect_map, probExpect_bind]
    exact congrArg _ (funext ih)

variable {Y : Type} {C G Q D C' G' Q' D' : ℕ}

def bind : ResetFreshTree n B Out → (Out → ResetFreshTree n B Y) → ResetFreshTree n B Y
  | .halt x, F => F x
  | .measure s next, F => .measure s (fun y => bind (next y) F)
  | .reset s next, F => .reset s (fun y => bind (next y) F)
  | .coin q next, F => .coin q (fun y => bind (next y) F)

theorem expect_bind (T : ResetFreshTree n B Out) (F : Out → ResetFreshTree n B Y)
    (ρ : MState (QubitVec n)) (f : Y → ℝ) :
    (T.bind F).expect ρ f = T.expect ρ (fun x => (F x).expect ρ f) := by
  induction T with
  | halt x => simp [bind, expect]
  | measure s next ih | reset s next ih | coin s next ih =>
    simp only [bind, expect]
    exact congrArg _ (funext ih)

theorem Bounds.mono {T : ResetFreshTree n B Out} (h : T.Bounds C G Q D)
    (hc : C ≤ C') (hg : G ≤ G') (hq : Q ≤ Q') (hd : D ≤ D') :
    T.Bounds C' G' Q' D' := by
  induction T generalizing C G D C' G' D' with
  | halt x => simp [Bounds]
  | measure s next ih | reset s next ih =>
    rw [Bounds] at h ⊢
    obtain ⟨a,b,c,d,e⟩ := h
    exact ⟨a.trans hc,b.trans hg,c.trans hq,d.trans hd,fun y =>
      ih y (e y) (Nat.sub_le_sub_right hc _) (Nat.sub_le_sub_right hg _) (Nat.sub_le_sub_right hd _)⟩
  | coin q next ih =>
    rw [Bounds] at h ⊢
    exact ⟨h.1.trans hd,fun y => ih y (h.2 y) hc hg (Nat.sub_le_sub_right hd _)⟩

theorem Bounds.bind {T : ResetFreshTree n B Out} {F : Out → ResetFreshTree n B Y}
    (h : T.Bounds C G Q D) (hf : ∀ x, (F x).Bounds C' G' Q D') :
    (T.bind F).Bounds (C+C') (G+G') Q (D+D') := by
  induction T generalizing C G D with
  | halt x =>
    rw [ResetFreshTree.bind]
    exact (hf x).mono (by omega) (by omega) le_rfl (by omega)
  | measure s next ih | reset s next ih =>
    rw [Bounds] at h
    rw [ResetFreshTree.bind, Bounds]
    obtain ⟨a,b,c,d,e⟩ := h
    refine ⟨by omega,by omega,c,by omega,fun y => ?_⟩
    exact (ih y (e y)).mono (by omega) (by omega) le_rfl (by omega)
  | coin q next ih =>
    rw [Bounds] at h
    rw [ResetFreshTree.bind, Bounds]
    refine ⟨by omega,fun y => ?_⟩
    exact (ih y (h.2 y)).mono le_rfl le_rfl le_rfl (by omega)

end ResetFreshTree

variable {n B : ℕ} {Out : Type}

def ResetTreeCert (P : AdaptiveBatchProtocol (QubitVec n) Out B) (C G Q D : ℕ) : Prop :=
  ∃ T : ResetFreshTree n B Out, T.Bounds C G Q D ∧ ∀ ρ f,
    T.expect ρ f = probExpect (P.transcriptLaw (iidSupply ρ)) (fun τ => f (transcriptOut τ))

namespace ResetTreeCert
variable {P : AdaptiveBatchProtocol (QubitVec n) Out B} {C G Q D C' G' Q' D' : ℕ}

theorem mono (h : ResetTreeCert P C G Q D)
    (hc : C ≤ C') (hg : G ≤ G') (hq : Q ≤ Q') (hd : D ≤ D') :
    ResetTreeCert P C' G' Q' D' := by
  obtain ⟨T,b,e⟩ := h
  exact ⟨T,b.mono hc hg hq hd,e⟩

theorem halt (x : Out) : ResetTreeCert (n := n) (B := B) (.halt x) C G Q D := by
  refine ⟨.halt x, by simp [ResetFreshTree.Bounds], fun ρ f => ?_⟩
  simp [ResetFreshTree.expect, transcriptLaw, transcriptOut, probExpect_const]

end ResetTreeCert
end WUP.Foundations



