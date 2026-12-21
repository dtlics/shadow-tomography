import WUP.FermionicPool.Table3AdaptiveController

/-! # Deterministic controller prefixes for generating adaptive measurement plans -/
namespace WUP.FermionicPool.Tournament
open WUP.Foundations CostedBatchProtocol
noncomputable section

variable {n c d : ℕ} {A X : Type} {x : A} {y : X} {P : Table3Controller n 1 A}

def Plan (P : Table3Controller n 1 A) (cost : ℕ) (x : A) :=
  ∃ b, b ≤ cost ∧ P.erase = .halt x b 0

lemma Plan.ram {R M W : ℕ} (q : SRamProg R M W) (hq : sramMaxCoins q = 0)
    (s : SRamState R M W) : Plan (n := n) (.ram q hq s) (sramWorstBitOps q)
      (sramFinalState q (fun _ => false) s) := by
  obtain ⟨_,_,_,_,_,_,h⟩ := realizedDetRAM_spec n 1 q hq
  exact ⟨_, sramBitOps_le_worst q _ s, h s⟩

lemma Plan.compute (f : BitComp A) : Plan (n := n) (.bits f) f.steps f.val :=
  ⟨_,le_rfl,rfl⟩

lemma Plan.mono (h : Plan P c x) (hc : c ≤ d) : Plan P d x := by
  obtain ⟨b,hb,he⟩ := h
  exact ⟨b,hb.trans hc,he⟩

lemma Plan.bind (h : Plan P c x) {K : A → Table3Controller n 1 X}
    (hk : Plan (K x) d y) : Plan (.bind P K) (c+d) y := by
  obtain ⟨a,ha,he⟩ := h
  obtain ⟨b,hb,hf⟩ := hk
  refine ⟨a+b,Nat.add_le_add ha hb,?_⟩
  simp [Table3Controller.erase, he, costedBind, hf, addEntryCost]

lemma Plan.wire (h : Plan P c x) (f : A → X) :
    Plan (.bind P (fun a => .bits (.pure (f a)))) c (f x) :=
  h.bind (K := fun a => .bits (.pure (f a))) (Plan.compute (.pure _))

def planSeq : {k : ℕ} → (Fin k → Table3Controller n 1 A) →
    Table3Controller n 1 (Fin k → A)
  | 0, _ => .bits (.pure Fin.elim0)
  | k+1, Ps => .bind (Ps 0) fun a => .bind (planSeq (fun i : Fin k => Ps i.succ))
      fun tail => .bits (.pure (Fin.cons (α := fun _ => A) a tail))

lemma Plan.seq {k : ℕ} {Ps : Fin k → Table3Controller n 1 A} {x : Fin k → A}
    (h : ∀ i, Plan (Ps i) c (x i)) : Plan (planSeq Ps) (k*c) x := by
  induction k with
  | zero =>
    rw [planSeq, zero_mul, show x = Fin.elim0 from funext fun i => Fin.elim0 i]
    exact Plan.compute _
  | succ k ih =>
    rw [planSeq, Nat.succ_mul, Nat.add_comm (k*c) c]
    have he : Fin.cons (α := fun _ => A) (x 0) (fun i => x i.succ) = x := by
      funext i; cases i using Fin.cases <;> simp
    have ht := (ih (fun i => h i.succ)).wire (Fin.cons (α := fun _ => A) (x 0))
    rw [he] at ht
    exact (h 0).bind ht

end
end WUP.FermionicPool.Tournament

