import WUP.GeneralTomography.StructuralGateBuffer
import WUP.GeneralTomography.StructuralFreshH5Bind

noncomputable section
namespace WUP.GeneralTomography.FreshTree
open WUP.Foundations GateBuffer RealizedProtocol

variable {n B : ℕ} {Out : Type}

/-- Every nonempty measurement can be loaded and dispatched on demand.
A zero-width outcome is unique, so its continuation is deterministic. -/
def Buffered (G Q : ℕ) : FreshTree n B Out → ℕ → Prop
  | .halt _, _ => True
  | .coin _ f, costCap => ∀ x, Buffered G Q (f x) costCap
  | .measure s f, costCap =>
    let r := compiled s G Q 1
    if s.stepLiveQubits = 0 then
      Subsingleton (QubitVec s.stepLiveQubits) ∧ ∀ x, Buffered G Q (f x) costCap
    else
      r.worstCopies = s.k ∧ r.worstGates = s.stepGateCount ∧
      r.worstPeakQubits ≤ s.stepLiveQubits ∧ r.worstBitOps ≤ costCap ∧
      (∀ st (k : (Fin Q → Fin (2^width G Q)) → CostedBatchProtocol (QubitVec n) Out B),
        let k' := fun u : SRamState 3 (cells G Q) (width G Q) =>
          k (fun i => u.readMemNat (G+i.val))
        (r.toCostedK st k').toProtocol =
          ((qMeasureStatic s G .halt).toCostedK st k').toProtocol) ∧
      ∀ x, Buffered G Q (f x) (costCap - r.worstBitOps)

theorem buffered {G Q : ℕ} {T : FreshTree n B Out} {C g D : ℕ} (h : T.Bounds C g Q D)
    (hg : g ≤ G) (cap : ℕ) (hc : D * cost G Q 1 ≤ cap) : T.Buffered G Q cap := by
  induction T generalizing C g D cap with
  | halt => trivial
  | coin q f ih =>
    rw [Bounds] at h
    rw [Buffered]
    exact fun x => ih x (h.2 x) hg cap ((Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans hc)
  | measure s f ih =>
    rw [Bounds] at h
    obtain ⟨_,hsg,hsq,hsd,hf⟩ := h
    have hi := fun x => ih x (hf x) ((Nat.sub_le _ _).trans hg)
    rw [Buffered]
    dsimp only
    split
    · next hz =>
      refine ⟨?_,fun x => hi x cap ((Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans hc)⟩
      rw [hz]
      infer_instance
    · next hp =>
      obtain ⟨a,b,c,d⟩ := compiled_cost s (hsg.trans hg) hsq 1
      have hs : (D - s.stepLiveQubits) * cost G Q 1 + cost G Q 1 ≤ cap := by
        rw [← Nat.succ_mul]
        exact (Nat.mul_le_mul_right _ (by omega)).trans hc
      exact ⟨a.trans (one_mul _),b.trans (one_mul _),c,by omega,
        compiled_shot s (hsg.trans hg) hsq,fun x => hi x _ (by omega)⟩

end WUP.GeneralTomography.FreshTree
