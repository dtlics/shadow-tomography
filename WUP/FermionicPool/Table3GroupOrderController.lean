import WUP.FermionicPool.Table3GroupOrderMask
import WUP.FermionicPool.Table3GroupOrderSeq

/-! Combine mask traversal and joint measurement symmetry. Read every result
back to the fixed support bank, zeroing unused wires. The statistical labels
from equivFinOfCardEq disappear before further classical computation. -/
noncomputable section
namespace WUP.FermionicPool.GroupOrder
open WUP.Foundations LinkTable 
set_option maxHeartbeats 1200000
variable {n N k : ℕ}

theorem orderCost_le (n : ℕ) :
    packCost n ((2*n)^3) + readCost ((2*n)^3) ≤ 32*(2*n+1)^10 := by
  unfold packCost readCost bitCost pickCost
  linarith only [Nat.zero_le n, Nat.zero_le (n^2), Nat.zero_le (n^3), Nat.zero_le (n^4),
    Nat.zero_le (n^5), Nat.zero_le (n^6), Nat.zero_le (n^7), Nat.zero_le (n^8),
    Nat.zero_le (n^9), Nat.zero_le (n^10)]

variable (H : FermionicObjective n) (i : Fin (2*n)) (hi : 0 < H.commonWeight i)
    (S T : Finset (Edge n)) (signal : ↥T → Bool)
    (hs : S ⊆ T) (he : ∀ e : ↥T, signal e = true ↔ e.val ∈ S)
    (bound : T.card ≤ N)

def unpack (bound : T.card ≤ N) (x : Outcome H k) : BitComp (H.ι × (↥T → Bool)) :=
  let a := (Fintype.equivFin (H.ι × (Fin k → Bool))).symm x
  let e := traversal T
  (BitComp.mapFin T.card fun j => read T signal bound a.2 (e j).val).map
    fun b => (a.1, b ∘ e.symm)

def ideal (x : Outcome H S.card) : H.ι × (↥T → Bool) :=
  let a := (Fintype.equivFin (H.ι × (Fin S.card → Bool))).symm x
  (a.1, fun e => if h : e.val ∈ S then a.2 ((book S).symm ⟨e.val,h⟩) else false)

include hs he in
theorem unpack_val (bound : T.card ≤ N) (x : Outcome H S.card) :
    (unpack H T signal bound x).val = ideal H S T (relabel H (slots S) x) := by
  simp only [unpack,BitComp.map_val,ideal,decode_relabel]
  congr 1
  funext e
  simp only [Function.comp_apply,BitComp.mapFin_val,Equiv.apply_symm_apply]
  split_ifs with h
  · rw [slot_inverse]
    exact read_val S T signal hs he bound _ ⟨_,h⟩
  · have hh : ¬ active T signal e.val := by simp [active,he,h]
    simp [read, ← Bool.not_eq_true, GroupRouting.anyGate_spec, BitComp.bind_val,
      bAnd,Tournament.Freq.Test.spec,Tournament.Decode.pick,hh]

include hs in
theorem unpack_steps (bound : T.card ≤ N) (x : Outcome H S.card) :
    (unpack H T signal bound x).steps ≤ readCost N := by
  unfold unpack
  rw [BitComp.map_steps]
  exact (BitComp.mapFin_steps_le _ _ _ (fun _ => read_steps _ _ _ _ _)).trans
    (Nat.mul_le_mul bound (Nat.mul_le_mul_right _ ((Finset.card_le_card hs).trans bound)))

theorem pack_singletons (hS : S ⊆ singletonsAt n i)
    (m : ↥(singletonsAt n i) → Bool) (hm : ∀ e, m e = true ↔ e.val ∈ S) :
    (pack i (singletonsAt n i) m (card_singletonsAt_le n i)).val =
      ⟨S.card,fun r => (traversal S r).val⟩ := by
  rw [pack_val i S _ m hS hm]
  congr 1
  funext r
  have h := hS (traversal S r).property
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
  exact Finset.insert_eq_of_mem (by rw [← hj]; simp)

/-- For singleton masks, the shot list is traversed in physical order. Return
values can be consumed by any continuation on the active labels. -/
theorem singleton_law {B : ℕ} {X : Type}
    (s : AdaptiveBatchProtocol.BatchSupply (QubitVec n) B)
    (P : Edge n → AdaptiveBatchProtocol (QubitVec n) X B)
    (f : (↥S → X) → ℝ) :
    let A := protocolSeqFin (fun j => P (traversal S j).val)
    let L := protocolSeqFin (fun j => P (book S j).val)
    probExpect (A.transcriptLaw s) (fun t => f (AdaptiveBatchProtocol.transcriptOut t ∘ (traversal S).symm)) =
      probExpect (L.transcriptLaw s) (fun t => f (AdaptiveBatchProtocol.transcriptOut t ∘ (book S).symm)) := by
  let G := fun j => P (book S j).val
  have h : G ∘ slots S = fun j => P (traversal S j).val := by
    funext j
    simp [G,slots]
  have h' := seq_perm s G (slots S) (fun z => f (z ∘ (book S).symm))
  rw [h] at h'
  simpa only [Function.comp_def,slot_inverse,G] using h'

end WUP.FermionicPool.GroupOrder
end
