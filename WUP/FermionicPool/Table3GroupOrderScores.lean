import WUP.FermionicPool.Table3GroupOrderShot

/-! Signed scoring directly on the ambient support wires returned by
packedShot_exists. The number of hits, repeated supports, repetitions of
one fixed group and empty lists are all allowed. -/
noncomputable section
namespace WUP.FermionicPool.GroupOrder
open WUP.Foundations LinkTable GroupRouting

variable {n N : ℕ} {α : Type} [Fintype α]
  (H : FermionicObjective n) (i : Fin (2*n))
  (T : Finset (Edge n)) (e : ↥T)

/-- Read only the static wire e for each hit. Neither the packed group
order nor the logical index of e is an input to this computation. -/
def scoreBank (raw : α → H.ι × (↥T → Bool)) (h : 2 * Fintype.card α ≤ N) :
    BitComp (EmpiricalScore N) :=
  scoreDep i (supports H) (fun _ => mask (insert i e.val))
    (fun _ => 1) (fun _ => 0)
    (fun a => (encode H (raw a).1, fun _ => (raw a).2 e)) h

lemma scoreBank_steps (raw : α → H.ι × (↥T → Bool)) (h : 2 * Fintype.card α ≤ N) :
    let D := Fintype.card H.ι
    (scoreBank H i T e raw h).steps ≤ 2*Fintype.card α*(2*n*(D*(3*D+2)+8)+8) :=
  scoreDep_steps _ _ _ _ _ _ _

theorem scoreBank_val (S : α → Finset (Edge n))
    (hit : ∀ a, e.val ∈ S a) (out : ∀ a, Outcome H (S a).card)
    (h : 2 * Fintype.card α ≤ N) :
    (scoreBank H i T e (fun a => ideal H (S a) T (out a)) h).val =
      shiftScoreDep H i (fun a => (S a).card) (fun a => logical i (S a))
        (fun a => (book (S a)).symm ⟨e.val,hit a⟩) out h := by
  unfold scoreBank scoreDep shiftScoreDep
  rw [BitComp.map_val]
  congr 1
  funext j
  rw [BitComp.mapFin_val,route_spec]
  simp only [ideal,logical,Equiv.apply_symm_apply,dite_eq_left (hit _)]

theorem scoreBank_unpack (S : α → Finset (Edge n))
    (signal : α → ↥T → Bool) (hs : ∀ a, S a ⊆ T)
    (he : ∀ a x, signal a x = true ↔ x.val ∈ S a)
    (hit : ∀ a, e.val ∈ S a) (out : ∀ a, Outcome H (S a).card)
    (h : 2 * Fintype.card α ≤ N) {M : ℕ} (bound : T.card ≤ M) :
    (scoreBank H i T e (fun a => (unpack H T (signal a) bound (out a)).val) h).val =
      shiftScoreDep H i (fun a => (S a).card) (fun a => physical i (S a))
        (fun a => (traversal (S a)).symm ⟨e.val,hit a⟩) out h := by
  simp only [fun a => unpack_val H (S a) T (signal a) (hs a) (he a) bound (out a)]
  rw [scoreBank_val H i T e S hit,scoreDep_perm]
  simp only [physical_eq,slot_inverse]

end WUP.FermionicPool.GroupOrder
end
