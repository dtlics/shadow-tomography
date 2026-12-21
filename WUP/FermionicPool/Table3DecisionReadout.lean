import WUP.FermionicPool.Table3TopK
import WUP.FermionicPool.Table3Preload

/-! # Reading the finite threshold and tournament decisions

The input order is the exact list used by the paper's `keepTopK`. Sorted
payloads therefore reproduce its choice even on ties. Strict pruning needs
the successor of the integer floor of the threshold in record units.
-/
namespace WUP.FermionicPool
open WUP.Foundations
noncomputable section
variable {α : Type} [DecidableEq α] {W K : ℕ}

def decisionCut (r scale : ℝ) := ⌊r / scale⌋₊ + 1

theorem decisionCut_spec {r scale : ℝ} (hr : 0 ≤ r) (hs : 0 < scale) (m : ℕ) :
    decisionCut r scale ≤ m ↔ r < scale * m := by
  rw [decisionCut, Nat.succ_le_iff, Nat.floor_lt (div_nonneg hr hs.le),
    div_lt_iff₀ hs, mul_comm]

/-- The first slice is the signed, packed input. All other cells may be dirty. -/
def DecisionRecords (S : Finset α) (z : α → ℤ)
    (s : SRamState 11 (3*S.toList.length) W) : Prop :=
  ∀ i : Fin S.toList.length, s.mem ⟨i.val, by omega⟩ = signedRecord W (z (S.toList.get i))

def decisionIndex (s : SRamState 11 (3*K) W) (i : Fin K) : Fin K :=
  let j := (s.mem ⟨K+i.val, by omega⟩).val
  if h : j < K then ⟨j,h⟩ else i

def decisionTop (S : Finset α) (k : ℕ) (s : SRamState 11 (3*S.toList.length) W) : Finset α :=
  (((List.ofFn (decisionIndex s)).map S.toList.get).take k).toFinset

def decisionActive (S : Finset α) (s : SRamState 11 (3*S.toList.length) W) : Finset α :=
  (Finset.univ.filter (fun i : Fin S.toList.length =>
    (s.mem ⟨2*S.toList.length+i.val, by omega⟩).val = 1)).image S.toList.get

def DecisionOutputs (S : Finset α) (z : α → ℤ) (cut : ℕ)
    (t : SRamState 11 (3*S.toList.length) W) : Prop :=
  (∀ i : Fin S.toList.length, (t.mem ⟨2*S.toList.length+i.val, by omega⟩).val =
    if cut ≤ (z (S.toList.get i)).natAbs then 1 else 0) ∧
  List.ofFn (decisionIndex t) = (List.finRange S.toList.length).mergeSort
    (fun i j => decide ((z (S.toList.get j)).natAbs ≤ (z (S.toList.get i)).natAbs))

theorem DecisionOutputs.exact {S : Finset α} {z : α → ℤ} {r scale : ℝ}
    {t : SRamState 11 (3*S.toList.length) W}
    (h : DecisionOutputs S z (decisionCut r scale) t)
    (hr : 0 ≤ r) (hs : 0 < scale) (est : α → ℝ)
    (he : ∀ a ∈ S, |est a| = scale * (z a).natAbs) :
    decisionActive S t = S.filter (fun a => r < |est a|) ∧
    ∀ k, decisionTop S k t = keepTopK S (fun a => |est a|) k := by
  have hm (i : Fin S.toList.length) : S.toList.get i ∈ S :=
    Finset.mem_toList.mp (S.toList.get_mem i)
  constructor
  · ext a
    rw [decisionActive, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hflag := (Finset.mem_filter.mp hi).2
      rw [h.1] at hflag
      refine ⟨hm i, ?_⟩
      rw [he _ (hm i), ← decisionCut_spec hr hs]
      split at hflag <;> simp_all only [Nat.zero_ne_one]
    · rintro ⟨ha, he'⟩
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr ha)
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rw [he _ ha, ← decisionCut_spec hr hs] at he'
      rw [h.1, ite_eq_left he']
  · intro k
    have hm' : (List.finRange S.toList.length).map S.toList.get = S.toList := by
      rw [← List.ofFn_eq_map, List.ofFn_get]
    unfold decisionTop keepTopK
    rw [h.2, List.map_mergeSort (s := fun a b => decide (|est b| ≤ |est a|)) _, hm']
    intro i _ j _
    rw [he _ (hm i), he _ (hm j)]
    simp only [mul_le_mul_iff_right₀ hs, Nat.cast_le]

end
end WUP.FermionicPool

