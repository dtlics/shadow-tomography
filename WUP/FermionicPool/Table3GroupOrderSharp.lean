import WUP.FermionicPool.Table3GroupOrderController

/-! Sharper traversal accounting. The circuit builds only as many output
rows as marked supports, and reads only that many measurement bits. -/
noncomputable section
namespace WUP.FermionicPool.GroupOrder
open WUP.Foundations LinkTable Tournament.Freq
set_option maxHeartbeats 1200000
variable {n N k U : ℕ}

def traversalCost (n k : ℕ) :=
  let N := (2*n)^3
  (N*0+3*N) + k*(2*n*bitCost N) + N*(k*(pickCost N + 1 + 1))

lemma traversalCost_le (hn : n ≤ U) (hk : k ≤ U) :
    traversalCost n k ≤ 10^8 * U^8 := by
  have h : traversalCost n k ≤ traversalCost U U := by
    simp only [traversalCost,bitCost,pickCost]
    gcongr
  refine h.trans ?_
  by_cases hU : U = 0
  · subst U; decide
  have hp : 1 ≤ U := Nat.one_le_iff_ne_zero.mpr hU
  have hpow (m : ℕ) (hm : m ≤ 8) : U^m ≤ U^8 := Nat.pow_le_pow_right hp hm
  simp only [traversalCost,bitCost,pickCost]
  linarith only [hpow 1 (by decide),hpow 2 (by decide),hpow 3 (by decide),hpow 4 (by decide),
    hpow 5 (by decide),hpow 6 (by decide),hpow 7 (by decide),Nat.zero_le (U^8)]

variable (H : FermionicObjective n) (i : Fin (2*n)) (S T : Finset (Edge n))
    (signal : ↥T → Bool) (hs : S ⊆ T)
    (he : ∀ e : ↥T, signal e = true ↔ e.val ∈ S)

include hs he in
theorem pack_steps_sharp (bound : T.card ≤ N) :
    (pack i T signal bound).steps ≤ (N*0+3*N) + S.card*(2*n*bitCost N) := by
  have hc := congrArg Bank.size (pack_val i S T signal hs he bound)
  simp only [pack,BitComp.bind_val,BitComp.map_val] at hc
  rw [pack,BitComp.bind_steps,hc,BitComp.map_steps]
  exact Nat.add_le_add (Plan.work _) (BitComp.mapFin_steps_le _ _ _ (fun j =>
    (row i T signal bound j.val).work))

theorem unpack_steps_sharp (bound : T.card ≤ N) (x : Outcome H k) :
    (unpack H T signal bound x).steps ≤ N*(k*(pickCost N + 1 + 1)) := by
  unfold unpack
  rw [BitComp.map_steps]
  exact (BitComp.mapFin_steps_le _ _ _ (fun _ => read_steps _ _ _ _ _)).trans
    (Nat.mul_le_mul_right _ bound)

include hs he in
theorem mask_steps (bound : T.card ≤ (2*n)^3) (x : Outcome H S.card)
    (hn : n ≤ U) (hk : S.card ≤ U) :
    (pack i T signal bound).steps + (unpack H T signal bound x).steps ≤ 10^8 * U^8 :=
  (Nat.add_le_add (pack_steps_sharp i S T signal hs he bound)
    (unpack_steps_sharp H T signal bound x)).trans (traversalCost_le hn hk)

end WUP.FermionicPool.GroupOrder
end
