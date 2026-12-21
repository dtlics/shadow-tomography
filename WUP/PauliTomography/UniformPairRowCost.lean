import WUP.PauliTomography.UniformPairRow
import WUP.PauliTomography.UniformRetryPath

/-! # The two sampled vote lanes fit the retry controller budget -/
namespace WUP.PauliTomography.UniformPair
open WUP.Foundations WUP.PauliTomography.UniformRetry

def rowReadCharge {M : ℕ} (i : Fin M) :=
  let p := routeMachine (2*M) (3*M+1) (pickBit left (UniformRetry.addr M) (3*M) i)
  NatExpr.syntaxNodes p + sramWorstBitOps p +
    (3*M+1 + routeRegs (2*M) + 1)*routeWidth (2*M) (3*M+1)

lemma rowReadCharge_le {M : ℕ} (i : Fin M) : rowReadCharge i ≤ gatePrice (2*M) := by
  unfold rowReadCharge
  refine route_price (le_refl _) (by omega) ?_
  let m : ℕ → ℕ := fun _ => 0
  obtain ⟨_,h2,h3,h4⟩ := pickBase_spec (N:=3*M+1) left (fun _ => 0) (3*M) m
    (by intro j; unfold left; omega) (fun _ => rfl) (by omega) i le_rfl (by simp)
  obtain ⟨_,hz,_⟩ := selectBit_bound (N:=3*M+1) (mem:=m)
    (a:=UniformRetry.addr M (m:=2*M)) (pickBase left (3*M) i)
    (by intro j; unfold UniformRetry.addr; omega) (fun _ => Nat.zero_le 1) h2 h4
  have hmul := Nat.mul_le_mul_left (2*M)
    (show (pickBase left (3*M) i).size + 6 ≤ 1+2*M*2+6 by omega)
  simp only [pickBit,routeRegs,gateBudget,NatExpr.size]
  omega

def rowWork (L : ℕ) := 2 * ∑ i : Fin (max 2 L), rowReadCharge i

lemma rowWork_le (L : ℕ) : rowWork L ≤ nodePrice L := by
  have h : ∑ i : Fin (max 2 L), rowReadCharge i ≤
      max 2 L * gatePrice (2*max 2 L) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => rowReadCharge_le (M:=max 2 L) i)
  unfold rowWork nodePrice
  refine (Nat.mul_le_mul_left 2 h).trans ?_
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

/-- The extra memory cell for each offset and both sampled vote bits are
accounted for on top of all retry nodes, once per round. -/
theorem paired_control_work (L R T : ℕ) :
    T * (max 2 L * votePrice L (2^R) T + (treeCalls R * nodePrice L + rowWork L)) ≤
      controllerBudget L R T := by
  have h := Nat.mul_le_mul_right (nodePrice L) (treeCalls_bound R)
  rw [Nat.add_mul] at h
  refine Nat.mul_le_mul_left T (Nat.add_le_add le_rfl ?_)
  refine le_trans ?_ h
  exact Nat.add_le_add le_rfl (by have := rowWork_le L; omega)

/-- Charge the counter updates and branch tests for every allocation on
the actual vote path, plus both sampled lanes for every padded row. -/
theorem paired_path_work {L : ℕ} (R T : ℕ) (active : Fin L → Bool)
    (votes : Fin T → Fin L → Option Bool) :
    pathOps R T active T (fun _ => 0) votes + T * rowWork L ≤ controllerBudget L R T := by
  refine (Nat.add_le_add_right (pathOps_le R T active T _ votes (by simp)) _).trans ?_
  rw [← Nat.mul_add, Nat.add_assoc]
  exact paired_control_work L R T

end WUP.PauliTomography.UniformPair
