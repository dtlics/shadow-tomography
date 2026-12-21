import WUP.PauliTomography.UniformPublicCost
import WUP.PauliTomography.UniformPairPublic

namespace WUP.PauliTomography
open WUP.Foundations UniformPublic
namespace UniformPair

def overhead (n M E F Λ : ℕ) :=
  let N := cells n M
  let W := bits n M E F Λ
  let R := work n M E F Λ
  7*R+1 + R*(40*(sramAddrWidth N + W + 1)^2) + (R+1+N)*W


theorem overhead_bound (n M E F Λ : ℕ) :
    let N := cells n M
    let W := bits n M E F Λ
    let R := work n M E F Λ
    let p := compiled n M E F Λ
    NatExpr.syntaxNodes p + sramWorstBitOps p + (R+1+N)*W ≤ overhead n M E F Λ := by
  have h := program_cost n M E F Λ
  refine Nat.add_le_add (Nat.add_le_add ?_ ?_) le_rfl
  · exact (NatProgram.compile_nodes _ _ _ _).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 7 h) 1)
  · exact (NatProgram.compile_cost _ _ _ _).2.trans (Nat.mul_le_mul h (NatExpr.unitCost_le _ _))

open UniformDedup

set_option maxHeartbeats 2000000 in
theorem overhead_poly {ι : Type} {s n M E F : ι → ℕ} (Λ : ℕ)
    (hn : FitsPoly s n) (hM : FitsPoly s M) (hE : FitsPoly s E) (hF : FitsPoly s F) :
    FitsPoly s (fun i => overhead (n i) (M i) (E i) (F i) Λ) := by
  have hma : FitsPoly s (fun i => matchBudget (n i)) := by
    unfold matchBudget
    repeat' first | assumption | apply FitsPoly.const | apply FitsPoly.add
  have hke : FitsPoly s (fun i => keepBudget (n i) (M i)) := by
    unfold keepBudget
    repeat' first | assumption | apply FitsPoly.const | apply FitsPoly.add | apply FitsPoly.mul
  have h0 : FitsPoly s (fun i => posBudget (n i) (M i)) := by
    unfold posBudget
    repeat' first | assumption | apply FitsPoly.const | apply FitsPoly.add | apply FitsPoly.mul
  have h1 : FitsPoly s (fun i => codeBudget (n i) (M i)) := by
    unfold codeBudget
    repeat' first | assumption | apply FitsPoly.const | apply FitsPoly.add | apply FitsPoly.mul
  have h2 : FitsPoly s (fun i => labelBudget (n i) (M i)) := by
    unfold labelBudget
    repeat' first | assumption | apply FitsPoly.const | apply FitsPoly.add | apply FitsPoly.mul
  have h3 : FitsPoly s (fun i => budget (n i) (M i)) := by
    unfold budget sizeBudget
    repeat' first | assumption | apply FitsPoly.const | apply FitsPoly.add | apply FitsPoly.mul
  have h4 : FitsPoly s (fun i => width (n i) (M i)) := by
    unfold width
    repeat' first | assumption | apply FitsPoly.const | apply FitsPoly.add | apply FitsPoly.mul
  have h5 : FitsPoly s (fun i => cells (n i) (M i)) := by
    unfold cells schedAt argsAt rankAt rankBase
    repeat' first | assumption | apply FitsPoly.const | apply FitsPoly.add | apply FitsPoly.mul
  have h6 : FitsPoly s (fun i => bound (n i) (M i) (E i) (F i) Λ) := by
    unfold bound
    repeat' first | assumption | apply FitsPoly.const | apply FitsPoly.add
  have h7 : FitsPoly s (fun i => power (n i) (M i) (E i) (F i) Λ) := by
    unfold power
    exact h6.pow Selector.degree
  have h8 : FitsPoly s (fun i => work (n i) (M i) (E i) (F i) Λ) := by
    unfold work preparationCost UniformDedup.work rankBudget
    repeat' first | assumption | apply FitsPoly.const | apply FitsPoly.add | apply FitsPoly.mul
  have h9 : FitsPoly s (fun i => bits (n i) (M i) (E i) (F i) Λ) := by
    unfold bits
    repeat' first | assumption | apply FitsPoly.const | apply FitsPoly.add
  unfold overhead
  exact ((((FitsPoly.const s 7).mul h8).add (FitsPoly.const s 1)).add
    (h8.mul ((FitsPoly.const s 40).mul (((h5.addr.add h9).add (FitsPoly.const s 1)).pow 2)))).add
      (((h8.add (FitsPoly.const s 1)).add h5).mul h9)
end UniformPair
end WUP.PauliTomography

