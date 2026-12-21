import WUP.PauliTomography.UniformPublic
import WUP.PauliTomography.UniformMedian

/-! Polynomial resource estimates for the two fixed endpoint programs. -/
namespace WUP.PauliTomography
open WUP.Foundations

def FitsPoly {ι : Type} (size cost : ι → ℕ) : Prop :=
  ∃ A d : ℕ, ∀ i, cost i ≤ A * (size i + 1)^d

namespace FitsPoly
variable {ι : Type} {size f g : ι → ℕ}

theorem self (size : ι → ℕ) : FitsPoly size size :=
  ⟨1,1,by intro i; simp⟩

theorem const (size : ι → ℕ) (c : ℕ) : FitsPoly size (fun _ => c) :=
  ⟨c,0,by simp⟩

theorem mono (h : FitsPoly size f) (hle : ∀ i, g i ≤ f i) : FitsPoly size g := by
  obtain ⟨A,d,hf⟩ := h
  exact ⟨A,d,fun i => (hle i).trans (hf i)⟩

theorem add (hf : FitsPoly size f) (hg : FitsPoly size g) :
    FitsPoly size (fun i => f i + g i) := by
  obtain ⟨A,d,ha⟩ := hf
  obtain ⟨B,e,hb⟩ := hg
  refine ⟨A+B,d+e,fun i => ?_⟩
  rw [Nat.add_mul]
  apply Nat.add_le_add
  · exact (ha i).trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_right (by omega) (by omega)))
  · exact (hb i).trans (Nat.mul_le_mul_left B (Nat.pow_le_pow_right (by omega) (by omega)))

theorem mul (hf : FitsPoly size f) (hg : FitsPoly size g) :
    FitsPoly size (fun i => f i * g i) := by
  obtain ⟨A,d,ha⟩ := hf
  obtain ⟨B,e,hb⟩ := hg
  refine ⟨A*B,d+e,fun i => ?_⟩
  rw [pow_add,mul_mul_mul_comm]
  exact Nat.mul_le_mul (ha i) (hb i)

theorem pow (hf : FitsPoly size f) (d : ℕ) : FitsPoly size (fun i => f i ^ d) := by
  obtain ⟨A,e,ha⟩ := hf
  refine ⟨A^d,e*d,fun i => ?_⟩
  rw [pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left (ha i) d

theorem trans (hf : FitsPoly size f) (hg : FitsPoly f g) : FitsPoly size g := by
  obtain ⟨A,d,ha⟩ := hg
  exact ((const size A).mul ((hf.add (const size 1)).pow d)).mono ha

theorem addr (hf : FitsPoly size f) : FitsPoly size (fun i => sramAddrWidth (f i)) := by
  refine (hf.add (const size 1)).mono (fun i => max_le (by omega) ?_)
  exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    (Nat.le_trans (by omega) Nat.lt_two_pow_self.le)

theorem mem (hf : FitsPoly size f) (hg : FitsPoly size g) :
    FitsPoly size (fun i => sramMemOpCost (f i) (g i)) :=
  hf.addr.add ((hg.add (const size 1)).mono (fun _ => max_le (by omega) (by omega)))

end FitsPoly

namespace UniformPublic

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
    exact h6.pow Schedule.degree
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
end UniformPublic
end WUP.PauliTomography
