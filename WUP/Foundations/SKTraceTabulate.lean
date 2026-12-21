import WUP.Foundations.SKTraceBase

namespace WUP.Foundations.SKTrace.Calc

variable {α β : Type}

def scan (xs : List α) (f : α → Calc β) : List Event :=
  xs.flatMap fun i => (f i).events

lemma scan_bound (xs : List α) (f : α → Calc β) {n : ℕ} (h : ∀ i, (f i).price ≤ n) :
    ((scan xs f).map Event.volume).sum ≤ xs.length * n := by
  induction xs with
  | nil => simp [scan]
  | cons x xs ih =>
    rw [show scan (x :: xs) f = (f x).events ++ scan xs f from rfl,
      List.map_append, List.sum_append, List.length_cons, Nat.succ_mul, Nat.add_comm _ n]
    exact Nat.add_le_add (h x) ih

/-- Evaluate each entry once, in index order. The entry calculation accounts for
the indexing and storage cost, which may depend on the representation. -/
def tabulate {N : ℕ} (f : Fin N → Calc α) : Calc (Fin N → α) :=
  ⟨⟨fun i => (f i).raw.val, ∑ i, (f i).raw.steps⟩, scan (List.finRange N) f⟩

lemma tabulate_bound {N : ℕ} (f : Fin N → Calc α) {n : ℕ} (h : ∀ i, (f i).price ≤ n) :
    (tabulate f).price ≤ N * n := by
  simpa only [List.length_finRange, price, tabulate] using scan_bound (List.finRange N) f h

end WUP.Foundations.SKTrace.Calc


