import WUP.PauliTomography.UniformNatBound

/-! Bounded scans for the public integer selector. They read an integer-valued
subexpression, with neither a real logarithm nor a data-dependent code generator. -/
namespace WUP.PauliTomography.Schedule
open NatExpr

def logScan (b : ℕ) (x : NatExpr) : ℕ → NatExpr
  | 0 => .const 0
  | i+1 => .add (logScan b x i) (.le (.const (b^i + 1)) x)

def powScan (b : ℕ) (x : NatExpr) : ℕ → NatExpr
  | 0 => .const 1
  | i+1 => .mux (.eq x (.const (i+1))) (.const (b^(i+1))) (powScan b x i)

lemma logScan_eval {b : ℕ} (hb : 1 < b) (x : NatExpr) (mem : ℕ → ℕ) (K : ℕ) :
    (logScan b x K).eval mem = min K (Nat.clog b (x.eval mem)) := by
  induction K with
  | zero => simp [logScan, eval]
  | succ i ih =>
    simp only [logScan,eval,ih]
    have h : Nat.clog b (x.eval mem) ≤ i ↔ x.eval mem ≤ b^i := Nat.clog_le_iff_le_pow hb
    by_cases hc : b^i + 1 ≤ x.eval mem <;> simp only [hc, ↓reduceIte] <;> omega

lemma powScan_eval {b : ℕ} (x : NatExpr) (mem : ℕ → ℕ) {K : ℕ} (h : x.eval mem ≤ K) :
    (powScan b x K).eval mem = b ^ x.eval mem := by
  induction K with
  | zero => simp [powScan,eval,Nat.eq_zero_of_le_zero h]
  | succ i ih =>
    by_cases he : x.eval mem = i+1
    · simp [powScan,eval,he]
    · simp [powScan,eval,he,ih (by omega)]

lemma logScan_bounds {b : ℕ} (hb : b ≤ 4) (x : NatExpr) (K : ℕ) :
    (logScan b x K).size ≤ 1 + K*(x.size+5) ∧ (logScan b x K).span ≤ x.span ∧
    (logScan b x K).literal ≤ max x.literal (4^K + 1) := by
  induction K with
  | zero => simp [logScan,size,span,literal]
  | succ i ih =>
    simp only [logScan,size,span,literal, Nat.succ_mul]
    have h := Nat.pow_le_pow_left hb i
    rw [pow_succ 4]
    omega

lemma powScan_bounds {b : ℕ} (hb : b ≤ 4) (x : NatExpr) (K : ℕ) :
    (powScan b x K).size ≤ 1 + K*(x.size+5) ∧ (powScan b x K).span ≤ x.span ∧
    (powScan b x K).literal ≤ max x.literal (4^K + 1) := by
  induction K with
  | zero => simp [powScan,size,span,literal]
  | succ i ih =>
    simp only [powScan,size,span,literal, Nat.succ_mul]
    have h := Nat.pow_le_pow_left hb (i+1)
    have hi := Nat.lt_two_pow_self (n := i)
    have hi' := Nat.pow_le_pow_left (by decide : 2 ≤ 4) i
    rw [pow_succ 4] at h ⊢
    omega

end WUP.PauliTomography.Schedule
