import WUP.PauliTomography.UniformRatExpr

import WUP.PauliTomography.UniformNatBound

set_option linter.unusedSimpArgs false
namespace WUP.PauliTomography.RatExpr

variable (x y : RatExpr)

theorem size_mul_le : (x.mul y).size ≤ 2 * (x.size + y.size) + 7 := by
  simp only [size, IntExpr.size, mul, mux, ofNat, ofInt,
    IntExpr.scale, IntExpr.negate, IntExpr.add, IntExpr.le, IntExpr.lt, IntExpr.mul, IntExpr.mux,
    IntExpr.ofNat, IntExpr.natAbs, NatExpr.size]
  omega

theorem span_mul_le : (x.mul y).span ≤ max x.span y.span := by
  simp only [span, IntExpr.span, mul, mux, ofNat, ofInt,
    IntExpr.scale, IntExpr.negate, IntExpr.add, IntExpr.le, IntExpr.lt, IntExpr.mul, IntExpr.mux,
    IntExpr.ofNat, IntExpr.natAbs, NatExpr.span, max_le_iff]
  (repeat' apply And.intro) <;>
    solve_by_elim (maxDepth := 6) only [le_rfl, le_max_of_le_left, le_max_of_le_right, Nat.zero_le]

theorem literal_mul_le : (x.mul y).literal ≤ max x.literal y.literal := by
  simp only [literal, IntExpr.literal, mul, mux, ofNat, ofInt,
    IntExpr.scale, IntExpr.negate, IntExpr.add, IntExpr.le, IntExpr.lt, IntExpr.mul, IntExpr.mux,
    IntExpr.ofNat, IntExpr.natAbs, NatExpr.literal, max_le_iff]
  (repeat' apply And.intro) <;>
    solve_by_elim (maxDepth := 6) only [le_rfl, le_max_of_le_left, le_max_of_le_right, Nat.zero_le]

theorem size_add_le : (x.add y).size ≤ 3 * (x.size + y.size) + 7 := by
  simp only [size, IntExpr.size, add, mul, mux, ofNat, ofInt,
    IntExpr.scale, IntExpr.negate, IntExpr.add, IntExpr.le, IntExpr.lt, IntExpr.mul, IntExpr.mux,
    IntExpr.ofNat, IntExpr.natAbs, NatExpr.size]
  omega

theorem span_add_le : (x.add y).span ≤ max x.span y.span := by
  simp only [span, IntExpr.span, add, mul, mux, ofNat, ofInt,
    IntExpr.scale, IntExpr.negate, IntExpr.add, IntExpr.le, IntExpr.lt, IntExpr.mul, IntExpr.mux,
    IntExpr.ofNat, IntExpr.natAbs, NatExpr.span, max_le_iff]
  (repeat' apply And.intro) <;>
    solve_by_elim (maxDepth := 6) only [le_rfl, le_max_of_le_left, le_max_of_le_right, Nat.zero_le]

theorem literal_add_le : (x.add y).literal ≤ max x.literal y.literal := by
  simp only [literal, IntExpr.literal, add, mul, mux, ofNat, ofInt,
    IntExpr.scale, IntExpr.negate, IntExpr.add, IntExpr.le, IntExpr.lt, IntExpr.mul, IntExpr.mux,
    IntExpr.ofNat, IntExpr.natAbs, NatExpr.literal, max_le_iff]
  (repeat' apply And.intro) <;>
    solve_by_elim (maxDepth := 6) only [le_rfl, le_max_of_le_left, le_max_of_le_right, Nat.zero_le]

theorem size_divSafe_le : (x.divSafe y).size ≤ 10 * (x.size + y.size) + 40 := by
  simp only [size, IntExpr.size, divSafe, mul, mux, ofNat, ofInt,
    IntExpr.scale, IntExpr.negate, IntExpr.add, IntExpr.le, IntExpr.lt, IntExpr.mul, IntExpr.mux,
    IntExpr.ofNat, IntExpr.natAbs, NatExpr.size]
  omega

theorem span_divSafe_le : (x.divSafe y).span ≤ max x.span y.span := by
  simp only [span, IntExpr.span, divSafe, mul, mux, ofNat, ofInt,
    IntExpr.scale, IntExpr.negate, IntExpr.add, IntExpr.le, IntExpr.lt, IntExpr.mul, IntExpr.mux,
    IntExpr.ofNat, IntExpr.natAbs, NatExpr.span, max_le_iff]
  (repeat' apply And.intro) <;>
    solve_by_elim (maxDepth := 6) only [le_rfl, le_max_of_le_left, le_max_of_le_right, Nat.zero_le]

theorem literal_divSafe_le : (x.divSafe y).literal ≤ max 1 (max x.literal y.literal) := by
  simp only [literal, IntExpr.literal, divSafe, mul, mux, ofNat, ofInt,
    IntExpr.scale, IntExpr.negate, IntExpr.add, IntExpr.le, IntExpr.lt, IntExpr.mul, IntExpr.mux,
    IntExpr.ofNat, IntExpr.natAbs, NatExpr.literal, max_le_iff]
  (repeat' apply And.intro) <;>
    solve_by_elim (maxDepth := 6) only [le_rfl, le_max_of_le_left, le_max_of_le_right, Nat.zero_le]

theorem size_leCheck_le : (x.leCheck y).size ≤ 2 * (x.size + y.size) + 7 := by
  simp only [size, IntExpr.size, leCheck, mul, mux, ofNat, ofInt,
    IntExpr.scale, IntExpr.negate, IntExpr.add, IntExpr.le, IntExpr.lt, IntExpr.mul, IntExpr.mux,
    IntExpr.ofNat, IntExpr.natAbs, NatExpr.size]
  omega

theorem span_leCheck_le : (x.leCheck y).span ≤ max x.span y.span := by
  simp only [span, IntExpr.span, leCheck, mul, mux, ofNat, ofInt,
    IntExpr.scale, IntExpr.negate, IntExpr.add, IntExpr.le, IntExpr.lt, IntExpr.mul, IntExpr.mux,
    IntExpr.ofNat, IntExpr.natAbs, NatExpr.span, max_le_iff]
  (repeat' apply And.intro) <;>
    solve_by_elim (maxDepth := 6) only [le_rfl, le_max_of_le_left, le_max_of_le_right, Nat.zero_le]

theorem literal_leCheck_le : (x.leCheck y).literal ≤ max x.literal y.literal := by
  simp only [literal, IntExpr.literal, leCheck, mul, mux, ofNat, ofInt,
    IntExpr.scale, IntExpr.negate, IntExpr.add, IntExpr.le, IntExpr.lt, IntExpr.mul, IntExpr.mux,
    IntExpr.ofNat, IntExpr.natAbs, NatExpr.literal, max_le_iff]
  (repeat' apply And.intro) <;>
    solve_by_elim (maxDepth := 6) only [le_rfl, le_max_of_le_left, le_max_of_le_right, Nat.zero_le]

theorem size_ltCheck_le : (x.ltCheck y).size ≤ 2 * (x.size + y.size) + 9 := by
  simp only [size, IntExpr.size, ltCheck, mul, mux, ofNat, ofInt,
    IntExpr.scale, IntExpr.negate, IntExpr.add, IntExpr.le, IntExpr.lt, IntExpr.mul, IntExpr.mux,
    IntExpr.ofNat, IntExpr.natAbs, NatExpr.size]
  omega

theorem span_ltCheck_le : (x.ltCheck y).span ≤ max x.span y.span := by
  simp only [span, IntExpr.span, ltCheck, mul, mux, ofNat, ofInt,
    IntExpr.scale, IntExpr.negate, IntExpr.add, IntExpr.le, IntExpr.lt, IntExpr.mul, IntExpr.mux,
    IntExpr.ofNat, IntExpr.natAbs, NatExpr.span, max_le_iff]
  (repeat' apply And.intro) <;>
    solve_by_elim (maxDepth := 6) only [le_rfl, le_max_of_le_left, le_max_of_le_right, Nat.zero_le]

theorem literal_ltCheck_le : (x.ltCheck y).literal ≤ max 1 (max x.literal y.literal) := by
  simp only [literal, IntExpr.literal, ltCheck, mul, mux, ofNat, ofInt,
    IntExpr.scale, IntExpr.negate, IntExpr.add, IntExpr.le, IntExpr.lt, IntExpr.mul, IntExpr.mux,
    IntExpr.ofNat, IntExpr.natAbs, NatExpr.literal, max_le_iff]
  (repeat' apply And.intro) <;>
    solve_by_elim (maxDepth := 6) only [le_rfl, le_max_of_le_left, le_max_of_le_right, Nat.zero_le]

theorem size_neg_le : x.neg.size ≤ x.size := by
  simp only [size, IntExpr.size, neg, mul, mux, ofNat, ofInt,
    IntExpr.scale, IntExpr.negate, IntExpr.add, IntExpr.le, IntExpr.lt, IntExpr.mul, IntExpr.mux,
    IntExpr.ofNat, IntExpr.natAbs, NatExpr.size]
  omega

theorem span_neg_le : x.neg.span ≤ x.span := by
  simp only [span, IntExpr.span, neg, mul, mux, ofNat, ofInt,
    IntExpr.scale, IntExpr.negate, IntExpr.add, IntExpr.le, IntExpr.lt, IntExpr.mul, IntExpr.mux,
    IntExpr.ofNat, IntExpr.natAbs, NatExpr.span, max_le_iff]
  (repeat' apply And.intro) <;>
    solve_by_elim (maxDepth := 6) only [le_rfl, le_max_of_le_left, le_max_of_le_right, Nat.zero_le]

theorem literal_neg_le : x.neg.literal ≤ x.literal := by
  simp only [literal, IntExpr.literal, neg, mul, mux, ofNat, ofInt,
    IntExpr.scale, IntExpr.negate, IntExpr.add, IntExpr.le, IntExpr.lt, IntExpr.mul, IntExpr.mux,
    IntExpr.ofNat, IntExpr.natAbs, NatExpr.literal, max_le_iff]
  (repeat' apply And.intro) <;>
    solve_by_elim (maxDepth := 6) only [le_rfl, le_max_of_le_left, le_max_of_le_right, Nat.zero_le]

theorem size_sq_le : x.sq.size ≤ 4 * x.size + 7 := by
  simp only [size, IntExpr.size, sq, mul, mux, ofNat, ofInt,
    IntExpr.scale, IntExpr.negate, IntExpr.add, IntExpr.le, IntExpr.lt, IntExpr.mul, IntExpr.mux,
    IntExpr.ofNat, IntExpr.natAbs, NatExpr.size]
  omega

theorem span_sq_le : x.sq.span ≤ x.span := by
  simp only [span, IntExpr.span, sq, mul, mux, ofNat, ofInt,
    IntExpr.scale, IntExpr.negate, IntExpr.add, IntExpr.le, IntExpr.lt, IntExpr.mul, IntExpr.mux,
    IntExpr.ofNat, IntExpr.natAbs, NatExpr.span, max_le_iff]
  (repeat' apply And.intro) <;>
    solve_by_elim (maxDepth := 6) only [le_rfl, le_max_of_le_left, le_max_of_le_right, Nat.zero_le]

theorem literal_sq_le : x.sq.literal ≤ x.literal := by
  simp only [literal, IntExpr.literal, sq, mul, mux, ofNat, ofInt,
    IntExpr.scale, IntExpr.negate, IntExpr.add, IntExpr.le, IntExpr.lt, IntExpr.mul, IntExpr.mux,
    IntExpr.ofNat, IntExpr.natAbs, NatExpr.literal, max_le_iff]
  (repeat' apply And.intro) <;>
    solve_by_elim (maxDepth := 6) only [le_rfl, le_max_of_le_left, le_max_of_le_right, Nat.zero_le]

theorem size_abs_le : x.abs.size ≤ 2 * x.size + 5 := by
  simp only [size, IntExpr.size, abs, mul, mux, ofNat, ofInt,
    IntExpr.scale, IntExpr.negate, IntExpr.add, IntExpr.le, IntExpr.lt, IntExpr.mul, IntExpr.mux,
    IntExpr.ofNat, IntExpr.natAbs, NatExpr.size]
  omega

theorem span_abs_le : x.abs.span ≤ x.span := by
  simp only [span, IntExpr.span, abs, mul, mux, ofNat, ofInt,
    IntExpr.scale, IntExpr.negate, IntExpr.add, IntExpr.le, IntExpr.lt, IntExpr.mul, IntExpr.mux,
    IntExpr.ofNat, IntExpr.natAbs, NatExpr.span, max_le_iff]
  (repeat' apply And.intro) <;>
    solve_by_elim (maxDepth := 6) only [le_rfl, le_max_of_le_left, le_max_of_le_right, Nat.zero_le]

theorem literal_abs_le : x.abs.literal ≤ x.literal := by
  simp only [literal, IntExpr.literal, abs, mul, mux, ofNat, ofInt,
    IntExpr.scale, IntExpr.negate, IntExpr.add, IntExpr.le, IntExpr.lt, IntExpr.mul, IntExpr.mux,
    IntExpr.ofNat, IntExpr.natAbs, NatExpr.literal, max_le_iff]
  (repeat' apply And.intro) <;>
    solve_by_elim (maxDepth := 6) only [le_rfl, le_max_of_le_left, le_max_of_le_right, Nat.zero_le]

private theorem natPeakMul {mem : ℕ → ℕ} {x y : NatExpr} {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hx : x.peak mem ≤ a) (hy : y.peak mem ≤ b) :
    (x.mul y).peak mem ≤ a*b := by
  simp only [NatExpr.peak, NatExpr.eval]
  exact max_le (max_le (hx.trans (Nat.le_mul_of_pos_right _ hb))
    (hy.trans (Nat.le_mul_of_pos_left _ ha))) (Nat.mul_le_mul
      ((x.eval_le_peak mem).trans hx) ((y.eval_le_peak mem).trans hy))

private theorem natPeakMux {mem : ℕ → ℕ} {c x y : NatExpr} {a : ℕ}
    (hc : c.peak mem ≤ a) (hx : x.peak mem ≤ a) (hy : y.peak mem ≤ a) :
    (c.mux x y).peak mem ≤ a := by
  simp only [NatExpr.peak, NatExpr.eval]
  refine max_le (max_le (max_le hc hx) hy) ?_
  split
  · exact (x.eval_le_peak mem).trans hx
  · exact (y.eval_le_peak mem).trans hy

theorem divSafe_peak_le (mem : ℕ → ℕ) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hx : x.peak mem ≤ a) (hy : y.peak mem ≤ b) : (x.divSafe y).peak mem ≤ a*b := by
  simp only [peak, IntExpr.peak, max_le_iff] at hx hy
  have h1 := Nat.le_mul_of_pos_left b ha
  have h2 : 1 ≤ a*b := hb.trans h1
  have hp := (y.num.pos.eval_le_peak mem).trans hy.1.1
  have hn := (y.num.neg.eval_le_peak mem).trans hy.1.2
  have habs : y.num.natAbs.peak mem ≤ b := by
    simp only [IntExpr.natAbs, NatExpr.peak, NatExpr.eval, max_le_iff]
    omega
  have hz : (NatExpr.le (.const 1) y.num.natAbs).peak mem ≤ a*b := by
    rw [NatExpr.peak, NatExpr.eval]
    refine max_le (max_le h2 (habs.trans h1)) ?_
    split <;> omega
  have hs : (NatExpr.le y.num.neg y.num.pos).peak mem ≤ a*b := by
    rw [NatExpr.peak, NatExpr.eval]
    refine max_le (max_le (hy.1.2.trans h1) (hy.1.1.trans h1)) ?_
    split <;> omega
  have hpos := natPeakMul ha hb hx.1.1 hy.2
  have hneg := natPeakMul ha hb hx.1.2 hy.2
  exact max_le (max_le (natPeakMux hz (natPeakMux hs hpos hneg) (Nat.zero_le _))
    (natPeakMux hz (natPeakMux hs hneg hpos) (Nat.zero_le _)))
    (natPeakMux hz (natPeakMul ha hb hx.2 habs) h2)

theorem peak_lt {mem : ℕ → ℕ} {b : ℕ} (e : RatExpr) (hb : 0 < b)
    (hl : e.literal < 2^b) (hm : ∀ i < e.span, mem i < 2^b) :
    e.peak mem < 2^(b*e.size) := by
  simp only [peak, IntExpr.peak, max_lt_iff]
  simp only [literal, IntExpr.literal, max_lt_iff] at hl
  unfold span IntExpr.span at hm
  unfold size IntExpr.size
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact (NatExpr.peak_lt _ hb hl.1.1 (fun i hi => hm i (by omega))).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega)))
  · exact (NatExpr.peak_lt _ hb hl.1.2 (fun i hi => hm i (by omega))).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega)))
  · exact (NatExpr.peak_lt _ hb hl.2 (fun i hi => hm i (by omega))).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega)))

end WUP.PauliTomography.RatExpr
