import WUP.GeneralTomography.StructuralFreshOutputs

namespace WUP.GeneralTomography.FreshPredict
open WUP.PauliTomography WUP.Foundations

/-- Capping the public threshold at the first impossible square preserves
strict comparison, including the exact equality case. -/
theorem cutoff_iff {N D L : ℕ} {t : ℝ}
    (hN : N < 2^L) (hD : 0 < D) (ht : 0 ≤ t) :
    min ⌊t * (D:ℝ)^2⌋₊ (2^(2*L)) < N^2 ↔ t < ((N:ℝ)/D)^2 := by
  have hs : N^2 < 2^(2*L) := by
    rw [Nat.mul_comm 2 L, pow_mul]
    exact Nat.pow_lt_pow_left hN (by decide)
  rw [min_lt_iff, or_iff_left (not_lt.mpr hs.le),
    Nat.floor_lt (by positivity), div_pow, lt_div_iff₀ (by positivity)]
  push_cast
  rfl

/-- The only threshold input of the executable comparison. -/
def cutoffExpr (x : RatExpr) (c : ℕ) : NatExpr :=
  .eq (.le (.mul x.num.natAbs x.num.natAbs) (.const c)) (.const 0)

noncomputable def cutoff (w K : ℕ) (x : RatExpr) (t : ℝ) : NatExpr :=
  cutoffExpr x (min ⌊t * (x.den.eval (fun _ => 0):ℝ)^2⌋₊ (2^(2*(w*K))))

theorem cutoff_output {D w K : ℕ} {mem : ℕ → ℕ} {x : RatExpr} {q : RatPair} {v t : ℝ}
    (h : RatExpr.Valid mem D w K x q) (hw : 0 < w) (hm : ∀ i < D, mem i < 2^w)
    (hv : q.toReal = v) (ht : 0 ≤ t) (hd : x.den.eval mem = x.den.eval (fun _ => 0)) :
    Output mem D (2*(w*K)+1) (6*K+20) (cutoff w K x t) (if t < v^2 then 1 else 0) := by
  have hp := (x.peak_lt hw h.lit (fun i hi => hm i (hi.trans_le h.span))).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left w h.size))
  have hn : q.num.natAbs < 2^(w*K) := by
    rw [← h.rep.1, IntExpr.eval]
    have hp1 := x.num.pos.eval_le_peak mem
    have hp2 := x.num.neg.eval_le_peak mem
    unfold RatExpr.peak IntExpr.peak at hp
    omega
  have hv2 : ((q.num.natAbs:ℝ) / q.den)^2 = v^2 := by
    rw [← hv, RatPair.toReal, div_pow, div_pow, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have he := cutoff_iff hn q.hden ht
    rw [hv2, sq q.num.natAbs] at he
    simp only [cutoff, ← hd, h.rep.2, cutoffExpr, NatExpr.eval, IntExpr.eval_natAbs, h.rep.1]
    simp only [← he]
    split_ifs <;> omega
  · have hs := h.span
    simp only [RatExpr.span, IntExpr.span, cutoff, cutoffExpr, IntExpr.natAbs, NatExpr.span] at *
    omega
  · have hl := h.lit
    have hK : 1 ≤ K := by
      have hs := h.size
      unfold RatExpr.size at hs
      have := x.den.size_pos
      omega
    have h1 := Nat.le_mul_of_pos_right w hK
    have h2 : 2^w ≤ (2:ℕ)^(2*(w*K)+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 2^(2*(w*K)) < (2:ℕ)^(2*(w*K)+1) := Nat.pow_lt_pow_right (by decide) (by omega)
    simp only [RatExpr.literal, IntExpr.literal, cutoff, cutoffExpr, IntExpr.natAbs, NatExpr.literal] at *
    omega
  · have hs := h.size
    simp only [RatExpr.size, IntExpr.size, cutoff, cutoffExpr, IntExpr.natAbs, NatExpr.size] at *
    omega

end WUP.GeneralTomography.FreshPredict

