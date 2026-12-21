import WUP.PauliTomography.UniformRatBound
import WUP.PauliTomography.UniformPilot

/-! Compute the adaptive multiplier from the two raw Bell records. The positive
count and its complement are tallied inside the expression. A zero comparison
returns the canonical 0/1. Otherwise the unreduced denominator retains all
factors, including odd factors in the comparison tally. -/

namespace WUP.PauliTomography
open WUP.Foundations

variable {n V VJ VE base baseJ baseE : ℕ} {mem : ℕ → ℕ}

def bellTallyExpr (P : PauliString n) (V base : ℕ) : RatExpr :=
  ⟨⟨.mul (.const 2) (bellPlusCount P V base), .const V⟩, .const (4*V)⟩

def bellRatioExpr (P : PauliString n) (VJ VE baseJ baseE : ℕ) : RatExpr :=
  (bellTallyExpr P VJ baseJ).divSafe (bellTallyExpr P VE baseE)

theorem bellTallyExpr_rep {outs : Fin V → Fin n → Qubit × Qubit}
    (P : PauliString n) (hV : 0 < V) (hrows : BellRows mem base outs) :
    (bellTallyExpr P V base).Rep mem (bellTallyRat hV P outs) := by
  refine ⟨?_, rfl⟩
  simpa only [bellTallyExpr, IntExpr.eval, NatExpr.eval, Int.natCast_mul, Nat.cast_ofNat,
    bellTallyRat] using (bellPlusCount_spec P hrows).1

theorem bellRatioExpr_rep {J : Fin VJ → Fin n → Qubit × Qubit}
    {E : Fin VE → Fin n → Qubit × Qubit} (P : PauliString n)
    (hJ : 0 < VJ) (hE : 0 < VE) (hj : BellRows mem baseJ J) (he : BellRows mem baseE E) :
    (bellRatioExpr P VJ VE baseJ baseE).Rep mem
      ((bellTallyRat hJ P J).divSafe (bellTallyRat hE P E)) :=
  (bellTallyExpr_rep P hJ hj).divSafe (bellTallyExpr_rep P hE he)

theorem bellTallyExpr_size (P : PauliString n) (V base : ℕ) :
    (bellTallyExpr P V base).size ≤ 5+V*(3+6*n) := by
  simp only [bellTallyExpr, RatExpr.size, IntExpr.size, NatExpr.size]
  have := bellPlusCount_size P V base
  omega

theorem bellTallyExpr_span (P : PauliString n) (V base : ℕ) :
    (bellTallyExpr P V base).span ≤ base+V*(2*n) := by
  simpa [bellTallyExpr, RatExpr.span, IntExpr.span, NatExpr.span] using bellPlusCount_span P V base

private theorem row_literal (P : PauliString n) (x z : ℕ) :
    (bellRowPlus P x z).literal ≤ 1 := by
  induction n generalizing x z with
  | zero => simp [bellRowPlus, NatExpr.literal]
  | succ n ih =>
    simp only [bellRowPlus, NatExpr.literal]
    apply max_le _ (ih _ _ _)
    cases P 0 <;> simp [bellLocalPlus, NatExpr.literal]

theorem bellTallyExpr_literal (P : PauliString n) (V base : ℕ) :
    (bellTallyExpr P V base).literal ≤ 2+4*V := by
  have h : (bellPlusCount P V base).literal ≤ 1 := by
    induction V generalizing base with
    | zero => simp [bellPlusCount, NatExpr.literal]
    | succ V ih =>
      simp only [bellPlusCount, NatExpr.literal]
      exact max_le (row_literal _ _ _) (ih _)
  simp only [bellTallyExpr, RatExpr.literal, IntExpr.literal, NatExpr.literal]
  omega

theorem bellRatioExpr_size (P : PauliString n) (VJ VE baseJ baseE : ℕ) :
    (bellRatioExpr P VJ VE baseJ baseE).size ≤ 140 + 10*((VJ+VE)*(3+6*n)) := by
  refine (RatExpr.size_divSafe_le _ _).trans ?_
  have := bellTallyExpr_size P VJ baseJ
  have := bellTallyExpr_size P VE baseE
  rw [Nat.add_mul]
  omega

theorem bellRatioExpr_span (P : PauliString n) (VJ VE baseJ baseE : ℕ) :
    (bellRatioExpr P VJ VE baseJ baseE).span ≤ max (baseJ+VJ*(2*n)) (baseE+VE*(2*n)) :=
  (RatExpr.span_divSafe_le _ _).trans (max_le_max (bellTallyExpr_span P _ _) (bellTallyExpr_span P _ _))

theorem bellRatioExpr_literal (P : PauliString n) (VJ VE baseJ baseE : ℕ) :
    (bellRatioExpr P VJ VE baseJ baseE).literal ≤ 2+4*(VJ+VE) := by
  refine (RatExpr.literal_divSafe_le _ _).trans ?_
  have := bellTallyExpr_literal P VJ baseJ
  have := bellTallyExpr_literal P VE baseE
  omega

theorem bellTallyExpr_peak {outs : Fin V → Fin n → Qubit × Qubit}
    (P : PauliString n) (hrows : BellRows mem base outs) :
    (bellTallyExpr P V base).peak mem ≤ 2+4*V := by
  obtain ⟨_, he, hp⟩ := bellPlusCount_spec P hrows
  simp only [bellTallyExpr, RatExpr.peak, IntExpr.peak, NatExpr.peak, NatExpr.eval]
  omega

theorem bellRatioExpr_peak {J : Fin VJ → Fin n → Qubit × Qubit}
    {E : Fin VE → Fin n → Qubit × Qubit} (P : PauliString n)
    (hj : BellRows mem baseJ J) (he : BellRows mem baseE E) :
    (bellRatioExpr P VJ VE baseJ baseE).peak mem ≤ 16*(VJ+1)*(VE+1) := by
  have hx := bellTallyExpr_peak P hj
  have hy := bellTallyExpr_peak P he
  exact ((RatExpr.divSafe_peak_le _ _ mem (2+4*VJ) (2+4*VE)
    (by omega) (by omega) hx hy)).trans (by nlinarith)

end WUP.PauliTomography
