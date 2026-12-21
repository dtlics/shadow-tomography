import WUP.PauliTomography.UniformRatBound

/-! A left fold duplicates the earlier denominator, whose own size grows
linearly. Tracking denominator size separately gives a quadratic syntax bound. -/

namespace WUP.PauliTomography.RatExpr

def sumFin : {m : ℕ} → (Fin m → RatExpr) → RatExpr
  | 0, _ => ofNat (.const 0)
  | m+1, f => (sumFin (fun i : Fin m => f i.castSucc)).add (f (Fin.last m))

theorem rep_sumFin {m : ℕ} {mem : ℕ → ℕ} {f : Fin m → RatExpr} {q : Fin m → RatPair}
    (h : ∀ i, (f i).Rep mem (q i)) : (sumFin f).Rep mem (RatPair.sumFin q) := by
  induction m with
  | zero => exact ⟨by simp [sumFin, RatPair.sumFin, ofNat, ofInt, RatPair.ofNat, NatExpr.eval], rfl⟩
  | succ m ih =>
    rw [sumFin, RatPair.sumFin]
    exact (ih (f := fun i => f i.castSucc) (q := fun i => q i.castSucc) (fun i => h _)).add (h _)

private theorem size_add_exact (x y : RatExpr) :
    (x.add y).size = x.size + y.size + 2 * (x.den.size + y.den.size) + 7 := by
  simp only [size, IntExpr.size, add, IntExpr.scale, IntExpr.add, NatExpr.size]
  omega

def sumSize (m S : ℕ) := 3 + (3*S+9)*m + (S+1)*m*m

theorem sumFin_size {m S : ℕ} (f : Fin m → RatExpr) (h : ∀ i, (f i).size ≤ S) :
    (sumFin f).size ≤ sumSize m S ∧ (sumFin f).den.size ≤ 1+(S+1)*m := by
  induction m with
  | zero => simp [sumFin, sumSize, size, IntExpr.size, ofNat, ofInt, IntExpr.ofNat, NatExpr.size]
  | succ m ih =>
    obtain ⟨hs,hd⟩ := ih (fun i => f i.castSucc) (fun i => h _)
    have hl := h (Fin.last m)
    have hl' : (f (Fin.last m)).den.size ≤ S := (Nat.le_add_left _ _).trans hl
    rw [sumFin]
    constructor
    · rw [size_add_exact]
      have eq : sumSize (m+1) S = sumSize m S + (3*S+9) + 2*((S+1)*m) + (S+1) := by
        unfold sumSize
        ring
      rw [eq]
      omega
    · simp only [add, NatExpr.size, Nat.mul_succ]
      omega

theorem sumFin_span {m M : ℕ} (f : Fin m → RatExpr) (h : ∀ i, (f i).span ≤ M) :
    (sumFin f).span ≤ M := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    rw [sumFin]
    exact (span_add_le _ _).trans (max_le (ih _ fun i => h _) (h _))

theorem sumFin_literal {m L : ℕ} (f : Fin m → RatExpr) (hL : 1 ≤ L) (h : ∀ i, (f i).literal ≤ L) :
    (sumFin f).literal ≤ L := by
  induction m with
  | zero => exact hL
  | succ m ih =>
    rw [sumFin]
    exact (literal_add_le _ _).trans (max_le (ih _ fun i => h _) (h _))

end WUP.PauliTomography.RatExpr
