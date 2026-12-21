import WUP.Foundations.SKTraceTabulate
import WUP.Foundations.StructuralSK

namespace WUP.Foundations.SKTrace

private theorem fit_dyadic {b : ℕ} {a : ℤ} (ha : |dyadic b a| ≤ 2) :
    ZFit (b + 2) a := by
  have hscale : (a.natAbs : ℝ) = |dyadic b a| * (2 : ℝ) ^ b := by
    unfold dyadic
    rw [abs_mul, abs_of_pos (two_rpow_neg_pos b), mul_assoc,
      mul_comm ((2 : ℝ) ^ (-(b : ℝ))) ((2 : ℝ) ^ b), two_rpow_neg_mul_two_pow,
      mul_one, ← Int.cast_abs, ← Int.natCast_natAbs]
    rfl
  have hlt : (a.natAbs : ℝ) < (2 : ℝ) ^ (b + 2) := by
    rw [hscale, pow_add, mul_comm |dyadic b a|]
    exact mul_lt_mul_of_pos_left (ha.trans_lt (by norm_num)) (by positivity)
  unfold ZFit
  exact_mod_cast hlt

/-- The same width bound works for every compatible unitary, also at precision zero. -/
theorem MFit.of_unitary {ι : Type} [Fintype ι] [DecidableEq ι] {b : ℕ}
    {V : Matrix ι ι FPC} {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (h : ∀ x y, ‖decodeFiniteEntry b (V x y) - U x y‖ ≤ (2 : ℝ)^(-(b:ℝ))) :
    MFit (b + 2) V := by
  intro x y
  have hn : ‖decodeFiniteEntry b (V x y)‖ ≤ 2 := by
    linarith only [norm_sub_norm_le (decodeFiniteEntry b (V x y)) (U x y),
      unitary_entry_norm_le_one hU x y, h x y, two_rpow_neg_le_one b]
  exact ⟨fit_dyadic ((Complex.abs_re_le_norm _).trans hn),
    fit_dyadic ((Complex.abs_im_le_norm _).trans hn)⟩

theorem MFit.controlled {c q b : ℕ} {V : FiniteEntryMat q b} (h : MFit (b+2) V) :
    MFit (b+2) (controlledFiniteEntryMat c q b V) := by
  intro x y
  simp only [controlledFiniteEntryMat, Matrix.of_apply]
  split_ifs
  · exact h _ _
  · exact CFit.one (by omega)
  · exact CFit.zero _
  · exact CFit.zero _

/-- The three tests scan at most c, c and q bits. The first block covers both
binary index traversals, control tests, suffix extraction and routing. The second
covers writing a shifted one (a single set bit and b zeros) or zero, and reading
and storing both signed fields at their actual widths. -/
private def controlledCell (c q b : ℕ) (V : FiniteEntryMat q b)
    (x y : Fin (c+q) → Qubit) : Calc FPC :=
  let z := controlledFiniteEntryMat c q b V x y
  Calc.tick (2 * b + 2 * z.1.natAbs.size + 2 * z.2.natAbs.size + 8)
    (Calc.atom (SynthComp.pure z) (16 * (c + q + 1)))

private def controlledRow (c q b : ℕ) (V : FiniteEntryMat q b)
    (x : Fin (c+q) → Qubit) : Calc ((Fin (c+q) → Qubit) → FPC) :=
  let f := controlledCell c q b V x
  ⟨SynthComp.pure (fun y => (f y).raw.val), Calc.scan (List.ofFn (finQubitEquiv (c+q))) f⟩

def tControlledFiniteEntryMat (c q b : ℕ) (V : FiniteEntryMat q b) :
    Calc (FiniteEntryMat (c+q) b) :=
  let f := controlledRow c q b V
  ⟨SynthComp.pure (Matrix.of fun x => (f x).raw.val),
   Calc.scan (List.ofFn (finQubitEquiv (c+q))) f⟩

@[simp] theorem tControlledFiniteEntryMat_raw (c q b : ℕ) (V : FiniteEntryMat q b) :
    (tControlledFiniteEntryMat c q b V).raw = SynthComp.pure (controlledFiniteEntryMat c q b V) :=
  rfl

def kControlled (c q : ℕ) : ℕ :=
  2^(c+q) * (2^(c+q) * (16 * (c+q) + 40))

theorem tControlledFiniteEntryMat_bound {c q b : ℕ} {V : FiniteEntryMat q b}
    (h : MFit (b+2) V) :
    (tControlledFiniteEntryMat c q b V).price ≤ kControlled c q * (b+1) ∧
    MFit (b+2) (controlledFiniteEntryMat c q b V) := by
  have hc := MFit.controlled (c := c) h
  refine ⟨?_, hc⟩
  have cell : ∀ x y, (controlledCell c q b V x y).price ≤
      (16 * (c+q) + 40) * (b+1) := by
    intro x y
    have hr := Nat.size_le.mpr (hc x y).1
    have hi := Nat.size_le.mpr (hc x y).2
    simp only [controlledCell, Calc.tick_price, Calc.atom_price, Nat.add_mul, Nat.mul_add]
    omega
  have row : ∀ x, (controlledRow c q b V x).price ≤
      2^(c+q) * ((16 * (c+q) + 40) * (b+1)) := by
    intro x
    simpa only [List.length_ofFn, Calc.price, controlledRow] using Calc.scan_bound
      (List.ofFn (finQubitEquiv (c+q))) (controlledCell c q b V x) (cell x)
  simpa only [List.length_ofFn, Calc.price, tControlledFiniteEntryMat, kControlled, Nat.mul_assoc] using Calc.scan_bound
    (List.ofFn (finQubitEquiv (c+q))) (controlledRow c q b V) row

end WUP.Foundations.SKTrace

