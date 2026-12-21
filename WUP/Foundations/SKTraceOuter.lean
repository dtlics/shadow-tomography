import WUP.Foundations.SKTraceTabulate
import WUP.Foundations.SKTraceScalar
import WUP.Foundations.SKTraceGivens
import WUP.Foundations.SKTraceTwo
import WUP.Foundations.SKTraceWord

namespace WUP.Foundations.SKTrace

noncomputable section

/-- Decode the row and column as q-bit indices, read both signed components, clamp
and rescale each once, and store the pair. The bulk event covers both index
traversals, reads at actual input widths, and the output slot at working precision. -/
private def readCell (q b B : ℕ) (z : FPC) : Calc FPC :=
  let x := tClampShiftC b B z.1
  let y := tClampShiftC b B z.2
  ⟨⟨(x.raw.val, y.raw.val), x.raw.steps + y.raw.steps⟩,
    Event.block (4 * q + z.1.natAbs.size + z.2.natAbs.size + 2 * B + 8) ::
      (x.events ++ y.events)⟩

private theorem readCell_price {q b B w : ℕ} {z : FPC}
    (hq : q < w) (hw : B < w) (hb : b < w) (hz : CFit w z) :
    (readCell q b B z).price ≤ 32 * w := by
  have hx := (tClampShiftC_bound hw hb hz.1).1
  have hy := (tClampShiftC_bound hw hb hz.2).1
  have hr : z.1.natAbs.size ≤ w := Nat.size_le.mpr hz.1
  have hi : z.2.natAbs.size ≤ w := Nat.size_le.mpr hz.2
  simp only [Calc.price, readCell, List.map_cons, List.sum_cons, List.map_append,
    List.sum_append, Event.volume_block] at hx hy ⊢
  omega

def tRescaleMatC (q b B : ℕ) (U : FiniteEntryMat q b) :
    Calc (Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) FPC) :=
  Calc.tabulate fun i => Calc.tabulate fun j =>
    readCell q b B (U (finQubitEquiv q i) (finQubitEquiv q j))

@[simp] theorem tRescaleMatC_raw (q b B : ℕ) (U : FiniteEntryMat q b) :
    (tRescaleMatC q b B U).raw = fpRescaleMatC q b B U := rfl

theorem tRescaleMatC_bound {q b B w : ℕ} {U : FiniteEntryMat q b}
    (hq : q < w) (hw : B < w) (hb : b < w) (hf : MFit w U) :
    (tRescaleMatC q b B U).price ≤ 2^q * (2^q * (32 * w)) ∧
    MFit (4 * w) (fpRescaleMatC q b B U).val := by
  constructor
  · unfold tRescaleMatC
    apply Calc.tabulate_bound
    intro i
    apply Calc.tabulate_bound
    intro j
    exact readCell_price hq hw hb (hf _ _)
  · intro i j
    have h := hf (finQubitEquiv q i) (finQubitEquiv q j)
    exact ⟨(tClampShiftC_bound hw hb h.1).2, (tClampShiftC_bound hw hb h.2).2⟩


private def setup (width : ℕ) {α : Type} (x : Calc α) : Calc α :=
  ⟨x.raw, Event.block (128 * width) :: x.events⟩

private lemma setup_raw (width : ℕ) {α : Type} (x : Calc α) :
    (setup width x).raw = x.raw := rfl

private lemma setup_price (width : ℕ) {α : Type} (x : Calc α) :
    (setup width x).price = x.price + 128 * width + 1 := by
  simp only [Calc.price, setup, List.map_cons, List.sum_cons, Event.volume_block]
  omega

/-- The setup event covers reading q,p, the arity test, and the fixed affine
schedule for the two cutoffs, entry precision, gate precision and working
precision. The net precision is a hardwired constant. All schedule operands
and intermediate results are bounded by the final working precision. -/
def tFiniteSynthComp (q p : ℕ) (U : FiniteEntryMat q (finiteEntryBits q p)) :
    Calc (List (CliffordTGate q)) :=
  setup (finiteWorkBits q p) <|
    if hq : 1 ≤ q then
      have hN : 2 ≤ 2 ^ q := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hq
      let B := finiteWorkBits q p
      (tRescaleMatC q (finiteEntryBits q p) B U).bind fun M =>
      (tGivensDecompC hN B (finiteGivensCutBits q p) M).bind fun l =>
      (tTwoLevelListToElemC q B (finiteBarencoCutBits q p) l).bind fun gs =>
      tCompileElemWordC (finiteGatePrecBits q p) B gs
    else Calc.atom ⟨[], 1⟩ 0

@[simp] theorem tFiniteSynthComp_raw (q p : ℕ) (U : FiniteEntryMat q (finiteEntryBits q p)) :
    (tFiniteSynthComp q p U).raw = finiteSynthComp q p U := by
  unfold tFiniteSynthComp finiteSynthComp
  rw [setup_raw]
  split
  · simp only [Calc.bind_raw, tRescaleMatC_raw, tGivensDecompC_raw,
      tTwoLevelListToElemC_raw, tCompileElemWordC_raw]
  · rfl

private theorem work_le (q p : ℕ) :
    finiteWorkBits q p < (finiteWorkBits q 1 + 1) * (p + 1) := by
  rw [Nat.mul_add, Nat.mul_one]
  have h : 654 ≤ finiteWorkBits q 1 + 1 := by
    unfold finiteWorkBits finiteGatePrecBits
    omega
  have hm := Nat.mul_le_mul_right p h
  unfold finiteWorkBits finiteGatePrecBits finiteBarencoCutBits finiteGivensCutBits at hm ⊢
  omega

private theorem outer_poly (p a d c n g t m : ℕ) :
    let w := c * (p+1)
    n * (n * (32 * w)) + g * (4 * w) + t * (g * (4 * w)) + 132 * w +
        (m + 1) * (a * w^d * (t * (g * (4 * w)))) ≤
      ((n * n * 32 + g * 4 + t * g * 4 + 132) * c +
        (m + 1) * a * c^d * t * g * 4 * c) * (p+1)^(d+1) := by
  dsimp only
  have h := Nat.mul_le_mul_left ((n * n * 32 + g * 4 + t * g * 4 + 132) * c)
    (show p+1 ≤ (p+1)^(d+1) by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < p+1)
        (show 1 ≤ d+1 by omega))
  rw [mul_pow, pow_succ]
  rw [pow_succ] at h
  linarith only [h]


private theorem stages_add {x y z r X Y Z R B w : ℕ} (hw : B < w)
    (hx : x ≤ X) (hy : y ≤ Y) (hz : z ≤ Z) (hr : r ≤ R) :
    x + (y + (z + r + 1) + 1) + 1 + 128 * B + 1 ≤ X + Y + Z + 132 * w + R := by
  omega

/- At fixed arity both intermediate list lengths have uniform bounds. The first
three stages increase the working width by arity-dependent factors. Only the
last stage uses a polynomial in gate precision, so the linear envelope for
width costs one additional degree. -/
set_option maxHeartbeats 1200000 in
theorem tFiniteSynthComp_bound (q : ℕ) :
    ∃ A d : ℕ, ∀ {p : ℕ} {U : FiniteEntryMat q (finiteEntryBits q p)},
      1 ≤ p → MFit (finiteEntryBits q p + 2) U →
      (tFiniteSynthComp q p U).price ≤ A * (p+1)^d := by
  obtain ⟨a,d,hwc⟩ := tCompileElemWordC_bound q
  let n := 2^q
  let g := kGivensDecomp n
  let lmax := n^2 + n
  let m := lmax * (10 * 3^q)
  let t := kTwoLevelListToElem q lmax
  let c := finiteWorkBits q 1 + 1
  refine ⟨(n * n * 32 + g * 4 + t * g * 4 + 132) * c +
    (m + 1) * a * c^d * t * g * 4 * c, d+1, ?_⟩
  intro p U _hp hf
  apply le_trans _ (outer_poly p a d c n g t m)
  let w := c * (p+1)
  have hw : finiteWorkBits q p < w := work_le q p
  have hcut : finiteGivensCutBits q p < w ∧ finiteBarencoCutBits q p < w ∧
      q < w ∧ finiteEntryBits q p + 2 ≤ w ∧ finiteGatePrecBits q p + 1 ≤ w := by
    unfold finiteWorkBits finiteGatePrecBits finiteBarencoCutBits finiteGivensCutBits at hw
    unfold finiteGatePrecBits finiteBarencoCutBits finiteGivensCutBits finiteEntryBits
    omega
  obtain ⟨hg,hb,hq',hf',hpg⟩ := hcut
  unfold tFiniteSynthComp
  rw [setup_price]
  split
  next hq =>
    have hN : 2 ≤ 2 ^ q := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) hq
    have h4 : w ≤ 4*w := by omega
    obtain ⟨hr,hm⟩ := tRescaleMatC_bound (b := finiteEntryBits q p) hq' hw
      (by omega) (hf.mono hf')
    obtain ⟨hgp,hl⟩ := tGivensDecompC_bound (hN := hN) (hw.trans_le h4) (hg.trans_le h4) hm
    let M := (fpRescaleMatC q (finiteEntryBits q p) (finiteWorkBits q p) U).val
    let l := (fpGivensDecompC hN (finiteWorkBits q p) (finiteGivensCutBits q p) M).val
    have hlen : l.length ≤ lmax := (fpGivensDecompC_len_steps hN _ _ M).1
    have hg4 : w ≤ g * (4*w) := h4.trans (Nat.le_mul_of_pos_left _ (kGivensDecomp_pos n))
    obtain ⟨htp,he⟩ := tTwoLevelListToElemC_bound (l := l) hq
      (hw.trans_le hg4) (hb.trans_le hg4) hl
    have hmono := Nat.mul_le_mul_right (g * (4*w)) (kTwoLevelListToElem_mono q hlen)
    have ht := htp.trans hmono
    let gs := (fpTwoLevelListToElemC q (finiteWorkBits q p) (finiteBarencoCutBits q p) l).val
    have hgs : gs.length ≤ m := (tTwoLevelListToElemC_length (l := l) hq).trans
      (Nat.mul_le_mul_right _ hlen)
    have ht4 : w ≤ t * (g * (4*w)) :=
      hg4.trans (Nat.le_mul_of_pos_left _ (kTwoLevelListToElem_pos q lmax))
    have hword := hwc (gs := gs) (p := finiteGatePrecBits q p)
      (by unfold finiteGatePrecBits; omega) (hw.trans_le ht4) (fun x hx => (he x hx).mono hmono)
    have hw' := hword.trans (Nat.mul_le_mul (Nat.add_le_add_right hgs 1)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left a (Nat.pow_le_pow_left hpg d))))
    simp only [Calc.bind_price, tRescaleMatC_raw, tGivensDecompC_raw, tTwoLevelListToElemC_raw]
    exact stages_add hw hr hgp ht hw'
  next =>
    rw [Calc.atom_price]
    omega

end
end WUP.Foundations.SKTrace
