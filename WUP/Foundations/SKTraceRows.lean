import WUP.Foundations.SKTraceCtrlMat

/-! The trace for one elimination. Column pairs are tabulated once and reused for both
rows. The returned dense matrix uses a fresh table of references to immutable entries. -/

namespace WUP.Foundations.SKTrace
open BigOperators Matrix

def tRowPairColC (B : ℕ) (G : Matrix Qubit Qubit FPC) (a b : FPC) : Calc (FPC × FPC) :=
  (tcMulC B (G 0 0) a).bind fun p00 =>
  (tcMulC B (G 0 1) b).bind fun p01 =>
  (tcAddC B p00 p01).bind fun r0 =>
  (tcMulC B (G 1 0) a).bind fun p10 =>
  (tcMulC B (G 1 1) b).bind fun p11 =>
  (tcAddC B p10 p11).bind fun r1 =>
  Calc.pure (r0, r1)

@[simp] theorem tRowPairColC_raw (B : ℕ) (G : Matrix Qubit Qubit FPC) (a b : FPC) :
    (tRowPairColC B G a b).raw = fpRowPairColC B G a b := by
  simp only [tRowPairColC, Calc.bind_raw, Calc.pure_raw, tcMulC_raw, tcAddC_raw,
    fpRowPairColC]

def kRowPairCol : ℕ := 4 * kcMul + 2 * kcAdd * kcMul + 7

theorem kRowPairCol_pos : 0 < kRowPairCol := by unfold kRowPairCol; omega

theorem tRowPairColC_bound {B w : ℕ} {G : Matrix Qubit Qubit FPC} {a b : FPC}
    (hw : B < w) (hG : MFit w G) (ha : CFit w a) (hb : CFit w b) :
    (tRowPairColC B G a b).price ≤ kRowPairCol * w ∧
    CFit (kRowPairCol * w) (fpRowPairColC B G a b).val.1 ∧
    CFit (kRowPairCol * w) (fpRowPairColC B G a b).val.2 := by
  obtain ⟨p00, h00⟩ := tcMulC_bound hw (hG 0 0) ha
  obtain ⟨p01, h01⟩ := tcMulC_bound hw (hG 0 1) hb
  obtain ⟨p10, h10⟩ := tcMulC_bound hw (hG 1 0) ha
  obtain ⟨p11, h11⟩ := tcMulC_bound hw (hG 1 1) hb
  have hw' := hw.trans_le (Nat.le_mul_of_pos_left w kcMul_pos)
  obtain ⟨p0, h0⟩ := tcAddC_bound hw' h00 h01
  obtain ⟨p1, h1⟩ := tcAddC_bound hw' h10 h11
  have hl : kcAdd * (kcMul * w) ≤ kRowPairCol * w := by
    simp only [kRowPairCol, Nat.add_mul, Nat.mul_assoc]
    omega
  refine ⟨?_, h0.mono hl, h1.mono hl⟩
  simp only [tRowPairColC, Calc.bind_price, Calc.pure_price, tcMulC_raw, tcAddC_raw,
    kRowPairCol, Nat.add_mul, Nat.mul_assoc]
  omega

/-- Charge all column calls in index order and a scan to fill the reference table. -/
def tRowUpdateC {N : ℕ} (B : ℕ) (j i : Fin N) (G : Matrix Qubit Qubit FPC)
    (M : Matrix (Fin N) (Fin N) FPC) : Calc (Matrix (Fin N) (Fin N) FPC) :=
  let pairs := fun k => tRowPairColC B G (M j k) (M i k)
  Calc.tick (N * N + N)
    ⟨⟨Matrix.of fun r k =>
          if r = j then (pairs k).raw.val.1
          else if r = i then (pairs k).raw.val.2
          else M r k,
      ∑ k : Fin N, (pairs k).raw.steps⟩,
     (List.finRange N).flatMap fun k => (pairs k).events⟩

@[simp] theorem tRowUpdateC_raw {N : ℕ} (B : ℕ) (j i : Fin N)
    (G : Matrix Qubit Qubit FPC) (M : Matrix (Fin N) (Fin N) FPC) :
    (tRowUpdateC B j i G M).raw = fpRowUpdateC B j i G M := by
  simp only [tRowUpdateC, Calc.tick_raw, tRowPairColC_raw, fpRowUpdateC]

private theorem tabulate_bound {N c : ℕ} (l : List (Fin N)) (f : Fin N → Calc (FPC × FPC))
    (h : ∀ k, (f k).price ≤ c) :
    ((l.flatMap fun k => (f k).events).map Event.volume).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons k l ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.length_cons,
      Nat.succ_mul, Nat.add_comm (l.length * c)]
    exact Nat.add_le_add (h k) ih

def kRowUpdate (N : ℕ) := N * kRowPairCol + (N * N + N + 1) + kRowPairCol

theorem kRowUpdate_pos (N : ℕ) : 0 < kRowUpdate N := by unfold kRowUpdate; omega

theorem tRowUpdateC_bound {N B w : ℕ} (j i : Fin N) {G : Matrix Qubit Qubit FPC}
    {M : Matrix (Fin N) (Fin N) FPC} (hw : B < w) (hG : MFit w G) (hM : MFit w M) :
    (tRowUpdateC B j i G M).price ≤ kRowUpdate N * w ∧
    MFit (kRowUpdate N * w) (fpRowUpdateC B j i G M).val := by
  have hp := fun k => tRowPairColC_bound hw hG (hM j k) (hM i k)
  constructor
  · have ht := tabulate_bound (List.finRange N)
      (fun k => tRowPairColC B G (M j k) (M i k)) (fun k => (hp k).1)
    rw [List.length_finRange] at ht
    have hc := Nat.le_mul_of_pos_right (N * N + N + 1) (show 0 < w by omega)
    simp only [tRowUpdateC, Calc.tick_price]
    simp only [Calc.price]
    unfold kRowUpdate
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc N kRowPairCol]
    omega
  · have hl := Nat.mul_le_mul_right w (show kRowPairCol ≤ kRowUpdate N by
      unfold kRowUpdate; omega)
    intro r k
    simp only [fpRowUpdateC, Matrix.of_apply]
    split
    · exact (hp k).2.1.mono hl
    split
    · exact (hp k).2.2.mono hl
    · exact (hM r k).mono (Nat.le_mul_of_pos_left _ (kRowUpdate_pos N))


private def finishStep {N : ℕ} (B : ℕ) (j i : Fin N) (hji : j ≠ i)
    (M : Matrix (Fin N) (Fin N) FPC) (r : ℤ) :
    Calc (FPTwoLevel N × Matrix (Fin N) (Fin N) FPC) :=
  (tcConjC B (M j j)).bind fun ac =>
  (tcConjC B (M i j)).bind fun bc =>
  (tcNegC B (M i j)).bind fun nb =>
  (tcDivRealC B ac r).bind fun g00 =>
  (tcDivRealC B bc r).bind fun g01 =>
  (tcDivRealC B nb r).bind fun g10 =>
  (tcDivRealC B (M j j) r).bind fun g11 =>
  let G : Matrix Qubit Qubit FPC := !![g00, g01; g10, g11]
  (tMat2ConjTransposeC B G).bind fun Gh =>
  (tRowUpdateC B j i G M).bind fun M' =>
  Calc.tick 4 (Calc.pure (⟨j, i, hji, Gh⟩, M'))

private def kFinish (N : ℕ) : ℕ :=
  15 + 2 * kcConj + kcNeg + 4 * kcDivReal * 1024 +
    kMat2ConjTranspose * kcDivReal * 1024 + kRowUpdate N * kcDivReal * 1024

set_option maxHeartbeats 800000 in
private theorem finishStep_bound {N B w : ℕ} {j i : Fin N} (hji : j ≠ i)
    {M : Matrix (Fin N) (Fin N) FPC} {r : ℤ} (hw : B < w)
    (hM : MFit w M) (hr : ZFit (1024 * w) r) :
    (finishStep B j i hji M r).price ≤ kFinish N * w ∧
    TFit (kFinish N * w) (finishStep B j i hji M r).raw.val.1 ∧
    MFit (kFinish N * w) (finishStep B j i hji M r).raw.val.2 := by
  obtain ⟨pa, ha⟩ := tcConjC_bound hw (hM j j)
  obtain ⟨pb, hb⟩ := tcConjC_bound hw (hM i j)
  obtain ⟨pn, hn⟩ := tcNegC_bound hw (hM i j)
  have h1 : w ≤ 1024 * w := by omega
  have h2 : kcConj * w ≤ 1024 * w := Nat.mul_le_mul_right w (by decide)
  have h3 : kcNeg * w ≤ 1024 * w := Nat.mul_le_mul_right w (by decide)
  have hw' := hw.trans_le h1
  obtain ⟨p00, h00⟩ := tcDivRealC_bound hw' (ha.mono h2) hr
  obtain ⟨p01, h01⟩ := tcDivRealC_bound hw' (hb.mono h2) hr
  obtain ⟨p10, h10⟩ := tcDivRealC_bound hw' (hn.mono h3) hr
  obtain ⟨p11, h11⟩ := tcDivRealC_bound hw' ((hM j j).mono h1) hr
  let G : Matrix Qubit Qubit FPC :=
    !![(fpcDivRealC B (fpcConjC B (M j j)).val r).val, (fpcDivRealC B (fpcConjC B (M i j)).val r).val;
       (fpcDivRealC B (fpcNegC B (M i j)).val r).val, (fpcDivRealC B (M j j) r).val]
  have hG : MFit (kcDivReal * (1024 * w)) G := by
    intro a b
    fin_cases a <;> fin_cases b
    · exact h00
    · exact h01
    · exact h10
    · exact h11
  have hg := h1.trans (Nat.le_mul_of_pos_left _ kcDivReal_pos)
  obtain ⟨pt, ht⟩ := tMat2ConjTransposeC_bound (hw.trans_le hg) hG
  obtain ⟨pu, hu⟩ := tRowUpdateC_bound j i (hw.trans_le hg) hG (hM.mono hg)
  have ht' : kMat2ConjTranspose * (kcDivReal * (1024 * w)) ≤ kFinish N * w := by
    simp only [kFinish, Nat.add_mul, Nat.mul_assoc]; omega
  have hu' : kRowUpdate N * (kcDivReal * (1024 * w)) ≤ kFinish N * w := by
    simp only [kFinish, Nat.add_mul, Nat.mul_assoc]; omega
  refine ⟨?_, ht.mono ht', hu.mono hu'⟩
  simp only [finishStep, Calc.bind_price, Calc.tick_price, Calc.pure_price,
    tcConjC_raw, tcNegC_raw, tcDivRealC_raw, kFinish, Nat.add_mul, Nat.mul_assoc]
  unfold G at pt pu
  omega

private def chooseStep {N : ℕ} (B : ℕ) (j i : Fin N) (hji : j ≠ i)
    (M : Matrix (Fin N) (Fin N) FPC) (r : ℤ) (isSmall : Bool) :
    Calc (FPTwoLevel N × Matrix (Fin N) (Fin N) FPC) :=
  if isSmall then Calc.pure (⟨j, i, hji, fpIdMat2 B⟩, M)
  else finishStep B j i hji M r

/-- The setup event covers reading the two entries, comparison of the precisions,
truncated subtraction, writing the power of two (or zero), and the identity literals. -/
def tGivensStepC {N : ℕ} (B B_cut : ℕ) (j i : Fin N) (hji : j ≠ i)
    (M : Matrix (Fin N) (Fin N) FPC) :
    Calc (FPTwoLevel N × Matrix (Fin N) (Fin N) FPC) :=
  let thresh : ℤ := if B_cut ≤ B then (2 : ℤ) ^ (B - B_cut) else 0
  Calc.tick (8 * (B + B_cut + 1) + N) <|
  (tcNormSqC B (M j j)).bind fun n2a =>
  (tcNormSqC B (M i j)).bind fun n2b =>
  (tAddC B n2a n2b).bind fun n2 =>
  (tSqrtC B n2).bind fun r =>
  (tCmpLeC B r thresh).bind fun isSmall =>
  chooseStep B j i hji M r isSmall

@[simp] theorem tGivensStepC_raw {N : ℕ} (B B_cut : ℕ) (j i : Fin N)
    (hji : j ≠ i) (M : Matrix (Fin N) (Fin N) FPC) :
    (tGivensStepC B B_cut j i hji M).raw = fpGivensStepC B B_cut j i hji M := by
  simp only [tGivensStepC, chooseStep, finishStep, fpGivensStepC, Calc.bind_raw, Calc.pure_raw,
    Calc.tick_raw, tcNormSqC_raw, tAddC_raw, tSqrtC_raw, tCmpLeC_raw, apply_ite Calc.raw,
    tcConjC_raw, tcNegC_raw, tcDivRealC_raw, tMat2ConjTransposeC_raw, tRowUpdateC_raw]

def kGivensStep (N : ℕ) : ℕ := kFinish N + N + 6000

theorem kGivensStep_pos (N : ℕ) : 0 < kGivensStep N := by unfold kGivensStep; omega


set_option maxHeartbeats 800000 in
theorem tGivensStepC_bound {N B B_cut w : ℕ} {j i : Fin N} (hji : j ≠ i)
    {M : Matrix (Fin N) (Fin N) FPC} (hw : B < w) (hcut : B_cut < w) (hM : MFit w M) :
    (tGivensStepC B B_cut j i hji M).price ≤ kGivensStep N * w ∧
    TFit (kGivensStep N * w) (fpGivensStepC B B_cut j i hji M).val.1 ∧
    MFit (kGivensStep N * w) (fpGivensStepC B B_cut j i hji M).val.2 := by
  obtain ⟨pa, ha⟩ := tcNormSqC_bound hw (hM j j)
  obtain ⟨pb, hb⟩ := tcNormSqC_bound hw (hM i j)
  unfold kcNormSq at pa ha pb hb
  obtain ⟨pn, hn⟩ := tAddC_bound (B := B) (by omega) ha hb
  obtain ⟨pr, hr⟩ := tSqrtC_bound (B := B) (by omega) hn
  have hr' := hr.mono (show 4 * (4 * (64 * w)) ≤ 1024 * w by omega)
  have hth : ZFit w (if B_cut ≤ B then (2 : ℤ) ^ (B - B_cut) else 0) := by
    split
    · exact ZFit.one (B := B - B_cut) (by omega)
    · exact ZFit.zero w
  have pc := tCmpLeC_bound (B := B) (by omega) hr' (hth.mono (by omega))
  have hN := Nat.le_mul_of_pos_right N (show 0 < w by omega)
  have hw' := Nat.le_mul_of_pos_left w (kGivensStep_pos N)
  have hf := Nat.mul_le_mul_right w (show kFinish N ≤ kGivensStep N by
    unfold kGivensStep; omega)
  rw [← tGivensStepC_raw]
  simp only [tGivensStepC, Calc.tick_price, Calc.bind_price, Calc.tick_raw, Calc.bind_raw,
    SynthComp.bind_val, tcNormSqC_raw, tAddC_raw, tSqrtC_raw, tCmpLeC_raw]
  generalize (if B_cut ≤ B then (2 : ℤ) ^ (B - B_cut) else 0) = threshold at pc ⊢
  obtain ⟨pf, ht, hu⟩ := finishStep_bound hji hw hM hr'
  generalize (fpCmpLeC B (fpSqrtC B (fpAddC B (fpcNormSqC B (M j j)).val
    (fpcNormSqC B (M i j)).val).val).val threshold).val = small
  unfold chooseStep
  constructor
  · split
    · simp only [Calc.pure_price, kGivensStep, Nat.add_mul]
      omega
    · simp only [kGivensStep, Nat.add_mul]
      omega
  split
  · have hid : MFit w (fpIdMat2 B) := by
      intro a b
      fin_cases a <;> fin_cases b
      · exact CFit.one hw
      · exact CFit.zero w
      · exact CFit.zero w
      · exact CFit.one hw
    exact ⟨hid.mono hw', hM.mono hw'⟩
  · exact ⟨ht.mono hf, hu.mono hf⟩

end WUP.Foundations.SKTrace
