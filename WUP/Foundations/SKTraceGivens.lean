import WUP.Foundations.SKTraceRows
import WUP.Foundations.SKTraceDiag

/-! Givens elimination with width and work bounds independent of accuracy hypotheses.
Loop control and index comparisons are charged N per iteration. Appending copies the
spine of the accumulated prefix, sharing immutable gates and the right list. -/

namespace WUP.Foundations.SKTrace

variable {N B B_cut w : ℕ} {M : Matrix (Fin N) (Fin N) FPC}

def tGivensColAuxC (B B_cut : ℕ) (j : Fin N) :
    (m : ℕ) → m ≤ N → Matrix (Fin N) (Fin N) FPC →
    Calc (List (FPTwoLevel N) × Matrix (Fin N) (Fin N) FPC)
  | 0, _, M => Calc.pure ([], M)
  | m + 1, hm, M =>
      (tGivensColAuxC B B_cut j m (Nat.le_of_succ_le hm) M).bind fun res =>
      let i : Fin N := ⟨m, hm⟩
      if hji : j < i then
        (tGivensStepC B B_cut j i (ne_of_lt hji) res.2).bind fun step =>
        Calc.tick (N + res.1.length) (Calc.pure (res.1 ++ [step.1], step.2))
      else Calc.tick N (Calc.pure res)

@[simp] lemma tGivensColAuxC_raw (B B_cut : ℕ) (j : Fin N) (m : ℕ) (hm : m ≤ N)
    (M : Matrix (Fin N) (Fin N) FPC) :
    (tGivensColAuxC B B_cut j m hm M).raw = fpGivensColAuxC B B_cut j m hm M := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [tGivensColAuxC, fpGivensColAuxC, Calc.bind_raw, ih]
    split_ifs <;> simp only [Calc.tick_raw, Calc.pure_raw, Calc.bind_raw, tGivensStepC_raw]

def tGivensOuterC (B B_cut : ℕ) :
    (k : ℕ) → k ≤ N → Matrix (Fin N) (Fin N) FPC →
    Calc (List (FPTwoLevel N) × Matrix (Fin N) (Fin N) FPC)
  | 0, _, M => Calc.pure ([], M)
  | k + 1, hk, M =>
      (tGivensOuterC B B_cut k (Nat.le_of_succ_le hk) M).bind fun res =>
      (tGivensColAuxC B B_cut ⟨k, hk⟩ N (le_refl N) res.2).bind fun colRes =>
      Calc.tick (N + res.1.length) (Calc.pure (res.1 ++ colRes.1, colRes.2))

@[simp] lemma tGivensOuterC_raw (B B_cut k : ℕ) (hk : k ≤ N)
    (M : Matrix (Fin N) (Fin N) FPC) :
    (tGivensOuterC B B_cut k hk M).raw = fpGivensOuterC B B_cut k hk M := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [tGivensOuterC, fpGivensOuterC, Calc.bind_raw, ih, tGivensColAuxC_raw,
      Calc.tick_raw, Calc.pure_raw]

def tGivensDecompC (hN : 2 ≤ N) (B B_cut : ℕ) (M : Matrix (Fin N) (Fin N) FPC) :
    Calc (List (FPTwoLevel N)) :=
  (tGivensOuterC B B_cut N (le_refl N) M).bind fun res =>
  (tDiagDecompAuxC hN B res.2 N (le_refl N)).bind fun diagList =>
  Calc.tick (N + res.1.length) (Calc.pure (res.1 ++ diagList))

@[simp] lemma tGivensDecompC_raw (hN : 2 ≤ N) (B B_cut : ℕ) (M : Matrix (Fin N) (Fin N) FPC) :
    (tGivensDecompC hN B B_cut M).raw = fpGivensDecompC hN B B_cut M := by
  simp only [tGivensDecompC, fpGivensDecompC, Calc.bind_raw, tGivensOuterC_raw,
    tDiagDecompAuxC_raw, Calc.tick_raw, Calc.pure_raw]

private def advance (a b n : ℕ) := a + b * a + (n + 4)

private lemma advance_bound {a b n x y t : ℕ} (hw : 0 < w) (hx : x ≤ a * w)
    (hy : y ≤ b * (a * w)) (ht : t ≤ n) :
    x + (y + (1 + t + 1) + 1) + 1 ≤ advance a b n * w ∧
    a * w ≤ advance a b n * w ∧ b * (a * w) ≤ advance a b n * w := by
  unfold advance
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
  have h := Nat.le_mul_of_pos_right (n + 4) hw
  omega

def kGivensColAux (N : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => advance (kGivensColAux N m) (kGivensStep N) (N + m)

lemma kGivensColAux_pos (N m : ℕ) : 0 < kGivensColAux N m := by
  cases m <;> simp only [kGivensColAux, advance] <;> omega

lemma tGivensColAuxC_bound (j : Fin N) {m : ℕ} (hm : m ≤ N) (hw : B < w)
    (hcut : B_cut < w) (hf : MFit w M) :
    (tGivensColAuxC B B_cut j m hm M).price ≤ kGivensColAux N m * w ∧
    (fpGivensColAuxC B B_cut j m hm M).val.1.length ≤ m ∧
    (∀ g ∈ (fpGivensColAuxC B B_cut j m hm M).val.1, TFit (kGivensColAux N m * w) g) ∧
    MFit (kGivensColAux N m * w) (fpGivensColAuxC B B_cut j m hm M).val.2 := by
  have hpos : 0 < w := Nat.zero_lt_of_lt hw
  induction m with
  | zero =>
    simp only [tGivensColAuxC, fpGivensColAuxC, Calc.pure_price, SynthComp.pure_val,
      kGivensColAux, one_mul]
    exact ⟨hpos, le_rfl, by simp, hf⟩
  | succ m ih =>
    obtain ⟨hp, hl, hg, ha⟩ := ih (Nat.le_of_succ_le hm)
    have hle := Nat.le_mul_of_pos_left w (kGivensColAux_pos N m)
    simp only [tGivensColAuxC, fpGivensColAuxC, Calc.bind_price, tGivensColAuxC_raw,
      SynthComp.bind_val, kGivensColAux]
    split_ifs with hji
    · obtain ⟨hs, ht, hu⟩ := tGivensStepC_bound (ne_of_lt hji)
        (hw.trans_le hle) (hcut.trans_le hle) ha
      obtain ⟨he, h1, h2⟩ := advance_bound hpos hp hs (Nat.add_le_add_left hl N)
      simp only [Calc.bind_price, Calc.tick_price, Calc.pure_price, SynthComp.bind_val,
        SynthComp.pure_val, List.length_append, List.length_singleton]
      refine ⟨he, Nat.succ_le_succ hl, ?_, hu.mono h2⟩
      intro g h
      rcases List.mem_append.mp h with h | h
      · exact (hg g h).mono h1
      · rw [List.mem_singleton.mp h]
        exact ht.mono h2
    · obtain ⟨he, h1, _⟩ := advance_bound hpos hp
        (Nat.zero_le (kGivensStep N * (kGivensColAux N m * w))) (Nat.le_add_right N m)
      simp only [Calc.tick_price, Calc.pure_price, SynthComp.pure_val]
      exact ⟨by omega, hl.trans (Nat.le_succ m), fun g h => (hg g h).mono h1, ha.mono h1⟩

def kGivensOuter (N : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => advance (kGivensOuter N k) (kGivensColAux N N) (N + k * N)

lemma kGivensOuter_pos (N k : ℕ) : 0 < kGivensOuter N k := by
  cases k <;> simp only [kGivensOuter, advance] <;> omega

lemma tGivensOuterC_bound {k : ℕ} (hk : k ≤ N) (hw : B < w)
    (hcut : B_cut < w) (hf : MFit w M) :
    (tGivensOuterC B B_cut k hk M).price ≤ kGivensOuter N k * w ∧
    (fpGivensOuterC B B_cut k hk M).val.1.length ≤ k * N ∧
    (∀ g ∈ (fpGivensOuterC B B_cut k hk M).val.1, TFit (kGivensOuter N k * w) g) ∧
    MFit (kGivensOuter N k * w) (fpGivensOuterC B B_cut k hk M).val.2 := by
  have hpos : 0 < w := Nat.zero_lt_of_lt hw
  induction k with
  | zero =>
    simp only [tGivensOuterC, fpGivensOuterC, Calc.pure_price, SynthComp.pure_val,
      kGivensOuter, one_mul, zero_mul]
    exact ⟨hpos, le_rfl, by simp, hf⟩
  | succ k ih =>
    obtain ⟨hp, hl, hg, ha⟩ := ih (Nat.le_of_succ_le hk)
    have hle := Nat.le_mul_of_pos_left w (kGivensOuter_pos N k)
    obtain ⟨hs, hm, ht, hu⟩ := tGivensColAuxC_bound ⟨k, hk⟩ (le_refl N)
      (hw.trans_le hle) (hcut.trans_le hle) ha
    obtain ⟨he, h1, h2⟩ := advance_bound hpos hp hs (Nat.add_le_add_left hl N)
    simp only [tGivensOuterC, fpGivensOuterC, Calc.bind_price, tGivensOuterC_raw,
      SynthComp.bind_val, kGivensOuter, Calc.tick_price, Calc.pure_price,
      SynthComp.pure_val, List.length_append]
    refine ⟨he, ?_, ?_, hu.mono h2⟩
    · rw [Nat.succ_mul]
      exact Nat.add_le_add hl hm
    · intro g h
      rcases List.mem_append.mp h with h | h
      · exact (hg g h).mono h1
      · exact (ht g h).mono h2

def kGivensDecomp (N : ℕ) :=
  advance (kGivensOuter N N) (kDiagDecompAux N N) (N + N * N)

lemma kGivensDecomp_pos (N : ℕ) : 0 < kGivensDecomp N := by
  unfold kGivensDecomp advance
  omega

lemma tGivensDecompC_bound {hN : 2 ≤ N} (hw : B < w) (hcut : B_cut < w) (hf : MFit w M) :
    (tGivensDecompC hN B B_cut M).price ≤ kGivensDecomp N * w ∧
    ∀ g ∈ (fpGivensDecompC hN B B_cut M).val, TFit (kGivensDecomp N * w) g := by
  obtain ⟨hp, hl, hg, ha⟩ := tGivensOuterC_bound (le_refl N) hw hcut hf
  have hle := Nat.le_mul_of_pos_left w (kGivensOuter_pos N N)
  obtain ⟨hs, ht⟩ := tDiagDecompAuxC_bound hN (le_refl N) (hw.trans_le hle) ha
  obtain ⟨he, h1, h2⟩ := advance_bound (Nat.zero_lt_of_lt hw) hp hs (Nat.add_le_add_left hl N)
  simp only [tGivensDecompC, fpGivensDecompC, Calc.bind_price, tGivensOuterC_raw,
    SynthComp.bind_val, kGivensDecomp, Calc.tick_price, Calc.pure_price, SynthComp.pure_val]
  refine ⟨he, ?_⟩
  intro g h
  rcases List.mem_append.mp h with h | h
  · exact (hg g h).mono h1
  · exact (ht g h).mono h2

end WUP.Foundations.SKTrace

