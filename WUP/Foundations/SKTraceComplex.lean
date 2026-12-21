import WUP.Foundations.SKTraceScalar

/-!
# Tracing complex fixed-point operations

Each primitive sees the width of its actual arguments. Products can enlarge the width
before a subsequent sum or difference. A common factor 64 covers four products at
width w, two additions at width 4w, six binds and a pair constructor.
-/

namespace WUP.Foundations.SKTrace

def tcAddC (B : ℕ) (z u : FPC) : Calc FPC :=
  (tAddC B z.1 u.1).bind fun r =>
  (tAddC B z.2 u.2).bind fun i =>
  Calc.pure (r, i)

@[simp] theorem tcAddC_raw (B : ℕ) (z u : FPC) :
    (tcAddC B z u).raw = fpcAddC B z u := by
  simp only [tcAddC, fpcAddC, Calc.bind_raw, Calc.pure_raw, tAddC_raw]

def kcAdd : ℕ := 64

theorem kcAdd_pos : 0 < kcAdd := by decide

theorem tcAddC_bound {B w : ℕ} {z u : FPC}
    (hw : B < w) (hz : CFit w z) (hu : CFit w u) :
    (tcAddC B z u).price ≤ kcAdd * w ∧
      CFit (kcAdd * w) (fpcAddC B z u).val := by
  unfold kcAdd
  obtain ⟨hp1, hx1⟩ := tAddC_bound hw hz.1 hu.1
  obtain ⟨hp2, hx2⟩ := tAddC_bound hw hz.2 hu.2
  constructor
  · simp only [tcAddC, Calc.bind_price, Calc.pure_price]
    omega
  · simp only [fpcAddC, SynthComp.bind_val, SynthComp.pure_val]
    exact ⟨hx1.mono (by omega), hx2.mono (by omega)⟩

def tcSubC (B : ℕ) (z u : FPC) : Calc FPC :=
  (tSubC B z.1 u.1).bind fun r =>
  (tSubC B z.2 u.2).bind fun i =>
  Calc.pure (r, i)

@[simp] theorem tcSubC_raw (B : ℕ) (z u : FPC) :
    (tcSubC B z u).raw = fpcSubC B z u := by
  simp only [tcSubC, fpcSubC, Calc.bind_raw, Calc.pure_raw, tSubC_raw]

def kcSub : ℕ := 64

theorem kcSub_pos : 0 < kcSub := by decide

theorem tcSubC_bound {B w : ℕ} {z u : FPC}
    (hw : B < w) (hz : CFit w z) (hu : CFit w u) :
    (tcSubC B z u).price ≤ kcSub * w ∧
      CFit (kcSub * w) (fpcSubC B z u).val := by
  unfold kcSub
  obtain ⟨hp1, hx1⟩ := tSubC_bound hw hz.1 hu.1
  obtain ⟨hp2, hx2⟩ := tSubC_bound hw hz.2 hu.2
  constructor
  · simp only [tcSubC, Calc.bind_price, Calc.pure_price]
    omega
  · simp only [fpcSubC, SynthComp.bind_val, SynthComp.pure_val]
    exact ⟨hx1.mono (by omega), hx2.mono (by omega)⟩

def tcNegC (B : ℕ) (z : FPC) : Calc FPC :=
  (tNegC B z.1).bind fun r =>
  (tNegC B z.2).bind fun i =>
  Calc.pure (r, i)

@[simp] theorem tcNegC_raw (B : ℕ) (z : FPC) :
    (tcNegC B z).raw = fpcNegC B z := by
  simp only [tcNegC, fpcNegC, Calc.bind_raw, Calc.pure_raw, tNegC_raw]

def kcNeg : ℕ := 64

theorem kcNeg_pos : 0 < kcNeg := by decide

theorem tcNegC_bound {B w : ℕ} {z : FPC}
    (hw : B < w) (hz : CFit w z) :
    (tcNegC B z).price ≤ kcNeg * w ∧
      CFit (kcNeg * w) (fpcNegC B z).val := by
  unfold kcNeg
  obtain ⟨hp1, hx1⟩ := tNegC_bound hw hz.1
  obtain ⟨hp2, hx2⟩ := tNegC_bound hw hz.2
  constructor
  · simp only [tcNegC, Calc.bind_price, Calc.pure_price]
    omega
  · simp only [fpcNegC, SynthComp.bind_val, SynthComp.pure_val]
    exact ⟨hx1.mono (by omega), hx2.mono (by omega)⟩

def tcConjC (B : ℕ) (z : FPC) : Calc FPC :=
  (tNegC B z.2).bind fun i =>
  Calc.pure (z.1, i)

@[simp] theorem tcConjC_raw (B : ℕ) (z : FPC) :
    (tcConjC B z).raw = fpcConjC B z := by
  simp only [tcConjC, fpcConjC, Calc.bind_raw, Calc.pure_raw, tNegC_raw]

def kcConj : ℕ := 64

theorem kcConj_pos : 0 < kcConj := by decide

theorem tcConjC_bound {B w : ℕ} {z : FPC}
    (hw : B < w) (hz : CFit w z) :
    (tcConjC B z).price ≤ kcConj * w ∧
      CFit (kcConj * w) (fpcConjC B z).val := by
  unfold kcConj
  obtain ⟨hp1, hx1⟩ := tNegC_bound hw hz.2
  constructor
  · simp only [tcConjC, Calc.bind_price, Calc.pure_price]
    omega
  · simp only [fpcConjC, SynthComp.bind_val, SynthComp.pure_val]
    exact ⟨hz.1.mono (by omega), hx1.mono (by omega)⟩

def tcMulC (B : ℕ) (z u : FPC) : Calc FPC :=
  (tMulC B z.1 u.1).bind fun ac =>
  (tMulC B z.2 u.2).bind fun bd =>
  (tMulC B z.1 u.2).bind fun ad =>
  (tMulC B z.2 u.1).bind fun bc =>
  (tSubC B ac bd).bind fun re =>
  (tAddC B ad bc).bind fun im =>
  Calc.pure (re, im)

@[simp] theorem tcMulC_raw (B : ℕ) (z u : FPC) :
    (tcMulC B z u).raw = fpcMulC B z u := by
  simp only [tcMulC, fpcMulC, Calc.bind_raw, Calc.pure_raw, tMulC_raw, tSubC_raw, tAddC_raw]

def kcMul : ℕ := 64

theorem kcMul_pos : 0 < kcMul := by decide

theorem tcMulC_bound {B w : ℕ} {z u : FPC}
    (hw : B < w) (hz : CFit w z) (hu : CFit w u) :
    (tcMulC B z u).price ≤ kcMul * w ∧
      CFit (kcMul * w) (fpcMulC B z u).val := by
  unfold kcMul
  have hw4 : B < 4 * w := by omega
  obtain ⟨hp1, hx1⟩ := tMulC_bound hw hz.1 hu.1
  obtain ⟨hp2, hx2⟩ := tMulC_bound hw hz.2 hu.2
  obtain ⟨hp3, hx3⟩ := tMulC_bound hw hz.1 hu.2
  obtain ⟨hp4, hx4⟩ := tMulC_bound hw hz.2 hu.1
  obtain ⟨hp5, hx5⟩ := tSubC_bound hw4 hx1 hx2
  obtain ⟨hp6, hx6⟩ := tAddC_bound hw4 hx3 hx4
  constructor
  · simp only [tcMulC, Calc.bind_price, Calc.pure_price, tMulC_raw]
    omega
  · simp only [fpcMulC, SynthComp.bind_val, SynthComp.pure_val]
    exact ⟨hx5.mono (by omega), hx6.mono (by omega)⟩

def tcNormSqC (B : ℕ) (z : FPC) : Calc ℤ :=
  (tMulC B z.1 z.1).bind fun x2 =>
  (tMulC B z.2 z.2).bind fun y2 =>
  tAddC B x2 y2

@[simp] theorem tcNormSqC_raw (B : ℕ) (z : FPC) :
    (tcNormSqC B z).raw = fpcNormSqC B z := by
  simp only [tcNormSqC, fpcNormSqC, Calc.bind_raw, tMulC_raw, tAddC_raw]

def kcNormSq : ℕ := 64

theorem kcNormSq_pos : 0 < kcNormSq := by decide

theorem tcNormSqC_bound {B w : ℕ} {z : FPC}
    (hw : B < w) (hz : CFit w z) :
    (tcNormSqC B z).price ≤ kcNormSq * w ∧
      ZFit (kcNormSq * w) (fpcNormSqC B z).val := by
  unfold kcNormSq
  have hw4 : B < 4 * w := by omega
  obtain ⟨hp1, hx1⟩ := tMulC_bound hw hz.1 hz.1
  obtain ⟨hp2, hx2⟩ := tMulC_bound hw hz.2 hz.2
  obtain ⟨hp3, hx3⟩ := tAddC_bound hw4 hx1 hx2
  constructor
  · simp only [tcNormSqC, Calc.bind_price, tMulC_raw]
    omega
  · simp only [fpcNormSqC, SynthComp.bind_val]
    exact hx3.mono (by omega)

def tcDivRealC (B : ℕ) (z : FPC) (r : ℤ) : Calc FPC :=
  (tDivC B z.1 r).bind fun re =>
  (tDivC B z.2 r).bind fun im =>
  Calc.pure (re, im)

@[simp] theorem tcDivRealC_raw (B : ℕ) (z : FPC) (r : ℤ) :
    (tcDivRealC B z r).raw = fpcDivRealC B z r := by
  simp only [tcDivRealC, fpcDivRealC, Calc.bind_raw, Calc.pure_raw, tDivC_raw]

def kcDivReal : ℕ := 64

theorem kcDivReal_pos : 0 < kcDivReal := by decide

theorem tcDivRealC_bound {B w : ℕ} {z : FPC} {r : ℤ}
    (hw : B < w) (hz : CFit w z) (hr : ZFit w r) :
    (tcDivRealC B z r).price ≤ kcDivReal * w ∧
      CFit (kcDivReal * w) (fpcDivRealC B z r).val := by
  unfold kcDivReal
  obtain ⟨hp1, hx1⟩ := tDivC_bound hw hz.1 hr
  obtain ⟨hp2, hx2⟩ := tDivC_bound hw hz.2 hr
  constructor
  · simp only [tcDivRealC, Calc.bind_price, Calc.pure_price]
    omega
  · simp only [fpcDivRealC, SynthComp.bind_val, SynthComp.pure_val]
    exact ⟨hx1.mono (by omega), hx2.mono (by omega)⟩

def tcMulRealC (B : ℕ) (r : ℤ) (z : FPC) : Calc FPC :=
  (tMulC B r z.1).bind fun re =>
  (tMulC B r z.2).bind fun im =>
  Calc.pure (re, im)

@[simp] theorem tcMulRealC_raw (B : ℕ) (r : ℤ) (z : FPC) :
    (tcMulRealC B r z).raw = fpcMulRealC B r z := by
  simp only [tcMulRealC, fpcMulRealC, Calc.bind_raw, Calc.pure_raw, tMulC_raw]

def kcMulReal : ℕ := 64

theorem kcMulReal_pos : 0 < kcMulReal := by decide

theorem tcMulRealC_bound {B w : ℕ} {r : ℤ} {z : FPC}
    (hw : B < w) (hr : ZFit w r) (hz : CFit w z) :
    (tcMulRealC B r z).price ≤ kcMulReal * w ∧
      CFit (kcMulReal * w) (fpcMulRealC B r z).val := by
  unfold kcMulReal
  obtain ⟨hp1, hx1⟩ := tMulC_bound hw hr hz.1
  obtain ⟨hp2, hx2⟩ := tMulC_bound hw hr hz.2
  constructor
  · simp only [tcMulRealC, Calc.bind_price, Calc.pure_price]
    omega
  · simp only [fpcMulRealC, SynthComp.bind_val, SynthComp.pure_val]
    exact ⟨hx1.mono (by omega), hx2.mono (by omega)⟩

end WUP.Foundations.SKTrace
