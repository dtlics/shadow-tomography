import WUP.Foundations.SKTraceComplex

/-! Traces of the two-branch complex square root and determinant normalization.
The estimates are for arbitrary input integers, including a vanishing determinant. -/
namespace WUP.Foundations.SKTrace

def tUnitSqrtC (B : ℕ) (z : FPC) : Calc FPC :=
  (tCmpLeC B 0 z.1).bind fun hge =>
  if hge then
    (tAddC B (fpOne B) z.1).bind fun s =>
    (tHalfC B s).bind fun h =>
    (tSqrtC B h).bind fun r =>
    (tDoubleC B r).bind fun r2 =>
    (tDivC B z.2 r2).bind fun im =>
    Calc.pure (r, im)
  else
    (tSubC B (fpOne B) z.1).bind fun s =>
    (tHalfC B s).bind fun h =>
    (tSqrtC B h).bind fun r =>
    (tDoubleC B r).bind fun r2 =>
    (tDivC B z.2 r2).bind fun re =>
    Calc.pure (re, r)

@[simp] theorem tUnitSqrtC_raw (B : ℕ) (z : FPC) :
    (tUnitSqrtC B z).raw = fpUnitSqrtC B z := by
  simp only [tUnitSqrtC, fpUnitSqrtC, Calc.bind_raw, apply_ite Calc.raw, Calc.pure_raw,
    tCmpLeC_raw, tAddC_raw, tSubC_raw, tHalfC_raw, tSqrtC_raw, tDoubleC_raw, tDivC_raw]

def kUnitSqrt : ℕ := 2048
theorem kUnitSqrt_pos : 0 < kUnitSqrt := by decide

theorem tUnitSqrtC_bound {B w : ℕ} {z : FPC} (hw : B < w) (hz : CFit w z) :
    (tUnitSqrtC B z).price ≤ kUnitSqrt * w ∧
      CFit (kUnitSqrt * w) (fpUnitSqrtC B z).val := by
  have pc := tCmpLeC_bound hw (ZFit.zero w) hz.1
  simp only [kUnitSqrt, tUnitSqrtC, fpUnitSqrtC, Calc.bind_price, tCmpLeC_raw,
    SynthComp.bind_val]
  by_cases hge : (fpCmpLeC B 0 z.1).val = true
  · obtain ⟨ps, hs⟩ := tAddC_bound hw (ZFit.one hw) hz.1
    obtain ⟨ph, hh⟩ := tHalfC_bound (B := B) (by omega) hs
    obtain ⟨pr, hr⟩ := tSqrtC_bound (B := B) (by omega) hh
    obtain ⟨pd, hd⟩ := tDoubleC_bound (B := B) (by omega) hr
    obtain ⟨pi, hi⟩ := tDivC_bound (B := B) (by omega) (hz.2.mono (by omega)) hd
    simp only [hge, ↓reduceIte, Calc.bind_price, Calc.pure_price, tAddC_raw, tHalfC_raw, tSqrtC_raw,
      tDoubleC_raw, SynthComp.bind_val, SynthComp.pure_val]
    exact ⟨by omega, hr.mono (by omega), hi.mono (by omega)⟩
  · obtain ⟨ps, hs⟩ := tSubC_bound hw (ZFit.one hw) hz.1
    obtain ⟨ph, hh⟩ := tHalfC_bound (B := B) (by omega) hs
    obtain ⟨pr, hr⟩ := tSqrtC_bound (B := B) (by omega) hh
    obtain ⟨pd, hd⟩ := tDoubleC_bound (B := B) (by omega) hr
    obtain ⟨pi, hi⟩ := tDivC_bound (B := B) (by omega) (hz.2.mono (by omega)) hd
    simp only [hge, Bool.false_eq_true, ↓reduceIte, Calc.bind_price, Calc.pure_price, tSubC_raw, tHalfC_raw, tSqrtC_raw,
      tDoubleC_raw, SynthComp.bind_val, SynthComp.pure_val]
    exact ⟨by omega, hi.mono (by omega), hr.mono (by omega)⟩

def tU2FactorC (B : ℕ) (V_hat : Matrix Qubit Qubit FPC) : Calc (FPC × FPQ) :=
  (tcMulC B (V_hat 0 0) (V_hat 1 1)).bind fun ad =>
  (tcMulC B (V_hat 0 1) (V_hat 1 0)).bind fun bc =>
  (tcSubC B ad bc).bind fun det_hat =>
  (tcNormSqC B det_hat).bind fun dsq =>
  (tSqrtC B dsq).bind fun r =>
  (tcConjC B det_hat).bind fun det_conj =>
  (tcDivRealC B det_conj r).bind fun u_hat =>
  (tUnitSqrtC B u_hat).bind fun zeta_hat =>
  (tcMulC B zeta_hat (V_hat 0 0)).bind fun a0 =>
  (tcMulC B zeta_hat (V_hat 0 1)).bind fun b0 =>
  (tNegC B b0.2).bind fun qx =>
  (tNegC B b0.1).bind fun qy =>
  (tNegC B a0.2).bind fun qz =>
  Calc.pure (zeta_hat, ⟨a0.1, qx, qy, qz⟩)

@[simp] theorem tU2FactorC_raw (B : ℕ) (V : Matrix Qubit Qubit FPC) :
    (tU2FactorC B V).raw = fpU2FactorC B V := by
  simp only [tU2FactorC, fpU2FactorC, Calc.bind_raw, Calc.pure_raw, tcMulC_raw,
    tcSubC_raw, tcNormSqC_raw, tSqrtC_raw, tcConjC_raw, tcDivRealC_raw, tUnitSqrtC_raw,
    tNegC_raw]

def kU2Factor : ℕ := 140737488355328
theorem kU2Factor_pos : 0 < kU2Factor := by decide

set_option maxHeartbeats 1200000 in
theorem tU2FactorC_bound {B w : ℕ} {V : Matrix Qubit Qubit FPC}
    (hw : B < w) (hV : MFit w V) :
    (tU2FactorC B V).price ≤ kU2Factor * w ∧
      CFit (kU2Factor * w) (fpU2FactorC B V).val.1 ∧
      QFit (kU2Factor * w) (fpU2FactorC B V).val.2 := by
  obtain ⟨pa, ha⟩ := tcMulC_bound hw (hV 0 0) (hV 1 1)
  obtain ⟨pb, hb⟩ := tcMulC_bound hw (hV 0 1) (hV 1 0)
  unfold kcMul at pa pb ha hb
  obtain ⟨pd, hd⟩ := tcSubC_bound (B := B) (by omega) ha hb
  unfold kcSub at pd hd
  obtain ⟨ps, hs⟩ := tcNormSqC_bound (B := B) (by omega) hd
  unfold kcNormSq at ps hs
  obtain ⟨pr, hr⟩ := tSqrtC_bound (B := B) (by omega) hs
  obtain ⟨pc, hc⟩ := tcConjC_bound (B := B) (by omega) hd
  unfold kcConj at pc hc
  obtain ⟨pu, hu⟩ := tcDivRealC_bound (B := B) (by omega) (hc.mono (by omega)) hr
  unfold kcDivReal at pu hu
  obtain ⟨pz, hz⟩ := tUnitSqrtC_bound (B := B) (by omega) hu
  unfold kUnitSqrt at pz hz
  obtain ⟨p₀, h₀⟩ := tcMulC_bound (B := B) (by omega) hz ((hV 0 0).mono (by omega))
  obtain ⟨p₁, h₁⟩ := tcMulC_bound (B := B) (by omega) hz ((hV 0 1).mono (by omega))
  unfold kcMul at p₀ h₀ p₁ h₁
  obtain ⟨px, hx⟩ := tNegC_bound (B := B) (by omega) h₁.2
  obtain ⟨py, hy⟩ := tNegC_bound (B := B) (by omega) h₁.1
  obtain ⟨pt, ht⟩ := tNegC_bound (B := B) (by omega) h₀.2
  simp only [kU2Factor, tU2FactorC, fpU2FactorC, Calc.bind_price, Calc.pure_price,
    tcMulC_raw, tcSubC_raw, tcNormSqC_raw, tSqrtC_raw, tcConjC_raw, tcDivRealC_raw,
    tUnitSqrtC_raw, tNegC_raw, SynthComp.bind_val, SynthComp.pure_val]
  exact ⟨by omega, hz.mono (by omega), h₀.1.mono (by omega),
    hx.mono (by omega), hy.mono (by omega), ht.mono (by omega)⟩

end WUP.Foundations.SKTrace
