import WUP.Foundations.SKTraceFactor
import WUP.Foundations.SKTraceComplex
import WUP.Foundations.SKTraceQuat

/-! Width-sensitive trace of the algebraic two-dimensional unitary square root. -/
namespace WUP.Foundations.SKTrace
open Matrix

def tSmulQuatMatC (B : ℕ) (xi : FPC) (q : FPQ) : Calc (Matrix Qubit Qubit FPC) :=
  (tNegC B q.z).bind fun nz =>
  (tNegC B q.y).bind fun ny =>
  (tNegC B q.x).bind fun nx =>
  (tcMulC B xi (q.w, nz)).bind fun m00 =>
  (tcMulC B xi (ny, nx)).bind fun m01 =>
  (tcMulC B xi (q.y, nx)).bind fun m10 =>
  (tcMulC B xi (q.w, q.z)).bind fun m11 =>
  Calc.pure !![m00, m01; m10, m11]

@[simp] lemma tSmulQuatMatC_raw (B : ℕ) (xi : FPC) (q : FPQ) :
    (tSmulQuatMatC B xi q).raw = fpSmulQuatMatC B xi q := by
  simp only [tSmulQuatMatC, fpSmulQuatMatC, Calc.bind_raw, Calc.pure_raw, tNegC_raw, tcMulC_raw]

def kSmulQuatMat : ℕ := 1100
lemma kSmulQuatMat_pos : 0 < kSmulQuatMat := by decide

lemma tSmulQuatMatC_bound {B w : ℕ} {xi : FPC} {q : FPQ}
    (hw : B < w) (hi : CFit w xi) (hq : QFit w q) :
    (tSmulQuatMatC B xi q).price ≤ kSmulQuatMat * w ∧
      MFit (kSmulQuatMat * w) (fpSmulQuatMatC B xi q).val := by
  obtain ⟨pz, hz⟩ := tNegC_bound hw hq.2.2.2
  obtain ⟨py, hy⟩ := tNegC_bound hw hq.2.2.1
  obtain ⟨px, hx⟩ := tNegC_bound hw hq.2.1
  have h4 : w ≤ 4 * w := by omega
  have hw4 := lt_of_lt_of_le hw h4
  have hi4 := hi.mono h4
  obtain ⟨p00, h00⟩ := tcMulC_bound hw4 hi4 (u := (q.w, (fpNegC B q.z).val))
    ⟨hq.1.mono h4, hz⟩
  obtain ⟨p01, h01⟩ := tcMulC_bound hw4 hi4 (u := ((fpNegC B q.y).val, (fpNegC B q.x).val))
    ⟨hy, hx⟩
  obtain ⟨p10, h10⟩ := tcMulC_bound hw4 hi4 (u := (q.y, (fpNegC B q.x).val))
    ⟨hq.2.2.1.mono h4, hx⟩
  obtain ⟨p11, h11⟩ := tcMulC_bound hw4 hi4 (u := (q.w, q.z))
    ⟨hq.1.mono h4, hq.2.2.2.mono h4⟩
  constructor
  · simp only [tSmulQuatMatC, Calc.bind_price, Calc.pure_price, tNegC_raw, tcMulC_raw]
    unfold kcMul at p00 p01 p10 p11
    unfold kSmulQuatMat
    omega
  · have hmw : kcMul * (4 * w) ≤ kSmulQuatMat * w := by unfold kcMul kSmulQuatMat; omega
    simp only [fpSmulQuatMatC, SynthComp.bind_val, SynthComp.pure_val]
    intro i j
    fin_cases i <;> fin_cases j
    · exact h00.mono hmw
    · exact h01.mono hmw
    · exact h10.mono hmw
    · exact h11.mono hmw

private def finish (B : ℕ) (rotate : Bool) (xi : FPC) (q : FPQ) :
    Calc (Matrix Qubit Qubit FPC) :=
  if rotate then
    (tNegC B xi.2).bind fun ny => tSmulQuatMatC B (ny, xi.1) q
  else tSmulQuatMatC B xi q

private lemma finish_bound {B w : ℕ} {xi : FPC} {q : FPQ} (rotate : Bool)
    (hw : B < w) (hi : CFit w xi) (hq : QFit w q) :
    (finish B rotate xi q).price ≤ 4500 * w ∧
      MFit (4500 * w) (finish B rotate xi q).raw.val := by
  cases rotate
  · obtain ⟨p, h⟩ := tSmulQuatMatC_bound hw hi hq
    simp only [finish, Bool.false_eq_true, ↓reduceIte, tSmulQuatMatC_raw]
    exact ⟨p.trans (by unfold kSmulQuatMat; omega), h.mono (by unfold kSmulQuatMat; omega)⟩
  · obtain ⟨pn, hn⟩ := tNegC_bound hw hi.2
    have h4 : w ≤ 4 * w := by omega
    obtain ⟨p, h⟩ := tSmulQuatMatC_bound (lt_of_lt_of_le hw h4)
      (xi := ((fpNegC B xi.2).val, xi.1)) ⟨hn, hi.1.mono h4⟩ (hq.mono h4)
    simp only [finish, ↓reduceIte, Calc.bind_price, Calc.bind_raw, tNegC_raw,
      SynthComp.bind_val, tSmulQuatMatC_raw]
    unfold kSmulQuatMat at p h
    exact ⟨by omega, h.mono (by omega)⟩

private def radical (B : ℕ) (rotate : Bool) (xi : FPC) (q : FPQ) :
    Calc (Matrix Qubit Qubit FPC) :=
  (tAddC B (fpOne B) q.w).bind fun opw =>
  (tDoubleC B opw).bind fun r2 =>
  (tSqrtC B r2).bind fun r =>
  (tDivC B opw r).bind fun ww =>
  (tDivC B q.x r).bind fun wx =>
  (tDivC B q.y r).bind fun wy =>
  (tDivC B q.z r).bind fun wz =>
  finish B rotate xi ⟨ww, wx, wy, wz⟩

private lemma radical_bound {B w : ℕ} {xi : FPC} {q : FPQ} (rotate : Bool)
    (hw : B < w) (hi : CFit w xi) (hq : QFit w q) :
    (radical B rotate xi q).price ≤ 1200000 * w ∧
      MFit (1200000 * w) (radical B rotate xi q).raw.val := by
  obtain ⟨pa, ha⟩ := tAddC_bound hw (ZFit.one hw) hq.1
  obtain ⟨pd, hd⟩ := tDoubleC_bound (B := B) (by omega) ha
  obtain ⟨ps, hs⟩ := tSqrtC_bound (B := B) (by omega) hd
  have h64 : B < 4 * (4 * (4 * w)) := by omega
  obtain ⟨pw, hw'⟩ := tDivC_bound h64 (ha.mono (by omega)) hs
  obtain ⟨px, hx⟩ := tDivC_bound h64 (hq.2.1.mono (by omega)) hs
  obtain ⟨py, hy⟩ := tDivC_bound h64 (hq.2.2.1.mono (by omega)) hs
  obtain ⟨pz, hz⟩ := tDivC_bound h64 (hq.2.2.2.mono (by omega)) hs
  let a := (fpAddC B (fpOne B) q.w).val
  let r := (fpSqrtC B (fpDoubleC B a).val).val
  have hq' : QFit (4 * (4 * (4 * (4 * w))))
      ⟨(fpDivC B a r).val, (fpDivC B q.x r).val, (fpDivC B q.y r).val,
       (fpDivC B q.z r).val⟩ := ⟨hw', hx, hy, hz⟩
  obtain ⟨pf, hf⟩ := finish_bound rotate (B := B) (by omega) (hi.mono (by omega)) hq'
  simp only [radical, Calc.bind_price, Calc.bind_raw, tAddC_raw, tDoubleC_raw, tSqrtC_raw,
    tDivC_raw, SynthComp.bind_val]
  dsimp only [a, r] at pf
  exact ⟨by omega, hf.mono (by omega)⟩

private def signedRoot (B : ℕ) (hge : Bool) (xi : FPC) (q : FPQ) :
    Calc (Matrix Qubit Qubit FPC) :=
  if hge then radical B false xi q
  else (tqNegC B q).bind fun qn => radical B true xi qn

private lemma signedRoot_bound {B w : ℕ} {xi : FPC} {q : FPQ} (hge : Bool)
    (hw : B < w) (hi : CFit w xi) (hq : QFit w q) :
    (signedRoot B hge xi q).price ≤ 27000000 * w ∧
      MFit (27000000 * w) (signedRoot B hge xi q).raw.val := by
  cases hge
  · obtain ⟨pn, hn⟩ := tqNegC_bound hw hq
    unfold kqNeg at pn hn
    obtain ⟨p, h⟩ := radical_bound true (B := B) (by omega) (hi.mono (by omega)) hn
    simp only [signedRoot, Bool.false_eq_true, ↓reduceIte, Calc.bind_price, Calc.bind_raw,
      tqNegC_raw, SynthComp.bind_val]
    exact ⟨by omega, h.mono (by omega)⟩
  · obtain ⟨p, h⟩ := radical_bound false hw hi hq
    simp only [signedRoot, ↓reduceIte]
    exact ⟨by omega, h.mono (by omega)⟩

def tU2SqrtC (B : ℕ) (V_hat : Matrix Qubit Qubit FPC) : Calc (Matrix Qubit Qubit FPC) :=
  (tU2FactorC B V_hat).bind fun res =>
  (tcConjC B res.1).bind fun zeta_conj =>
  (tUnitSqrtC B zeta_conj).bind fun xi0 =>
  (tCmpLeC B 0 res.2.w).bind fun hge =>
  signedRoot B hge xi0 res.2

@[simp] lemma tU2SqrtC_raw (B : ℕ) (V_hat : Matrix Qubit Qubit FPC) :
    (tU2SqrtC B V_hat).raw = fpU2SqrtC B V_hat := by
  simp only [tU2SqrtC, fpU2SqrtC, signedRoot, apply_ite Calc.raw, radical, finish,
    Bool.false_eq_true, ↓reduceIte, Calc.bind_raw, tU2FactorC_raw, tcConjC_raw,
    tUnitSqrtC_raw, tCmpLeC_raw, tqNegC_raw, tAddC_raw, tDoubleC_raw, tSqrtC_raw,
    tDivC_raw, tNegC_raw, tSmulQuatMatC_raw]

def kU2Sqrt : ℕ := 1000000000000000000000000000
lemma kU2Sqrt_pos : 0 < kU2Sqrt := by decide

lemma tU2SqrtC_bound {B w : ℕ} {V_hat : Matrix Qubit Qubit FPC} (hw : B < w)
    (hv : MFit w V_hat) :
    (tU2SqrtC B V_hat).price ≤ kU2Sqrt * w ∧
      MFit (kU2Sqrt * w) (fpU2SqrtC B V_hat).val := by
  obtain ⟨pf, hz, hq⟩ := tU2FactorC_bound hw hv
  unfold kU2Factor at pf hz hq
  obtain ⟨pc, hc⟩ := tcConjC_bound (B := B) (by omega) hz
  unfold kcConj at pc hc
  obtain ⟨ps, hs⟩ := tUnitSqrtC_bound (B := B) (by omega) hc
  unfold kUnitSqrt at ps hs
  have pt := tCmpLeC_bound (B := B) (by omega) (ZFit.zero _) hq.1
  obtain ⟨pr, hr⟩ := signedRoot_bound (fpCmpLeC B 0 (fpU2FactorC B V_hat).val.2.w).val
    (B := B) (by omega) hs (hq.mono (by omega))
  rw [← tU2SqrtC_raw]
  simp only [tU2SqrtC, Calc.bind_raw, Calc.bind_price, tU2FactorC_raw, tcConjC_raw,
    tUnitSqrtC_raw, tCmpLeC_raw, SynthComp.bind_val, kU2Sqrt]
  exact ⟨by omega, hr.mono (by omega)⟩

end WUP.Foundations.SKTrace
