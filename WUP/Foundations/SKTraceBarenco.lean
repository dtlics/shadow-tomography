import WUP.Foundations.SKTraceFactor

/-! Width-sensitive execution of the zero-trig Barenco decomposition. -/
namespace WUP.Foundations.SKTrace
open Matrix
set_option maxHeartbeats 2000000

private def tDiagSU2C (B : ℕ) (z : FPC) : Calc (Matrix Qubit Qubit FPC) :=
  (tcConjC B z).bind fun zc =>
  Calc.pure !![zc, fpcZero; fpcZero, z]

private def tDiagPhaseC (B : ℕ) (z : FPC) : Calc (Matrix Qubit Qubit FPC) :=
  Calc.pure !![fpcOne B, fpcZero; fpcZero, z]

private def tRyCSC (B : ℕ) (c s : ℤ) : Calc (Matrix Qubit Qubit FPC) :=
  (tNegC B s).bind fun ns =>
  Calc.pure !![(c, 0), (ns, 0); (s, 0), (c, 0)]

private def tMat2MulC (B : ℕ) (M N : Matrix Qubit Qubit FPC) :
    Calc (Matrix Qubit Qubit FPC) :=
  (tcMulC B (M 0 0) (N 0 0)).bind fun a1 =>
  (tcMulC B (M 0 1) (N 1 0)).bind fun a2 =>
  (tcAddC B a1 a2).bind fun c00 =>
  (tcMulC B (M 0 0) (N 0 1)).bind fun b1 =>
  (tcMulC B (M 0 1) (N 1 1)).bind fun b2 =>
  (tcAddC B b1 b2).bind fun c01 =>
  (tcMulC B (M 1 0) (N 0 0)).bind fun d1 =>
  (tcMulC B (M 1 1) (N 1 0)).bind fun d2 =>
  (tcAddC B d1 d2).bind fun c10 =>
  (tcMulC B (M 1 0) (N 0 1)).bind fun e1 =>
  (tcMulC B (M 1 1) (N 1 1)).bind fun e2 =>
  (tcAddC B e1 e2).bind fun c11 =>
  Calc.pure !![c00, c01; c10, c11]

/-- Step-counted zero-trig fixed-point Barenco 4.3 decomposition of a `2 × 2` approximate unitary `V_hat`:
    returns `(A_hat, B_hat, C_hat, P_hat)` realizing `C^1(V)` via
    `ctrl_P · A · CNOT · B · CNOT · C`. -/
private def body (B B_cut : ℕ) (V_hat : Matrix Qubit Qubit FPC) :
    Calc (Matrix Qubit Qubit FPC × Matrix Qubit Qubit FPC ×
               Matrix Qubit Qubit FPC × Matrix Qubit Qubit FPC) :=
  (tU2FactorC B V_hat).bind fun res =>
  let zeta_hat := res.1
  let q_hat := res.2
  (tcConjC B zeta_hat).bind fun zeta_conj =>
  (tDiagPhaseC B zeta_conj).bind fun P_hat =>
  -- `a = (q.w, -q.z)`, `b = (q.y, -q.x)`
  (tNegC B q_hat.z).bind fun nz =>
  (tNegC B q_hat.x).bind fun nx =>
  let a_hat : FPC := (q_hat.w, nz)
  let b_hat : FPC := (q_hat.y, nx)
  (tcNormSqC B a_hat).bind fun aSq =>
  (tcNormSqC B b_hat).bind fun bSq =>
  (tSqrtC B aSq).bind fun aAbs =>
  (tSqrtC B bSq).bind fun bAbs =>
  let cutI : ℤ := if B_cut ≤ B then (2 : ℤ) ^ (B - B_cut) else 0
  (tCmpLeC B bAbs cutI).bind fun hb_small =>
  if hb_small then
    -- Near-diagonal branch: `b ≈ 0`, `s_m = 1`, `c_q = 1`, `s_q = 0`
    (tcConjC B a_hat).bind fun ac =>
    (tcDivRealC B ac aAbs).bind fun u_hat =>
    (tUnitSqrtC B u_hat).bind fun sp =>
    (tcConjC B sp).bind fun spc =>
    (tDiagSU2C B sp).bind fun A_hat =>
    (tDiagSU2C B spc).bind fun B_hat =>
    (tDiagSU2C B (fpcOne B)).bind fun C_hat =>
    Calc.pure (A_hat, B_hat, C_hat, P_hat)
  else
    (tCmpLeC B aAbs cutI).bind fun ha_small =>
    if ha_small then
      -- Near-anti-diagonal branch: `a ≈ 0`, `s_p = 1`, `c_q = s_q = 1/√2`
      (tcDivRealC B b_hat bAbs).bind fun v_hat =>
      (tUnitSqrtC B v_hat).bind fun sm =>
      (tcConjC B sm).bind fun smc =>
      (tDoubleC B (fpOne B)).bind fun two =>
      (tSqrtC B two).bind fun s2 =>
      (tDivC B (fpOne B) s2).bind fun inv_s2 =>
      (tNegC B inv_s2).bind fun ninv_s2 =>
      (tDiagSU2C B sm).bind fun Dsm =>
      (tRyCSC B inv_s2 inv_s2).bind fun Rpos =>
      (tRyCSC B inv_s2 ninv_s2).bind fun B_hat =>
      (tMat2MulC B Dsm Rpos).bind fun A_hat =>
      (tDiagSU2C B smc).bind fun C_hat =>
      Calc.pure (A_hat, B_hat, C_hat, P_hat)
    else
      -- General branch: both `aAbs, bAbs > 2^{-B_cut}`
      (tcConjC B a_hat).bind fun ac =>
      (tcDivRealC B ac aAbs).bind fun u_hat =>
      (tcDivRealC B b_hat bAbs).bind fun v_hat =>
      (tUnitSqrtC B u_hat).bind fun sp =>
      (tUnitSqrtC B v_hat).bind fun sm =>
      (tcMulC B sp sm).bind fun spsm =>
      (tcConjC B sp).bind fun spc =>
      (tcConjC B sm).bind fun smc =>
      (tAddC B (fpOne B) aAbs).bind fun opa =>
      (tHalfC B opa).bind fun hopa =>
      (tSqrtC B hopa).bind fun cq =>
      (tDoubleC B cq).bind fun cq2 =>
      (tDivC B bAbs cq2).bind fun sq_v =>
      (tNegC B sq_v).bind fun nsq_v =>
      (tDiagSU2C B spsm).bind fun Dspsm =>
      (tRyCSC B cq sq_v).bind fun Rpos =>
      (tMat2MulC B Dspsm Rpos).bind fun A_hat =>
      (tRyCSC B cq nsq_v).bind fun Rneg =>
      (tDiagSU2C B spc).bind fun Dspc =>
      (tMat2MulC B Rneg Dspc).bind fun B_hat =>
      (tDiagSU2C B smc).bind fun C_hat =>
      Calc.pure (A_hat, B_hat, C_hat, P_hat)


private abbrev Mat := Matrix Qubit Qubit FPC
private abbrev Result := Mat × Mat × Mat × Mat

/-- Include setup of the cutoff and the shared constant one. -/
def tBarenco43C (B B_cut : ℕ) (V : Mat) : Calc Result :=
  Calc.tick (B + B_cut) (body B B_cut V)

@[simp] theorem tBarenco43C_raw (B B_cut : ℕ) (V : Mat) :
    (tBarenco43C B B_cut V).raw = fpBarenco43C B B_cut V := by
  simp only [tBarenco43C, Calc.tick_raw, body, fpBarenco43C, Calc.bind_raw,
    Calc.pure_raw, tU2FactorC_raw, tcConjC_raw, tNegC_raw, tcNormSqC_raw, tSqrtC_raw,
    tCmpLeC_raw, tcDivRealC_raw, tUnitSqrtC_raw, tDoubleC_raw, tDivC_raw,
    tcMulC_raw, tAddC_raw, tHalfC_raw, apply_ite Calc.raw]
  rfl

private lemma matFit {w : ℕ} {a b c d : FPC}
    (ha : CFit w a) (hb : CFit w b) (hc : CFit w c) (hd : CFit w d) :
    MFit w (!![a,b;c,d] : Mat) := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact ha
  · exact hb
  · exact hc
  · exact hd

private lemma diagBound {B w : ℕ} {z : FPC} (hw : B < w) (hz : CFit w z) :
    (tDiagSU2C B z).price ≤ 128 * w ∧ MFit (128 * w) (tDiagSU2C B z).raw.val := by
  obtain ⟨hp,hf⟩ := tcConjC_bound hw hz
  unfold kcConj at hp hf
  simp only [tDiagSU2C, Calc.bind_price, Calc.pure_price, Calc.bind_raw, tcConjC_raw,
    SynthComp.bind_val, Calc.pure_raw, SynthComp.pure_val]
  exact ⟨by omega, matFit (hf.mono (by omega)) (CFit.zero _) (CFit.zero _) (hz.mono (by omega))⟩

private lemma phaseBound {B w : ℕ} {z : FPC} (hw : B < w) (hz : CFit w z) :
    (tDiagPhaseC B z).price ≤ 1 * w ∧ MFit (1 * w) (tDiagPhaseC B z).raw.val := by
  simp only [tDiagPhaseC, Calc.pure_price, one_mul]
  exact ⟨by omega, matFit (CFit.one hw) (CFit.zero _) (CFit.zero _) hz⟩

private lemma ryBound {B w : ℕ} {c s : ℤ} (hw : B < w) (hc : ZFit w c) (hs : ZFit w s) :
    (tRyCSC B c s).price ≤ 8 * w ∧ MFit (8 * w) (tRyCSC B c s).raw.val := by
  obtain ⟨hp,hf⟩ := tNegC_bound hw hs
  simp only [tRyCSC, Calc.bind_price, Calc.pure_price, Calc.bind_raw, tNegC_raw,
    SynthComp.bind_val, Calc.pure_raw, SynthComp.pure_val]
  refine ⟨by omega, matFit ?_ ?_ ?_ ?_⟩
  · exact ⟨hc.mono (by omega), ZFit.zero _⟩
  · exact ⟨hf.mono (by omega), ZFit.zero _⟩
  · exact ⟨hs.mono (by omega), ZFit.zero _⟩
  · exact ⟨hc.mono (by omega), ZFit.zero _⟩

private lemma mulBound {B w : ℕ} {M N : Mat} (hw : B < w) (hM : MFit w M) (hN : MFit w N) :
    (tMat2MulC B M N).price ≤ 32768 * w ∧ MFit (32768 * w) (tMat2MulC B M N).raw.val := by
  have hw' : B < kcMul * w := by unfold kcMul; omega
  obtain ⟨p000,f000⟩ := tcMulC_bound hw (hM 0 0) (hN 0 0)
  obtain ⟨p001,f001⟩ := tcMulC_bound hw (hM 0 1) (hN 1 0)
  obtain ⟨p00,f00⟩ := tcAddC_bound hw' f000 f001
  obtain ⟨p010,f010⟩ := tcMulC_bound hw (hM 0 0) (hN 0 1)
  obtain ⟨p011,f011⟩ := tcMulC_bound hw (hM 0 1) (hN 1 1)
  obtain ⟨p01,f01⟩ := tcAddC_bound hw' f010 f011
  obtain ⟨p100,f100⟩ := tcMulC_bound hw (hM 1 0) (hN 0 0)
  obtain ⟨p101,f101⟩ := tcMulC_bound hw (hM 1 1) (hN 1 0)
  obtain ⟨p10,f10⟩ := tcAddC_bound hw' f100 f101
  obtain ⟨p110,f110⟩ := tcMulC_bound hw (hM 1 0) (hN 0 1)
  obtain ⟨p111,f111⟩ := tcMulC_bound hw (hM 1 1) (hN 1 1)
  obtain ⟨p11,f11⟩ := tcAddC_bound hw' f110 f111

  simp only [tMat2MulC, Calc.bind_price, Calc.pure_price, Calc.bind_raw,
    tcMulC_raw, tcAddC_raw, SynthComp.bind_val, Calc.pure_raw, SynthComp.pure_val]
  have h : kcAdd * (kcMul * w) ≤ 32768 * w := by unfold kcMul kcAdd; omega
  refine ⟨?_, matFit (f00.mono h) (f01.mono h) (f10.mono h) (f11.mono h)⟩
  simp only [kcAdd, kcMul] at *
  omega

-- At each bind advance one width stage. A branch needs at most 32 binds.
private def scale : ℕ := 32768 + kUnitSqrt + kU2Factor
private lemma scale_pos : 0 < scale := by unfold scale; omega

private def width (w i : ℕ) := scale ^ i * w
private lemma up {w i j : ℕ} (h : i ≤ j) : width w i ≤ width w j :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right scale_pos h)
private lemma base {w i : ℕ} : w ≤ width w i := by
  simpa [width] using (up (w := w) (Nat.zero_le i))
private lemma advance {w i c : ℕ} (hc : c ≤ scale) :
    c * width w i ≤ width w (i+1) := by
  unfold width
  rw [pow_succ', mul_assoc]
  exact Nat.mul_le_mul_right _ hc

private def fits (w : ℕ) (r : Result) : Prop :=
  MFit w r.1 ∧ MFit w r.2.1 ∧ MFit w r.2.2.1 ∧ MFit w r.2.2.2

private def cost (w i : ℕ) (x : Calc Result) : Prop :=
  x.price ≤ (36-i) * (width w 36 + 1) ∧ fits (width w 36) x.raw.val

private lemma step {α : Type} {w i c : ℕ} {x : Calc α} {y : SynthComp α}
    {k : α → Calc Result} {R : ℕ → α → Prop}
    (e : x.raw = y) (hc : c ≤ scale) (hi : i < 36)
    (hx : x.price ≤ c * width w i ∧ R (c * width w i) y.val)
    (lift : ∀ {a b z}, R a z → a ≤ b → R b z)
    (hk : ∀ z, R (width w (i+1)) z → cost w (i+1) (k z)) :
    cost w i (x.bind k) := by
  have h := advance (w := w) (i := i) hc
  obtain ⟨hp,hf⟩ := hk y.val (lift hx.2 h)
  simp only [cost, Calc.bind_price, Calc.bind_raw, SynthComp.bind_val, e]
  refine ⟨?_,hf⟩
  have hp' := hx.1.trans (h.trans (up hi))
  rw [show 36-i = 36-(i+1)+1 by omega, Nat.add_mul, one_mul]
  omega

private lemma doneCost {w i : ℕ} {r : Result} (hi : i < 36) (hf : fits (width w 36) r) :
    cost w i (Calc.pure r) := by
  refine ⟨?_, hf⟩
  rw [Calc.pure_price]
  exact Nat.mul_pos (by omega) (by omega)


private def factorFit (w : ℕ) (z : FPC × FPQ) := CFit w z.1 ∧ QFit w z.2

private lemma bodyCost {B B_cut w : ℕ} {V_hat : Mat}
    (hw : B < w) (hV : MFit w V_hat) : cost w 0 (body B B_cut V_hat) := by
  have hb (i : ℕ) : B < width w i := hw.trans_le base
  have hcutI : ZFit w (if B_cut ≤ B then (2 : ℤ) ^ (B - B_cut) else 0) := by
    split
    · exact ZFit.one (B := B - B_cut) (by omega)
    · exact ZFit.zero w
  unfold body
  refine step (R := factorFit) (c := kU2Factor) (tU2FactorC_raw B _) (by decide) (by decide)
    (tU2FactorC_bound (hb 0) (hV.mono base)) (fun h l => ⟨h.1.mono l, h.2.mono l⟩) ?_
  intro res hres
  refine step (R := CFit) (c := kcConj) (tcConjC_raw B _) (by decide) (by decide)
    (tcConjC_bound (hb 1) (hres.1.mono (up (by decide)))) CFit.mono ?_
  intro zeta_conj hzeta_conj
  refine step (R := MFit) (c := 1) rfl (by decide) (by decide)
    (phaseBound (hb 2) (hzeta_conj.mono (up (by decide)))) MFit.mono ?_
  intro P_hat hP_hat
  refine step (R := ZFit) (c := 4) (tNegC_raw B _) (by decide) (by decide)
    (tNegC_bound (hb 3) (hres.2.2.2.2.mono (up (by decide)))) ZFit.mono ?_
  intro nz hnz
  refine step (R := ZFit) (c := 4) (tNegC_raw B _) (by decide) (by decide)
    (tNegC_bound (hb 4) (hres.2.2.1.mono (up (by decide)))) ZFit.mono ?_
  intro nx hnx
  have ha_hat : CFit (width w 5) (res.2.w, nz) := ⟨hres.2.1.mono (up (by decide)), hnz.mono (up (by decide))⟩
  have hb_hat : CFit (width w 5) (res.2.y, nx) := ⟨hres.2.2.2.1.mono (up (by decide)), hnx⟩
  refine step (R := ZFit) (c := kcNormSq) (tcNormSqC_raw B _) (by decide) (by decide)
    (tcNormSqC_bound (hb 5) (ha_hat.mono (up (by decide)))) ZFit.mono ?_
  intro aSq haSq
  refine step (R := ZFit) (c := kcNormSq) (tcNormSqC_raw B _) (by decide) (by decide)
    (tcNormSqC_bound (hb 6) (hb_hat.mono (up (by decide)))) ZFit.mono ?_
  intro bSq hbSq
  refine step (R := ZFit) (c := 4) (tSqrtC_raw B _) (by decide) (by decide)
    (tSqrtC_bound (hb 7) (haSq.mono (up (by decide)))) ZFit.mono ?_
  intro aAbs haAbs
  refine step (R := ZFit) (c := 4) (tSqrtC_raw B _) (by decide) (by decide)
    (tSqrtC_bound (hb 8) (hbSq.mono (up (by decide)))) ZFit.mono ?_
  intro bAbs hbAbs
  refine step (R := (fun _ (_ : Bool) => True)) (c := 4) (tCmpLeC_raw B _ _) (by decide) (by decide)
    (⟨tCmpLeC_bound (hb 9) (hbAbs.mono (up (by decide))) (hcutI.mono base), trivial⟩) (fun _ _ => trivial) ?_
  intro hb_small hhb_small
  split
  · refine step (R := CFit) (c := kcConj) (tcConjC_raw B _) (by decide) (by decide)
      (tcConjC_bound (hb 10) (ha_hat.mono (up (by decide)))) CFit.mono ?_
    intro ac hac
    refine step (R := CFit) (c := kcDivReal) (tcDivRealC_raw B _ _) (by decide) (by decide)
      (tcDivRealC_bound (hb 11) (hac.mono (up (by decide))) (haAbs.mono (up (by decide)))) CFit.mono ?_
    intro u_hat hu_hat
    refine step (R := CFit) (c := kUnitSqrt) (tUnitSqrtC_raw B _) (by decide) (by decide)
      (tUnitSqrtC_bound (hb 12) (hu_hat.mono (up (by decide)))) CFit.mono ?_
    intro sp hsp
    refine step (R := CFit) (c := kcConj) (tcConjC_raw B _) (by decide) (by decide)
      (tcConjC_bound (hb 13) (hsp.mono (up (by decide)))) CFit.mono ?_
    intro spc hspc
    refine step (R := MFit) (c := 128) rfl (by decide) (by decide)
      (diagBound (hb 14) (hsp.mono (up (by decide)))) MFit.mono ?_
    intro A_hat hA_hat
    refine step (R := MFit) (c := 128) rfl (by decide) (by decide)
      (diagBound (hb 15) (hspc.mono (up (by decide)))) MFit.mono ?_
    intro B_hat hB_hat
    refine step (R := MFit) (c := 128) rfl (by decide) (by decide)
      (diagBound (hb 16) (CFit.one (hb 16))) MFit.mono ?_
    intro C_hat hC_hat
    exact doneCost (by decide) ⟨hA_hat.mono (up (by decide)), hB_hat.mono (up (by decide)),
      hC_hat.mono (up (by decide)), hP_hat.mono (up (by decide))⟩
  · refine step (R := (fun _ (_ : Bool) => True)) (c := 4) (tCmpLeC_raw B _ _) (by decide) (by decide)
      (⟨tCmpLeC_bound (hb 10) (haAbs.mono (up (by decide))) (hcutI.mono base), trivial⟩) (fun _ _ => trivial) ?_
    intro ha_small hha_small
    split
    · refine step (R := CFit) (c := kcDivReal) (tcDivRealC_raw B _ _) (by decide) (by decide)
        (tcDivRealC_bound (hb 11) (hb_hat.mono (up (by decide))) (hbAbs.mono (up (by decide)))) CFit.mono ?_
      intro v_hat hv_hat
      refine step (R := CFit) (c := kUnitSqrt) (tUnitSqrtC_raw B _) (by decide) (by decide)
        (tUnitSqrtC_bound (hb 12) (hv_hat.mono (up (by decide)))) CFit.mono ?_
      intro sm hsm
      refine step (R := CFit) (c := kcConj) (tcConjC_raw B _) (by decide) (by decide)
        (tcConjC_bound (hb 13) (hsm.mono (up (by decide)))) CFit.mono ?_
      intro smc hsmc
      refine step (R := ZFit) (c := 4) (tDoubleC_raw B _) (by decide) (by decide)
        (tDoubleC_bound (hb 14) (ZFit.one (hb 14))) ZFit.mono ?_
      intro two htwo
      refine step (R := ZFit) (c := 4) (tSqrtC_raw B _) (by decide) (by decide)
        (tSqrtC_bound (hb 15) (htwo.mono (up (by decide)))) ZFit.mono ?_
      intro s2 hs2
      refine step (R := ZFit) (c := 4) (tDivC_raw B _ _) (by decide) (by decide)
        (tDivC_bound (hb 16) (ZFit.one (hb 16)) (hs2.mono (up (by decide)))) ZFit.mono ?_
      intro inv_s2 hinv_s2
      refine step (R := ZFit) (c := 4) (tNegC_raw B _) (by decide) (by decide)
        (tNegC_bound (hb 17) (hinv_s2.mono (up (by decide)))) ZFit.mono ?_
      intro ninv_s2 hninv_s2
      refine step (R := MFit) (c := 128) rfl (by decide) (by decide)
        (diagBound (hb 18) (hsm.mono (up (by decide)))) MFit.mono ?_
      intro Dsm hDsm
      refine step (R := MFit) (c := 8) rfl (by decide) (by decide)
        (ryBound (hb 19) (hinv_s2.mono (up (by decide))) (hinv_s2.mono (up (by decide)))) MFit.mono ?_
      intro Rpos hRpos
      refine step (R := MFit) (c := 8) rfl (by decide) (by decide)
        (ryBound (hb 20) (hinv_s2.mono (up (by decide))) (hninv_s2.mono (up (by decide)))) MFit.mono ?_
      intro B_hat hB_hat
      refine step (R := MFit) (c := 32768) rfl (by decide) (by decide)
        (mulBound (hb 21) (hDsm.mono (up (by decide))) (hRpos.mono (up (by decide)))) MFit.mono ?_
      intro A_hat hA_hat
      refine step (R := MFit) (c := 128) rfl (by decide) (by decide)
        (diagBound (hb 22) (hsmc.mono (up (by decide)))) MFit.mono ?_
      intro C_hat hC_hat
      exact doneCost (by decide) ⟨hA_hat.mono (up (by decide)), hB_hat.mono (up (by decide)),
        hC_hat.mono (up (by decide)), hP_hat.mono (up (by decide))⟩
    · refine step (R := CFit) (c := kcConj) (tcConjC_raw B _) (by decide) (by decide)
        (tcConjC_bound (hb 11) (ha_hat.mono (up (by decide)))) CFit.mono ?_
      intro ac hac
      refine step (R := CFit) (c := kcDivReal) (tcDivRealC_raw B _ _) (by decide) (by decide)
        (tcDivRealC_bound (hb 12) (hac.mono (up (by decide))) (haAbs.mono (up (by decide)))) CFit.mono ?_
      intro u_hat hu_hat
      refine step (R := CFit) (c := kcDivReal) (tcDivRealC_raw B _ _) (by decide) (by decide)
        (tcDivRealC_bound (hb 13) (hb_hat.mono (up (by decide))) (hbAbs.mono (up (by decide)))) CFit.mono ?_
      intro v_hat hv_hat
      refine step (R := CFit) (c := kUnitSqrt) (tUnitSqrtC_raw B _) (by decide) (by decide)
        (tUnitSqrtC_bound (hb 14) (hu_hat.mono (up (by decide)))) CFit.mono ?_
      intro sp hsp
      refine step (R := CFit) (c := kUnitSqrt) (tUnitSqrtC_raw B _) (by decide) (by decide)
        (tUnitSqrtC_bound (hb 15) (hv_hat.mono (up (by decide)))) CFit.mono ?_
      intro sm hsm
      refine step (R := CFit) (c := kcMul) (tcMulC_raw B _ _) (by decide) (by decide)
        (tcMulC_bound (hb 16) (hsp.mono (up (by decide))) (hsm.mono (up (by decide)))) CFit.mono ?_
      intro spsm hspsm
      refine step (R := CFit) (c := kcConj) (tcConjC_raw B _) (by decide) (by decide)
        (tcConjC_bound (hb 17) (hsp.mono (up (by decide)))) CFit.mono ?_
      intro spc hspc
      refine step (R := CFit) (c := kcConj) (tcConjC_raw B _) (by decide) (by decide)
        (tcConjC_bound (hb 18) (hsm.mono (up (by decide)))) CFit.mono ?_
      intro smc hsmc
      refine step (R := ZFit) (c := 4) (tAddC_raw B _ _) (by decide) (by decide)
        (tAddC_bound (hb 19) (ZFit.one (hb 19)) (haAbs.mono (up (by decide)))) ZFit.mono ?_
      intro opa hopa
      refine step (R := ZFit) (c := 4) (tHalfC_raw B _) (by decide) (by decide)
        (tHalfC_bound (hb 20) (hopa.mono (up (by decide)))) ZFit.mono ?_
      intro hopa hhopa
      refine step (R := ZFit) (c := 4) (tSqrtC_raw B _) (by decide) (by decide)
        (tSqrtC_bound (hb 21) (hhopa.mono (up (by decide)))) ZFit.mono ?_
      intro cq hcq
      refine step (R := ZFit) (c := 4) (tDoubleC_raw B _) (by decide) (by decide)
        (tDoubleC_bound (hb 22) (hcq.mono (up (by decide)))) ZFit.mono ?_
      intro cq2 hcq2
      refine step (R := ZFit) (c := 4) (tDivC_raw B _ _) (by decide) (by decide)
        (tDivC_bound (hb 23) (hbAbs.mono (up (by decide))) (hcq2.mono (up (by decide)))) ZFit.mono ?_
      intro sq_v hsq_v
      refine step (R := ZFit) (c := 4) (tNegC_raw B _) (by decide) (by decide)
        (tNegC_bound (hb 24) (hsq_v.mono (up (by decide)))) ZFit.mono ?_
      intro nsq_v hnsq_v
      refine step (R := MFit) (c := 128) rfl (by decide) (by decide)
        (diagBound (hb 25) (hspsm.mono (up (by decide)))) MFit.mono ?_
      intro Dspsm hDspsm
      refine step (R := MFit) (c := 8) rfl (by decide) (by decide)
        (ryBound (hb 26) (hcq.mono (up (by decide))) (hsq_v.mono (up (by decide)))) MFit.mono ?_
      intro Rpos hRpos
      refine step (R := MFit) (c := 32768) rfl (by decide) (by decide)
        (mulBound (hb 27) (hDspsm.mono (up (by decide))) (hRpos.mono (up (by decide)))) MFit.mono ?_
      intro A_hat hA_hat
      refine step (R := MFit) (c := 8) rfl (by decide) (by decide)
        (ryBound (hb 28) (hcq.mono (up (by decide))) (hnsq_v.mono (up (by decide)))) MFit.mono ?_
      intro Rneg hRneg
      refine step (R := MFit) (c := 128) rfl (by decide) (by decide)
        (diagBound (hb 29) (hspc.mono (up (by decide)))) MFit.mono ?_
      intro Dspc hDspc
      refine step (R := MFit) (c := 32768) rfl (by decide) (by decide)
        (mulBound (hb 30) (hRneg.mono (up (by decide))) (hDspc.mono (up (by decide)))) MFit.mono ?_
      intro B_hat hB_hat
      refine step (R := MFit) (c := 128) rfl (by decide) (by decide)
        (diagBound (hb 31) (hsmc.mono (up (by decide)))) MFit.mono ?_
      intro C_hat hC_hat
      exact doneCost (by decide) ⟨hA_hat.mono (up (by decide)), hB_hat.mono (up (by decide)),
        hC_hat.mono (up (by decide)), hP_hat.mono (up (by decide))⟩

def kBarenco43 : ℕ := 75 * scale ^ 36

theorem kBarenco43_pos : 0 < kBarenco43 :=
  Nat.mul_pos (by decide) (pow_pos scale_pos _)

theorem tBarenco43C_bound {B B_cut w : ℕ} {V_hat : Mat}
    (hw : B < w) (hcut : B_cut < w) (hV : MFit w V_hat) :
    (tBarenco43C B B_cut V_hat).price ≤ kBarenco43 * w ∧
    MFit (kBarenco43 * w) (fpBarenco43C B B_cut V_hat).val.1 ∧
    MFit (kBarenco43 * w) (fpBarenco43C B B_cut V_hat).val.2.1 ∧
    MFit (kBarenco43 * w) (fpBarenco43C B B_cut V_hat).val.2.2.1 ∧
    MFit (kBarenco43 * w) (fpBarenco43C B B_cut V_hat).val.2.2.2 := by
  obtain ⟨hp,ha,hb,hc,hd⟩ := bodyCost (B_cut := B_cut) hw hV
  have he : kBarenco43 * w = 75 * width w 36 := Nat.mul_assoc _ _ _
  have hl : w ≤ width w 36 := base
  have hm : width w 36 ≤ kBarenco43 * w := by rw [he]; omega
  rw [← tBarenco43C_raw, tBarenco43C, Calc.tick_price, Calc.tick_raw]
  exact ⟨by rw [he]; omega, ha.mono hm, hb.mono hm, hc.mono hm, hd.mono hm⟩

end WUP.Foundations.SKTrace
