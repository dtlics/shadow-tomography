import WUP.Foundations.SKTraceScalar

/-! Quaternion traces. Each scalar operation receives a width bound derived from its
actual predecessors. No normalization hypothesis on the inputs is required. -/

namespace WUP.Foundations.SKTrace

def tqNegC (B : ℕ) (a : FPQ) : Calc FPQ :=
  (tNegC B a.w).bind fun w =>
  (tNegC B a.x).bind fun x =>
  (tNegC B a.y).bind fun y =>
  (tNegC B a.z).bind fun z =>
  Calc.pure ⟨w, x, y, z⟩

@[simp] lemma tqNegC_raw (B : ℕ) (a : FPQ) :
    (tqNegC B a).raw = fpqNegC B a := by
  simp only [tqNegC, fpqNegC, Calc.bind_raw, Calc.pure_raw, tNegC_raw]

def kqNeg : ℕ := 22

lemma kqNeg_pos : 0 < kqNeg := by decide

lemma tqNegC_bound {B w : ℕ} {a : FPQ} (hw : B < w) (ha : QFit w a) :
    (tqNegC B a).price ≤ kqNeg * w ∧
      QFit (kqNeg * w) (fpqNegC B a).val := by
  obtain ⟨p_w, h_w⟩ := tNegC_bound hw ha.1
  obtain ⟨p_x, h_x⟩ := tNegC_bound hw ha.2.1
  obtain ⟨p_y, h_y⟩ := tNegC_bound hw ha.2.2.1
  obtain ⟨p_z, h_z⟩ := tNegC_bound hw ha.2.2.2
  unfold kqNeg
  constructor
  · simp only [tqNegC, Calc.bind_price, Calc.pure_price, tNegC_raw]
    omega
  · simp only [fpqNegC, SynthComp.bind_val, SynthComp.pure_val]
    exact ⟨h_w.mono (by omega),
      h_x.mono (by omega),
      h_y.mono (by omega),
      h_z.mono (by omega)⟩

def tqConjC (B : ℕ) (a : FPQ) : Calc FPQ :=
  (tNegC B a.x).bind fun x =>
  (tNegC B a.y).bind fun y =>
  (tNegC B a.z).bind fun z =>
  Calc.pure ⟨a.w, x, y, z⟩

@[simp] lemma tqConjC_raw (B : ℕ) (a : FPQ) :
    (tqConjC B a).raw = fpqConjC B a := by
  simp only [tqConjC, fpqConjC, Calc.bind_raw, Calc.pure_raw, tNegC_raw]

def kqConj : ℕ := 16

lemma kqConj_pos : 0 < kqConj := by decide

lemma tqConjC_bound {B w : ℕ} {a : FPQ} (hw : B < w) (ha : QFit w a) :
    (tqConjC B a).price ≤ kqConj * w ∧
      QFit (kqConj * w) (fpqConjC B a).val := by
  obtain ⟨p_x, h_x⟩ := tNegC_bound hw ha.2.1
  obtain ⟨p_y, h_y⟩ := tNegC_bound hw ha.2.2.1
  obtain ⟨p_z, h_z⟩ := tNegC_bound hw ha.2.2.2
  unfold kqConj
  constructor
  · simp only [tqConjC, Calc.bind_price, Calc.pure_price, tNegC_raw]
    omega
  · simp only [fpqConjC, SynthComp.bind_val, SynthComp.pure_val]
    exact ⟨ha.1.mono (by omega),
      h_x.mono (by omega),
      h_y.mono (by omega),
      h_z.mono (by omega)⟩

def tqSubC (B : ℕ) (a b : FPQ) : Calc FPQ :=
  (tSubC B a.w b.w).bind fun w =>
  (tSubC B a.x b.x).bind fun x =>
  (tSubC B a.y b.y).bind fun y =>
  (tSubC B a.z b.z).bind fun z =>
  Calc.pure ⟨w, x, y, z⟩

@[simp] lemma tqSubC_raw (B : ℕ) (a b : FPQ) :
    (tqSubC B a b).raw = fpqSubC B a b := by
  simp only [tqSubC, fpqSubC, Calc.bind_raw, Calc.pure_raw, tSubC_raw]

def kqSub : ℕ := 22

lemma kqSub_pos : 0 < kqSub := by decide

lemma tqSubC_bound {B w : ℕ} {a b : FPQ} (hw : B < w) (ha : QFit w a) (hb : QFit w b) :
    (tqSubC B a b).price ≤ kqSub * w ∧
      QFit (kqSub * w) (fpqSubC B a b).val := by
  obtain ⟨p_w, h_w⟩ := tSubC_bound hw ha.1 hb.1
  obtain ⟨p_x, h_x⟩ := tSubC_bound hw ha.2.1 hb.2.1
  obtain ⟨p_y, h_y⟩ := tSubC_bound hw ha.2.2.1 hb.2.2.1
  obtain ⟨p_z, h_z⟩ := tSubC_bound hw ha.2.2.2 hb.2.2.2
  unfold kqSub
  constructor
  · simp only [tqSubC, Calc.bind_price, Calc.pure_price, tSubC_raw]
    omega
  · simp only [fpqSubC, SynthComp.bind_val, SynthComp.pure_val]
    exact ⟨h_w.mono (by omega),
      h_x.mono (by omega),
      h_y.mono (by omega),
      h_z.mono (by omega)⟩

def tqNormSqC (B : ℕ) (a : FPQ) : Calc ℤ :=
  (tMulC B a.w a.w).bind fun w2 =>
  (tMulC B a.x a.x).bind fun x2 =>
  (tMulC B a.y a.y).bind fun y2 =>
  (tMulC B a.z a.z).bind fun z2 =>
  (tAddC B w2 x2).bind fun s1 =>
  (tAddC B y2 z2).bind fun s2 =>
  tAddC B s1 s2

@[simp] lemma tqNormSqC_raw (B : ℕ) (a : FPQ) :
    (tqNormSqC B a).raw = fpqNormSqC B a := by
  simp only [tqNormSqC, fpqNormSqC, Calc.bind_raw, tMulC_raw, tAddC_raw]

def kqNormSq : ℕ := 128

lemma kqNormSq_pos : 0 < kqNormSq := by decide

lemma tqNormSqC_bound {B w : ℕ} {a : FPQ} (hw : B < w) (ha : QFit w a) :
    (tqNormSqC B a).price ≤ kqNormSq * w ∧
      ZFit (kqNormSq * w) (fpqNormSqC B a).val := by
  obtain ⟨p_w2, h_w2⟩ := tMulC_bound hw ha.1 ha.1
  obtain ⟨p_x2, h_x2⟩ := tMulC_bound hw ha.2.1 ha.2.1
  obtain ⟨p_y2, h_y2⟩ := tMulC_bound hw ha.2.2.1 ha.2.2.1
  obtain ⟨p_z2, h_z2⟩ := tMulC_bound hw ha.2.2.2 ha.2.2.2
  obtain ⟨p_s1, h_s1⟩ := tAddC_bound (B := B) (w := 4 * w) (by omega) h_w2 h_x2
  obtain ⟨p_s2, h_s2⟩ := tAddC_bound (B := B) (w := 4 * w) (by omega) h_y2 h_z2
  obtain ⟨p_out, h_out⟩ := tAddC_bound (B := B) (w := 16 * w) (by omega) (h_s1.mono (by omega)) (h_s2.mono (by omega))
  unfold kqNormSq
  constructor
  · simp only [tqNormSqC, Calc.bind_price, tMulC_raw, tAddC_raw]
    omega
  · simp only [fpqNormSqC, SynthComp.bind_val]
    exact h_out.mono (by omega)

def tqDistSqC (B : ℕ) (a b : FPQ) : Calc ℤ :=
  (tqSubC B a b).bind fun d => tqNormSqC B d

@[simp] lemma tqDistSqC_raw (B : ℕ) (a b : FPQ) :
    (tqDistSqC B a b).raw = fpqDistSqC B a b := by
  simp only [tqDistSqC, fpqDistSqC, Calc.bind_raw, tqSubC_raw, tqNormSqC_raw]

def kqDistSq : ℕ := 3000

lemma kqDistSq_pos : 0 < kqDistSq := by decide

lemma tqDistSqC_bound {B w : ℕ} {a b : FPQ} (hw : B < w) (ha : QFit w a) (hb : QFit w b) :
    (tqDistSqC B a b).price ≤ kqDistSq * w ∧
      ZFit (kqDistSq * w) (fpqDistSqC B a b).val := by
  obtain ⟨p_d, h_d⟩ := tqSubC_bound hw ha hb
  unfold kqSub at p_d h_d
  obtain ⟨p_out, h_out⟩ := tqNormSqC_bound (B := B) (w := 22 * w) (by omega) h_d
  unfold kqNormSq at p_out h_out
  unfold kqDistSq
  constructor
  · simp only [tqDistSqC, Calc.bind_price, tqSubC_raw, tqNormSqC_raw]
    omega
  · simp only [fpqDistSqC, SynthComp.bind_val]
    exact h_out.mono (by omega)

def tqMulC (B : ℕ) (a b : FPQ) : Calc FPQ :=
  (tMulC B a.w b.w).bind fun ww =>
  (tMulC B a.x b.x).bind fun xx =>
  (tMulC B a.y b.y).bind fun yy =>
  (tMulC B a.z b.z).bind fun zz =>
  (tSubC B ww xx).bind fun w1 =>
  (tSubC B w1 yy).bind fun w2 =>
  (tSubC B w2 zz).bind fun w =>
  (tMulC B a.w b.x).bind fun wx =>
  (tMulC B a.x b.w).bind fun xw =>
  (tMulC B a.y b.z).bind fun yz =>
  (tMulC B a.z b.y).bind fun zy =>
  (tAddC B wx xw).bind fun x1 =>
  (tAddC B x1 yz).bind fun x2 =>
  (tSubC B x2 zy).bind fun x =>
  (tMulC B a.w b.y).bind fun wy =>
  (tMulC B a.x b.z).bind fun xz =>
  (tMulC B a.y b.w).bind fun yw =>
  (tMulC B a.z b.x).bind fun zx =>
  (tSubC B wy xz).bind fun y1 =>
  (tAddC B y1 yw).bind fun y2 =>
  (tAddC B y2 zx).bind fun y =>
  (tMulC B a.w b.z).bind fun wz =>
  (tMulC B a.x b.y).bind fun xy =>
  (tMulC B a.y b.x).bind fun yx =>
  (tMulC B a.z b.w).bind fun zw =>
  (tAddC B wz xy).bind fun z1 =>
  (tSubC B z1 yx).bind fun z2 =>
  (tAddC B z2 zw).bind fun z =>
  Calc.pure ⟨w, x, y, z⟩

@[simp] lemma tqMulC_raw (B : ℕ) (a b : FPQ) :
    (tqMulC B a b).raw = fpqMulC B a b := by
  simp only [tqMulC, fpqMulC, Calc.bind_raw, Calc.pure_raw, tMulC_raw, tSubC_raw, tAddC_raw]

def kqMul : ℕ := 1500

lemma kqMul_pos : 0 < kqMul := by decide

set_option maxHeartbeats 1500000 in
lemma tqMulC_bound {B w : ℕ} {a b : FPQ} (hw : B < w) (ha : QFit w a) (hb : QFit w b) :
    (tqMulC B a b).price ≤ kqMul * w ∧
      QFit (kqMul * w) (fpqMulC B a b).val := by
  obtain ⟨p_ww, h_ww⟩ := tMulC_bound hw ha.1 hb.1
  obtain ⟨p_xx, h_xx⟩ := tMulC_bound hw ha.2.1 hb.2.1
  obtain ⟨p_yy, h_yy⟩ := tMulC_bound hw ha.2.2.1 hb.2.2.1
  obtain ⟨p_zz, h_zz⟩ := tMulC_bound hw ha.2.2.2 hb.2.2.2
  obtain ⟨p_w1, h_w1⟩ := tSubC_bound (B := B) (w := 4 * w) (by omega) h_ww h_xx
  obtain ⟨p_w2, h_w2⟩ := tSubC_bound (B := B) (w := 16 * w) (by omega) (h_w1.mono (by omega)) (h_yy.mono (by omega))
  obtain ⟨p_w, h_w⟩ := tSubC_bound (B := B) (w := 64 * w) (by omega) (h_w2.mono (by omega)) (h_zz.mono (by omega))
  obtain ⟨p_wx, h_wx⟩ := tMulC_bound hw ha.1 hb.2.1
  obtain ⟨p_xw, h_xw⟩ := tMulC_bound hw ha.2.1 hb.1
  obtain ⟨p_yz, h_yz⟩ := tMulC_bound hw ha.2.2.1 hb.2.2.2
  obtain ⟨p_zy, h_zy⟩ := tMulC_bound hw ha.2.2.2 hb.2.2.1
  obtain ⟨p_x1, h_x1⟩ := tAddC_bound (B := B) (w := 4 * w) (by omega) h_wx h_xw
  obtain ⟨p_x2, h_x2⟩ := tAddC_bound (B := B) (w := 16 * w) (by omega) (h_x1.mono (by omega)) (h_yz.mono (by omega))
  obtain ⟨p_x, h_x⟩ := tSubC_bound (B := B) (w := 64 * w) (by omega) (h_x2.mono (by omega)) (h_zy.mono (by omega))
  obtain ⟨p_wy, h_wy⟩ := tMulC_bound hw ha.1 hb.2.2.1
  obtain ⟨p_xz, h_xz⟩ := tMulC_bound hw ha.2.1 hb.2.2.2
  obtain ⟨p_yw, h_yw⟩ := tMulC_bound hw ha.2.2.1 hb.1
  obtain ⟨p_zx, h_zx⟩ := tMulC_bound hw ha.2.2.2 hb.2.1
  obtain ⟨p_y1, h_y1⟩ := tSubC_bound (B := B) (w := 4 * w) (by omega) h_wy h_xz
  obtain ⟨p_y2, h_y2⟩ := tAddC_bound (B := B) (w := 16 * w) (by omega) (h_y1.mono (by omega)) (h_yw.mono (by omega))
  obtain ⟨p_y, h_y⟩ := tAddC_bound (B := B) (w := 64 * w) (by omega) (h_y2.mono (by omega)) (h_zx.mono (by omega))
  obtain ⟨p_wz, h_wz⟩ := tMulC_bound hw ha.1 hb.2.2.2
  obtain ⟨p_xy, h_xy⟩ := tMulC_bound hw ha.2.1 hb.2.2.1
  obtain ⟨p_yx, h_yx⟩ := tMulC_bound hw ha.2.2.1 hb.2.1
  obtain ⟨p_zw, h_zw⟩ := tMulC_bound hw ha.2.2.2 hb.1
  obtain ⟨p_z1, h_z1⟩ := tAddC_bound (B := B) (w := 4 * w) (by omega) h_wz h_xy
  obtain ⟨p_z2, h_z2⟩ := tSubC_bound (B := B) (w := 16 * w) (by omega) (h_z1.mono (by omega)) (h_yx.mono (by omega))
  obtain ⟨p_z, h_z⟩ := tAddC_bound (B := B) (w := 64 * w) (by omega) (h_z2.mono (by omega)) (h_zw.mono (by omega))
  unfold kqMul
  constructor
  · simp only [tqMulC, Calc.bind_price, Calc.pure_price, tMulC_raw, tSubC_raw, tAddC_raw]
    omega
  · simp only [fpqMulC, SynthComp.bind_val, SynthComp.pure_val]
    exact ⟨h_w.mono (by omega),
      h_x.mono (by omega),
      h_y.mono (by omega),
      h_z.mono (by omega)⟩

def tqCommC (B : ℕ) (a b : FPQ) : Calc FPQ :=
  (tqMulC B a b).bind fun ab =>
  (tqConjC B a).bind fun ac =>
  (tqConjC B b).bind fun bc =>
  (tqMulC B ac bc).bind fun ab_inv =>
  tqMulC B ab ab_inv

@[simp] lemma tqCommC_raw (B : ℕ) (a b : FPQ) :
    (tqCommC B a b).raw = fpqCommC B a b := by
  simp only [tqCommC, fpqCommC, Calc.bind_raw, tqMulC_raw, tqConjC_raw]

def kqComm : ℕ := 40000000

lemma kqComm_pos : 0 < kqComm := by decide

lemma tqCommC_bound {B w : ℕ} {a b : FPQ} (hw : B < w) (ha : QFit w a) (hb : QFit w b) :
    (tqCommC B a b).price ≤ kqComm * w ∧
      QFit (kqComm * w) (fpqCommC B a b).val := by
  obtain ⟨p_ab, h_ab⟩ := tqMulC_bound hw ha hb
  unfold kqMul at p_ab h_ab
  obtain ⟨p_ac, h_ac⟩ := tqConjC_bound hw ha
  unfold kqConj at p_ac h_ac
  obtain ⟨p_bc, h_bc⟩ := tqConjC_bound hw hb
  unfold kqConj at p_bc h_bc
  obtain ⟨p_ab_inv, h_ab_inv⟩ := tqMulC_bound (B := B) (w := 16 * w) (by omega) h_ac h_bc
  unfold kqMul at p_ab_inv h_ab_inv
  obtain ⟨p_out, h_out⟩ := tqMulC_bound (B := B) (w := 24000 * w) (by omega) (h_ab.mono (by omega)) (h_ab_inv.mono (by omega))
  unfold kqMul at p_out h_out
  unfold kqComm
  constructor
  · simp only [tqCommC, Calc.bind_price, tqMulC_raw, tqConjC_raw]
    omega
  · simp only [fpqCommC, SynthComp.bind_val]
    exact h_out.mono (by omega)

end WUP.Foundations.SKTrace

