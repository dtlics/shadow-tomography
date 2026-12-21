import WUP.Foundations.SKTraceQuat

/-! Width and event bounds for the fixed-point Dawson–Nielsen commutator.
The two-rotation branch charges all three axis tests and only the selected cross product. -/

namespace WUP.Foundations.SKTrace

private def VFit (w : ℕ) (u : FP3) : Prop :=
  ZFit w u.1 ∧ ZFit w u.2.1 ∧ ZFit w u.2.2

private lemma VFit.mono {a b : ℕ} {u : FP3} (hu : VFit a u) (h : a ≤ b) : VFit b u :=
  ⟨hu.1.mono h, hu.2.1.mono h, hu.2.2.mono h⟩

variable {B w : ℕ} {u v : FP3}

private def t3DotC (B : ℕ) (u v : FP3) : Calc ℤ :=
  (tMulC B u.1 v.1).bind fun x =>
  (tMulC B u.2.1 v.2.1).bind fun y =>
  (tMulC B u.2.2 v.2.2).bind fun z =>
  (tAddC B x y).bind fun xy =>
  tAddC B xy z

private def t3NormSqC (B : ℕ) (u : FP3) : Calc ℤ := t3DotC B u u

private def t3AddC (B : ℕ) (u v : FP3) : Calc FP3 :=
  (tAddC B u.1 v.1).bind fun x =>
  (tAddC B u.2.1 v.2.1).bind fun y =>
  (tAddC B u.2.2 v.2.2).bind fun z =>
  Calc.pure (x, y, z)

private def t3SubC (B : ℕ) (u v : FP3) : Calc FP3 :=
  (tSubC B u.1 v.1).bind fun x =>
  (tSubC B u.2.1 v.2.1).bind fun y =>
  (tSubC B u.2.2 v.2.2).bind fun z =>
  Calc.pure (x, y, z)

private def t3NormalizeQuatC (B : ℕ) (u : FP3) : Calc FPQ :=
  (t3NormSqC B u).bind fun nsq =>
  (tSqrtC B nsq).bind fun r =>
  (tDivC B u.1 r).bind fun x =>
  (tDivC B u.2.1 r).bind fun y =>
  (tDivC B u.2.2 r).bind fun z =>
  Calc.pure ⟨0, x, y, z⟩


private lemma t3DotC_bound (hw : B < w) (hu : VFit w u) (hv : VFit w v) :
    (t3DotC B u v).price ≤ 96 * w ∧ ZFit (96 * w) (t3DotC B u v).raw.val := by
  obtain ⟨px, hx⟩ := tMulC_bound hw hu.1 hv.1
  obtain ⟨py, hy⟩ := tMulC_bound hw hu.2.1 hv.2.1
  obtain ⟨pz, hz⟩ := tMulC_bound hw hu.2.2 hv.2.2
  obtain ⟨pxy, hxy⟩ := tAddC_bound (B := B) (by omega : B < 4 * w) hx hy
  obtain ⟨pr, hr⟩ := tAddC_bound (by omega : B < 4 * (4 * w)) hxy (hz.mono (by omega))
  constructor
  · simp only [t3DotC, Calc.bind_price, tMulC_raw, tAddC_raw]
    omega
  · exact hr.mono (by omega)

private lemma t3NormSqC_bound (hw : B < w) (hu : VFit w u) :
    (t3NormSqC B u).price ≤ 96 * w ∧ ZFit (96 * w) (t3NormSqC B u).raw.val :=
  t3DotC_bound hw hu hu

private lemma t3AddC_bound (hw : B < w) (hu : VFit w u) (hv : VFit w v) :
    (t3AddC B u v).price ≤ 16 * w ∧ VFit (4 * w) (t3AddC B u v).raw.val := by
  obtain ⟨px, hx⟩ := tAddC_bound hw hu.1 hv.1
  obtain ⟨py, hy⟩ := tAddC_bound hw hu.2.1 hv.2.1
  obtain ⟨pz, hz⟩ := tAddC_bound hw hu.2.2 hv.2.2
  constructor
  · simp only [t3AddC, Calc.bind_price, Calc.pure_price]
    omega
  · exact ⟨hx, hy, hz⟩

private lemma t3SubC_bound (hw : B < w) (hu : VFit w u) (hv : VFit w v) :
    (t3SubC B u v).price ≤ 16 * w ∧ VFit (4 * w) (t3SubC B u v).raw.val := by
  obtain ⟨px, hx⟩ := tSubC_bound hw hu.1 hv.1
  obtain ⟨py, hy⟩ := tSubC_bound hw hu.2.1 hv.2.1
  obtain ⟨pz, hz⟩ := tSubC_bound hw hu.2.2 hv.2.2
  constructor
  · simp only [t3SubC, Calc.bind_price, Calc.pure_price]
    omega
  · exact ⟨hx, hy, hz⟩

private lemma t3NormalizeQuatC_bound (hw : B < w) (hu : VFit w u) :
    (t3NormalizeQuatC B u).price ≤ 5200 * w ∧
    QFit (1600 * w) (t3NormalizeQuatC B u).raw.val := by
  obtain ⟨pn, hn⟩ := t3NormSqC_bound hw hu
  obtain ⟨pr, hr⟩ := tSqrtC_bound (by omega : B < 96 * w) hn
  have hw' : B < 4 * (96 * w) := by omega
  obtain ⟨px, hx⟩ := tDivC_bound hw' (hu.1.mono (by omega)) hr
  obtain ⟨py, hy⟩ := tDivC_bound hw' (hu.2.1.mono (by omega)) hr
  obtain ⟨pz, hz⟩ := tDivC_bound hw' (hu.2.2.mono (by omega)) hr
  constructor
  · simp only [t3NormalizeQuatC, Calc.bind_price, Calc.pure_price, tSqrtC_raw]
    omega
  · have h : 4 * (4 * (96 * w)) ≤ 1600 * w := by omega
    exact ⟨ZFit.zero _, hx.mono h, hy.mono h, hz.mono h⟩

private def tCrossC (B : ℕ) (u : FP3) (hxy hxz hyz : Bool) : Calc FP3 :=
    if hxy && hxz then
      -- `e_x = (1, 0, 0)`, `u × e_x = (0, u.z, -u.y)`
      (tNegC B u.2.1).bind fun ny => Calc.pure ((0 : ℤ), u.2.2, ny)
    else if hyz then
      -- `e_y = (0, 1, 0)`, `u × e_y = (-u.z, 0, u.x)`
      (tNegC B u.2.2).bind fun nz => Calc.pure (nz, (0 : ℤ), u.1)
    else
      -- `e_z = (0, 0, 1)`, `u × e_z = (u.y, -u.x, 0)`
      (tNegC B u.1).bind fun nx => Calc.pure (u.2.1, nx, (0 : ℤ))

private lemma tCrossC_bound (hw : B < w) (hu : VFit w u) (i j k : Bool) :
    (tCrossC B u i j k).price ≤ 6 * w ∧ VFit (4 * w) (tCrossC B u i j k).raw.val := by
  have h : w ≤ 4 * w := by omega
  unfold tCrossC
  split
  · obtain ⟨p, hh⟩ := tNegC_bound hw hu.2.1
    exact ⟨by rw [Calc.bind_price, Calc.pure_price]; omega, ZFit.zero _, hu.2.2.mono h, hh⟩
  split
  · obtain ⟨p, hh⟩ := tNegC_bound hw hu.2.2
    exact ⟨by rw [Calc.bind_price, Calc.pure_price]; omega, hh, ZFit.zero _, hu.1.mono h⟩
  · obtain ⟨p, hh⟩ := tNegC_bound hw hu.1
    exact ⟨by rw [Calc.bind_price, Calc.pure_price]; omega, hu.2.1.mono h, hh, ZFit.zero _⟩

private def tIndirectC (B : ℕ) (u v : FP3) : Calc FPQ :=
    -- Pick coordinate axis with smallest `u_i²`, so `u × e_i` has norm² ≥ (2/3)|u|²
    (tMulC B u.1 u.1).bind fun ux2 =>
    (tMulC B u.2.1 u.2.1).bind fun uy2 =>
    (tMulC B u.2.2 u.2.2).bind fun uz2 =>
    (tCmpLeC B ux2 uy2).bind fun hxy =>
    (tCmpLeC B ux2 uz2).bind fun hxz =>
    (tCmpLeC B uy2 uz2).bind fun hyz =>
    (tCrossC B u hxy hxz hyz).bind fun w1 =>
    (t3NormalizeQuatC B w1).bind fun S1 =>
    (t3SubC B v u).bind fun w2 =>
    (t3NormalizeQuatC B w2).bind fun S2 =>
    tqMulC B S2 S1

private lemma tIndirectC_bound (hw : B < w) (hu : VFit w u) (hv : VFit w v) :
    (tIndirectC B u v).price ≤ 10000000 * w ∧
    QFit (10000000 * w) (tIndirectC B u v).raw.val := by
  obtain ⟨px, hx⟩ := tMulC_bound hw hu.1 hu.1
  obtain ⟨py, hy⟩ := tMulC_bound hw hu.2.1 hu.2.1
  obtain ⟨pz, hz⟩ := tMulC_bound hw hu.2.2 hu.2.2
  have hw' : B < 4 * w := by omega
  have pxy := tCmpLeC_bound hw' hx hy
  have pxz := tCmpLeC_bound hw' hx hz
  have pyz := tCmpLeC_bound hw' hy hz
  let x := (fpMulC B u.1 u.1).val
  let y := (fpMulC B u.2.1 u.2.1).val
  let z := (fpMulC B u.2.2 u.2.2).val
  obtain ⟨pc, hc⟩ := tCrossC_bound hw hu
    (fpCmpLeC B x y).val (fpCmpLeC B x z).val (fpCmpLeC B y z).val
  obtain ⟨p1, h1⟩ := t3NormalizeQuatC_bound hw' hc
  obtain ⟨ps, hs⟩ := t3SubC_bound hw hv hu
  obtain ⟨p2, h2⟩ := t3NormalizeQuatC_bound hw' hs
  obtain ⟨pm, hm⟩ := tqMulC_bound (by omega : B < 1600 * (4 * w)) h2 h1
  dsimp only [x, y, z] at pc p1 pm
  unfold kqMul at pm hm
  constructor
  · simp only [tIndirectC, Calc.bind_price, tMulC_raw, tCmpLeC_raw]
    omega
  · exact hm.mono (by omega)

private def tDirectionC (B : ℕ) (u v s : FP3) (dir : Bool) : Calc FPQ :=
  if dir then t3NormalizeQuatC B s else tIndirectC B u v

private lemma tDirectionC_bound (hw : B < w) (hu : VFit w u) (hv : VFit w v)
    {s : FP3} (hs : VFit (4 * w) s) (dir : Bool) :
    (tDirectionC B u v s dir).price ≤ 10000000 * w ∧
    QFit (10000000 * w) (tDirectionC B u v s dir).raw.val := by
  unfold tDirectionC
  split
  · obtain ⟨p, h⟩ := t3NormalizeQuatC_bound (by omega : B < 4 * w) hs
    exact ⟨by omega, h.mono (by omega)⟩
  · exact tIndirectC_bound hw hu hv

def tBisectorConjC (B : ℕ) (u v : FP3) : Calc FPQ :=
  (t3AddC B u v).bind fun s =>
  (t3NormSqC B u).bind fun uSq =>
  (t3NormSqC B s).bind fun sSq =>
  (tCmpLeC B uSq sSq).bind fun hdir =>
  tDirectionC B u v s hdir

private lemma raw_ite {α : Type} (p : Prop) [Decidable p] (x y : Calc α) :
    (if p then x else y).raw = if p then x.raw else y.raw := by
  split <;> rfl

@[simp] lemma tBisectorConjC_raw (B : ℕ) (u v : FP3) :
    (tBisectorConjC B u v).raw = fpBisectorConjC B u v := by
  simp only [tBisectorConjC, tDirectionC, tIndirectC, tCrossC, raw_ite, Calc.bind_raw]
  rfl

def kBisectorConj : ℕ := 11000000

lemma kBisectorConj_pos : 0 < kBisectorConj := by decide

private lemma tBisectorConjC_bound (hw : B < w) (hu : VFit w u) (hv : VFit w v) :
    (tBisectorConjC B u v).price ≤ kBisectorConj * w ∧
    QFit (kBisectorConj * w) (fpBisectorConjC B u v).val := by
  obtain ⟨pa, ha⟩ := t3AddC_bound hw hu hv
  obtain ⟨pu, hu'⟩ := t3NormSqC_bound hw hu
  obtain ⟨ps, hs⟩ := t3NormSqC_bound (by omega : B < 4 * w) ha
  have pc := tCmpLeC_bound (by omega : B < 96 * (4 * w)) (hu'.mono (by omega)) hs
  obtain ⟨pd, hd⟩ := tDirectionC_bound hw hu hv ha
    (fpCmpLeC B (t3NormSqC B u).raw.val
      (t3NormSqC B (t3AddC B u v).raw.val).raw.val).val
  unfold kBisectorConj
  constructor
  · simp only [tBisectorConjC, Calc.bind_price, tCmpLeC_raw]
    omega
  · rw [← tBisectorConjC_raw]
    exact hd.mono (by omega)

def tGroupCommutatorC (B : ℕ) (Δ_hat : FPQ) : Calc (FPQ × FPQ) :=
  (tqDistSqC B Δ_hat (fpQOne B)).bind fun dSq =>
  (tSqrtC B dSq).bind fun d =>
  (tHalfC B d).bind fun dHalf =>
  (tSqrtC B dHalf).bind fun s =>
  (tMulC B s s).bind fun s2 =>
  (tSubC B (fpOne B) s2).bind fun oms2 =>
  (tSqrtC B oms2).bind fun c =>
  let V0 : FPQ := ⟨c, s, 0, 0⟩
  let W0 : FPQ := ⟨c, 0, s, 0⟩
  (tqCommC B V0 W0).bind fun C0 =>
  (tBisectorConjC B (C0.x, C0.y, C0.z) (Δ_hat.x, Δ_hat.y, Δ_hat.z)).bind fun S =>
  (tqConjC B S).bind fun Sc =>
  (tqMulC B S V0).bind fun SV0 =>
  (tqMulC B SV0 Sc).bind fun V =>
  (tqMulC B S W0).bind fun SW0 =>
  (tqMulC B SW0 Sc).bind fun W =>
  Calc.pure (V, W)

@[simp] lemma tGroupCommutatorC_raw (B : ℕ) (a : FPQ) :
    (tGroupCommutatorC B a).raw = fpGroupCommutatorC B a := by
  simp only [tGroupCommutatorC, fpGroupCommutatorC, Calc.bind_raw, Calc.pure_raw,
    tBisectorConjC_raw, tqDistSqC_raw, tSqrtC_raw, tHalfC_raw, tMulC_raw,
    tSubC_raw, tqCommC_raw, tqConjC_raw, tqMulC_raw]

def kGroupCommutator : ℕ := 6000000 * kBisectorConj * kqComm * 13000000

lemma kGroupCommutator_pos : 0 < kGroupCommutator := by
  unfold kGroupCommutator
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) kBisectorConj_pos) kqComm_pos)
    (by decide)

private lemma vec {q : FPQ} (h : QFit w q) : VFit w (q.x, q.y, q.z) :=
  ⟨h.2.1, h.2.2.1, h.2.2.2⟩

set_option maxHeartbeats 800000 in
lemma tGroupCommutatorC_bound {B w : ℕ} {a : FPQ} (hw : B < w) (ha : QFit w a) :
    (tGroupCommutatorC B a).price ≤ kGroupCommutator * w ∧
    QFit (kGroupCommutator * w) (fpGroupCommutatorC B a).val.1 ∧
    QFit (kGroupCommutator * w) (fpGroupCommutatorC B a).val.2 := by
  obtain ⟨pd2, hd2⟩ := tqDistSqC_bound hw ha (QFit.one hw)
  unfold kqDistSq at pd2 hd2
  obtain ⟨pd, hd⟩ := tSqrtC_bound (B := B) (w := 3000 * w) (by omega) hd2
  obtain ⟨ph, hh⟩ := tHalfC_bound (B := B) (w := 12000 * w) (by omega)
    (hd.mono (by omega))
  obtain ⟨ps, hs⟩ := tSqrtC_bound (B := B) (w := 48000 * w) (by omega)
    (hh.mono (by omega))
  have hs' := hs.mono (by omega : 4 * (48000 * w) ≤ 192000 * w)
  obtain ⟨ps2, hs2⟩ := tMulC_bound (by omega : B < 192000 * w) hs' hs'
  obtain ⟨po, ho⟩ := tSubC_bound (by omega : B < 768000 * w)
    (ZFit.one (by omega : B < 768000 * w)) (hs2.mono (by omega))
  obtain ⟨pc, hc⟩ := tSqrtC_bound (by omega : B < 3072000 * w) (ho.mono (by omega))
  have hc' := hc.mono (by omega : 4 * (3072000 * w) ≤ 13000000 * w)
  have hs'' := hs'.mono (by omega : 192000 * w ≤ 13000000 * w)
  let s := (fpSqrtC B (fpHalfC B (fpSqrtC B (fpqDistSqC B a (fpQOne B)).val).val).val).val
  let c := (fpSqrtC B (fpSubC B (fpOne B) (fpMulC B s s).val).val).val
  have hv : QFit (13000000 * w) ⟨c, s, 0, 0⟩ := ⟨hc', hs'', ZFit.zero _, ZFit.zero _⟩
  have ht : QFit (13000000 * w) ⟨c, 0, s, 0⟩ := ⟨hc', ZFit.zero _, hs'', ZFit.zero _⟩
  obtain ⟨p0, h0⟩ := tqCommC_bound (by omega : B < 13000000 * w) hv ht
  unfold kqComm at p0 h0
  let n := 40000000 * (13000000 * w)
  have hN : w ≤ n := by unfold n; omega
  have hA := ha.mono hN
  obtain ⟨pb, hb⟩ := tBisectorConjC_bound (hw.trans_le hN)
    (vec h0) (vec hA)
  unfold kBisectorConj at pb hb
  have hm : 13000000 * w ≤ 11000000 * n := by unfold n; omega
  have hB : B < 11000000 * n := by omega
  obtain ⟨pr, hr⟩ := tqConjC_bound hB hb
  obtain ⟨pv, hv'⟩ := tqMulC_bound hB hb (hv.mono hm)
  obtain ⟨pt, ht'⟩ := tqMulC_bound hB hb (ht.mono hm)
  unfold kqConj at pr hr
  unfold kqMul at pv hv' pt ht'
  have hB' : B < 1500 * (11000000 * n) := by omega
  have hr' := hr.mono (by omega : 16 * (11000000 * n) ≤ 1500 * (11000000 * n))
  obtain ⟨pV, hV⟩ := tqMulC_bound hB' hv' hr'
  obtain ⟨pT, hT⟩ := tqMulC_bound hB' ht' hr'
  unfold kqMul at pV hV pT hT
  unfold kGroupCommutator kBisectorConj kqComm
  have hn : n = 40000000 * (13000000 * w) := rfl
  constructor
  · dsimp only [c, s] at p0 pb pr pv pt pV pT
    simp only [tGroupCommutatorC, Calc.bind_price, Calc.pure_price, tBisectorConjC_raw,
      tqDistSqC_raw, tSqrtC_raw, tHalfC_raw, tMulC_raw, tSubC_raw,
      tqCommC_raw, tqConjC_raw, tqMulC_raw]
    omega
  · simp only [fpGroupCommutatorC, SynthComp.bind_val, SynthComp.pure_val]
    exact ⟨hV.mono (by omega), hT.mono (by omega)⟩

end WUP.Foundations.SKTrace
