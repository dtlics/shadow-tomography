import WUP.Foundations.SKTraceQuat

/-! Traces for the fixed base net. The two independent widths track the target
and the precomputed candidates. The target can influence which candidate wins,
but cannot enlarge the selected quaternion. -/

namespace WUP.Foundations.SKTrace

/-- Fixed-point `H` quaternion `(0, 1/√2, 0, 1/√2)` computed via a single `tSqrtC`. -/
def tQH_C (B : ℕ) : Calc FPQ :=
  (tDoubleC B (fpOne B)).bind fun two =>
  (tSqrtC B two).bind fun s2 =>
  (tDivC B (fpOne B) s2).bind fun inv_s2 =>
  Calc.pure ⟨0, inv_s2, 0, inv_s2⟩

/-- Fixed-point `T` quaternion `(√(2+√2)/2, 0, 0, √(2-√2)/2)` computed via three `tSqrtC`s. -/
def tQT_C (B : ℕ) : Calc FPQ :=
  (tDoubleC B (fpOne B)).bind fun two =>
  (tSqrtC B two).bind fun s2 =>
  (tAddC B two s2).bind fun p2 =>
  (tSubC B two s2).bind fun m2 =>
  (tSqrtC B p2).bind fun sp =>
  (tSqrtC B m2).bind fun sm =>
  (tHalfC B sp).bind fun c =>
  (tHalfC B sm).bind fun s =>
  Calc.pure ⟨c, 0, 0, s⟩

/-- Fixed-point `T†` quaternion. -/
def tQTdag_C (B : ℕ) : Calc FPQ :=
  (tQT_C B).bind fun qt => tqConjC B qt

/-- Fixed-point quaternion of a single `CliffordTGate 1`. -/
def tEval1QGateC (B : ℕ) : CliffordTGate 1 → Calc FPQ
  | .H _ => tQH_C B
  | .T _ => tQT_C B
  | .Tdag _ => tQTdag_C B
  | .CNOT ctrl tgt hne => False.elim (hne (Subsingleton.elim ctrl tgt))

/-- Fixed-point quaternion evaluation of a `List (CliffordTGate 1)` word. -/
def tEval1QWordC (B : ℕ) : List (CliffordTGate 1) → Calc FPQ
  | [] => Calc.tick B (Calc.pure (fpQOne B))
  | g :: gs =>
      (tEval1QGateC B g).bind fun qg =>
      (tEval1QWordC B gs).bind fun qgs =>
      tqMulC B qg qgs

def tBaseNetLookupAuxC (B : ℕ) (q_hat : FPQ) :
    List (CliffordTGate 1) → FPQ → ℤ → List (List (CliffordTGate 1)) →
    Calc (List (CliffordTGate 1) × FPQ)
  | bestW, bestQ, _, [] => Calc.pure (bestW, bestQ)
  | bestW, bestQ, bestD, w :: rest =>
      (Calc.tick w.length (tEval1QWordC B w)).bind fun qw =>
      (tqNegC B qw).bind fun qwn =>
      (tqDistSqC B q_hat qw).bind fun dp =>
      (tqDistSqC B q_hat qwn).bind fun dn =>
      (tCmpLeC B dp dn).bind fun hpos =>
      let candQ := if hpos then qw else qwn
      let candD := if hpos then dp else dn
      (tCmpLeC B candD bestD).bind fun hbetter =>
      if hbetter then
        tBaseNetLookupAuxC B q_hat w candQ candD rest
      else
        tBaseNetLookupAuxC B q_hat bestW bestQ bestD rest

/-- Step-counted base-net lookup returning `(w, q_w_hat)` nearest to `q_hat`. -/
def tBaseNetLookupC (net : List (List (CliffordTGate 1))) (B : ℕ) (q_hat : FPQ) :
    Calc (List (CliffordTGate 1) × FPQ) :=
  (tqDistSqC B q_hat (fpQOne B)).bind fun d0 =>
  tBaseNetLookupAuxC B q_hat [] (fpQOne B) d0 net

@[simp] lemma tQH_C_raw (B : ℕ) : (tQH_C B).raw = fpQH_C B := by
  simp only [tQH_C, fpQH_C, Calc.bind_raw, Calc.pure_raw, tDoubleC_raw, tSqrtC_raw, tDivC_raw]

@[simp] lemma tQT_C_raw (B : ℕ) : (tQT_C B).raw = fpQT_C B := by
  simp only [tQT_C, fpQT_C, Calc.bind_raw, Calc.pure_raw, tDoubleC_raw, tSqrtC_raw,
    tAddC_raw, tSubC_raw, tHalfC_raw]

@[simp] lemma tQTdag_C_raw (B : ℕ) : (tQTdag_C B).raw = fpQTdag_C B := by
  simp only [tQTdag_C, fpQTdag_C, Calc.bind_raw, tQT_C_raw, tqConjC_raw]

@[simp] lemma tEval1QGateC_raw (B : ℕ) (g : CliffordTGate 1) :
    (tEval1QGateC B g).raw = fpEval1QGateC B g := by
  cases g with
  | H => exact tQH_C_raw B
  | T => exact tQT_C_raw B
  | Tdag => exact tQTdag_C_raw B
  | CNOT i j h => exact (h (Subsingleton.elim i j)).elim

@[simp] lemma tEval1QWordC_raw (B : ℕ) (gs : List (CliffordTGate 1)) :
    (tEval1QWordC B gs).raw = fpEval1QWordC B gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [tEval1QWordC, fpEval1QWordC, Calc.bind_raw, tEval1QGateC_raw, ih, tqMulC_raw]

@[simp] lemma tBaseNetLookupAuxC_raw (B : ℕ) (q : FPQ)
    (u : List (CliffordTGate 1)) (a : FPQ) (d : ℤ) (net : List (List (CliffordTGate 1))) :
    (tBaseNetLookupAuxC B q u a d net).raw = fpBaseNetLookupAuxC B q u a d net := by
  induction net generalizing u a d with
  | nil => rfl
  | cons g gs ih =>
    simp only [tBaseNetLookupAuxC, fpBaseNetLookupAuxC, Calc.bind_raw, Calc.tick_raw,
      tEval1QWordC_raw, tqNegC_raw, tqDistSqC_raw, tCmpLeC_raw, apply_ite Calc.raw, ih]

@[simp] lemma tBaseNetLookupC_raw (net : List (List (CliffordTGate 1))) (B : ℕ) (q : FPQ) :
    (tBaseNetLookupC net B q).raw = fpBaseNetLookupC net B q := by
  simp only [tBaseNetLookupC, fpBaseNetLookupC, Calc.bind_raw, tqDistSqC_raw,
    tBaseNetLookupAuxC_raw]

lemma tQH_C_bound {B w : ℕ} (hw : B < w) :
    (tQH_C B).price ≤ 128 * w ∧ QFit (128 * w) (fpQH_C B).val := by
  have h := ZFit.one hw
  obtain ⟨p, hp⟩ := tDoubleC_bound hw h
  obtain ⟨s, hs⟩ := tSqrtC_bound (B := B) (by omega) hp
  obtain ⟨d, hd⟩ := tDivC_bound (B := B) (by omega) (h.mono (by omega)) hs
  constructor
  · simp only [tQH_C, Calc.bind_price, Calc.pure_price, tDoubleC_raw, tSqrtC_raw]
    omega
  · simp only [fpQH_C, SynthComp.bind_val, SynthComp.pure_val]
    exact ⟨ZFit.zero _, hd.mono (by omega), ZFit.zero _, hd.mono (by omega)⟩

lemma tQT_C_bound {B w : ℕ} (hw : B < w) :
    (tQT_C B).price ≤ 4096 * w ∧ QFit (4096 * w) (fpQT_C B).val := by
  obtain ⟨p, hp⟩ := tDoubleC_bound hw (ZFit.one hw)
  obtain ⟨s, hs⟩ := tSqrtC_bound (B := B) (by omega) hp
  obtain ⟨a, ha⟩ := tAddC_bound (B := B) (by omega) (hp.mono (by omega)) hs
  obtain ⟨b, hb⟩ := tSubC_bound (B := B) (by omega) (hp.mono (by omega)) hs
  obtain ⟨c, hc⟩ := tSqrtC_bound (B := B) (by omega) ha
  obtain ⟨d, hd⟩ := tSqrtC_bound (B := B) (by omega) hb
  obtain ⟨e, he⟩ := tHalfC_bound (B := B) (by omega) hc
  obtain ⟨f, hf⟩ := tHalfC_bound (B := B) (by omega) hd
  constructor
  · simp only [tQT_C, Calc.bind_price, Calc.pure_price, tDoubleC_raw, tSqrtC_raw,
      tAddC_raw, tSubC_raw]
    omega
  · simp only [fpQT_C, SynthComp.bind_val, SynthComp.pure_val]
    exact ⟨he.mono (by omega), ZFit.zero _, ZFit.zero _, hf.mono (by omega)⟩

lemma tEval1QGateC_bound {B w : ℕ} (hw : B < w) (g : CliffordTGate 1) :
    (tEval1QGateC B g).price ≤ 70000 * w ∧ QFit (70000 * w) (fpEval1QGateC B g).val := by
  cases g with
  | H =>
    obtain ⟨p, h⟩ := tQH_C_bound hw
    exact ⟨p.trans (by omega), h.mono (by omega)⟩
  | T =>
    obtain ⟨p, h⟩ := tQT_C_bound hw
    exact ⟨p.trans (by omega), h.mono (by omega)⟩
  | Tdag =>
    obtain ⟨p, h⟩ := tQT_C_bound hw
    obtain ⟨r, hr⟩ := tqConjC_bound (B := B) (by omega) h
    unfold kqConj at r hr
    simp only [tEval1QGateC, fpEval1QGateC, tQTdag_C, fpQTdag_C, Calc.bind_price,
      SynthComp.bind_val, tQT_C_raw]
    exact ⟨by omega, hr.mono (by omega)⟩
  | CNOT i j h => exact (h (Subsingleton.elim i j)).elim

def kEval1QWord : List (CliffordTGate 1) → ℕ
  | [] => 2
  | _ :: gs => 1504 * (70000 + kEval1QWord gs)

lemma kEval1QWord_pos (gs : List (CliffordTGate 1)) : 0 < kEval1QWord gs := by
  cases gs <;> simp only [kEval1QWord] <;> omega

lemma tEval1QWordC_bound {B w : ℕ} (hw : B < w) (gs : List (CliffordTGate 1)) :
    (tEval1QWordC B gs).price ≤ kEval1QWord gs * w ∧
      QFit (kEval1QWord gs * w) (fpEval1QWordC B gs).val := by
  induction gs with
  | nil =>
    simp only [tEval1QWordC, fpEval1QWordC, Calc.tick_price, Calc.pure_price,
      SynthComp.pure_val, kEval1QWord]
    exact ⟨by omega, (QFit.one hw).mono (by omega)⟩
  | cons g gs ih =>
    obtain ⟨p, h⟩ := tEval1QGateC_bound hw g
    obtain ⟨r, hr⟩ := ih
    obtain ⟨s, hs⟩ := tqMulC_bound (B := B) (w := 70000*w + kEval1QWord gs*w)
      (by omega) (h.mono (by omega)) (hr.mono (by omega))
    unfold kqMul at s hs
    simp only [tEval1QWordC, fpEval1QWordC, Calc.bind_price, SynthComp.bind_val,
      tEval1QGateC_raw, tEval1QWordC_raw, kEval1QWord, Nat.mul_assoc, Nat.add_mul]
    exact ⟨by omega, hs.mono (by omega)⟩

def kBaseNetAux : List (List (CliffordTGate 1)) → ℕ
  | [] => 1
  | g :: gs =>
    kBaseNetAux gs * (66000 * (1 + kEval1QWord g)) +
      1000000 * (1 + kEval1QWord g) + g.length

set_option maxHeartbeats 1000000 in
lemma tBaseNetLookupAuxC_bound (net : List (List (CliffordTGate 1))) {B w b : ℕ}
    {q : FPQ} (u : List (CliffordTGate 1)) {a : FPQ} {d : ℤ}
    (hb : B < b) (hbw : b ≤ w) (hq : QFit w q) (ha : QFit b a) (hd : ZFit w d) :
    (tBaseNetLookupAuxC B q u a d net).price ≤ kBaseNetAux net * w ∧
      QFit (kBaseNetAux net * b) (fpBaseNetLookupAuxC B q u a d net).val.2 := by
  induction net generalizing w b u a d with
  | nil =>
    simp only [tBaseNetLookupAuxC, fpBaseNetLookupAuxC, Calc.pure_price, SynthComp.pure_val,
      kBaseNetAux, Nat.one_mul]
    exact ⟨by omega, ha⟩
  | cons g gs ih =>
    let x := (fpEval1QWordC B g).val
    let y := (fpqNegC B x).val
    let X := b + kEval1QWord g * b
    let W := w + kEval1QWord g * w
    have hX : b ≤ X := Nat.le_add_right _ _
    have hW : w ≤ W := Nat.le_add_right _ _
    have hXW : X ≤ W := Nat.add_le_add hbw (Nat.mul_le_mul_left _ hbw)
    obtain ⟨p, hx⟩ := tEval1QWordC_bound hb g
    have hx' : QFit X x := hx.mono (Nat.le_add_left _ _)
    obtain ⟨r, hy⟩ := tqNegC_bound (B := B) (by omega) hx'
    unfold kqNeg at r hy
    have hy' : QFit (22 * X) y := hy
    have hw : B < 22 * W := by omega
    obtain ⟨s, hs⟩ := tqDistSqC_bound hw (hq.mono (by omega)) (hx'.mono (by omega))
    obtain ⟨t, ht⟩ := tqDistSqC_bound hw (hq.mono (by omega)) (hy'.mono (by omega))
    unfold kqDistSq at s hs t ht
    have hw' : B < 3000 * (22 * W) := by omega
    have c := tCmpLeC_bound hw' hs ht
    have e := tCmpLeC_bound hw' hs (hd.mono (by omega))
    have f := tCmpLeC_bound hw' ht (hd.mono (by omega))
    have recBound (v : List (CliffordTGate 1)) {z : FPQ} {l : ℤ}
        (hz : QFit (66000 * X) z) (hl : ZFit (66000 * W) l) :=
      ih (w := 66000 * W) (b := 66000 * X) v (by omega) (by omega)
        (hq.mono (by omega)) hz hl
    have old := recBound u (ha.mono (by omega)) (hd.mono (by omega))
    have pos := recBound g (hx'.mono (by omega)) (hs.mono (by omega))
    have neg := recBound g (hy'.mono (by omega)) (ht.mono (by omega))
    have len := Nat.le_mul_of_pos_right g.length (show 0 < w by omega)
    have p' : (tEval1QWordC B g).price ≤ W := p.trans ((Nat.le_add_left _ _).trans hXW)
    simp only [tBaseNetLookupAuxC, fpBaseNetLookupAuxC, Calc.bind_price, SynthComp.bind_val,
      Calc.tick_price, Calc.tick_raw, tEval1QWordC_raw, tqNegC_raw, tqDistSqC_raw, tCmpLeC_raw,
      kBaseNetAux, Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
    dsimp only [x, y, W, X] at r s t c e f old pos neg
    by_cases hpos : (fpCmpLeC B (fpqDistSqC B q (fpEval1QWordC B g).val).val
      (fpqDistSqC B q (fpqNegC B (fpEval1QWordC B g).val).val).val).val = true
    · simp only [hpos, ite_true]
      split_ifs
      · exact ⟨by omega, pos.2.mono (by omega)⟩
      · exact ⟨by omega, old.2.mono (by omega)⟩
    simp only [hpos, Bool.false_eq_true, ite_false]
    split_ifs
    · exact ⟨by omega, neg.2.mono (by omega)⟩
    · exact ⟨by omega, old.2.mono (by omega)⟩

def kBaseNetLookup (net : List (List (CliffordTGate 1))) : ℕ :=
  kBaseNetAux net * 3000 + 3001

lemma kBaseNetLookup_pos (net : List (List (CliffordTGate 1))) :
    0 < kBaseNetLookup net := by unfold kBaseNetLookup; omega

lemma tBaseNetLookupC_bound (net : List (List (CliffordTGate 1))) {B w : ℕ}
    {q_hat : FPQ} (hw : B < w) (hq : QFit w q_hat) :
    (tBaseNetLookupC net B q_hat).price ≤ kBaseNetLookup net * w ∧
      QFit (kBaseNetLookup net * (B + 1)) (fpBaseNetLookupC net B q_hat).val.2 := by
  obtain ⟨p, h⟩ := tqDistSqC_bound hw hq (QFit.one hw)
  unfold kqDistSq at p h
  have hb : B < B + 1 := Nat.lt_succ_self _
  obtain ⟨r, hr⟩ := tBaseNetLookupAuxC_bound net [] hb (by omega) (hq.mono (by omega))
    (QFit.one hb) h
  simp only [tBaseNetLookupC, fpBaseNetLookupC, Calc.bind_price, SynthComp.bind_val,
    tqDistSqC_raw]
  constructor
  · rw [kBaseNetLookup, Nat.add_mul, Nat.mul_assoc]
    omega
  · exact hr.mono (Nat.mul_le_mul_right _ (by unfold kBaseNetLookup; omega))

end WUP.Foundations.SKTrace
