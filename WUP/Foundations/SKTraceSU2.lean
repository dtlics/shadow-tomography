import WUP.Foundations.SKTraceNet
import WUP.Foundations.SKTraceComm
import WUP.Foundations.SKTraceSchedule
import WUP.Foundations.SKTraceEmit
import WUP.Foundations.SKTraceFactor

/-! # Compositional work bound for single-qubit synthesis

At depth k the **output** width depends on k and B alone. This is essential:
only the initial search comparisons and the residual used to request subproblems
see the supplied target. The returned quaternion uses the net and the three
previous-level answers. We allow width slack on inputs to the induction and
spend a constant factor of it when recursing on each commutator argument.
-/

namespace WUP.Foundations.SKTrace

private abbrev Answer := List (CliffordTGate 1) × FPQ
private abbrev Net := List (List (CliffordTGate 1))

private def finish (B : ℕ) (a v u : Answer) : Calc Answer :=
  (tWordInv1QC v.1).bind fun wVi =>
  (tWordInv1QC u.1).bind fun wWi =>
  (tAppendC v.1 u.1).bind fun w1 =>
  (tAppendC w1 wVi).bind fun w2 =>
  (tAppendC w2 wWi).bind fun w3 =>
  (tAppendC w3 a.1).bind fun wAll =>
  (tqCommC B v.2 u.2).bind fun qC =>
  (tqMulC B qC a.2).bind fun qNew =>
  Calc.pure (wAll, qNew)

def tSynthSU2C (net : List (List (CliffordTGate 1))) :
    ℕ → ℕ → FPQ → Calc (List (CliffordTGate 1) × FPQ)
  | 0, B, q => tBaseNetLookupC net B q
  | k + 1, B, q =>
      (tSynthSU2C net k B q).bind fun a =>
      (tqConjC B a.2).bind fun qc =>
      (tqMulC B q qc).bind fun delta =>
      (tqDistSqC B delta (fpQOne B)).bind fun d =>
      (Calc.tick (earlyCharge k B) (tCmpLeC B d (fpEarlyExitThr k B))).bind fun exit =>
      if exit then
        Calc.pure (a.1, a.2)
      else
        (tGroupCommutatorC B delta).bind fun vw =>
        (tSynthSU2C net k B vw.1).bind fun v =>
        (tSynthSU2C net k B vw.2).bind fun u =>
        finish B a v u

@[simp] lemma tSynthSU2C_raw (net : List (List (CliffordTGate 1))) (k B : ℕ) (q : FPQ) :
    (tSynthSU2C net k B q).raw = fpSynthSU2C net k B q := by
  induction k generalizing q with
  | zero => exact tBaseNetLookupC_raw net B q
  | succ k ih =>
    rw [tSynthSU2C, fpSynthSU2C]
    simp only [finish, Calc.bind_raw, Calc.tick_raw, Calc.pure_raw, ih,
      tqConjC_raw, tqMulC_raw, tqDistSqC_raw, tCmpLeC_raw, apply_ite Calc.raw,
      tGroupCommutatorC_raw, tWordInv1QC_raw, tAppendC_raw, tqCommC_raw]

private lemma inflate {C : ℕ} (hc : 1 ≤ C) (w : ℕ) : w ≤ C * w :=
  Nat.le_mul_of_pos_left w hc

private lemma finish_bound {C B s w : ℕ} {a v u : Answer}
    (hc : 1 ≤ C) (hcomm : kqComm ≤ C) (hmul : kqMul ≤ C)
    (hs : B < s) (hsw : s ≤ w)
    (ha : QFit s a.2) (hv : QFit s v.2) (hu : QFit s u.2)
    (la : a.1.length ≤ w) (lv : v.1.length ≤ w) (lu : u.1.length ≤ w) :
    (finish B a v u).price ≤ 60 * (C * (C * w)) ∧
    QFit (C * (C * s)) (finish B a v u).raw.val.2 := by
  obtain ⟨pc, fc⟩ := tqCommC_bound hs hv hu
  have h1 := inflate hc s
  have h2 := Nat.mul_le_mul_right s hcomm
  obtain ⟨pm, fm⟩ := tqMulC_bound (hs.trans_le h1) (fc.mono h2) (ha.mono h1)
  have h3 := Nat.mul_le_mul_right (C * s) hmul
  constructor
  · have h4 := inflate hc (C * s)
    have h5 := Nat.mul_le_mul_left C (Nat.mul_le_mul_left C hsw)
    have h6 := inflate hc w
    have h7 := inflate hc (C * w)
    simp only [finish, Calc.bind_price, Calc.pure_price, tqCommC_raw, tAppendC_price,
      tWordInv1QC_price, tWordInv1QC_raw, tAppendC_raw, fpAppendC, fpWordInv1QC,
      List.length_append, fpWordInv1Q_length]
    omega
  · simp only [finish, Calc.bind_raw, Calc.pure_raw, SynthComp.bind_val,
      SynthComp.pure_val, tqCommC_raw, tqMulC_raw]
    exact fm.mono h3

private def scale (net : Net) :=
  128 + kqConj + kqMul + kqDistSq + kGroupCommutator + kqComm +
    kBaseNetLookup net + netMaxLen net

private def rate (C : ℕ) := 100 * (C * (C * (C * C)))

private lemma rate_ge {C : ℕ} (hc : 1 ≤ C) : C ≤ rate C := by
  exact (inflate hc C).trans ((inflate hc _).trans ((inflate hc _).trans
    (inflate (C := 100) (by decide) _)))

private lemma length_width {C : ℕ} (hC : 5 ≤ C) (net : Net) (hn : netMaxLen net ≤ C)
    (k B : ℕ) (q : FPQ) :
    (fpSynthSU2C net k B q).val.1.length ≤ (C*C)^(k+1) * (B+1) := by
  have hc : C ≤ C*C := inflate (by omega) _
  refine (fpSynthSU2C_len_steps net k B q).1.trans ?_
  apply le_trans _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos B))
  rw [pow_succ]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (hC.trans hc) _) (hn.trans hc)


set_option maxHeartbeats 1600000 in
private lemma rec_bound (net : Net) (C : ℕ) (hscale : scale net ≤ C)
    (k B w : ℕ) (q : FPQ) (hw : (C*C)^(k+1) * (B+1) ≤ w) (hq : QFit w q) :
    (tSynthSU2C net k B q).price ≤ rate C ^ (k+1) * w ∧
    QFit ((C*C)^(k+1) * (B+1)) (fpSynthSU2C net k B q).val.2 := by
  unfold scale at hscale
  have hc : 1 ≤ C := by omega
  have hd : C ≤ rate C := rate_ge hc
  have hs : ∀ n : ℕ, B < (C*C)^(n+1) * (B+1) :=
    fun n => Nat.le_mul_of_pos_left _ (pow_pos (Nat.mul_pos hc hc) _)
  induction k generalizing w q with
  | zero =>
    obtain ⟨p,f⟩ := tBaseNetLookupC_bound net ((hs 0).trans_le hw) hq
    have hb : kBaseNetLookup net ≤ C := by omega
    rw [tSynthSU2C, fpSynthSU2C, pow_one, pow_one]
    exact ⟨p.trans (Nat.mul_le_mul_right _ (hb.trans hd)),
      f.mono (Nat.mul_le_mul_right _ (hb.trans (inflate hc _)))⟩
  | succ k ih =>
    let s := (C*C)^(k+1) * (B+1)
    have heq : (C*C)^(k+1+1) * (B+1) = C * (C * s) := by
      rw [pow_succ' (C*C) (k+1)]
      simp only [s, Nat.mul_assoc]
    rw [heq] at hw ⊢
    have hsw : s ≤ w := (inflate hc _).trans ((inflate hc _).trans hw)
    have hw0 := (hs k).trans_le hsw
    have e1 := inflate hc w
    have e2 := inflate hc (C*w)
    have e3 := inflate hc (C*(C*w))
    have e4 := inflate hc (C*(C*(C*w)))
    have hw1 := hw0.trans_le e1
    have hw2 := hw1.trans_le e2
    have hw3 := hw2.trans_le e3
    let R := rate C ^ (k+1) * (C * (C * (C * (C*w))))
    have hR : C * (C * (C * (C*w))) ≤ R :=
      Nat.le_mul_of_pos_left _ (pow_pos (hc.trans hd) _)
    have hprice : rate C ^ (k+1+1) * w = 100 * R := by
      rw [pow_succ (rate C) (k+1)]
      dsimp only [R, rate]
      ac_rfl
    rw [hprice]
    obtain ⟨pa,fa⟩ := ih w q hsw hq
    have ec := Nat.mul_le_mul_right w (show kqConj ≤ C by omega)
    obtain ⟨pc,fc⟩ := tqConjC_bound hw0 (fa.mono hsw)
    have em := Nat.mul_le_mul_right (C*w) (show kqMul ≤ C by omega)
    obtain ⟨pm,fm⟩ := tqMulC_bound hw1 (hq.mono e1) (fc.mono ec)
    have ed := Nat.mul_le_mul_right (C*(C*w)) (show kqDistSq ≤ C by omega)
    obtain ⟨pd,fd⟩ := tqDistSqC_bound hw2 (fm.mono em) (QFit.one hw2)
    have pt := tCmpLeC_bound hw3 (fd.mono ed) (earlyCharge_bound (k := k) hw3).2
    have eg := Nat.mul_le_mul_right (C*(C*w)) (show kGroupCommutator ≤ C by omega)
    obtain ⟨pg,fg,fg'⟩ := tGroupCommutatorC_bound hw2 (fm.mono em)
    have hwr := e1.trans (e2.trans (e3.trans e4))
    have par : (tSynthSU2C net k B q).price ≤ R := pa.trans (Nat.mul_le_mul_left _ hwr)
    have per : earlyCharge k B ≤ R := (earlyCharge_le_pow hw0).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_left (show 128 ≤ rate C by omega) _) hwr)
    have hr := hsw.trans hwr
    obtain ⟨pv,fv⟩ := ih _ _ hr (fg.mono (eg.trans e4))
    obtain ⟨pu,fu⟩ := ih _ _ hr (fg'.mono (eg.trans e4))
    have hl := fun x => (length_width (C := C) (by omega) net (by omega) k B x).trans hsw
    obtain ⟨pf,ff⟩ := finish_bound hc (by omega) (by omega) (hs k) hsw
      (a := (fpSynthSU2C net k B q).val)
      (v := (fpSynthSU2C net k B (fpGroupCommutatorC B
        (fpqMulC B q (fpqConjC B (fpSynthSU2C net k B q).val.2).val).val).val.1).val)
      (u := (fpSynthSU2C net k B (fpGroupCommutatorC B
        (fpqMulC B q (fpqConjC B (fpSynthSU2C net k B q).val.2).val).val).val.2).val)
      fa fv fu (hl _) (hl _) (hl _)
    rw [← tSynthSU2C_raw net (k+1) B q, tSynthSU2C]
    simp only [Calc.bind_price, Calc.bind_raw, Calc.tick_price, Calc.tick_raw, SynthComp.bind_val,
      tSynthSU2C_raw, tqConjC_raw, tqMulC_raw, tqDistSqC_raw, tCmpLeC_raw]
    by_cases hex : (fpCmpLeC B (fpqDistSqC B (fpqMulC B q (fpqConjC B (fpSynthSU2C net k B q).val.2).val).val (fpQOne B)).val (fpEarlyExitThr k B)).val = true
    · simp only [hex, ite_true, Calc.pure_price, Calc.pure_raw, SynthComp.pure_val]
      exact ⟨by omega, fa.mono ((inflate hc _).trans (inflate hc _))⟩
    · simp only [hex, Bool.false_eq_true, ite_false, Calc.bind_price, Calc.bind_raw, SynthComp.bind_val,
        tGroupCommutatorC_raw, tSynthSU2C_raw]
      exact ⟨by omega, ff⟩


theorem tSynthSU2C_bound (net : List (List (CliffordTGate 1))) :
    ∃ D : ℕ, ∀ {k B w : ℕ} {q : FPQ}, B < w → QFit w q →
      (tSynthSU2C net k B q).price ≤ D ^ (k+1) * w := by
  let C := scale net
  have hC : 1 ≤ C := by unfold C scale; omega
  refine ⟨rate C * (C*C), ?_⟩
  intro k B w q hw hq
  rw [mul_pow, Nat.mul_assoc]
  exact (rec_bound net C le_rfl k B _ q (Nat.mul_le_mul_left _ hw)
    (hq.mono (Nat.le_mul_of_pos_left _ (pow_pos (Nat.mul_pos hC hC) _)))).1

def tSynthU2OfNetC (net : List (List (CliffordTGate 1))) (p B : ℕ)
    (V : Matrix Qubit Qubit FPC) : Calc (List (CliffordTGate 1)) :=
  (tU2FactorC B V).bind fun f =>
  (Calc.tick (depthCharge p) (tSynthSU2C net (fpSkDepth p) B f.2)).bind fun a =>
  Calc.pure a.1

@[simp] lemma tSynthU2OfNetC_raw (net : List (List (CliffordTGate 1))) (p B : ℕ)
    (V : Matrix Qubit Qubit FPC) :
    (tSynthU2OfNetC net p B V).raw = fpSynthU2OfNetC net p B V := by
  simp only [tSynthU2OfNetC, fpSynthU2OfNetC, Calc.bind_raw, Calc.tick_raw, Calc.pure_raw,
    tU2FactorC_raw, tSynthSU2C_raw]

noncomputable def tSynthU2C (p B : ℕ) (V : Matrix Qubit Qubit FPC) :
    Calc (List (CliffordTGate 1)) := tSynthU2OfNetC skBaseNet p B V

@[simp] lemma tSynthU2C_raw (p B : ℕ) (V : Matrix Qubit Qubit FPC) :
    (tSynthU2C p B V).raw = fpSynthU2C p B V := tSynthU2OfNetC_raw _ _ _ _

lemma tSynthU2OfNetC_bound (net : List (List (CliffordTGate 1))) :
    ∃ A d : ℕ, ∀ {p B w : ℕ} {V : Matrix Qubit Qubit FPC}, 1 ≤ p → B < w →
      MFit w V → (tSynthU2OfNetC net p B V).price ≤ A * (p+1)^d * w := by
  obtain ⟨D, hD⟩ := tSynthSU2C_bound net
  obtain ⟨A, d, hA⟩ := pow_fpSkDepth_poly D
  refine ⟨kU2Factor + A * kU2Factor + 1028, d + 3, ?_⟩
  intro p B w V hp hw hV
  obtain ⟨pf, _, hf⟩ := tU2FactorC_bound hw hV
  have ps := hD (k := fpSkDepth p) (hw.trans_le (inflate kU2Factor_pos w)) hf
  let X := (p+1)^(d+3)
  have hx : 1 ≤ X := pow_pos (Nat.succ_pos _) _
  have hw' : 1 ≤ w := by omega
  have h1 := pf.trans (Nat.mul_le_mul_right w (Nat.le_mul_of_pos_right kU2Factor hx))
  have h2 : D^(fpSkDepth p + 1) * (kU2Factor*w) ≤ A * kU2Factor * X * w := by
    apply le_trans (Nat.mul_le_mul_right _ ((hA p hp).trans
      (Nat.mul_le_mul_left A (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_right d 3)))))
    dsimp only [X]
    exact le_of_eq (by ac_rfl)
  have h3 : depthCharge p ≤ 1024 * X * w := (depthCharge_bound p).trans
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left 3 d))).trans
      (Nat.le_mul_of_pos_right _ hw'))
  have h4 := Nat.mul_le_mul hx hw'
  simp only [tSynthU2OfNetC, Calc.bind_price, Calc.tick_price, Calc.pure_price, tU2FactorC_raw]
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
  simp only [X, Nat.mul_assoc] at h1 h2 h3 h4 ⊢
  omega

lemma tSynthU2C_bound :
    ∃ A d : ℕ, ∀ {p B w : ℕ} {V : Matrix Qubit Qubit FPC}, 1 ≤ p → B < w →
      MFit w V → (tSynthU2C p B V).price ≤ A * (p+1)^d * w :=
  tSynthU2OfNetC_bound skBaseNet

end WUP.Foundations.SKTrace
