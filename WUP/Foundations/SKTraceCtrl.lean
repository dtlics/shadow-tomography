import WUP.Foundations.SKTraceCtrlMat
import WUP.Foundations.SKTraceSqrt
import WUP.Foundations.SKTraceBarenco

/-!
# Controlled gates

Lists hold immutable gate references. Charge the six records of a controlled gate,
each control comparison, the fixed-point X constant and all five segments of the
concatenation, including both uses of the second segment.
-/
namespace WUP.Foundations.SKTrace

def tCtrl1C {q : ℕ} (B B_cut : ℕ) (c t : Fin q) (hne : c ≠ t)
    (V : Matrix Qubit Qubit FPC) : Calc (List (FPElemGate q)) :=
  (tBarenco43C B B_cut V).bind fun res =>
  Calc.tick (6 * (q + 1)) (Calc.pure
    [.single c res.2.2.2, .single t res.1, .cnot c t hne,
     .single t res.2.1, .cnot c t hne, .single t res.2.2.1])

@[simp] theorem tCtrl1C_raw {q : ℕ} (B B_cut : ℕ) (c t : Fin q) (hne : c ≠ t)
    (V : Matrix Qubit Qubit FPC) :
    (tCtrl1C B B_cut c t hne V).raw = fpCtrl1C B B_cut c t hne V := by
  simp only [tCtrl1C, fpCtrl1C, Calc.bind_raw, tBarenco43C_raw, Calc.tick_raw, Calc.pure_raw]

def kCtrl1 (q : ℕ) := kBarenco43 + (6 * q + 9)

theorem kCtrl1_pos (q : ℕ) : 0 < kCtrl1 q := by unfold kCtrl1; omega

theorem tCtrl1C_bound {q B B_cut w : ℕ} {c t : Fin q} {hne : c ≠ t}
    {V : Matrix Qubit Qubit FPC} (hw : B < w) (hcut : B_cut < w) (hv : MFit w V) :
    (tCtrl1C B B_cut c t hne V).price ≤ kCtrl1 q * w ∧
      ∀ g ∈ (fpCtrl1C B B_cut c t hne V).val, EFit (kCtrl1 q * w) g := by
  obtain ⟨hp, ha, hb, hc, hd⟩ := tBarenco43C_bound hw hcut hv
  constructor
  · have h : 6 * q + 9 ≤ (6 * q + 9) * w := Nat.le_mul_of_pos_right _ (by omega)
    simp only [tCtrl1C, Calc.bind_price, Calc.tick_price, Calc.pure_price]
    rw [kCtrl1, Nat.add_mul]
    omega
  · have h : kBarenco43 * w ≤ kCtrl1 q * w :=
      Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    simp only [fpCtrl1C, SynthComp.bind_val, SynthComp.pure_val, List.forall_mem_cons,
      List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨hd.mono h, ha.mono h, trivial, hb.mono h, trivial, hc.mono h⟩

private theorem pauliX_fit {B w : ℕ} (hw : B < w) : MFit w (fpPauliXMat B) := by
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact CFit.zero w | exact CFit.one hw

def tCtrlKC {q : ℕ} (B B_cut : ℕ) :
    List (Fin q) → Fin q → Matrix Qubit Qubit FPC → Calc (List (FPElemGate q))
  | [], tgt, V => Calc.tick (q + 1) (Calc.pure [.single tgt V])
  | [c], tgt, V =>
      Calc.tick (q + 1) (if h : c ≠ tgt then tCtrl1C B B_cut c tgt h V else Calc.pure [])
  | c :: c' :: rest, tgt, V =>
      Calc.tick (q + 1) (if h : c ≠ tgt then
        (tU2SqrtC B V).bind fun W =>
        (tMat2ConjTransposeC B W).bind fun Wh =>
        (tCtrl1C B B_cut c tgt h W).bind fun w1 =>
        (Calc.tick (B + 4) (tCtrlKC B B_cut (c' :: rest) c (fpPauliXMat B))).bind fun w2 =>
        (tCtrl1C B B_cut c tgt h Wh).bind fun w3 =>
        (tCtrlKC B B_cut (c' :: rest) tgt W).bind fun w5 =>
        let n := w1.length + w2.length + w3.length + w2.length + w5.length
        Calc.atom ⟨w1 ++ w2 ++ w3 ++ w2 ++ w5, n + 1⟩ (5 * n)
      else Calc.pure [])

@[simp] theorem tCtrlKC_raw {q : ℕ} (B B_cut : ℕ) (ctrls : List (Fin q)) (tgt : Fin q)
    (V : Matrix Qubit Qubit FPC) :
    (tCtrlKC B B_cut ctrls tgt V).raw = fpCtrlKC B B_cut ctrls tgt V := by
  induction ctrls generalizing tgt V with
  | nil => rw [tCtrlKC, fpCtrlKC]; rfl
  | cons c rest ih =>
    cases rest with
    | nil =>
      rw [tCtrlKC, fpCtrlKC, Calc.tick_raw]
      split <;> simp only [tCtrl1C_raw, Calc.pure_raw]
    | cons d l =>
      rw [tCtrlKC, fpCtrlKC, Calc.tick_raw]
      split
      · simp only [Calc.bind_raw, Calc.tick_raw, Calc.atom_raw, tU2SqrtC_raw,
          tMat2ConjTransposeC_raw, tCtrl1C_raw, ih]
      · rfl

private def stretch := kMat2ConjTranspose * kU2Sqrt

def kCtrlK (q : ℕ) : ℕ → ℕ
  | 0 => kCtrl1 q + q + 4
  | n + 1 => kCtrlK q n +
      (2 * kCtrl1 q + 2 * kCtrlK q n + 3) * stretch + (q + 100 + 90 * 3 ^ n)

theorem kCtrlK_mono (q : ℕ) : Monotone (kCtrlK q) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [kCtrlK]
  omega

private theorem ctrl_base (q n : ℕ) : kCtrl1 q + q + 4 ≤ kCtrlK q n :=
  kCtrlK_mono q (Nat.zero_le n)

theorem kCtrlK_pos (q n : ℕ) : 0 < kCtrlK q n := by
  have := ctrl_base q n
  omega

private theorem ctrl_budget (q n w : ℕ) (hw : 0 < w) :
    2 * (kCtrl1 q * (stretch * w)) + 2 * (kCtrlK q n * (stretch * w)) +
      3 * (stretch * w) + (q + 100 + 90 * 3 ^ n) ≤ kCtrlK q (n + 1) * w := by
  have := Nat.le_mul_of_pos_right (q + 100 + 90 * 3 ^ n) hw
  rw [kCtrlK, Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.add_mul, Nat.add_mul,
    Nat.mul_assoc, Nat.mul_assoc]
  omega

private theorem ctrl_len {q : ℕ} (B B_cut : ℕ) (c : Fin q) (l : List (Fin q))
    (tgt : Fin q) (V : Matrix Qubit Qubit FPC) :
    (fpCtrlKC B B_cut (c :: l) tgt V).val.length ≤ 6 * 3 ^ (c :: l).length := by
  have h := (fpCtrlKC_len_steps B B_cut (c :: l) tgt V).1
  rw [ite_eq_right (by simp)] at h
  omega

private theorem base_price {q w : ℕ} (hw' : 0 < w) (n : ℕ) :
    kCtrl1 q * w + (q + 4) ≤ kCtrlK q n * w := by
    have h := Nat.mul_le_mul_right w (ctrl_base q n)
    rw [Nat.add_assoc, Nat.add_mul] at h
    exact le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hw') _) h

set_option maxHeartbeats 1000000 in
theorem tCtrlKC_bound {q B B_cut w : ℕ} {ctrls : List (Fin q)} {tgt : Fin q}
    {V_hat : Matrix Qubit Qubit FPC} (hw : B < w) (hcut : B_cut < w) (hv : MFit w V_hat) :
    (tCtrlKC B B_cut ctrls tgt V_hat).price ≤ kCtrlK q ctrls.length * w ∧
      ∀ g ∈ (fpCtrlKC B B_cut ctrls tgt V_hat).val, EFit (kCtrlK q ctrls.length * w) g := by
  induction ctrls generalizing w tgt V_hat with
  | nil =>
    rw [tCtrlKC, fpCtrlKC]
    simp only [Calc.tick_price, Calc.pure_price, SynthComp.pure_val, List.length_nil,
      List.forall_mem_singleton]
    exact ⟨by have := base_price (q := q) (w := w) (by omega) 0; omega, hv.mono (Nat.le_mul_of_pos_left _ (kCtrlK_pos _ _))⟩
  | cons c l ih =>
    cases l with
    | nil =>
      rw [tCtrlKC, fpCtrlKC]
      have := base_price (q := q) (w := w) (by omega) [c].length
      split
      · rename_i h
        obtain ⟨hp, hg⟩ := tCtrl1C_bound (hne := h) hw hcut hv
        rw [Calc.tick_price]
        exact ⟨by omega, fun g hmem => (hg g hmem).mono (by omega)⟩
      · simp only [Calc.tick_price, Calc.pure_price, SynthComp.pure_val,
          List.not_mem_nil, false_implies, implies_true, and_true]
        omega
    | cons d rest =>
      rw [tCtrlKC, fpCtrlKC]
      split
      · rename_i h
        let W := (fpU2SqrtC B V_hat).val
        let Wh := (fpMat2ConjTransposeC B W).val
        obtain ⟨ps, hs⟩ := tU2SqrtC_bound hw hv
        have h1 : w ≤ kU2Sqrt * w := Nat.le_mul_of_pos_left _ kU2Sqrt_pos
        obtain ⟨pt, ht⟩ := tMat2ConjTransposeC_bound (hw.trans_le h1) hs
        have h2 : kU2Sqrt * w ≤ stretch * w := by
          rw [stretch, Nat.mul_assoc]
          exact Nat.le_mul_of_pos_left _ kMat2ConjTranspose_pos
        rw [← Nat.mul_assoc] at ht pt
        have hb := hw.trans_le (h1.trans h2)
        have hc := hcut.trans_le (h1.trans h2)
        obtain ⟨p1, g1⟩ := tCtrl1C_bound (hne := h) hb hc (hs.mono h2)
        obtain ⟨p3, g3⟩ := tCtrl1C_bound (hne := h) hb hc ht
        obtain ⟨p2, g2⟩ := ih (tgt := c) hb hc (pauliX_fit hb)
        obtain ⟨p5, g5⟩ := ih (tgt := tgt) hb hc (hs.mono h2)
        have budget := ctrl_budget q (d :: rest).length w (by omega)
        rw [List.length_cons]
        constructor
        · have l1 := (fpCtrl1C_len_steps B B_cut c tgt h W).1
          have l3 := (fpCtrl1C_len_steps B B_cut c tgt h Wh).1
          have l2 := ctrl_len B B_cut d rest c (fpPauliXMat B)
          have l5 := ctrl_len B B_cut d rest tgt W
          dsimp only [Wh, W] at l1 l3 l5
          simp only [Calc.tick_price, Calc.bind_price, Calc.atom_price, Calc.tick_raw,
            tU2SqrtC_raw, tMat2ConjTransposeC_raw, tCtrlKC_raw, tCtrl1C_raw]
          change _ ≤ stretch * w at pt
          change _ ≤ kCtrl1 q * (stretch * w) at p3
          omega
        · have a : kCtrl1 q * (stretch * w) ≤ kCtrlK q ((d :: rest).length + 1) * w := by omega
          have b : kCtrlK q (d :: rest).length * (stretch * w) ≤
              kCtrlK q ((d :: rest).length + 1) * w := by omega
          simp only [SynthComp.bind_val, List.forall_mem_append]
          exact ⟨⟨⟨⟨fun g hg => (g1 g hg).mono a, fun g hg => (g2 g hg).mono b⟩,
            fun g hg => (g3 g hg).mono a⟩, fun g hg => (g2 g hg).mono b⟩,
            fun g hg => (g5 g hg).mono b⟩
      · have := base_price (q := q) (w := w) (by omega) (c :: d :: rest).length
        simp only [Calc.tick_price, Calc.pure_price, SynthComp.pure_val,
          List.not_mem_nil, false_implies, implies_true, and_true]
        omega

end WUP.Foundations.SKTrace

