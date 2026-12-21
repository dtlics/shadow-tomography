import WUP.Foundations.SKTraceEmit
import WUP.Foundations.SKTraceSU2

/-! # Compiling elementary words

Every single-qubit result is lifted to the ambient register. The recursive
word compiler copies this prefix once and shares the compiled suffix.
-/

namespace WUP.Foundations.SKTrace

variable {q : ℕ}

noncomputable def tCompileElemGateC (p B : ℕ) :
    FPElemGate q → Calc (List (CliffordTGate q))
  | .single i V => (tSynthU2C p B V).bind fun w => tLiftWordC i w
  | .cnot c t hne => tEmitGateC (.CNOT c t hne)
  | .pauliX i => tEmitWordC (fpPauliXWord i)

noncomputable def tCompileElemWordC (p B : ℕ) :
    List (FPElemGate q) → Calc (List (CliffordTGate q))
  | [] => Calc.pure []
  | g :: gs =>
      (tCompileElemGateC p B g).bind fun hd =>
      (tCompileElemWordC p B gs).bind fun tl =>
      tPrependC hd tl

@[simp] lemma tCompileElemGateC_raw (p B : ℕ) (g : FPElemGate q) :
    (tCompileElemGateC p B g).raw = fpCompileElemGateC p B g := by
  cases g <;> simp only [tCompileElemGateC, fpCompileElemGateC, Calc.bind_raw,
    tSynthU2C_raw, tLiftWordC_raw, tEmitGateC_raw, tEmitWordC_raw]

@[simp] lemma tCompileElemWordC_raw (p B : ℕ) (gs : List (FPElemGate q)) :
    (tCompileElemWordC p B gs).raw = fpCompileElemWordC p B gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [tCompileElemWordC, fpCompileElemWordC, Calc.bind_raw,
      tCompileElemGateC_raw, ih, tPrependC_raw]

@[simp] lemma tCompileElemWordC_price (p B : ℕ) (g : FPElemGate q) (gs : List (FPElemGate q)) :
    (tCompileElemWordC p B (g :: gs)).price =
      (tCompileElemGateC p B g).price + (tCompileElemWordC p B gs).price +
        (q + 1) * (fpCompileElemGateC p B g).val.length + 3 := by
  simp only [tCompileElemWordC, Calc.bind_price, tPrependC_price, tCompileElemGateC_raw]
  omega

lemma tCompileElemGateC_paid (p B : ℕ) (g : FPElemGate q) :
    WordPaid (tCompileElemGateC p B g) := by
  cases g with
  | single i V =>
    simp only [WordPaid, tCompileElemGateC, Calc.bind_raw, SynthComp.bind_val,
      Calc.bind_price, tLiftWordC_price, tLiftWordC_raw, fpLiftWordC,
      liftCliffordTWord_length, Nat.mul_zero]
    omega
  | cnot c t hne => exact tEmitGateC_paid (.CNOT c t hne)
  | pauliX i => exact tEmitWordC_paid (fpPauliXWord i)

lemma tCompileElemWordC_paid (p B : ℕ) (gs : List (FPElemGate q)) :
    WordPaid (tCompileElemWordC p B gs) := by
  induction gs with
  | nil => simp [WordPaid, tCompileElemWordC]
  | cons g gs ih =>
    simp only [WordPaid, tCompileElemWordC_raw, tCompileElemWordC_price,
      fpCompileElemWordC, SynthComp.bind_val, fpPrependC, List.length_append,
      Nat.mul_add, Nat.mul_zero] at ih ⊢
    omega

lemma tCompileElemGateC_bound (q : ℕ) :
    ∃ A d : ℕ, ∀ {p B w : ℕ} {g : FPElemGate q}, 1 ≤ p → B < w → EFit w g →
      (tCompileElemGateC p B g).price ≤ A * (p + 1)^d * w := by
  obtain ⟨A, d, h⟩ := tSynthU2C_bound
  refine ⟨A + (q + 1) * fpSU2BaseConst + ((q + 1) * 6 + 2), d + 4, ?_⟩
  intro p B w g hp hw hg
  have hw' : 1 ≤ w := by omega
  have hd := Nat.pow_le_pow_right (by omega : 0 < p + 1) (by omega : d ≤ d + 4)
  have h4 : p^4 ≤ (p+1)^(d+4) :=
    (Nat.pow_le_pow_left (Nat.le_succ p) 4).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  have h1 : 1 ≤ (p+1)^(d+4) * w := Nat.mul_pos (by positivity) hw'
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul,
    Nat.mul_assoc ((q + 1) * 6 + 2)]
  have hfixed := Nat.mul_le_mul_left ((q + 1) * 6 + 2) h1
  rw [Nat.mul_one] at hfixed
  cases g with
  | single i V =>
    have hs := (h hp hw (show MFit w V from hg)).trans
      (Nat.mul_le_mul_right w (Nat.mul_le_mul_left A hd))
    have hl := Nat.mul_le_mul_left (q+1) (fpSynthU2C_len_steps hp B V).1
    rw [← Nat.mul_assoc] at hl
    have he := hl.trans (Nat.mul_le_mul_left _ h4)
    have hf := he.trans (Nat.le_mul_of_pos_right _ hw')
    simp only [tCompileElemGateC, Calc.bind_price, tLiftWordC_price, tSynthU2C_raw]
    omega
  | cnot c t hne =>
    simp only [tCompileElemGateC, tEmitGateC_price]
    omega
  | pauliX i =>
    simp only [tCompileElemGateC, tEmitWordC_price, fpPauliXWord,
      List.length_cons, List.length_nil]
    omega

lemma tCompileElemWordC_bound (q : ℕ) :
    ∃ A d : ℕ, ∀ {p B w : ℕ} {gs : List (FPElemGate q)},
      1 ≤ p → B < w → (∀ g ∈ gs, EFit w g) →
      (tCompileElemWordC p B gs).price ≤ (gs.length + 1) * (A * (p + 1)^d * w) := by
  obtain ⟨A, d, h⟩ := tCompileElemGateC_bound q
  refine ⟨2 * A + 2, d, ?_⟩
  intro p B w gs hp hw hgs
  have hw' : 0 < w := by omega
  have h1 : 1 ≤ (p+1)^d * w := Nat.mul_pos (by positivity) hw'
  induction gs with
  | nil =>
    simp only [tCompileElemWordC, Calc.pure_price, List.length_nil, zero_add, one_mul]
    exact Nat.mul_pos (Nat.mul_pos (by positivity) (by positivity)) hw'
  | cons g gs ih =>
    have hg := h hp hw (hgs g List.mem_cons_self)
    have ht := ih (fun a ha => hgs a (List.mem_cons_of_mem _ ha))
    have he := tCompileElemGateC_paid p B g
    simp only [WordPaid, tCompileElemGateC_raw, Nat.mul_zero] at he
    rw [tCompileElemWordC_price, List.length_cons, Nat.succ_mul (gs.length + 1)]
    have hstep : (2 * A + 2) * (p+1)^d * w =
        2 * (A * (p+1)^d * w) + 2 * ((p+1)^d * w) := by ring
    rw [hstep] at ht ⊢
    omega

end WUP.Foundations.SKTrace
