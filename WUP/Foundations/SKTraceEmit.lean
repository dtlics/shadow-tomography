import WUP.Foundations.SKTraceBase

/-!
Each word operation charges one unit of control plus q+1 per gate traversed or
emitted. A constant number of such units covers two wire addresses (each in Fin q)
and the gate tag. Inversion uses a single reversed map, equivalently a map and
a reverse at constant factor. Prepending copies the prefix and shares the tail.
-/

namespace WUP.Foundations.SKTrace

variable {q : ℕ}

def tEmitGateC (g : CliffordTGate q) : Calc (List (CliffordTGate q)) :=
  Calc.atom (fpEmitGateC g) (q + 1)

@[simp] lemma tEmitGateC_raw (g : CliffordTGate q) :
    (tEmitGateC g).raw = fpEmitGateC g := rfl

@[simp] lemma tEmitGateC_price (g : CliffordTGate q) :
    (tEmitGateC g).price = q + 1 + 1 := by
  rw [tEmitGateC, Calc.atom_price]

def tEmitWordC (w : List (CliffordTGate q)) : Calc (List (CliffordTGate q)) :=
  Calc.atom (fpEmitWordC w) ((q + 1) * w.length)

@[simp] lemma tEmitWordC_raw (w : List (CliffordTGate q)) :
    (tEmitWordC w).raw = fpEmitWordC w := rfl

@[simp] lemma tEmitWordC_price (w : List (CliffordTGate q)) :
    (tEmitWordC w).price = (q + 1) * w.length + 1 := by
  rw [tEmitWordC, Calc.atom_price]

def tAppendC (w₁ w₂ : List (CliffordTGate q)) : Calc (List (CliffordTGate q)) :=
  Calc.atom (fpAppendC w₁ w₂) ((q + 1) * (w₁.length + w₂.length))

@[simp] lemma tAppendC_raw (w₁ w₂ : List (CliffordTGate q)) :
    (tAppendC w₁ w₂).raw = fpAppendC w₁ w₂ := rfl

@[simp] lemma tAppendC_price (w₁ w₂ : List (CliffordTGate q)) :
    (tAppendC w₁ w₂).price = (q + 1) * (w₁.length + w₂.length) + 1 := by
  rw [tAppendC, Calc.atom_price]

def tPrependC (w₁ w₂ : List (CliffordTGate q)) : Calc (List (CliffordTGate q)) :=
  Calc.atom (fpPrependC w₁ w₂) ((q + 1) * w₁.length)

@[simp] lemma tPrependC_raw (w₁ w₂ : List (CliffordTGate q)) :
    (tPrependC w₁ w₂).raw = fpPrependC w₁ w₂ := rfl

@[simp] lemma tPrependC_price (w₁ w₂ : List (CliffordTGate q)) :
    (tPrependC w₁ w₂).price = (q + 1) * w₁.length + 1 := by
  rw [tPrependC, Calc.atom_price]

def tWordInv1QC (w : List (CliffordTGate 1)) : Calc (List (CliffordTGate 1)) :=
  Calc.atom (fpWordInv1QC w) (2 * w.length)

@[simp] lemma tWordInv1QC_raw (w : List (CliffordTGate 1)) :
    (tWordInv1QC w).raw = fpWordInv1QC w := rfl

@[simp] lemma tWordInv1QC_price (w : List (CliffordTGate 1)) :
    (tWordInv1QC w).price = 2 * w.length + 1 := by
  rw [tWordInv1QC, Calc.atom_price]

def tLiftWordC (i : Fin q) (w : List (CliffordTGate 1)) : Calc (List (CliffordTGate q)) :=
  Calc.atom (fpLiftWordC i w) ((q + 1) * w.length)

@[simp] lemma tLiftWordC_raw (i : Fin q) (w : List (CliffordTGate 1)) :
    (tLiftWordC i w).raw = fpLiftWordC i w := rfl

@[simp] lemma tLiftWordC_price (i : Fin q) (w : List (CliffordTGate 1)) :
    (tLiftWordC i w).price = (q + 1) * w.length + 1 := by
  rw [tLiftWordC, Calc.atom_price]


/-- Cost certificate for a materialised word, with a credit for an optional
already constructed suffix shared without copying. -/
def WordPaid (c : Calc (List (CliffordTGate q))) (shared : ℕ := 0) : Prop :=
  (q + 1) * c.raw.val.length + 1 ≤ c.price + (q + 1) * shared

lemma tEmitGateC_paid (g : CliffordTGate q) : WordPaid (tEmitGateC g) := by
  simp [WordPaid, fpEmitGateC]

lemma tEmitWordC_paid (w : List (CliffordTGate q)) : WordPaid (tEmitWordC w) := by
  simp [WordPaid, fpEmitWordC]

lemma tAppendC_paid (a b : List (CliffordTGate q)) : WordPaid (tAppendC a b) := by
  simp [WordPaid, fpAppendC]

lemma tPrependC_paid (a b : List (CliffordTGate q)) :
    WordPaid (tPrependC a b) b.length := by
  simp [WordPaid, fpPrependC, Nat.mul_add, Nat.add_right_comm]

lemma tWordInv1QC_paid (w : List (CliffordTGate 1)) : WordPaid (tWordInv1QC w) := by
  simp [WordPaid, fpWordInv1QC]

lemma tLiftWordC_paid (i : Fin q) (w : List (CliffordTGate 1)) :
    WordPaid (tLiftWordC i w) := by
  simp [WordPaid, fpLiftWordC, liftCliffordTWord_length]

end WUP.Foundations.SKTrace
