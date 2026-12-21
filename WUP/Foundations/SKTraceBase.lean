import Mathlib.Data.Nat.Size
import WUP.Foundations.FiniteSolovayKitaev

/-!
# Width-sensitive traces for the finite compiler

The raw projection keeps the original value **and** the old step projection. The additional
list records the width of each operation on the path actually taken. An event of payload n
has volume n+1, so even control and tuple operations count. A returned immutable tuple
bundles references. Arithmetic, traversal and bulk copies have their own operations.
-/

namespace WUP.Foundations.SKTrace

/-- An operation records its operands on this run, with scale distinct from word width. -/
inductive Op where
  | add (B : ℕ) (a b : ℤ)
  | sub (B : ℕ) (a b : ℤ)
  | neg (B : ℕ) (a : ℤ)
  | cmpLe (B : ℕ) (a b : ℤ)
  | half (B : ℕ) (a : ℤ)
  | double (B : ℕ) (a : ℤ)
  | mul (B : ℕ) (a b : ℤ)
  | div (B : ℕ) (a b : ℤ)
  | sqrt (B : ℕ) (a : ℤ)
  | clampShift (b B : ℕ) (a : ℤ)

abbrev Op.result : Op → Type
  | .cmpLe .. => Bool
  | _ => ℤ

def Op.run : (o : Op) → SynthComp o.result
  | .add B a b => fpAddC B a b
  | .sub B a b => fpSubC B a b
  | .neg B a => fpNegC B a
  | .cmpLe B a b => fpCmpLeC B a b
  | .half B a => fpHalfC B a
  | .double B a => fpDoubleC B a
  | .mul B a b => fpMulC B a b
  | .div B a b => fpDivC B a b
  | .sqrt B a => fpSqrtC B a
  | .clampShift b B a => fpClampShiftC b B a

def Op.width : Op → ℕ
  | .add B a b => B + a.natAbs.size + b.natAbs.size
  | .sub B a b => B + a.natAbs.size + b.natAbs.size
  | .neg B a => B + a.natAbs.size
  | .cmpLe B a b => B + a.natAbs.size + b.natAbs.size
  | .half B a => B + a.natAbs.size
  | .double B a => B + a.natAbs.size
  | .mul B a b => B + a.natAbs.size + b.natAbs.size
  | .div B a b => B + a.natAbs.size + b.natAbs.size
  | .sqrt B a => B + a.natAbs.size
  | .clampShift b B a => b + B + a.natAbs.size

inductive Event where
  | block (payload : ℕ)
  | arith (op : Op)

def Event.volume : Event → ℕ
  | .block n => n + 1
  | .arith o => o.width + 1

@[simp] theorem Event.volume_block (n : ℕ) : (Event.block n).volume = n + 1 := rfl
@[simp] theorem Event.volume_arith (o : Op) : (Event.arith o).volume = o.width + 1 := rfl

structure Calc (α : Type) where
  raw : SynthComp α
  events : List Event

namespace Calc
variable {α β : Type}

def price (x : Calc α) : ℕ := (x.events.map Event.volume).sum

def atom (x : SynthComp α) (n : ℕ) : Calc α := ⟨x, [.block n]⟩

def scalar (o : Op) : Calc o.result := ⟨o.run, [.arith o]⟩

@[simp] theorem scalar_raw (o : Op) : (scalar o).raw = o.run := rfl
@[simp] theorem scalar_price (o : Op) : (scalar o).price = o.width + 1 := by
  simp [scalar, price]

def pure (a : α) : Calc α := atom (SynthComp.pure a) 0

def tick (n : ℕ) (x : Calc α) : Calc α := ⟨x.raw, x.events ++ [.block n]⟩

def bind (x : Calc α) (k : α → Calc β) : Calc β :=
  ⟨x.raw.bind (fun a => (k a).raw), x.events ++ (k x.raw.val).events ++ [.block 0]⟩

@[simp] theorem atom_raw (x : SynthComp α) (n : ℕ) : (atom x n).raw = x := rfl
@[simp] theorem atom_price (x : SynthComp α) (n : ℕ) : (atom x n).price = n + 1 := by
  simp [price, atom]

@[simp] theorem pure_raw (a : α) : (pure a).raw = SynthComp.pure a := rfl
@[simp] theorem pure_price (a : α) : (pure a).price = 1 := by simp [pure]

@[simp] theorem tick_raw (n : ℕ) (x : Calc α) : (tick n x).raw = x.raw := rfl
@[simp] theorem tick_price (n : ℕ) (x : Calc α) : (tick n x).price = x.price + n + 1 := by
  simp [tick, price, Nat.add_assoc]

@[simp] theorem bind_raw (x : Calc α) (k : α → Calc β) :
    (x.bind k).raw = x.raw.bind (fun a => (k a).raw) := rfl
@[simp] theorem bind_price (x : Calc α) (k : α → Calc β) :
    (x.bind k).price = x.price + (k x.raw.val).price + 1 := by
  simp [bind, price, Nat.add_assoc]

end Calc

def ZFit (w : ℕ) (x : ℤ) : Prop := x.natAbs < 2 ^ w
def CFit (w : ℕ) (z : FPC) : Prop := ZFit w z.1 ∧ ZFit w z.2
def QFit (w : ℕ) (q : FPQ) : Prop :=
  ZFit w q.w ∧ ZFit w q.x ∧ ZFit w q.y ∧ ZFit w q.z
def MFit {ι : Type} (w : ℕ) (M : Matrix ι ι FPC) : Prop := ∀ i j, CFit w (M i j)
def EFit (w : ℕ) {q : ℕ} (g : FPElemGate q) : Prop :=
  match g with
  | .single _ M => MFit w M
  | _ => True
def TFit (w : ℕ) {N : ℕ} (g : FPTwoLevel N) : Prop := MFit w g.V_hat

variable {a b w B : ℕ}

theorem ZFit.mono {x : ℤ} (h : ZFit a x) (hab : a ≤ b) : ZFit b x :=
  Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide : 0 < 2) hab)
theorem CFit.mono {x : FPC} (h : CFit a x) (hab : a ≤ b) : CFit b x :=
  ⟨h.1.mono hab, h.2.mono hab⟩
theorem QFit.mono {x : FPQ} (h : QFit a x) (hab : a ≤ b) : QFit b x :=
  ⟨h.1.mono hab, h.2.1.mono hab, h.2.2.1.mono hab, h.2.2.2.mono hab⟩
theorem MFit.mono {ι : Type} {M : Matrix ι ι FPC} (h : MFit a M) (hab : a ≤ b) : MFit b M :=
  fun i j => (h i j).mono hab
theorem EFit.mono {q : ℕ} {g : FPElemGate q} (h : EFit a g) (hab : a ≤ b) : EFit b g := by
  cases g with
  | single _ _ => exact MFit.mono h hab
  | cnot | pauliX => trivial
theorem TFit.mono {N : ℕ} {g : FPTwoLevel N} (h : TFit a g) (hab : a ≤ b) : TFit b g :=
  MFit.mono h hab

theorem ZFit.zero (w : ℕ) : ZFit w 0 := by
  simp only [ZFit, Int.natAbs_zero]
  exact pow_pos (by decide) _
theorem ZFit.one (hw : B < w) : ZFit w (fpOne B) := by
  simp only [ZFit, fpOne, Int.natAbs_pow]
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) hw
theorem ZFit.half (hw : B < w) : ZFit w (fpHalf B) :=
  ZFit.one (B := B - 1) (by omega)
theorem CFit.zero (w : ℕ) : CFit w fpcZero := ⟨ZFit.zero w, ZFit.zero w⟩
theorem CFit.one (hw : B < w) : CFit w (fpcOne B) := ⟨ZFit.one hw, ZFit.zero w⟩
theorem QFit.one (hw : B < w) : QFit w (fpQOne B) :=
  ⟨ZFit.one hw, ZFit.zero w, ZFit.zero w, ZFit.zero w⟩

end WUP.Foundations.SKTrace
