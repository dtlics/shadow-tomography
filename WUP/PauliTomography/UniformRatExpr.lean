import WUP.PauliTomography.StructuralMain1AndE4Core
import WUP.PauliTomography.UniformNatExpr

/-! Exact signed rational operations in the finite natural expression language.

A signed numerator is represented by the difference of two unsigned words.
The same program computes the sign and the zero-divisor test for all records.
-/

namespace WUP.PauliTomography

structure IntExpr where
  pos : NatExpr
  neg : NatExpr

namespace IntExpr

def eval (mem : ℕ → ℕ) (x : IntExpr) : ℤ :=
  (x.pos.eval mem : ℤ) - (x.neg.eval mem : ℤ)

def size (x : IntExpr) : ℕ := x.pos.size + x.neg.size
def span (x : IntExpr) : ℕ := max x.pos.span x.neg.span
def peak (mem : ℕ → ℕ) (x : IntExpr) : ℕ := max (x.pos.peak mem) (x.neg.peak mem)

def const (z : ℤ) : IntExpr := ⟨.const z.toNat, .const (-z).toNat⟩
def ofNat (x : NatExpr) : IntExpr := ⟨x, .const 0⟩
def negate (x : IntExpr) : IntExpr := ⟨x.neg, x.pos⟩
def add (x y : IntExpr) : IntExpr := ⟨.add x.pos y.pos, .add x.neg y.neg⟩
def sub (x y : IntExpr) : IntExpr := x.add y.negate
def mul (x y : IntExpr) : IntExpr :=
  ⟨.add (.mul x.pos y.pos) (.mul x.neg y.neg), .add (.mul x.pos y.neg) (.mul x.neg y.pos)⟩
def scale (x : IntExpr) (n : NatExpr) : IntExpr := ⟨.mul x.pos n, .mul x.neg n⟩
def natAbs (x : IntExpr) : NatExpr := .add (.sub x.pos x.neg) (.sub x.neg x.pos)
def le (x y : IntExpr) : NatExpr := .le (.add x.pos y.neg) (.add y.pos x.neg)
def lt (x y : IntExpr) : NatExpr := .le (.add (.add x.pos y.neg) (.const 1)) (.add y.pos x.neg)
def mux (c : NatExpr) (x y : IntExpr) : IntExpr := ⟨.mux c x.pos y.pos, .mux c x.neg y.neg⟩

variable (mem : ℕ → ℕ) (x y : IntExpr)

@[simp] theorem eval_const (z : ℤ) : (const z).eval mem = z := by
  simp only [const, eval, NatExpr.eval]
  omega

@[simp] theorem eval_ofNat (n : NatExpr) : (ofNat n).eval mem = (n.eval mem : ℤ) := by
  simp [ofNat, eval, NatExpr.eval]

@[simp] theorem eval_negate : x.negate.eval mem = - x.eval mem := by
  simp [negate, eval]

@[simp] theorem eval_add : (x.add y).eval mem = x.eval mem + y.eval mem := by
  simp [add, eval, NatExpr.eval]
  ring

@[simp] theorem eval_sub : (x.sub y).eval mem = x.eval mem - y.eval mem := by
  simp [sub, sub_eq_add_neg]

@[simp] theorem eval_mul : (x.mul y).eval mem = x.eval mem * y.eval mem := by
  simp [mul, eval, NatExpr.eval]
  ring

@[simp] theorem eval_scale (n : NatExpr) : (x.scale n).eval mem = x.eval mem * (n.eval mem : ℤ) := by
  simp [scale, eval, NatExpr.eval, sub_mul]

@[simp] theorem eval_natAbs : x.natAbs.eval mem = (x.eval mem).natAbs := by
  simp only [natAbs, NatExpr.eval, eval]
  omega

@[simp] theorem eval_le : (x.le y).eval mem = if x.eval mem ≤ y.eval mem then 1 else 0 := by
  simp only [le, eval, NatExpr.eval]
  congr 1
  exact propext (by omega)

@[simp] theorem eval_lt : (x.lt y).eval mem = if x.eval mem < y.eval mem then 1 else 0 := by
  simp only [lt, eval, NatExpr.eval]
  congr 1
  exact propext (by omega)

@[simp] theorem eval_mux (c : NatExpr) :
    (mux c x y).eval mem = if c.eval mem ≠ 0 then x.eval mem else y.eval mem := by
  simp only [mux, eval, NatExpr.eval]
  split_ifs <;> omega

end IntExpr

structure RatExpr where
  num : IntExpr
  den : NatExpr

namespace RatExpr

def Rep (mem : ℕ → ℕ) (x : RatExpr) (q : RatPair) : Prop :=
  x.num.eval mem = q.num ∧ x.den.eval mem = q.den

def size (x : RatExpr) : ℕ := x.num.size + x.den.size
def span (x : RatExpr) : ℕ := max x.num.span x.den.span
def peak (mem : ℕ → ℕ) (x : RatExpr) : ℕ := max (x.num.peak mem) (x.den.peak mem)

def const (q : RatPair) : RatExpr := ⟨.const q.num, .const q.den⟩
def ofInt (x : IntExpr) : RatExpr := ⟨x, .const 1⟩
def ofNat (x : NatExpr) : RatExpr := ofInt (.ofNat x)
def neg (x : RatExpr) : RatExpr := ⟨x.num.negate, x.den⟩
def abs (x : RatExpr) : RatExpr := ⟨.ofNat x.num.natAbs, x.den⟩
def add (x y : RatExpr) : RatExpr :=
  ⟨.add (x.num.scale y.den) (y.num.scale x.den), .mul x.den y.den⟩
def sub (x y : RatExpr) : RatExpr := x.add y.neg
def mul (x y : RatExpr) : RatExpr := ⟨x.num.mul y.num, .mul x.den y.den⟩
def sq (x : RatExpr) : RatExpr := x.mul x
def mux (c : NatExpr) (x y : RatExpr) : RatExpr :=
  ⟨.mux c x.num y.num, .mux c x.den y.den⟩
def divSafe (x y : RatExpr) : RatExpr :=
  let n := x.num.scale y.den
  mux (.le (.const 1) y.num.natAbs)
    ⟨.mux (.le y.num.neg y.num.pos) n n.negate, .mul x.den y.num.natAbs⟩ (ofNat (.const 0))
def leCheck (x y : RatExpr) : NatExpr := (x.num.scale y.den).le (y.num.scale x.den)
def ltCheck (x y : RatExpr) : NatExpr := (x.num.scale y.den).lt (y.num.scale x.den)

variable {mem : ℕ → ℕ} {x y : RatExpr} {q r : RatPair}

theorem rep_const (mem : ℕ → ℕ) (q : RatPair) : (const q).Rep mem q := by
  simp [Rep, const, NatExpr.eval]

theorem rep_ofInt (mem : ℕ → ℕ) (e : IntExpr) :
    (ofInt e).Rep mem (.ofInt (e.eval mem)) := ⟨rfl, rfl⟩

theorem rep_ofNat (mem : ℕ → ℕ) (e : NatExpr) :
    (ofNat e).Rep mem (.ofNat (e.eval mem)) := ⟨IntExpr.eval_ofNat _ _, rfl⟩

theorem Rep.neg (hx : x.Rep mem q) : x.neg.Rep mem q.neg := by
  simp [Rep, RatExpr.neg, RatPair.neg, hx.1, hx.2]

theorem Rep.abs (hx : x.Rep mem q) : x.abs.Rep mem q.abs := by
  simp [Rep, RatExpr.abs, RatPair.abs, hx.1, hx.2]

theorem Rep.add (hx : x.Rep mem q) (hy : y.Rep mem r) : (x.add y).Rep mem (q.add r) := by
  simp [Rep, RatExpr.add, RatPair.add, NatExpr.eval, hx.1, hx.2, hy.1, hy.2]

theorem Rep.sub (hx : x.Rep mem q) (hy : y.Rep mem r) : (x.sub y).Rep mem (q.sub r) :=
  hx.add hy.neg

theorem Rep.mul (hx : x.Rep mem q) (hy : y.Rep mem r) : (x.mul y).Rep mem (q.mul r) := by
  simp [Rep, RatExpr.mul, RatPair.mul, NatExpr.eval, hx.1, hx.2, hy.1, hy.2]

theorem Rep.sq (hx : x.Rep mem q) : x.sq.Rep mem q.sq := hx.mul hx

theorem Rep.divSafe (hx : x.Rep mem q) (hy : y.Rep mem r) :
    (x.divSafe y).Rep mem (q.divSafe r) := by
  have hy' := hy.1
  unfold IntExpr.eval at hy'
  unfold RatExpr.divSafe RatPair.divSafe
  by_cases h : r.num = 0
  · simp [Rep, h, mux, ofNat, ofInt, RatPair.ofNat, NatExpr.eval, hy.1]
  have hn : 1 ≤ r.num.natAbs := Int.natAbs_pos.mpr h
  by_cases hp : 0 < r.num
  · have hle : y.num.neg.eval mem ≤ y.num.pos.eval mem := by omega
    simp [Rep, h, hp, mux, NatExpr.eval, hx.1, hx.2, hy.1, hy.2, hn, hle]
  · have hle : ¬ y.num.neg.eval mem ≤ y.num.pos.eval mem := by omega
    simp [Rep, h, hp, mux, NatExpr.eval, hx.1, hx.2, hy.1, hy.2, hn, hle]

theorem Rep.leCheck (hx : x.Rep mem q) (hy : y.Rep mem r) :
    (x.leCheck y).eval mem = (q.leCheck r).toNat := by
  simp [RatExpr.leCheck, RatPair.leCheck, hx.1, hx.2, hy.1, hy.2, Bool.toNat]

theorem Rep.ltCheck (hx : x.Rep mem q) (hy : y.Rep mem r) :
    (x.ltCheck y).eval mem = (q.ltCheck r).toNat := by
  simp [RatExpr.ltCheck, RatPair.ltCheck, hx.1, hx.2, hy.1, hy.2, Bool.toNat]

end RatExpr

def IntExpr.literal (x : IntExpr) : ℕ := max x.pos.literal x.neg.literal
def RatExpr.literal (x : RatExpr) : ℕ := max x.num.literal x.den.literal

end WUP.PauliTomography
