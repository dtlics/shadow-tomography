import WUP.Foundations.StructuralCostModel

/-! Straight-line unsigned arithmetic with immutable input bits. Width, stack
space and bit-operations are bounded by the syntax, including literal widths. -/
namespace WUP.GeneralTomography
open WUP.Foundations

inductive FreshOp where
  | plus | times | below

inductive FreshExpr where
  | lit (a : ℕ)
  | powTwo (a : ℕ)
  | bit (i : ℕ) (v : Bool)
  | bin (op : FreshOp) (a b : FreshExpr)

namespace FreshExpr
variable {M R W : ℕ}

def opVal : FreshOp → ℕ → ℕ → ℕ
  | .plus, a, b => a + b
  | .times, a, b => a * b
  | .below, a, b => if a < b then 1 else 0

def val (x : ℕ → Bool) : FreshExpr → ℕ
  | .lit a => a
  | .powTwo a => 2^a
  | .bit i v => if x i = v then 1 else 0
  | .bin op a b => opVal op (val x a) (val x b)

def size : FreshExpr → ℕ
  | .lit a | .powTwo a => a+1
  | .bit i _ => i+1
  | .bin _ a b => a.size + b.size + 1

lemma size_pos (a : FreshExpr) : 0 < a.size := by cases a <;> simp [size]

lemma val_lt (a : FreshExpr) (x : ℕ → Bool) : a.val x < 2^a.size := by
  induction a with
  | lit i =>
    exact (Nat.lt_two_pow_self (n := i)).trans_le (Nat.pow_le_pow_right (by decide) (by simp [size]))
  | powTwo i => simp [val, size, pow_succ]
  | bit i v =>
    have h : 1 < 2^(i+1) := Nat.one_lt_pow (by omega) (by decide)
    simp only [val, size]; split <;> omega
  | bin op a b ha hb =>
    rw [val, size, pow_succ, pow_add]
    have h1 : 0 < 2^a.size := Nat.two_pow_pos _
    have h2 : 0 < 2^b.size := Nat.two_pow_pos _
    cases op <;> simp only [opVal]
    · nlinarith
    · nlinarith
    · split <;> nlinarith

def slot (R i : ℕ) : Fin (R+1) := ⟨i % (R+1), Nat.mod_lt _ (by omega)⟩

def act (p q : Fin (R+1)) : FreshOp → SRamInstr (R+1) M W
  | .plus => .addMod p p q
  | .times => .mulLo p p q
  | .below => .cmpLt p p q

def compile (R M W : ℕ) : FreshExpr → ℕ → SRamProg (R+1) M W
  | .lit a, i => .instr (.loadConst (slot R i) (sramWrap W a))
  | .powTwo a, i => .instr (.loadConst (slot R i) (sramWrap W (2^a)))
  | .bit j v, i =>
    let p := slot R i
    .seq (.instr (.loadConst p (sramWrap W j))) (.seq (.instr (.loadMem p p))
      (.ifNz p (.instr (.loadConst p (sramWrap W (if v then 1 else 0))))
        (.instr (.loadConst p (sramWrap W (if v then 0 else 1))))))
  | .bin op a b, i =>
    .seq (compile R M W a i) (.seq (compile R M W b (i+1))
      (.instr (act (slot R i) (slot R (i+1)) op)))

def Inputs (x : ℕ → Bool) (st : SRamState (R+1) M W) :=
  ∀ j, (st.readMemNat j).val ≠ 0 ↔ x j = true

def Holds (x : ℕ → Bool) (i : ℕ) (v : ℕ) (st st' : SRamState (R+1) M W) :=
  Inputs x st' ∧ (st'.regs (slot R i)).val = v ∧
    ∀ j, j < i → st'.regs (slot R j) = st.regs (slot R j)

lemma setReg_holds (x : ℕ → Bool) (st : SRamState (R+1) M W) (hx : Inputs x st)
    (i v : ℕ) (hi : i ≤ R) (hv : v < 2^W) :
    Holds x i v st (st.setReg (slot R i) (sramWrap W v)) := by
  refine ⟨hx, ?_, ?_⟩
  · simp only [SRamState.setReg, Function.update_self, sramWrap_val_of_lt hv]
  intro j hj
  have hne : slot R j ≠ slot R i := by
    simp [slot, Nat.mod_eq_of_lt (show j < R+1 by omega), Nat.mod_eq_of_lt (show i < R+1 by omega)]
    omega
  exact Function.update_of_ne hne _ _


lemma bit_exec (x : ℕ → Bool) (st : SRamState (R+1) M W) (hx : Inputs x st)
    (i j : ℕ) (v : Bool) (hj : j < 2^W) (cs : ℕ → Bool) :
    (execSRam (compile R M W (.bit j v) i) cs st).1 =
      st.setReg (slot R i) (sramWrap W (if x j = v then 1 else 0)) := by
  have h : ((st.setReg (slot R i) (sramWrap W j)).readMemNat j).val ≠ 0 ↔ x j = true := hx _
  simp only [compile, execSRam, execSRamInstr, SRamState.setReg, Function.update_self,
    sramWrap_val_of_lt hj, Function.update_idem]
  simp only [SRamState.setReg] at h
  cases hv : v <;> cases hxj : x j <;>
    simp only [hxj, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] at h ⊢ <;>
    simp [h]

lemma act_exec (op : FreshOp) (p q : Fin (R+1)) (cs : ℕ → Bool)
    (st : SRamState (R+1) M W) :
    execSRamInstr (act p q op) cs st =
      st.setReg p (sramWrap W (opVal op (st.regs p).val (st.regs q).val)) := by
  cases op <;> rfl

theorem compile_spec (a : FreshExpr) (x : ℕ → Bool) (cs : ℕ → Bool)
    (st : SRamState (R+1) M W) (hx : Inputs x st)
    (i : ℕ) (hi : i+a.size ≤ R) (hw : a.size ≤ W) :
    Holds x i (a.val x) st (execSRam (compile R M W a i) cs st).1 := by
  have hv := (val_lt a x).trans_le (Nat.pow_le_pow_right (by decide) hw)
  induction a generalizing i st with
  | lit j => exact setReg_holds x st hx i j (by omega) hv
  | powTwo j => exact setReg_holds x st hx i (2^j) (by omega) hv
  | bit j v =>
    have hj : j < 2^W := (Nat.lt_two_pow_self (n := j)).trans_le
      (Nat.pow_le_pow_right (by decide) (by simp only [size] at hw; omega))
    rw [bit_exec x st hx i j v hj]
    exact setReg_holds x st hx i _ (by omega) hv
  | bin op a b ia ib =>
    simp only [size] at hi hw
    have ha : a.size ≤ W := by omega
    have hb : b.size ≤ W := by omega
    let s := (execSRam (compile R M W a i) cs st).1
    have h1 := ia st hx i (by omega) ha ((a.val_lt x).trans_le (Nat.pow_le_pow_right (by decide) ha))
    let t := (execSRam (compile R M W b (i+1)) cs s).1
    have h2 := ib s h1.1 (i+1) (by omega) hb ((b.val_lt x).trans_le (Nat.pow_le_pow_right (by decide) hb))
    change Holds x i _ st (execSRamInstr (act (slot R i) (slot R (i+1)) op) cs t)
    have ht : t.regs (slot R i) = s.regs (slot R i) := h2.2.2 i (by omega)
    rw [act_exec, ht, h2.2.1, h1.2.1]
    have h3 := setReg_holds x t h2.1 i _ (by omega) hv
    refine ⟨h3.1, h3.2.1, fun j hj => ?_⟩
    exact (h3.2.2 j hj).trans ((h2.2.2 j (by omega)).trans (h1.2.2 j hj))


def unitCost (M W : ℕ) :=
  2 * sramAluCost W + sramMemOpCost M W + sramWordWidth W + sramMulCost W

theorem compile_cost (a : FreshExpr) (R M W i : ℕ) :
    sramMaxCoins (a.compile R M W i) = 0 ∧
    sramWorstBitOps (a.compile R M W i) ≤ a.size * unitCost M W := by
  induction a generalizing i with
  | lit j | powTwo j | bit j v =>
    simp only [compile, sramMaxCoins, sramInstrCoins, sramWorstBitOps, sramInstrCost,
      size, Nat.succ_mul, unitCost, max_self]
    constructor <;> first | trivial | omega
  | bin op a b ia ib =>
    obtain ⟨ha,ha'⟩ := ia i
    obtain ⟨hb,hb'⟩ := ib (i+1)
    cases op <;> simp only [compile, sramMaxCoins, sramInstrCoins, sramWorstBitOps, sramInstrCost,
      size, act, Nat.succ_mul, Nat.add_mul, ha, hb] <;>
      unfold unitCost at * <;> constructor <;> first | trivial | omega

end FreshExpr
end WUP.GeneralTomography


