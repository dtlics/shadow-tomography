import WUP.PauliTomography.UniformFeedback
import WUP.GeneralTomography.StructuralFreshH5Sign
import WUP.GeneralTomography.StructuralFreshH5Field

/-! Read each measured sign and offset cell from an interleaved tape. -/
noncomputable section
namespace WUP.GeneralTomography.FreshPredict
open WUP.PauliTomography WUP.Foundations WUP.InfoGain WUP.FeedbackInfo
set_option maxHeartbeats 2000000

variable {r g M B : ℕ} {d : Type} [Fintype d] [DecidableEq d]
variable (S : StateIndepFeedbackSpec d r g M B 1)

def stride (r B : ℕ) := rotStep r 1 * B + B
def cells (r g M B : ℕ) := 2 * FreshExpr.memCells g (rotStep r 1) (stride r B) M
def loc (r M B j l i : ℕ) := 2 * FreshExpr.addr M (stride r B) j l i
def coord (j : ℕ) (i : Fin M) := S.shotEquiv j ⟨i,⟨0,S.hN_cnt j i⟩⟩
def Input {t : ℕ} (h : DepPrefix S.StepOut t) (mem : ℕ → ℕ) :=
  ∀ (j : Fin t) (l : Fin (S.B_nat j.val)) (i : Fin M),
    let y := depGet j.val j.isLt h l (coord S j.val i)
    mem (loc r M B j.val l.val i.val) = y.1.toNat ∧
    mem (loc r M B j.val l.val i.val + 1) = y.2.val

def field (k : Fin (g*rotStep r 1+1)) (h : DepPrefix S.StepOut k.val) (i : Fin M) : ℝ :=
  let y := S.yPastOfPrefix (Nat.le_of_lt k.isLt) h
  let ext : Fin (g*rotStep r 1+1) → Fin M → ℝ :=
    fun j i => if hj : j.val < k.val then y ⟨j.val,hj⟩ i else 0
  if k.val = 0 then 0 else 32 * S.u k * (pathPred (rotp r g 1) ext k i - 1/4)

lemma batch_le (j : ℕ) : S.B_nat j ≤ stride r B := by
  simp only [StateIndepFeedbackSpec.B_nat, stride]
  split <;> omega

lemma loc_lt (j : Fin (g*rotStep r 1+1)) (l : Fin (S.B_nat j.val)) (i : Fin M) :
    loc r M B j.val l.val i.val + 1 < cells r g M B := by
  have := FreshExpr.addr_lt j.isLt (l.isLt.trans_le (batch_le S _)) i.isLt
  unfold loc cells
  omega

def raw {t : ℕ} (h : DepPrefix S.StepOut t) (j : Fin t) (l : Fin (S.B_nat j.val))
    (i : Fin M) (b : Fin 2) : ℕ :=
  let y := depGet j.val j.isLt h l (coord S j.val i)
  if b.val = 0 then y.1.toNat else y.2.val

abbrev TapeIndex (t : ℕ) := Σ j : Fin t, Fin (S.B_nat j.val) × Fin M × Fin 2

def slot {t : ℕ} (u : TapeIndex S t) :=
  loc r M B u.1.val u.2.1.val u.2.2.1.val + u.2.2.2.val

lemma slot_inj {t : ℕ} : Function.Injective (slot S (t := t)) := by
  rintro ⟨j,l,i,b⟩ ⟨k,m,n,c⟩ h
  change loc r M B j.val l.val i.val + b.val = loc r M B k.val m.val n.val + c.val at h
  unfold loc at h
  have he : FreshExpr.addr M (stride r B) j.val l.val i.val =
      FreshExpr.addr M (stride r B) k.val m.val n.val := by omega
  obtain ⟨hj,hl,hi⟩ := FreshExpr.addr_inj (l.isLt.trans_le (batch_le S _))
    (m.isLt.trans_le (batch_le S _)) i.isLt n.isLt he
  have hb : b = c := Fin.ext (by omega)
  cases Fin.ext hj
  cases Fin.ext hl
  cases Fin.ext hi
  cases hb
  rfl

open Classical in
def tape {t : ℕ} (h : DepPrefix S.StepOut t) (z : ℕ) : ℕ :=
  if hz : ∃ u : TapeIndex S t, slot S u = z then
    let u := hz.choose
    raw S h u.1 u.2.1 u.2.2.1 u.2.2.2
  else 0

lemma tape_slot {t : ℕ} (h : DepPrefix S.StepOut t) (u : TapeIndex S t) :
    tape S h (slot S u) = raw S h u.1 u.2.1 u.2.2.1 u.2.2.2 := by
  unfold tape
  split
  next hx => rw [slot_inj S hx.choose_spec]
  next hx => exact (hx ⟨u,rfl⟩).elim

theorem tape_input {t : ℕ} (h : DepPrefix S.StepOut t) : Input S h (tape S h) := by
  intro j l i
  exact ⟨tape_slot S h ⟨j,l,i,0⟩, tape_slot S h ⟨j,l,i,1⟩⟩

theorem tape_lt {t w : ℕ} (h : DepPrefix S.StepOut t) (hw : 0 < w)
    (hc : ∀ j < t, ∀ i, S.M_cell j i ≤ 2^w) (z : ℕ) : tape S h z < 2^w := by
  unfold tape
  split
  next hx =>
    let u := hx.choose
    dsimp only [raw]
    split
    · exact lt_of_le_of_lt (Bool.toNat_le _) (Nat.one_lt_pow hw.ne' (by decide))
    · exact (depGet u.1.val u.1.isLt h u.2.1 (coord S u.1.val u.2.2.1)).2.isLt.trans_le
        (hc _ u.1.isLt _)
  · positivity

end WUP.GeneralTomography.FreshPredict

