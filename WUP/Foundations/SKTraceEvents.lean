import WUP.Foundations.SKTraceMachine

/-!
# Cost of a compiler run on a common word format

The run records an arithmetic instruction or a structural block (list or matrix traversal,
literal construction, control, or bundling of immutable references). Each unit of block
volume reserves a bounded number of word transfers and elementary ALU instructions.
Arithmetic instructions reserve the same allowance plus their proved machine costs.
All addresses and words use a common, statically chosen capacity. The bound is deliberately
coarse. It is for deterministic bit work, independent of the bound on quantum gates.
-/
namespace WUP.Foundations.SKTrace

def cells (L : ℕ) := 2 ^ skWordWidth L

def ioRate (L : ℕ) := 64 *
  (sramMemOpCost (cells L) (skWordWidth L) + sramAluCost (skWordWidth L))

def Event.cost (L : ℕ) : Event → ℕ
  | .block n => (n + 1) * ioRate L
  | .arith o => (o.width + 1) * ioRate L + sramWorstBitOps (o.program L (cells L))

def Calc.bitWork {α : Type} (L : ℕ) (x : Calc α) : ℕ :=
  (x.events.map (Event.cost L)).sum

theorem ioRate_bound (L : ℕ) : ioRate L ≤ 4096 * (L+16)^2 := by
  have had : sramAddrWidth (cells L) ≤ skWordWidth L :=
    max_le (skWordWidth_ge_one L) (Nat.clog_le_of_le_pow (le_refl _))
  unfold ioRate sramMemOpCost sramAluCost
  have hw := sramWordWidth_skWordWidth_le L
  unfold skWordWidth at had
  nlinarith

theorem cells_bound (L : ℕ) : 64 * L ≤ cells L := by
  have h : L + 6 ≤ skWordWidth L := by unfold skWordWidth; omega
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) h)
  rw [pow_add, mul_comm]
  exact Nat.mul_le_mul_right 64 (Nat.lt_two_pow_self (n := L)).le

theorem Event.cost_le (L : ℕ) (e : Event) :
    e.cost L ≤ e.volume * (8192 * (L+16)^2) := by
  have h := ioRate_bound L
  cases e with
  | block n =>
    exact Nat.mul_le_mul_left _ (h.trans (Nat.mul_le_mul_right _ (by decide : 4096 ≤ 8192)))
  | arith o =>
    simp only [cost, volume_arith]
    calc
      _ ≤ (o.width+1) * (4096 * (L+16)^2) + (o.width+1) * (4096 * (L+16)^2) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ h)
            ((Op.program_price _ _ _).trans (Nat.le_mul_of_pos_left _ (by omega)))
      _ = _ := by ring

/-- A local machine contract, including the ability to load the actual recorded inputs
and a worst-case guarantee for all memory and coin streams. -/
structure Runnable (L : ℕ) (o : Op) : Prop where
  width : o.width ≤ L
  noCoins : sramMaxCoins (o.program L (cells L)) = 0
  load : ∀ st : SRamState 24 (cells L) (skWordWidth L),
    ∃ s : SRamState 24 (cells L) (skWordWidth L), o.Loaded s ∧
      s.mem = st.mem ∧ s.coinIdx = st.coinIdx
  result : ∀ (coins : ℕ → Bool) (s : SRamState 24 (cells L) (skWordWidth L)), o.Loaded s →
    let t := sramFinalState (o.program L (cells L)) coins s
    Op.Writes t o o.run.val ∧ t.mem = s.mem ∧ t.coinIdx = s.coinIdx
  paid : sramWorstBitOps (o.program L (cells L)) + (o.width + 1) * ioRate L =
    (Event.arith o).cost L

/-- A certificate over the same trace as the output. Total transfer capacity bounds
even a fresh cell for every transfer. This is an address-space bound, not an allocation
of all addressable cells. -/
structure Executed {α : Type} (L : ℕ) (x : Calc α) : Prop where
  volume : x.price ≤ L
  addressable : 64 * x.price ≤ cells L
  operands : ∀ o, Event.arith o ∈ x.events → Runnable L o
  bill : x.bitWork L ≤ 8192 * (L+16)^3

namespace Calc
variable {α β : Type}

theorem bitWork_bind (L : ℕ) (x : Calc α) (k : α → Calc β) :
    (x.bind k).bitWork L = x.bitWork L + (k x.raw.val).bitWork L + ioRate L := by
  simp [bitWork, bind, Event.cost, Nat.add_assoc]

theorem bitWork_tick (L n : ℕ) (x : Calc α) :
    (tick n x).bitWork L = x.bitWork L + (n+1) * ioRate L := by
  simp [bitWork, tick, Event.cost]

theorem bitWork_le (L : ℕ) (x : Calc α) :
    x.bitWork L ≤ x.price * (8192 * (L+16)^2) := by
  unfold bitWork price
  induction x.events with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, Nat.add_mul]
    exact Nat.add_le_add (e.cost_le L) ih

theorem event_le {e : Event} {x : Calc α} (h : e ∈ x.events) : e.volume ≤ x.price := by
  unfold price
  exact List.single_le_sum (fun a _ => Nat.zero_le a) e.volume (List.mem_map.mpr ⟨e, h, rfl⟩)

theorem execute {L : ℕ} {x : Calc α} (h : x.price ≤ L) : Executed L x := by
  refine ⟨h, (Nat.mul_le_mul_left _ h).trans (cells_bound _), ?_, ?_⟩
  · intro o ho
    have hw : o.width ≤ L := (Nat.le_succ _).trans ((event_le (x := x) ho).trans h)
    exact ⟨hw, Op.program_deterministic _ _ _, o.can_load hw,
      o.program_spec hw, Nat.add_comm _ _⟩
  · calc
      _ ≤ (L+16) * (8192 * (L+16)^2) :=
        (bitWork_le L x).trans (Nat.mul_le_mul_right _ (by omega))
      _ = _ := by ring
end Calc

end WUP.Foundations.SKTrace
