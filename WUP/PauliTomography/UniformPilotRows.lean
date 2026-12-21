import WUP.PauliTomography.UniformPilot
import WUP.PauliTomography.UniformPauliInput

/-! # Bell tally with labels supplied as two-bit memory words -/

namespace WUP.PauliTomography
open WUP.Foundations

def PauliRow {n : ℕ} (mem : ℕ → ℕ) (addr : ℕ) (P : PauliString n) :=
  ∀ i, mem (addr+i.val) = pauliDigit (P i)

lemma pauliRow_of_memSpec {n M : ℕ} {mem : ℕ → ℕ} {base : ℕ} {P : Fin M → PauliString n}
    (h : pauliMemSpec P base mem) (i : Fin M) : PauliRow mem (base+i.val*n) (P i) :=
  fun j => by simpa only [add_assoc] using h i j

def dynLocal (addr x z : ℕ) : NatExpr :=
  .mux (.eq (.load addr) (.const 0)) (bellLocalPlus x z .I)
    (.mux (.eq (.load addr) (.const 1)) (bellLocalPlus x z .X)
      (.mux (.eq (.load addr) (.const 2)) (bellLocalPlus x z .Y) (bellLocalPlus x z .Z)))

def dynRow : ℕ → ℕ → ℕ → ℕ → NatExpr
  | 0, _, _, _ => .const 1
  | n+1, addr, x, z => .eq (dynLocal addr x z) (dynRow n (addr+1) (x+1) (z+1))

def dynCount (n addr : ℕ) : ℕ → ℕ → NatExpr
  | 0, _ => .const 0
  | V+1, base => .add (dynRow n addr base (base+n)) (dynCount n addr V (base+2*n))

set_option maxHeartbeats 800000 in
lemma dynLocal_spec {mem : ℕ → ℕ} {addr x z : ℕ} (p : Pauli1)
    (o : Qubit × Qubit) (hl : mem addr = pauliDigit p)
    (hx : mem x = o.1.val) (hz : mem z = o.2.val) :
    let e := dynLocal addr x z
    2 * (e.eval mem : ℤ) - 1 = bellPauli1SignInt p o ∧
    e.eval mem ≤ 1 ∧ e.peak mem ≤ 3 := by
  rcases o with ⟨a,b⟩
  cases p <;> fin_cases a <;> fin_cases b <;>
    norm_num [dynLocal, bellLocalPlus, bellPauli1SignInt, NatExpr.eval, NatExpr.peak, hx, hz, hl, pauliDigit]

lemma dynRow_spec {n : ℕ} {mem : ℕ → ℕ} {addr x z : ℕ} {P : PauliString n} (hl : PauliRow mem addr P)
    (o : Fin n → Qubit × Qubit)
    (h : ∀ i, mem (x+i.val) = (o i).1.val ∧ mem (z+i.val) = (o i).2.val) :
    let e := dynRow n addr x z
    2 * (e.eval mem : ℤ) - 1 = bellPauliSignInt P o ∧
    e.eval mem ≤ 1 ∧ e.peak mem ≤ 3 := by
  induction n generalizing addr x z with
  | zero => simp [dynRow, bellPauliSignInt, NatExpr.eval, NatExpr.peak]
  | succ n ih =>
    obtain ⟨hs,ha,hp⟩ := dynLocal_spec (mem := mem) (x := x) (z := z)
      (P 0) (o 0) (show mem addr = pauliDigit (P 0) from hl 0) (h 0).1 (h 0).2
    obtain ⟨ht,hb,hq⟩ := ih (x := x+1) (z := z+1) (addr := addr+1) (P := fun i => P i.succ) (fun i => by simpa only [Fin.val_succ, add_assoc, add_comm 1] using hl i.succ)
      (fun i => o i.succ) (fun i => by
        simpa only [Fin.val_succ, add_assoc, add_comm 1] using h i.succ)
    unfold bellPauliSignInt at ht ⊢
    rw [Fin.prod_univ_succ, ← hs, ← ht]
    simp only [dynRow, NatExpr.eval, NatExpr.peak]
    generalize (dynLocal addr x z).eval mem = a at ha ⊢
    generalize (dynRow n (addr+1) (x+1) (z+1)).eval mem = b at hb ⊢
    interval_cases a <;> interval_cases b <;> norm_num <;> omega

theorem dynCount_spec {n V : ℕ} {mem : ℕ → ℕ} {base : ℕ}
    {outs : Fin V → Fin n → Qubit × Qubit} {addr : ℕ} {P : PauliString n} (hl : PauliRow mem addr P)
    (h : BellRows mem base outs) :
    let e := dynCount n addr V base
    2 * (e.eval mem : ℤ) - (V : ℤ) = bellTallyInt P outs ∧
    e.eval mem ≤ V ∧ e.peak mem ≤ V+3 := by
  induction V generalizing base with
  | zero => simp [dynCount, bellTallyInt, NatExpr.eval, NatExpr.peak]
  | succ V ih =>
    obtain ⟨hs,ha,hp⟩ := dynRow_spec (mem := mem) (x := base) (z := base+n)
      hl (outs 0) (fun i => by simpa using h 0 i)
    have htail : BellRows mem (base+2*n) (fun v : Fin V => outs v.succ) := by
      intro v i
      simpa only [Fin.val_succ, Nat.succ_mul v.val, add_assoc, add_left_comm (2*n)] using h v.succ i
    obtain ⟨ht,hb,hq⟩ := ih htail
    unfold bellTallyInt at ht ⊢
    rw [Fin.sum_univ_succ, ← hs, ← ht]
    simp only [dynCount, NatExpr.eval, NatExpr.peak]
    omega



lemma dynRow_bounds (n addr x z : ℕ) :
    (dynRow n addr x z).size ≤ 1 + 25*n ∧
    (dynRow n addr x z).span ≤ max addr (max x z) + n := by
  induction n generalizing addr x z with
  | zero => simp [dynRow, NatExpr.size, NatExpr.span]
  | succ n ih =>
    obtain ⟨hs,hp⟩ := ih (addr+1) (x+1) (z+1)
    have hl : (dynLocal addr x z).size = 24 := by rfl
    have ht : (dynLocal addr x z).span ≤ max addr (max x z) + 1 := by
      simp only [dynLocal, bellLocalPlus, NatExpr.span]; omega
    simp only [dynRow, NatExpr.size, NatExpr.span]; constructor <;> omega

theorem dynCount_bounds (n addr V base : ℕ) :
    (dynCount n addr V base).size ≤ 1 + V*(3 + 25*n) ∧
    (dynCount n addr V base).span ≤ max (addr+n) (base + V*(2*n)) := by
  induction V generalizing base with
  | zero => simp [dynCount, NatExpr.size, NatExpr.span]
  | succ V ih =>
    obtain ⟨hs,hp⟩ := ih (base+2*n)
    obtain ⟨ht,hq⟩ := dynRow_bounds n addr base (base+n)
    simp only [dynCount, NatExpr.size, NatExpr.span, Nat.succ_mul V]
    constructor <;> omega

end WUP.PauliTomography
