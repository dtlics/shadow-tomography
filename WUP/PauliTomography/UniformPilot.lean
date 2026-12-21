import WUP.PauliTomography.StructuralMain1Run
import WUP.PauliTomography.UniformNatExpr

/-! # Pilot and comparison arithmetic from raw Bell measurement bits

Each row is laid out as the two consecutive length-n qubit registers of
`bellOutEquiv`. A positive Pauli product is computed by equality of sign bits.
In particular a Y factor contributes the extra minus sign.
-/
namespace WUP.PauliTomography
open WUP.Foundations

def BellRows {n V : ℕ} (mem : ℕ → ℕ) (base : ℕ)
    (outs : Fin V → Fin n → Qubit × Qubit) : Prop :=
  ∀ v i, mem (base + v.val*(2*n) + i.val) = (outs v i).1.val ∧
    mem (base + v.val*(2*n) + n + i.val) = (outs v i).2.val

def bellLocalPlus (x z : ℕ) : Pauli1 → NatExpr
  | .I => .const 1
  | .X => .eq (.load x) (.const 0)
  | .Y => .eq (.eq (.load x) (.load z)) (.const 0)
  | .Z => .eq (.load z) (.const 0)

def bellRowPlus : {n : ℕ} → PauliString n → ℕ → ℕ → NatExpr
  | 0, _, _, _ => .const 1
  | n+1, P, x, z =>
    .eq (bellLocalPlus x z (P 0)) (bellRowPlus (n := n) (fun i => P i.succ) (x+1) (z+1))

def bellPlusCount {n : ℕ} (P : PauliString n) : ℕ → ℕ → NatExpr
  | 0, _ => .const 0
  | V+1, base => .add (bellRowPlus P base (base+n)) (bellPlusCount P V (base+2*n))

lemma bellLocalPlus_spec {mem : ℕ → ℕ} {x z : ℕ} (p : Pauli1) (o : Qubit × Qubit)
    (hx : mem x = o.1.val) (hz : mem z = o.2.val) :
    let e := bellLocalPlus x z p
    2 * (e.eval mem : ℤ) - 1 = bellPauli1SignInt p o ∧
    e.eval mem ≤ 1 ∧ e.peak mem ≤ 1 := by
  rcases o with ⟨a,b⟩
  cases p <;> fin_cases a <;> fin_cases b <;>
    norm_num [bellLocalPlus, bellPauli1SignInt, NatExpr.eval, NatExpr.peak, hx, hz]

lemma bellRowPlus_spec {n : ℕ} {mem : ℕ → ℕ} {x z : ℕ} (P : PauliString n)
    (o : Fin n → Qubit × Qubit)
    (h : ∀ i, mem (x+i.val) = (o i).1.val ∧ mem (z+i.val) = (o i).2.val) :
    let e := bellRowPlus P x z
    2 * (e.eval mem : ℤ) - 1 = bellPauliSignInt P o ∧
    e.eval mem ≤ 1 ∧ e.peak mem ≤ 1 := by
  induction n generalizing x z with
  | zero => simp [bellRowPlus, bellPauliSignInt, NatExpr.eval, NatExpr.peak]
  | succ n ih =>
    obtain ⟨hs,ha,hp⟩ := bellLocalPlus_spec (mem := mem) (x := x) (z := z)
      (P 0) (o 0) (h 0).1 (h 0).2
    obtain ⟨ht,hb,hq⟩ := ih (x := x+1) (z := z+1) (fun i => P i.succ)
      (fun i => o i.succ) (fun i => by
        simpa only [Fin.val_succ, add_assoc, add_comm 1] using h i.succ)
    unfold bellPauliSignInt at ht ⊢
    rw [Fin.prod_univ_succ, ← hs, ← ht]
    simp only [bellRowPlus, NatExpr.eval, NatExpr.peak]
    generalize (bellLocalPlus x z (P 0)).eval mem = a at ha ⊢
    generalize (bellRowPlus (fun i : Fin n => P i.succ) (x+1) (z+1)).eval mem = b at hb ⊢
    interval_cases a <;> interval_cases b <;> norm_num <;> omega

theorem bellPlusCount_spec {n V : ℕ} {mem : ℕ → ℕ} {base : ℕ}
    {outs : Fin V → Fin n → Qubit × Qubit} (P : PauliString n)
    (h : BellRows mem base outs) :
    let e := bellPlusCount P V base
    2 * (e.eval mem : ℤ) - (V : ℤ) = bellTallyInt P outs ∧
    e.eval mem ≤ V ∧ e.peak mem ≤ V+1 := by
  induction V generalizing base with
  | zero => simp [bellPlusCount, bellTallyInt, NatExpr.eval, NatExpr.peak]
  | succ V ih =>
    obtain ⟨hs,ha,hp⟩ := bellRowPlus_spec (mem := mem) (x := base) (z := base+n)
      P (outs 0) (fun i => by simpa using h 0 i)
    have htail : BellRows mem (base+2*n) (fun v : Fin V => outs v.succ) := by
      intro v i
      simpa only [Fin.val_succ, Nat.succ_mul v.val, add_assoc, add_left_comm (2*n)] using h v.succ i
    obtain ⟨ht,hb,hq⟩ := ih htail
    unfold bellTallyInt at ht ⊢
    rw [Fin.sum_univ_succ, ← hs, ← ht]
    simp only [bellPlusCount, NatExpr.eval, NatExpr.peak]
    omega

lemma bellLocalPlus_size (p : Pauli1) (x z : ℕ) :
    (bellLocalPlus x z p).size ≤ 5 := by
  cases p <;> simp [bellLocalPlus, NatExpr.size]

lemma bellLocalPlus_span (p : Pauli1) (x z : ℕ) :
    (bellLocalPlus x z p).span ≤ max x z + 1 := by
  cases p <;> simp only [bellLocalPlus, NatExpr.span] <;> omega

lemma bellRowPlus_size {n : ℕ} (P : PauliString n) (x z : ℕ) :
    (bellRowPlus P x z).size ≤ 1 + 6*n := by
  induction n generalizing x z with
  | zero => simp [bellRowPlus, NatExpr.size]
  | succ n ih =>
    have hs := ih (fun i => P i.succ) (x+1) (z+1)
    have ht := bellLocalPlus_size (P 0) x z
    simp only [bellRowPlus, NatExpr.size]; omega

lemma bellRowPlus_span {n : ℕ} (P : PauliString n) (x z : ℕ) :
    (bellRowPlus P x z).span ≤ max x z + n := by
  induction n generalizing x z with
  | zero => simp [bellRowPlus, NatExpr.span]
  | succ n ih =>
    have hs := ih (fun i => P i.succ) (x+1) (z+1)
    have ht := bellLocalPlus_span (P 0) x z
    simp only [bellRowPlus, NatExpr.span]; omega

theorem bellPlusCount_size {n : ℕ} (P : PauliString n) (V base : ℕ) :
    (bellPlusCount P V base).size ≤ 1 + V*(3 + 6*n) := by
  induction V generalizing base with
  | zero => simp [bellPlusCount, NatExpr.size]
  | succ V ih =>
    have hs := ih (base + 2*n)
    have ht := bellRowPlus_size P base (base+n)
    simp only [bellPlusCount, NatExpr.size, Nat.succ_mul V]; omega

theorem bellPlusCount_span {n : ℕ} (P : PauliString n) (V base : ℕ) :
    (bellPlusCount P V base).span ≤ base + V*(2*n) := by
  induction V generalizing base with
  | zero => simp [bellPlusCount, NatExpr.span]
  | succ V ih =>
    have hs := ih (base + 2*n)
    have ht := bellRowPlus_span P base (base+n)
    simp only [bellPlusCount, NatExpr.span, Nat.succ_mul V]; omega

end WUP.PauliTomography
