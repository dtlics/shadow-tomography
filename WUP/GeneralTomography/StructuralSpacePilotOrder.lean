import WUP.GeneralTomography.CompileSpace
import WUP.PauliTomography.UniformNatCompiler

/-! The pilot controller counts how many thresholds precede the first
one with at least k samples. Comparisons include equality, so that repeated
measurement outcomes contribute their full multiplicity. -/
namespace WUP.GeneralTomography
open WUP.Foundations WUP.PauliTomography
namespace PilotOrder
set_option maxHeartbeats 900000

def countE (t : ℕ) : ℕ → NatExpr
  | 0 => .const 0
  | n+1 => .add (countE t n) (.le (.load n) (.const t))

def beforeE (H k t : ℕ) : NatExpr :=
  .mux (.le (.const k) (countE t H)) (.const 0) (.const 1)

def scanE (H k : ℕ) : ℕ → NatExpr
  | 0 => .const 0
  | t+1 => .add (scanE H k t) (beforeE H k t)

variable {X H k t : ℕ} (m : ℕ → ℕ)

lemma count_eval (t n : ℕ) :
    (countE t n).eval m = ∑ r ∈ Finset.range n, if m r ≤ t then 1 else 0 := by
  induction n with
  | zero => simp [countE,NatExpr.eval]
  | succ n ih =>
    simp only [countE,NatExpr.eval,ih,Finset.sum_range_succ]
    by_cases h : m n ≤ t <;> simp [h]

lemma count_eq (x : Fin H → Fin X) (hm : ∀ i : Fin H, m i.val = (x i).val) (t : ℕ) :
    (countE t H).eval m = (Finset.univ.filter (fun i => (x i).val < t+1)).card := by
  rw [count_eval, ← Fin.sum_univ_eq_sum_range, Finset.card_filter]
  simp [hm]

lemma scan_eval (x : Fin H → Fin X) (hm : ∀ i : Fin H, m i.val = (x i).val)
    (hX : 1 ≤ X) (hk : 1 ≤ k) (hk' : k ≤ H) (ht : t ≤ X) :
    (scanE H k t).eval m = min t (kthOrderStat hX k x).val := by
  induction t with
  | zero => simp [scanE,NatExpr.eval]
  | succ t ih =>
    have hs := kthOrderStat_ge_iff hX hk hk' ht x
    simp only [scanE, beforeE, NatExpr.eval, ih (by omega), count_eq m x hm t]
    split_ifs <;> omega



lemma count_bounds {n : ℕ} (hm : ∀ i < n, m i < X) (ht : t < X) :
    (countE t n).span ≤ n ∧ (countE t n).size = 1 + 4*n ∧
    (countE t n).eval m ≤ n ∧ (countE t n).peak m ≤ X+n := by
  induction n with
  | zero => simp [countE,NatExpr.span,NatExpr.size,NatExpr.eval,NatExpr.peak]
  | succ n ih =>
    obtain ⟨ha,hb,hc,hd⟩ := ih (fun i hi => hm i (by omega))
    have hn := hm n (by omega)
    simp only [countE,NatExpr.span,NatExpr.size,NatExpr.eval,NatExpr.peak]
    by_cases h : m n ≤ t <;> simp [h] <;> omega

lemma scan_bounds (hm : ∀ i < H, m i < X) (hk : k ≤ H) (ht : t ≤ X) :
    (scanE H k t).span ≤ H ∧ (scanE H k t).size = 1+(7+4*H)*t ∧
    (scanE H k t).eval m ≤ t ∧ (scanE H k t).peak m ≤ X+H := by
  induction t with
  | zero => simp [scanE,NatExpr.span,NatExpr.size,NatExpr.eval,NatExpr.peak]
  | succ t ih =>
    obtain ⟨ha,hb,hc,hd⟩ := ih (by omega)
    obtain ⟨he,hf,hg,hh⟩ := count_bounds m hm ht
    simp only [scanE,beforeE,NatExpr.span,NatExpr.size,NatExpr.eval,NatExpr.peak,Nat.mul_succ]
    by_cases h : k ≤ NatExpr.eval m (countE t H) <;> simp [h] <;> omega


def regs (H X : ℕ) := 1+(7+4*H)*X
def width (H X : ℕ) := X+H+1

def prog (H X k : ℕ) : SRamProg (regs H X + 1) H (width H X) :=
  (scanE H k X).compile (regs H X) H (width H X) 0

theorem prog_exact (hX : 1 ≤ X) (hk : 1 ≤ k) (hk' : k ≤ H)
    (x : Fin H → Fin X) (cs : ℕ → Bool)
    (s : SRamState (regs H X+1) H (width H X))
    (h : ∀ i : Fin H, (s.readMemNat i.val).val = (x i).val) :
    NatExpr.Holds 0 (kthOrderStat hX k x).val s (execSRam (prog H X k) cs s).1 := by
  let mem := fun i => (s.readMemNat i).val
  have hm : ∀ i < H, mem i < X := by
    intro i hi
    exact (h ⟨i,hi⟩).trans_lt (x ⟨i,hi⟩).isLt
  obtain ⟨ha,hb,_,hd⟩ := scan_bounds mem hm hk' le_rfl
  have hu := Nat.lt_two_pow_self (n := width H X)
  have he := scan_eval mem x h hX hk hk' le_rfl
  rw [min_eq_right (kthOrderStat hX k x).isLt.le] at he
  rw [← he]
  unfold width at hu
  exact NatExpr.compile_spec _ mem cs s (fun _ => rfl) 0
    (by unfold regs; omega) (by unfold width; omega) (by unfold width; omega) (by unfold width; omega)

theorem prog_bits (k : ℕ) (hk : k ≤ H) (hX : 1 ≤ X) :
    sramWorstBitOps (prog H X k) ≤ regs H X * NatExpr.unitCost H (width H X) ∧
    sramMaxCoins (prog H X k) = 0 ∧ NatExpr.syntaxNodes (prog H X k) ≤ 7 * regs H X := by
  obtain ⟨hc,hb,hn⟩ := NatExpr.compile_resources (scanE H k X) (regs H X) H (width H X) 0
  have he := (scan_bounds (fun _ => 0) (X:=X) (fun _ _ => hX) hk le_rfl).2.1
  rw [he] at hb hn
  exact ⟨hb,hc,hn⟩

end PilotOrder

open PilotOrder

def PilotOrderReady (X k_q : ℕ) (hX : 1 ≤ X) (R : ℝ) : Prop :=
  let H := 4096*(1+k_q)
  let k := 1 + H/1024
  (sramWorstBitOps (PilotOrder.prog H X k) : ℝ) ≤ R^2048 ∧
  sramMaxCoins (PilotOrder.prog H X k) = 0 ∧
  NatExpr.syntaxNodes (PilotOrder.prog H X k) ≤ 7 * regs H X ∧
  ∀ (x : Fin H → Fin X) (cs : ℕ → Bool) (s : SRamState (regs H X+1) H (width H X)),
    (∀ i : Fin H, (s.readMemNat i.val).val = (x i).val) →
    NatExpr.Holds 0 (kthOrderStat hX k x).val s (execSRam (PilotOrder.prog H X k) cs s).1


set_option maxHeartbeats 1200000 in
set_option exponentiation.threshold 4096 in
theorem pilotOrderReady {X k_q : ℕ} {R : ℝ}
    (hX : 1 ≤ X) (hR : (2:ℝ)^200 ≤ R) (hXR : (X:ℝ) ≤ R) (hqR : (2:ℝ)^k_q ≤ R) :
    PilotOrderReady X k_q hX R := by
  let H := 4096*(1+k_q)
  let k := 1 + H/1024
  have hk : k ≤ H := by unfold k H; omega
  obtain ⟨hbits,hcoins,hn⟩ := prog_bits k hk hX
  refine ⟨?_,hcoins,hn,prog_exact hX (by omega) hk⟩
  have h1 : 1 ≤ R := by linarith
  have hkr : (k_q:ℝ) ≤ R :=
    le_trans (by exact_mod_cast (Nat.lt_two_pow_self (n:=k_q)).le) hqR
  have hr : (H:ℝ) ≤ 8192*R := by unfold H; push_cast; linarith
  have hwr : (width H X:ℝ) ≤ 8194*R := by unfold width; push_cast; linarith
  have hreg : (regs H X:ℝ) ≤ 32776*R^2 := by
    unfold regs
    push_cast
    calc _ ≤ 1+(7+4*(8192*R))*R := by gcongr
         _ ≤ _ := by nlinarith
  have hunit : NatExpr.unitCost H (width H X) ≤ 36*(width H X)^2 := by
    have ha : Nat.clog 2 H ≤ H :=
      (Nat.clog_le_iff_le_pow one_lt_two).mpr Nat.lt_two_pow_self.le
    have hword : sramWordWidth (width H X) = width H X := by
      unfold sramWordWidth width; omega
    have had : sramAddrWidth H ≤ width H X := by unfold sramAddrWidth width; omega
    unfold NatExpr.unitCost sramAluCost sramMemOpCost sramMulCost
    rw [hword]
    have hw : 1 ≤ width H X := by unfold width; omega
    nlinarith
  have hnat := hbits.trans (Nat.mul_le_mul_left _ hunit)
  calc
    _ ≤ (regs H X:ℝ) * (36*(width H X:ℝ)^2) := by exact_mod_cast hnat
    _ ≤ 32776*R^2 * (36*(8194*R)^2) := by gcongr
    _ = (32776*36*8194^2)*R^4 := by ring
    _ ≤ R * R^4 := by gcongr; linarith
    _ = R^5 := by ring
    _ ≤ _ := pow_le_pow_right₀ h1 (by decide)

end WUP.GeneralTomography




