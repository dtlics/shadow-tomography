import WUP.PauliTomography.UniformNatCompiler
import WUP.PauliTomography.UniformAssignments

/-! Sequential assignment compilation. Each right-hand side sees the preceding stores. -/
namespace WUP.PauliTomography.NatProgram
open WUP.Foundations

def compile (R N W : ℕ) : NatProgram → SRamProg (R+1) N W
  | [] => .nop
  | (j,e) :: p => .seq (e.store R N W j) (compile R N W p)

theorem compile_spec {R N W H : ℕ} (p : NatProgram) (m : ℕ → ℕ) (cs : ℕ → Bool)
    (st : SRamState (R+1) N W) (hx : ∀ k, k < N → (st.readMemNat k).val = m k)
    (hf : Fits N H p m) (hr : cost p ≤ R) (hn : N < 2^W) (hh : H < 2^W) :
    ∀ k, k < N → ((sramFinalState (compile R N W p) cs st).readMemNat k).val = run p m k := by
  induction p generalizing m st with
  | nil => exact hx
  | cons a p ih =>
    obtain ⟨j,e⟩ := a
    rw [cost] at hr
    rw [Fits] at hf
    obtain ⟨hj,hs,hp,ht⟩ := hf
    let st' := sramFinalState (e.store R N W j) cs st
    have hu : ∀ k, k < N → (st'.readMemNat k).val = Function.update m j (e.eval m) k := by
      intro k hk
      rw [Function.update_apply]
      exact e.store_spec m cs st hx j (by omega) hs hj (hp.trans_lt hh) hn k hk
    exact ih _ st' hu ht (by omega)

theorem compile_cost (p : NatProgram) (R N W : ℕ) :
    sramMaxCoins (compile R N W p) = 0 ∧
    sramWorstBitOps (compile R N W p) ≤ cost p * NatExpr.unitCost N W := by
  induction p with
  | nil => simp [compile, cost, sramMaxCoins, sramWorstBitOps]
  | cons a p ih =>
    obtain ⟨j,e⟩ := a
    have hc := e.store_cost R N W j
    simp only [compile, cost, sramMaxCoins, sramWorstBitOps, hc.1, ih.1, Nat.add_mul]
    exact ⟨trivial, Nat.add_le_add (by simpa only [Nat.add_mul] using hc.2) ih.2⟩

theorem compile_nodes (p : NatProgram) (R N W : ℕ) :
    NatExpr.syntaxNodes (compile R N W p) ≤ 7 * cost p + 1 := by
  induction p with
  | nil => simp [compile, cost, NatExpr.syntaxNodes]
  | cons a p ih =>
    obtain ⟨j,e⟩ := a
    have hc := (e.compile_resources R N W 0).2.2
    simp only [compile, cost, NatExpr.store, NatExpr.syntaxNodes]
    omega

theorem compile_bitOps (p : NatProgram) (R N W : ℕ) (cs : ℕ → Bool)
    (st : SRamState (R+1) N W) :
    sramBitOps (compile R N W p) cs st ≤ cost p * (40 * (sramAddrWidth N + W + 1)^2) :=
  (sramBitOps_le_worst _ cs st).trans
    ((compile_cost p R N W).2.trans (Nat.mul_le_mul_left _ (NatExpr.unitCost_le N W)))



/-- Concrete word width chosen from bounds on the memory index and peak value. -/
def width (N H : ℕ) := Nat.clog 2 (max N H + 1)

theorem width_spec (N H : ℕ) : N < 2^width N H ∧ H < 2^width N H := by
  have h : max N H + 1 ≤ 2^width N H := Nat.le_pow_clog (by norm_num) _
  omega

theorem run_compiled (N H : ℕ) (p : NatProgram) (m : ℕ → ℕ) (cs : ℕ → Bool)
    (st : SRamState (cost p + 1) N (width N H))
    (hx : ∀ k, k < N → (st.readMemNat k).val = m k) (hf : Fits N H p m) :
    let pr := compile (cost p) N (width N H) p
    (∀ k, k < N → ((sramFinalState pr cs st).readMemNat k).val = run p m k) ∧
    sramMaxCoins pr = 0 ∧ NatExpr.syntaxNodes pr ≤ 7 * cost p + 1 ∧
    sramBitOps pr cs st ≤ cost p * (40 * (sramAddrWidth N + width N H + 1)^2) :=
  ⟨compile_spec p m cs st hx hf le_rfl (width_spec N H).1 (width_spec N H).2,
   (compile_cost p _ _ _).1, compile_nodes p _ _ _, compile_bitOps p _ _ _ cs st⟩

end WUP.PauliTomography.NatProgram
