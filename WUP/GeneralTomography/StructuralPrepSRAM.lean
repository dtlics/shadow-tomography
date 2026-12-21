import WUP.GeneralTomography.StructuralPrepTaylor
import WUP.PauliTomography.UniformNatCompiler

namespace WUP.GeneralTomography
open WUP.Foundations WUP.BlockEncoding WUP.PauliTomography
set_option maxHeartbeats 1600000

def PrepTable.compile (R M W : ℕ) : PrepTable → SRamProg (R+1) M W
  | .sweep base len expr => prepStorePass (fun j => (expr j).store R M W (base+j)) len
  | .seq x y => .seq (compile R M W x) (compile R M W y)

variable {R M W : ℕ}

theorem PrepTable.Runs.compile_spec {p : PrepTable} {mem out : ℕ → ℕ}
    (h : PrepTable.Runs R M W p mem out) (hM : M < 2^W)
    (cs : ℕ → Bool) (st : SRamState (R+1) M W) (hx : PrepMem st mem) :
    PrepMem (sramFinalState (p.compile R M W) cs st) out := by
  induction h generalizing st with
  | sweep base len expr mem row hfit he =>
    rw [PrepTable.compile]
    apply prepStorePass_spec _ _ _ _ _ _ _ hx
    intro j hj t ht k hk
    obtain ⟨hi,hs,hp,hv⟩ := he j hj
    rw [(expr j).store_spec _ cs t ht _ hi hs (by omega) hp hM k hk, hv]
  | seq h₁ h₂ ih₁ ih₂ =>
    rw [PrepTable.compile]
    exact ih₂ _ (ih₁ st hx)

theorem PrepTable.Runs.compile_cost {p : PrepTable} {mem out : ℕ → ℕ}
    (h : PrepTable.Runs R M W p mem out) :
    sramMaxCoins (p.compile R M W) = 0 ∧
    sramWorstBitOps (p.compile R M W) ≤ p.cells * ((R+1)*NatExpr.unitCost M W) := by
  induction h with
  | sweep base len expr mem row hfit he =>
    rw [PrepTable.compile, PrepTable.cells]
    apply prepStorePass_cost
    intro j hj
    obtain ⟨hc,hb⟩ := (expr j).store_cost R M W (base+j)
    exact ⟨hc,hb.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ (he j hj).1))⟩
  | seq h₁ h₂ ih₁ ih₂ =>
    rw [PrepTable.compile, PrepTable.cells, sramMaxCoins, sramWorstBitOps,
      ih₁.1, ih₂.1, Nat.add_mul]
    exact ⟨rfl, Nat.add_le_add ih₁.2 ih₂.2⟩

/-- Integer Fejér weights by two linear passes per convolution and one square pass. -/
theorem sramFejerWeights_spec (m c q : ℕ)
    (hfit : 2*2^q+1 ≤ M) (hw : 2*c*q < W) (hM : M < 2^W)
    (cs : ℕ → Bool) (st : SRamState 4 M W) :
    let prog := (fejerWeightTable m c (2^q)).compile 3 M W
    let out := sramFinalState prog cs st
    sramMaxCoins prog = 0 ∧
    sramWorstBitOps prog ≤ (2^q + c*(2*2^q+1) + 2^q) * (4*NatExpr.unitCost M W) ∧
    ∀ v, (out.readMemNat (qubitVecToNat v)).val = fejerPrepWeight m c q v := by
  intro prog out
  obtain ⟨mem,hrun,hget⟩ := fejerWeightTable_runs m c q
    (fun i => (st.readMemNat i).val) (le_refl 3) hfit hw
  obtain ⟨hcoin,hcost⟩ := hrun.compile_cost
  rw [fejerWeightTable_cells] at hcost
  have hv := hrun.compile_spec hM cs st (fun _ _ => rfl)
  refine ⟨hcoin,hcost,fun v => ?_⟩
  have := qubitVecToNat_lt v
  exact (hv _ (by omega : qubitVecToNat v < M)).trans (hget v)

/-- The Taylor program is independent of the input numerator and denominator. Cells
0 and 1 hold those parameters, and the output table starts at cell 2. -/
theorem sramTaylorWeights_spec {m b : ℕ}
    (hfit : 2 + 2^h7QLen m ≤ M) (hb : 0 < b) (hm : m+2 < 2^b)
    (hw : b*taylorPrepRegs m ≤ W) (hM : M < 2^W)
    (cs : ℕ → Bool) (st : SRamState (taylorPrepRegs m+1) M W)
    (hu : (st.readMemNat 0).val < 2^b) (hv : (st.readMemNat 1).val < 2^b) :
    let num := (st.readMemNat 0).val
    let den := (st.readMemNat 1).val
    let prog := (taylorWeightTable m).compile (taylorPrepRegs m) M W
    let out := sramFinalState prog cs st
    sramMaxCoins prog = 0 ∧
    sramWorstBitOps prog ≤ 2^h7QLen m * ((taylorPrepRegs m+1)*NatExpr.unitCost M W) ∧
    ∀ v, (out.readMemNat (2+qubitVecToNat v)).val = taylorPrepWeight m num den v := by
  intro num den prog out
  obtain ⟨mem,hrun,hget⟩ := taylorWeightTable_runs m (fun i => (st.readMemNat i).val)
    (le_refl _) hfit hb hm hu hv hw
  obtain ⟨hcoin,hcost⟩ := hrun.compile_cost
  have hv' := hrun.compile_spec hM cs st (fun _ _ => rfl)
  refine ⟨hcoin,hcost,fun v => ?_⟩
  have := qubitVecToNat_lt v
  exact (hv' _ (by omega : 2 + qubitVecToNat v < M)).trans (hget v)

end WUP.GeneralTomography
