import WUP.PauliTomography.UniformRetryBranch
import WUP.PauliTomography.UniformNatCompiler

/-! # Bounded SRAM implementation of retry gates -/
namespace WUP.PauliTomography.UniformRetry
open WUP.Foundations
variable {M : ℕ}

def branchWidth (M : ℕ) := M*(M+1) + 2*M + 3

def gate (M : ℕ) (e : NatExpr) :=
  e.compile (gateBudget M) (2*M) (branchWidth M) 0

def execute (M : ℕ) (mem : ℕ → ℕ) (e : NatExpr) : ℕ :=
  let st := sramInitState (gateBudget M+1) (2*M) (branchWidth M)
    (fun i => sramWrap (branchWidth M) (mem i.val))
  ((sramFinalState (gate M e) (fun _ => false) st).regs (NatExpr.slot (gateBudget M) 0)).val

theorem gate_cost {e : NatExpr} (hs : e.size ≤ gateBudget M) :
    sramMaxCoins (gate M e) = 0 ∧
    sramWorstBitOps (gate M e) ≤ gateBudget M * (40*(sramAddrWidth (2*M) + branchWidth M + 1)^2) := by
  obtain ⟨hc,hb⟩ := e.compile_cost (gateBudget M) (2*M) (branchWidth M) 0
  exact ⟨hc,hb.trans (Nat.mul_le_mul hs (NatExpr.unitCost_le _ _))⟩

theorem execute_eq {mem : ℕ → ℕ} {e : NatExpr}
    (hm : ∀ j, mem j ≤ 1) (hs : e.span ≤ 2*M) (hz : e.size ≤ gateBudget M)
    (hp : e.peak mem ≤ M*(M+1)+1) :
    execute M mem e = e.eval mem := by
  let st := sramInitState (gateBudget M+1) (2*M) (branchWidth M)
    (fun i => sramWrap (branchWidth M) (mem i.val))
  have hW : branchWidth M < 2^branchWidth M := Nat.lt_two_pow_self
  unfold branchWidth at *
  refine (e.compile_bounded mem (fun _ => false) st ?_ 0 (by omega)
    (by omega) (by omega) (by omega)).2.2.1
  intro j hj
  have hj' : j < 2*M := by omega
  have hm' : mem j < 2^branchWidth M := by unfold branchWidth; have := hm j; omega
  simp [st,sramInitState,SRamState.readMemNat,show 0 < 2*M by omega,Nat.mod_eq_of_lt hj',
    Nat.mod_eq_of_lt hm']

/-- First row of M bits is the incoming active set. The second is the result
in the enumeration of compact transition coordinates, with unused bits zero. -/
def packet (S : Finset (Fin M)) {l : ℕ} (f : Fin l → Bool) (j : ℕ) :=
  if h : j < M then (if (⟨j,h⟩ : Fin M) ∈ S then 1 else 0)
  else if g : j-M < l then (f ⟨j-M,g⟩).toNat else 0

theorem packet_le (S : Finset (Fin M)) {l : ℕ} (f : Fin l → Bool) (j : ℕ) :
    packet S f j ≤ 1 := by
  unfold packet; split_ifs <;> first | omega | exact Bool.toNat_le _

def left (i : Fin M) := i.val
def right (i : Fin M) := M+i.val

theorem packet_left (S : Finset (Fin M)) {l : ℕ} (f : Fin l → Bool) :
    Mask (packet S f) left S := by
  intro i
  by_cases hi : i ∈ S <;> simp [packet,left,i.isLt,hi]

theorem packet_right (S : Finset (Fin M)) {l : ℕ} (f : Fin l → Bool) :
    Compact (packet S f) (right (M:=M)) f := by
  refine ⟨fun j => packet_le _ _ _,?_⟩
  intro j h
  simp [packet,right,h]

def runPass (S : Finset (Fin M)) (f : Fin S.card → Bool) (i : Fin M) :=
  execute M (packet S f) (pass left right i)

def runMiss (S : Finset (Fin M)) (f : Fin S.card → Bool) (i : Fin M) :=
  execute M (packet S f) (miss left right i)

theorem runPass_spec (S : Finset (Fin M)) (f : Fin S.card → Bool) (i : Fin M) :
    runPass S f i = (if i ∈ passed (S:=S) f then 1 else 0) ∧
    runMiss S f i = (if i ∈ S \ passed (S:=S) f then 1 else 0) := by
  have ha := packet_left S f
  have hb := packet_right S f
  obtain ⟨p,q,r,s,t,u⟩ := pass_bounds ha hb (N:=2*M)
    (by intro j; unfold left; omega) (by intro j; unfold right; omega) i
  have h := pass_spec ha hb i
  exact ⟨(execute_eq (packet_le S f) p r t).trans h.1,
    (execute_eq (packet_le S f) q s u).trans h.2⟩

def runActive (S : Finset (Fin M)) :=
  execute M (packet S (fun _ : Fin M => false)) (before (left (M:=M)) M)

theorem runActive_eq (S : Finset (Fin M)) : runActive S = S.card := by
  let f := fun _ : Fin M => false
  have ha := packet_left S f
  obtain ⟨hs,hz,hp⟩ := before_bounds (N:=2*M) (by intro j; unfold left; omega) ha M
  exact (execute_eq (packet_le S f) hs (by unfold gateBudget; nlinarith)
    (by nlinarith)).trans (before_all ha)

def runIncluded (S T : Finset (Fin M)) :=
  execute M (packet S (fun i : Fin M => decide (i ∈ T)))
    (scan fun i : Fin M => .sub (.load (left i)) (.load (right i)))

theorem runIncluded_eq (S T : Finset (Fin M)) :
    runIncluded S T = 0 ↔ S ⊆ T := by
  let f := fun i : Fin M => decide (i ∈ T)
  let mem := packet S f
  let x : Fin M → NatExpr := fun i => .sub (.load (left i)) (.load (right i))
  have hs : ∀ i, (x i).span ≤ 2*M ∧ (x i).size ≤ 3 ∧ (x i).peak mem ≤ 1 := by
    intro i
    have h := packet_le S f (left i)
    have g := packet_le S f (right i)
    simp only [x,mem,NatExpr.span,NatExpr.size,NatExpr.peak,NatExpr.eval]
    unfold left right at *; omega
  obtain ⟨p,q,r⟩ := scan_bounds x mem hs
  change execute M mem (scan x) = 0 ↔ _
  rw [execute_eq (packet_le S f) p (by unfold gateBudget; nlinarith) (by nlinarith),scan_eval,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  have he : ∀ i, (x i).eval mem = 0 ↔ (i ∈ S → i ∈ T) := by
    intro i
    have h := packet_left S f i
    have g := (packet_right S f).2 i i.isLt
    by_cases hi : i ∈ S <;> by_cases hj : i ∈ T <;>
      simp only [x,mem,NatExpr.eval,h,g,f,Fin.eta] <;> simp [hi,hj]
  simp only [Finset.mem_univ,true_implies]
  exact ⟨fun h i => (he i).mp (h i),fun h i => (he i).mpr (fun hi => h hi)⟩

def selectFlags (S : Finset (Fin M)) (f : Fin S.card → Bool) (j : Fin S.card) : Bool :=
  decide (runPass S f (S.pauliActiveOrder.symm j).val = 1)

theorem selectFlags_eq (S : Finset (Fin M)) (f : Fin S.card → Bool) :
    selectFlags S f = f := by
  funext j
  let i := S.pauliActiveOrder.symm j
  unfold selectFlags
  rw [(runPass_spec S f _).1]
  have he : S.pauliActiveOrder ⟨i.val,i.property⟩ = j := S.pauliActiveOrder.apply_symm_apply j
  change decide ((if i.val ∈ passed (S:=S) f then 1 else 0) = 1) = f j
  cases h : f j <;> simp [passed, i.property, he,h]

def checkActive (S : Finset (Fin M)) : Decidable S.Nonempty :=
  decidable_of_iff (0 < runActive S) (by rw [runActive_eq,Finset.card_pos])

def checkIncluded (S T : Finset (Fin M)) : Decidable (S ⊆ T) :=
  decidable_of_iff (runIncluded S T = 0) (runIncluded_eq S T)

theorem checkActive_eq (S : Finset (Fin M)) :
    checkActive S = inferInstanceAs (Decidable S.Nonempty) := Subsingleton.elim _ _

theorem checkIncluded_eq (S T : Finset (Fin M)) :
    checkIncluded S T = inferInstanceAs (Decidable (S ⊆ T)) := Subsingleton.elim _ _

end WUP.PauliTomography.UniformRetry
