import WUP.PauliTomography.UniformWordDecode
import WUP.PauliTomography.UniformPublicRun
import WUP.PauliTomography.UniformMedian

/-! Re-expand compact answers by indirect SRAM reads. Slot zero stores the
encoded identity. The next L cells are compact estimates, followed by the
M routing words from the public machine. -/
namespace WUP.PauliTomography.UniformPublic
open WUP.Foundations WUP.InfoGain
open AdaptiveBatchProtocol
set_option maxHeartbeats 800000
variable {n M L D : ℕ} {m : ℕ → ℕ} {a : Fin L → ℕ}

def restoreTable (n M L D : ℕ) (m : ℕ → ℕ) (a : Fin L → ℕ) (j : ℕ) :=
  if j = 0 then 2*D else
  if h : 0 < j ∧ j ≤ L then a ⟨j-1,by omega⟩ else
    m (M*n+(1+(j-(L+1))))

def restoreBus (M L D : ℕ) := L+1+M+2*D

def gather (N W j : ℕ) : SRamProg 1 N W :=
  .seq (.instr (.loadConst 0 (sramWrap W j)))
    (.seq (.instr (.loadMem 0 0)) (.instr (.loadMem 0 0)))

theorem gather_cost (N W j : ℕ) :
    sramMaxCoins (gather N W j) = 0 ∧
    sramWorstBitOps (gather N W j) ≤ 6*sramMemOpCost N W := by
  refine ⟨rfl,?_⟩
  simp only [gather,sramWorstBitOps,sramInstrCost,sramAluCost,sramMemOpCost]
  omega

def restore (n M L D : ℕ) (m : ℕ → ℕ) (a : Fin L → ℕ) (i : Fin M) :=
  let N := L+1+M
  let W := restoreBus M L D
  let s := sramInitState 1 N W (fun j => sramWrap W (restoreTable n M L D m a j.val))
  ((sramFinalState (gather N W (L+1+i.val)) (fun _ => false) s).regs 0).val

theorem restore_spec (hcodes : ∀ i : Fin M, m (M*n+(1+i.val)) ≤ L)
    (hD : 0 < D) (ha : ∀ j, a j ≤ 2*D) (i : Fin M) :
    restore n M L D m a i ≤ 2*D ∧
    decodeWords D (restore n M L D m a) i = route n M L m (decodeWords D a) i := by
  let c := m (M*n+(1+i.val))
  have hc : c ≤ L := hcodes i
  let W := restoreBus M L D
  let N := L+1+M
  have hj : L+1+i.val < N := by unfold N; omega
  have hk : c < N := by unfold N; omega
  have hw : W < 2^W := Nat.lt_two_pow_self
  have hn : N < 2^W ∧ 2*D < 2^W := by
    dsimp only [W,N,restoreBus] at hw ⊢; omega
  have hr : restoreTable n M L D m a (L+1+i.val) = c := by
    rw [restoreTable,ite_eq_right (by omega),dite_eq_right (by omega),Nat.add_sub_cancel_left]
  have ht : restoreTable n M L D m a c ≤ 2*D := by
    rw [restoreTable]
    split
    · exact le_rfl
    · rw [dite_eq_left (by omega)]
      exact ha _
  have he : restore n M L D m a i = restoreTable n M L D m a c := by
    have hp : 0 < N := Nat.zero_lt_of_lt hj
    dsimp only [N,W] at hp hj hk hn
    simp only [restore,gather,sramFinalState,execSRam_seq,execSRam_instr,execSRamInstr,
      SRamState.setReg,Function.update_self,SRamState.readMemNat,sramInitState,
      dite_eq_left hp,sramWrap_val_of_lt (hj.trans hn.1),Nat.mod_eq_of_lt hj,hr,
      sramWrap_val_of_lt (hk.trans hn.1),Nat.mod_eq_of_lt hk,sramWrap_val_of_lt (ht.trans_lt hn.2)]
  refine ⟨he.trans_le ht,?_⟩
  rw [decodeWords, he, min_eq_left ht,route]
  by_cases hz : c = 0
  · rw [restoreTable,ite_eq_left hz,dite_eq_right (show ¬ (0 < c ∧ c ≤ L) by omega)]
    have hp : (D:ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  · have h : 0 < c ∧ c ≤ L := by omega
    rw [restoreTable,ite_eq_right hz,dite_eq_left h,dite_eq_left h,decodeWords,min_eq_left (ha _)]

theorem map_restore (p : AdaptiveBatchProtocol (QubitVec n) (Fin L → ℕ) 2)
    (hcodes : ∀ i : Fin M, m (M*n+(1+i.val)) ≤ L)
    (hD : 0 < D) (ha : ∀ τ : p.Transcript, ∀ j, transcriptOut τ j ≤ 2*D) :
    protoMap (decodeWords D) (protoMap (restore n M L D m) p) =
      protoMap (route n M L m) (protoMap (decodeWords D) p) := by
  induction p with
  | halt a =>
    have hh : ∀ j, a j ≤ 2*D := ha PUnit.unit
    exact congrArg AdaptiveBatchProtocol.halt (funext fun i => (restore_spec hcodes hD hh i).2)
  | step k hk l hl Λ next ih =>
    simp only [protoMap,protoBind]
    congr 1
    funext y
    exact ih y (fun τ => ha ⟨y,τ⟩)

end WUP.PauliTomography.UniformPublic
