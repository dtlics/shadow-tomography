import WUP.PauliTomography.UniformWordDecode
import WUP.PauliTomography.UniformMedian
import WUP.PauliTomography.UniformSignVote

/-! Direct measurements store the number of positive outcomes doubled.
Subtracting K at decode gives the signed tally, including ties. -/
namespace WUP.PauliTomography.UniformDirect
open WUP.Foundations WUP.InfoGain UniformPilot
open AdaptiveBatchProtocol

variable {n L K : ℕ}

def positives (K : ℕ) : NatExpr :=
  total fun i : Fin K => .eq (.load i.val) (.const 0)

def tally (K : ℕ) : NatExpr := .mul (.const 2) (positives K)

def width (K : ℕ) := 2*K+2
def regs (K : ℕ) := 3+4*K

def machine (K : ℕ) : SRamProg (regs K+1) K (width K) :=
  (tally K).compile (regs K) K (width K) 0

lemma tally_size (K : ℕ) : (tally K).size ≤ regs K := by
  have h := total_size (k := 3)
    (fun i : Fin K => NatExpr.eq (.load i.val) (.const 0)) (fun _ => le_rfl)
  simp only [tally, NatExpr.size, regs, positives]
  omega

theorem machine_cost (K : ℕ) :
    sramMaxCoins (machine K) = 0 ∧
    sramWorstBitOps (machine K) ≤ regs K * NatExpr.unitCost K (width K) ∧
    NatExpr.syntaxNodes (machine K) ≤ 7 * regs K := by
  obtain ⟨h,h',h''⟩ := NatExpr.compile_resources (tally K) (regs K) K (width K) 0
  exact ⟨h,h'.trans (Nat.mul_le_mul_right _ (tally_size K)),
    h''.trans (Nat.mul_le_mul_left _ (tally_size K))⟩

def input (x : Fin K → Qubit) : SRamState (regs K+1) K (width K) :=
  sramInitState _ _ _ fun j => sramWrap _ (x j).val

def word (x : Fin K → Qubit) :=
  ((execSRam (machine K) (fun _ => false) (input x)).1.regs (NatExpr.slot _ 0)).val

theorem word_spec (x : Fin K → Qubit) :
    word x = 2 * ∑ i, if x i = 0 then 1 else 0 := by
  let m := fun j => ((input x).readMemNat j).val
  have hW := Nat.lt_two_pow_self (n := width K)
  have hw : 2*K+2 < 2^(width K) := hW
  have hm (i : Fin K) : m i.val = (x i).val := by
    have hK : 0 < K := Nat.zero_lt_of_lt i.isLt
    simp only [m,input,sramInitState,SRamState.readMemNat,dite_eq_left hK,
      Nat.mod_eq_of_lt i.isLt, Fin.eta]
    exact sramWrap_val_of_lt (by have : (x i).val < 2 := (x i).isLt; omega)
  have hb : (positives K).peak m ≤ K*1 ∧ (positives K).span ≤ K := by
    apply total_bound
    intro i
    simp only [NatExpr.peak, NatExpr.span, NatExpr.eval, hm]
    have : (x i).val < 2 := (x i).isLt
    split <;> omega
  have hev := (positives K).eval_le_peak m
  have hs : (tally K).span < 2^(width K) := by
    simp only [tally,NatExpr.span]; omega
  have hp : (tally K).peak m < 2^(width K) := by
    simp only [tally,NatExpr.peak,NatExpr.eval]; omega
  have h := (NatExpr.compile_spec (tally K) m (fun _ => false) (input x)
    (fun _ => rfl) 0 (by simpa using tally_size K) (by unfold width; omega) hs hp).2.2.1
  refine h.trans ?_
  simp [tally,positives,total_eval,NatExpr.eval,hm]

theorem word_bound (x : Fin K → Qubit) : word x ≤ 2*K := by
  rw [word_spec]
  apply Nat.mul_le_mul_left
  simpa using (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => show (if x i = 0 then 1 else 0) ≤ (1:ℕ) by split <;> omega))

theorem signed_tally (x : Fin K → Qubit) :
    (word x : ℝ) - K = ∑ i, if x i = 0 then (1:ℝ) else -1 := by
  rw [word_spec]
  have he (i : Fin K) :
      (if x i = 0 then (1:ℝ) else -1) = 2 * ((if x i = 0 then 1 else 0 : ℕ) : ℝ) - 1 := by
    split <;> norm_num
  simp_rw [he,Finset.sum_sub_distrib,← Finset.mul_sum]
  simp

noncomputable def direct (labels : Fin L → PauliString n) (K : ℕ) :
    AdaptiveBatchProtocol (QubitVec n) (Fin L → ℕ) 2 :=
  protoMap (fun res : Fin L → Fin K → Qubit => fun i => word (res i))
    (protoSeq L fun l => protoRepeat K (pauliDirectStep (labels l)))

theorem direct_bound (labels : Fin L → PauliString n) (K : ℕ)
    (τ : (direct labels K).Transcript) (i : Fin L) : transcriptOut τ i ≤ 2*K := by
  unfold direct at τ ⊢
  rw [protoMap_transcriptOut]
  exact word_bound _

theorem direct_eq (labels : Fin L → PauliString n) (K : ℕ) (_h : 0 < K) :
    protoMap (UniformPublic.decodeWords K) (direct labels K) =
    protoMap (fun res : Fin L → Fin K → Qubit => fun l =>
      (K : ℝ)⁻¹ * ∑ s' : Fin K, if res l s' = 0 then (1 : ℝ) else -1)
      (protoSeq L fun l => protoRepeat K (pauliDirectStep (labels l))) := by
  unfold direct protoMap
  rw [UniformMedian.assoc]
  congr 1
  funext res
  simp only [protoBind]
  congr 1
  funext i
  simp only [UniformPublic.decodeWords, min_eq_left (word_bound _), signed_tally,
    div_eq_inv_mul]

end WUP.PauliTomography.UniformDirect

