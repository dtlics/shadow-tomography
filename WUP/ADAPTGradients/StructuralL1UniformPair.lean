import WUP.ADAPTGradients.StructuralL1UniformSpec
import WUP.PauliTomography.UniformMainController

/-! Transfer the selected public Pauli algorithm to the gradient cost model.
The output conversion stores one row of the already amplified estimates.
The reset compiler bounds executed work on every path. Its static tree
description is outside this resource measure. -/
namespace WUP.ADAPTGradients.L1
open WUP.Foundations WUP.InfoGain WUP.GeneralTomography WUP.PauliTomography
open WUP.PauliTomography.UniformPublic
open AdaptiveBatchProtocol
noncomputable section
set_option maxHeartbeats 2000000

private lemma ampRatio {M n k den : ℕ} (hd : 0 < den)
    (Q : AdaptiveBatchProtocol (QubitVec n) (Fin M → ℕ) 2)
    (τ : (UniformMedian.amplified k den Q).Transcript) (i : Fin M) :
    ∃ z : ℤ, z.natAbs ≤ den ∧ transcriptOut τ i = (z : ℝ) / den := by
  unfold UniformMedian.amplified at τ ⊢
  obtain ⟨t,ht⟩ := protoMap_transcriptOut_exists _ _ τ
  let rows := transcriptOut t
  rw [ht]
  change ∃ z : ℤ, z.natAbs ≤ den ∧ rowDecode den (UniformMedian.aggregate den rows i) = (z : ℝ) / den
  rw [UniformMedian.correct hd]
  let xs := fun j : Fin (2*k+1) => UniformMedian.decode den (rows j) i
  have hr : ∃ j, realMedian xs = xs j := by
    have hl : k < ((List.ofFn xs).mergeSort (fun a b => decide (a ≤ b))).length := by
      rw [List.length_mergeSort, List.length_ofFn]; omega
    unfold realMedian
    rw [List.getD_eq_getElem _ _ hl]
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp
      ((List.mergeSort_perm (List.ofFn xs) _).subset (List.getElem_mem hl))
    exact ⟨j,hj.symm⟩
  obtain ⟨j,hj⟩ := hr
  change ∃ z : ℤ, z.natAbs ≤ den ∧ realMedian xs = (z:ℝ) / den
  rw [hj]
  let c := min (rows j i) (2*den)
  have hc : c ≤ 2*den := min_le_right _ _
  refine ⟨(c:ℤ) - den, by omega, ?_⟩
  push_cast
  rfl

private theorem rowWork (M G D den : ℕ) :
    let N := D+M
    let W := N+2*den+1
    G + detRowBits M D N W + W ≤ 30 * (G + W)^2 := by
  intro N W
  have hw : sramWordWidth W = W := max_eq_right (by unfold W; omega)
  have hc : Nat.clog 2 N ≤ N := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hm : sramMemOpCost N W ≤ 2*W := by
    rw [sramMemOpCost,hw,sramAddrWidth]
    unfold W; omega
  have hu : resetTreeUnit N W ≤ 10*W := by
    unfold resetTreeUnit resetReadCost sramAluCost
    rw [hw]; unfold W at *; omega
  have h1 : 1 ≤ W := by unfold W; omega
  have hM : M ≤ W := by unfold W N; omega
  have hD : D ≤ W := by unfold W N; omega
  unfold detRowBits
  calc
    _ ≤ G + (W*(9*(2*W)) + W*(10*W)) + W := by gcongr
    _ ≤ 30*(G+W)^2 := by nlinarith

private theorem pairWork {M n b G D den : ℕ} {A ε δ : ℝ} {d : ℕ}
    (hA : 0 < A) (he : 0 < ε) (hb : (b : ℝ) ≤ 12 * paperLog (1/δ))
    (hw : ((G+D+den : ℕ) : ℝ) ≤ A * ((n:ℝ) + (M:ℝ) + 2*ε⁻¹)^d) :
    let N := b*D+M
    let W := N+2*den+1
    ((b*G + detRowBits M (b*D) N W + W : ℕ):ℝ) ≤
      (30 * (14*A*2^d+2)^2) * ((n:ℝ) + (M:ℝ) + ε⁻¹ + paperLog (1/δ)) ^ ((d+1)*2) := by
  intro N W
  let X := (n:ℝ) + M + ε⁻¹ + paperLog (1/δ)
  have hl := paperLog_ge_one (1/δ)
  have hx : paperLog (1/δ) ≤ X := le_add_of_nonneg_left (by positivity)
  have h1 := hl.trans hx
  have hM : (M:ℝ) ≤ X := by
    unfold X; linarith [inv_pos.mpr he,Nat.cast_nonneg (α := ℝ) n]
  have hy : (n:ℝ) + M + 2*ε⁻¹ ≤ 2*X := by
    unfold X; linarith [Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) M]
  have ht : (↑(b*G + W) : ℝ) ≤ (14*A*2^d+2)*X^(d+1) := by
    have hm : ((b:ℝ)+2) * ((G+D+den : ℕ):ℝ) ≤ (14*X)*(A*(2*X)^d) :=
      mul_le_mul (by linarith) (hw.trans (by gcongr)) (by positivity) (by linarith)
    have hX : X ≤ X^(d+1) := by
      simpa using pow_le_pow_right₀ h1 (show 1 ≤ d+1 by omega)
    unfold W N
    push_cast at hm ⊢
    rw [mul_pow] at hm
    rw [pow_succ] at hX ⊢
    nlinarith [Nat.cast_nonneg (α := ℝ) G,Nat.cast_nonneg (α := ℝ) D,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) b) (Nat.cast_nonneg (α := ℝ) den)]
  refine (Nat.cast_le.mpr (rowWork M (b*G) (b*D) den)).trans ?_
  rw [Nat.cast_mul,Nat.cast_pow,pow_mul]
  norm_num only [Nat.cast_ofNat]
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht 2) (by norm_num)

/-- The denominator and the full output law are tied to the packed-list
algorithm. The witness is a realized reset procedure reading a single
output row. No approximation slack is introduced by this transport. -/
def UniformPairSource {n M : ℕ} (L : Fin M → PauliString n) (ε δ : ℝ) (D : ℕ)
    (q : CostedBatchProtocol (QubitVec n) (Fin M → ℝ) 2) : Prop :=
  D = wordDen n M (memory L (bitsFor ε) (bitsFor δ)) ∧
  ∃ (N W base : ℕ) (p : RealizedResetProtocol n 2 8 N W),
    let s := sramInitState 8 N W (fun _ => sramZero W)
    2*D < 2^W ∧ base + M ≤ N ∧ N ≤ 2^W ∧
    q = CostedBatchProtocol.costedMap (readPauliEstimate M base D) 0 0 (p.toCosted s) ∧
    ∀ ρ, ProtoOutTVLe (readPauliEstimate M base D) (p.toAdaptive s)
      (algorithm L (bitsFor ε) (bitsFor δ)) (iidSupply ρ) 0

private lemma exactClip {M n N W base D : ℕ} (hD : 0 < D)
    {P : AdaptiveBatchProtocol (QubitVec n) (SRamState 8 N W) 2}
    {Q : AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) 2}
    {ρ : MState (QubitVec n)}
    (h : ProtoOutTVLe (detReadRow M base (rowDecode D) 0) P Q (iidSupply ρ) 0)
    (hr : ∀ τ : Q.Transcript, ∀ i, ∃ z : ℤ, z.natAbs ≤ D ∧
      transcriptOut τ i = (z : ℝ) / D) :
    ProtoOutTVLe (readPauliEstimate M base D) P Q (iidSupply ρ) 0 := by
  let clip := fun (x : Fin M → ℝ) (i : Fin M) => min (x i) 1
  have hd : 0 < (D:ℝ) := by exact_mod_cast hD
  have hp (s : SRamState 8 N W) :
      clip (detReadRow M base (rowDecode D) 0 s) = readPauliEstimate M base D s := by
    funext i
    simp only [clip,detReadRow,Nat.zero_mul,Nat.add_zero,rowDecode,readPauliEstimate]
    set w := (s.readMemNat (base+i.val)).val
    rcases le_total w (2*D) with hw|hw
    · have hh : (w:ℝ) ≤ 2*D := by exact_mod_cast hw
      rw [min_eq_left hw,min_eq_left ((div_le_iff₀ hd).mpr (by linarith))]
    · have hh : 2*(D:ℝ) ≤ w := by exact_mod_cast hw
      rw [min_eq_right hw,min_eq_right ((le_div_iff₀ hd).mpr (by linarith))]
      push_cast
      rw [eq_div_iff hd.ne']
      ring
  have hq (τ : Q.Transcript) : clip (transcriptOut τ) = transcriptOut τ := by
    funext i
    obtain ⟨z,hz,he⟩ := hr τ i
    change min _ _ = _
    rw [he]
    apply min_eq_left
    rw [div_le_iff₀ hd,one_mul]
    exact_mod_cast (show z ≤ (D:ℤ) by omega)
  intro f hf hf'
  have ht := h (fun x => f (clip x)) (fun _ => hf _) (fun _ => hf' _)
  simpa only [hp,hq] using ht

theorem uniformPair : ∃ (C A : ℝ) (d : ℕ), 0 < C ∧ 0 < A ∧ UniformPairBounds (@UniformPairSource) C A d := by
  obtain ⟨K,A,d,hK,hA,hQ⟩ := UniformPublic.algorithm_spec
  refine ⟨K,30 * (14*A*2^d+2)^2,(d+1)*2,hK,by positivity,?_⟩
  intro n M ε δ _hn hM L hε he hd hd'
  let m := memory L (bitsFor ε) (bitsFor δ)
  let Q := algorithm L (bitsFor ε) (bitsFor δ)
  let b := repeatFromMemory n M m
  let den := wordDen n M m
  obtain ⟨C,G,D,hcert,hc,hb,hden,hg,ha⟩ := hQ hM L ε δ hε he hd hd'
  let N := b*D+M
  let W := N+2*den+1
  have hW : 2*den < 2^W := lt_of_le_of_lt (by unfold W; omega) Nat.lt_two_pow_self
  have hN : N ≤ 2^W := le_trans (by unfold W; omega) Nat.lt_two_pow_self.le
  have hrat : ∀ τ : Q.Transcript, ∀ i, ∃ z : ℤ, z.natAbs ≤ den ∧
      transcriptOut τ i = (z:ℝ) / (den:ℝ) :=
    ampRatio (k := b / 2) hden (runFromMemoryWords uniformFiniteSynth1_of_finiteSK n M m)
  obtain ⟨p,⟨hp,hpg,hpeak,hpb⟩,htv,_⟩ := detRealizeOneRow Q hcert hden hW hrat 0
    (by simp only [Nat.zero_mul,Nat.add_zero]; exact le_refl N) hN
  let st := sramInitState 8 N W (fun _ => sramZero W)
  let f := readPauliEstimate M (b*D) den (N:=N) (W:=W)
  let q := p.toCosted st
  have hw := pairWork (δ := δ) hA hε hb hg
  refine ⟨den, CostedBatchProtocol.costedMap f 0 0 q, ⟨rfl,N,W,b*D,p,hW,le_rfl,hN,rfl,fun ρ => exactClip hden (htv st ρ) hrat⟩, hden, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro τ j
    rw [costedMap_transcriptOut_eq]
    unfold f readPauliEstimate
    set v := min _ (2*den)
    have hv : v ≤ 2*den := min_le_right _ _
    refine ⟨(v : ℤ) - den, by omega, ?_⟩
    push_cast
    rfl
  · intro τ
    rw [costedMap_transcriptOracleCalls_eq]
    exact p.toCosted_transcriptOracleCalls_eq_zero st _
  · intro τ
    rw [costedMap_transcriptPeakQubits_eq]
    exact (p.toCosted_transcriptPeakQubits_le st _).trans hpeak
  · intro τ
    rw [costedMap_transcriptCopies_eq]
    exact (Nat.cast_le.mpr ((p.toCosted_transcriptCopies_le st _).trans hp)).trans hc
  · intro τ
    rw [costedMap_transcriptWork_eq, Nat.add_zero]
    refine (Nat.cast_le.mpr ?_).trans hw
    unfold CostedBatchProtocol.transcriptWork
    rw [p.toCosted_transcriptOracleCalls_eq_zero, Nat.add_zero]
    exact (Nat.add_le_add ((p.toCosted_transcriptGates_le st _).trans hpg)
      ((p.toCosted_transcriptBitOps_le st _).trans hpb)).trans (Nat.le_add_right _ _)
  · have hcl : Nat.clog 2 den ≤ W := Nat.clog_le_of_le_pow (by omega)
    exact (Nat.cast_le.mpr (hcl.trans (Nat.le_add_left _ _))).trans hw
  · intro ρ
    let E := fun x : Fin M → ℝ => ∀ i, |x i - ρ.exp_val (pauliHerm (L i))| ≤ ε
    have hx := htv st ρ (fun x => if E x then (1:ℝ) else 0)
      (fun _ => by split <;> norm_num) (fun _ => by split <;> norm_num)
    rw [← probEvent_eq_expect, ← probEvent_eq_expect, abs_nonpos_iff, sub_eq_zero] at hx
    have h : 1 - δ ≤ probEvent (q.transcriptLaw (iidSupply ρ))
        (fun τ => ∀ i, |f (q.transcriptOut τ) i - ρ.exp_val (pauliHerm (L i))| ≤ ε) := by
      refine (ha ρ).trans (hx.symm.le.trans ?_)
      exact probEvent_mono _ fun τ hτ i => (detClippedEstimate hden L ρ _ i).trans (hτ i)
    rw [← costedMap_transcriptLaw_probEvent f 0] at h
    refine h.trans (probEvent_mono _ ?_)
    intro τ hτ
    rw [costedMap_transcriptOut_eq]
    exact hτ


end
end WUP.ADAPTGradients.L1




