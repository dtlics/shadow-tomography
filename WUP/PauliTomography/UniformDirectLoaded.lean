import WUP.PauliTomography.UniformDirectShot
import WUP.PauliTomography.UniformPublicRun

/-! Link SRam basis dispatch, parity and tally to canonical preprocessing. -/
noncomputable section
namespace WUP.PauliTomography.UniformDirect
open WUP.Foundations WUP.InfoGain WUP.GeneralTomography
open scoped HermitianMat

variable {n M L K E F : ℕ}

def measureDigits (d : Fin n → ℕ) : POVM Qubit (QubitVec n) where
  mats b := ∑ x ∈ Finset.univ.filter (fun x => outcome d x = b),
    (directUnitaryPOVM (evalCliffordTWord (emit d)) (evalCliffordTWord_mem_unitary _)
      (stdBasisPOVM (QubitVec n))).mats x
  nonneg b := Finset.sum_nonneg fun x _ => (directUnitaryPOVM _ _ _).nonneg x
  normalized := by
    rw [Fin.sum_univ_two]
    have hd : Disjoint (Finset.univ.filter fun x => outcome d x = 0)
        (Finset.univ.filter fun x => outcome d x = 1) := by
      rw [Finset.disjoint_filter]
      intro x _ h0 h1
      rw [h0] at h1
      exact absurd h1 (by decide)
    have hu : (Finset.univ.filter fun x => outcome d x = 0) ∪
        (Finset.univ.filter fun x => outcome d x = 1) = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      generalize outcome d x = b
      fin_cases b <;> simp
    rw [← Finset.sum_union hd, hu]
    exact (directUnitaryPOVM _ _ _).normalized

theorem measureDigits_eq (P : PauliString n) :
    measureDigits (fun i => pauliDigit (P i)) = pauliPOVM P := by
  rw [← directPauliCliffordTPOVM_eq_pauliPOVM]
  have hmat (A B : POVM Qubit (QubitVec n)) (he : A.mats = B.mats) : A = B := by
    cases A; cases B; congr
  apply hmat
  funext b
  simp only [measureDigits, directPauliCliffordTPOVM, outcome_eq, emit_eq]

def loaded (n M L K : ℕ) (m : ℕ → ℕ) :
    AdaptiveBatchProtocol (QubitVec n) (Fin L → ℕ) 2 :=
  protoMap (fun res : Fin L → Fin K → Qubit => fun i => word (res i))
    (protoSeq L fun l => protoRepeat K (singleCopyStep
      (measureDigits (n := n) fun j => m (M*n+1+M+(l.val*n+j.val)))))

theorem loaded_eq {P : Fin M → PauliString n} {m : ℕ → ℕ}
    (h : UniformPublic.Unique P m) (K : ℕ) :
    loaded n M (UniformPublic.labelSet P).card K m = direct (UniformPublic.labels P) K := by
  have hv (l : Fin (UniformPublic.labelSet P).card) :
      measureDigits (n := n) (fun j => m (M*n+1+M+(l.val*n+j.val))) =
        pauliPOVM (UniformPublic.labels P l) := by
    simp_rw [h.label l]
    exact measureDigits_eq _
  simp only [loaded,direct,pauliDirectStep,hv]

open UniformPublic in
theorem loaded_run {P : Fin M → PauliString n} {m : ℕ → ℕ}
    (synth : UniformFiniteSynth1)
    (h : Ready P E F (Nat.ceil pauliLambda) m)
    (hsmall : (Schedule.ofInput P E F).M ≤ (2^(Schedule.ofInput P E F).a)^2) :
    let L := m (M*n)
    let K := m (schedAt n M + 21)
    let p := loaded n M L K m
    runFromMemory synth n M m =
      protoMap (route n M L m) (protoMap (decodeWords K) p) ∧
    ResetTreeCert p (L*(K*1)) (L*(K*(3*n))) (2*n) (L*(K*(1+n))) ∧
    ∀ τ : p.Transcript, ∀ i, AdaptiveBatchProtocol.transcriptOut τ i ≤ 2*K := by
  dsimp only
  rw [h.count, loaded_eq h.toUnique,route_eq h.toUnique]
  refine ⟨?_,direct_cert _ _, direct_bound _ _⟩
  let p := Schedule.ofInput P E F
  have hk : m (schedAt n M + 21) = Schedule.direct p.a p.J := h.values 21
  rw [hk,direct_eq _ _ (show 0 < Schedule.direct p.a p.J from le_max_left 1 _),
    runFromMemory_rows synth h]
  dsimp only [runOnRows]
  rw [ite_eq_left hsmall,ite_eq_left (rfl : 1 = (1:ℕ))]
  unfold protoMap
  rw [UniformMedian.assoc]
  rfl

end WUP.PauliTomography.UniformDirect

