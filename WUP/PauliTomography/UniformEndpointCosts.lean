import WUP.PauliTomography.UniformPublicCost

/-! Median machine footprint and output grid. -/
namespace WUP.PauliTomography.UniformMedian
open WUP.Foundations WUP.InfoGain AdaptiveBatchProtocol

def overhead (k M D : ℕ) :=
  let N := (2*k+1)*M
  let W := width k M D
  nodes k M + M*(2*k+1)^2*(64*sramMemOpCost N W) + (8+N)*W

theorem overhead_bound (k M D : ℕ) :
    let p := machine k M D
    NatExpr.syntaxNodes p + sramWorstBitOps p + (8+(2*k+1)*M)*width k M D ≤
      overhead k M D := by
  obtain ⟨_,h1,h2⟩ := machine_resources k M D
  exact Nat.add_le_add (Nat.add_le_add h1 h2) le_rfl

theorem overhead_poly {ι : Type} {s k M D : ι → ℕ}
    (hk : FitsPoly s k) (hM : FitsPoly s M) (hD : FitsPoly s D) :
    FitsPoly s (fun i => overhead (k i) (M i) (D i)) := by
  have hw : FitsPoly s (fun i => width (k i) (M i) (D i)) := by
    unfold width
    repeat' first | assumption | apply FitsPoly.const | apply FitsPoly.add | apply FitsPoly.mul
  have hn : FitsPoly s (fun i => nodes (k i) (M i)) := by
    unfold nodes
    repeat' first | assumption | apply FitsPoly.const | apply FitsPoly.add | apply FitsPoly.mul
  have h := ((FitsPoly.const s 2).mul hk).add (FitsPoly.const s 1)
  have hc := h.mul hM
  exact (hn.add ((hM.mul (h.pow 2)).mul
    ((FitsPoly.const s 64).mul (hc.mem hw)))).add (((FitsPoly.const s 8).add hc).mul hw)

private lemma attained {k : ℕ} (xs : Fin (2*k+1) → ℝ) :
    ∃ r, realMedian xs = xs r := by
  have hlen : k < ((List.ofFn xs).mergeSort (fun a b => decide (a ≤ b))).length := by
    rw [List.length_mergeSort, List.length_ofFn]; omega
  unfold realMedian
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
  have hmem : ((List.ofFn xs).mergeSort (fun a b => decide (a ≤ b)))[k] ∈ List.ofFn xs :=
    (List.mergeSort_perm (List.ofFn xs) _).subset (List.getElem_mem hlen)
  rcases List.mem_ofFn.mp hmem with ⟨r, hr⟩
  exact ⟨r, hr.symm⟩

theorem output_grid {M D B : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (hD : 0 < D) (k : ℕ) (P : AdaptiveBatchProtocol d (Fin M → ℕ) B)
    (τ : (amplified k D P).Transcript) (i : Fin M) :
    ∃ z : ℤ, z.natAbs ≤ D ∧ transcriptOut τ i = (z:ℝ) / (D:ℝ) := by
  unfold amplified at τ ⊢
  rw [protoMap_transcriptOut]
  generalize transcriptOut (P := protoRepeat (2*k+1) P) _ = rows
  obtain ⟨r,hr⟩ := attained (fun r => decode D (rows r) i)
  refine ⟨((min (rows r i) (2*D) : ℕ) : ℤ) - D,by omega,?_⟩
  rw [correct hD,hr]
  simp [decode]

end WUP.PauliTomography.UniformMedian


