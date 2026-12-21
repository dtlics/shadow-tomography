import WUP.ADAPTGradients.StructuralSweepIdealClean

open BigOperators Complex Matrix WUP.Foundations WUP.BlockEncoding WUP.GeneralTomography
open WUP.PauliTomography
open scoped Matrix.Norms.L2Operator

namespace WUP.ADAPTGradients
noncomputable section

set_option maxHeartbeats 1200000

private theorem idealPass {R N : ℕ}
    (w : Fin R → List (CliffordTGate N))
    (U : Fin R → Matrix (QubitVec N) (QubitVec N) ℂ)
    (hU : ∀ r, U r ∈ Matrix.unitaryGroup _ ℂ)
    (φ ε : Fin R → ℝ)
    (h : ∀ r, ‖Complex.exp (Complex.I * (φ r:ℂ)) • evalCliffordTWord (w r) - U r‖ ≤ ε r) :
    (List.ofFn U).prod ∈ Matrix.unitaryGroup _ ℂ ∧
    ‖Complex.exp (Complex.I * ((∑ r, φ r : ℝ):ℂ)) • evalCliffordTWord (List.ofFn w).flatten -
      (List.ofFn U).prod‖ ≤ ∑ r, ε r := by
  have aux (L : List (Fin R)) :
      (L.map U).prod ∈ Matrix.unitaryGroup _ ℂ ∧
      ‖Complex.exp (Complex.I * ((L.map φ).sum:ℂ)) • evalCliffordTWord (L.map w).flatten -
        (L.map U).prod‖ ≤ (L.map ε).sum := by
    induction L with
    | nil => exact ⟨one_mem _, by simp [evalCliffordTWord]⟩
    | cons r L ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, List.flatten_cons]
      exact ⟨mul_mem (hU r) ih.1,
        (phase_word_mul_sub_le _ _ _ _ ih.1).trans (add_le_add (h r) ih.2)⟩
  simpa only [List.map_ofFn, Function.comp_def, id_eq, Fin.sum_ofFn] using aux (List.ofFn id)

/-- Errors are charged on each pass. The reverse pass uses the very same
compiled layers, so its global phase cancels the forward phase exactly. -/
theorem idealSweep {R m n a_w : ℕ}
    (G_circ : Fin R → List (CliffordTGate (n + a_w)))
    (G_mat : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hG_u : ∀ r : Fin R, G_mat r ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (A : Fin R → Matrix (QubitVec (n + a_w)) (QubitVec (n + a_w)) ℂ)
    (hA : ∀ r, A r ∈ Matrix.unitaryGroup _ ℂ)
    (hG_impl : ∀ r, LayerMatrixImplements (A r) (G_mat r))
    (φ ε : Fin R → ℝ)
    (herr : ∀ r, ‖Complex.exp (Complex.I * (φ r:ℂ)) • evalCliffordTWord (G_circ r) - A r‖ ≤ ε r)
    (gap : Fin m → Fin R) (Q : Fin m → PauliString n) :
    ∃ U : Matrix (QubitVec (sweepTotalQubits m n a_w)) (QubitVec (sweepTotalQubits m n a_w)) ℂ,
      U ∈ Matrix.unitaryGroup _ ℂ ∧
      (∀ lbl flag data x, U x (sweepPackClean m n a_w lbl flag data) =
        if ∃ (f' : Qubit) (d' : QubitVec n), x = sweepPackClean m n a_w lbl f' d' then
          (sweepExtObs G_mat gap Q (qubitVecEquivFin (Nat.clog 2 m) lbl)).mat
            (Fin.cons (x (sweepFlagWire m n a_w)) (fun q => x (sweepDataEmb m n a_w q)))
            (Fin.cons flag data)
        else 0) ∧
      ‖evalCliffordTWord (singleSweepFlagCircuitWord G_circ gap Q) - U‖ ≤ 2 * ∑ r, ε r := by
  let emb := sweepDataWorkEmb m n a_w
  let w := fun r => WUP.GeneralTomography.embedCliffordTWord emb (G_circ r)
  let B := fun r => liftSubsetMat emb (A r)
  let g := gapInsertWord (a_w := a_w) gap Q
  let y := negYWord (sweepFlagWire m n a_w)
  have hu : ∀ r, B r ∈ Matrix.unitaryGroup _ ℂ := fun r => liftSubsetMat_mem_unitary _ (hA r)
  have he : ∀ r, ‖Complex.exp (Complex.I * (φ r:ℂ)) • evalCliffordTWord (w r) - B r‖ ≤ ε r := by
    intro r
    unfold w B
    rw [WUP.GeneralTomography.evalCliffordTWord_embed, liftSubsetMat_smul, liftSubsetMat_sub]
    exact (liftSubsetMat_l2_opNorm_le emb _).trans (herr r)
  obtain ⟨huR,hR⟩ := idealPass w B hu φ ε he
  let f := fun r => g r ++ w r
  let F := fun r => evalCliffordTWord (g r) * B r
  have hF := idealPass f F (fun r => mul_mem (evalCliffordTWord_mem_unitary _) (hu r)) φ ε
    (fun r => by
      have hh := phase_word_mul_sub_le (U₁ := evalCliffordTWord (g r)) (g r) (w r) 0 (φ r) (hu r)
      simpa [f, F] using hh.trans (add_le_add le_rfl (he r)))
  have huD : (List.ofFn B).prodᴴ ∈ Matrix.unitaryGroup _ ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    exact (Matrix.mem_unitaryGroup_iff').mp huR
  refine ⟨idealSweepMatrix A gap Q, mul_mem (evalCliffordTWord_mem_unitary y) (mul_mem hF.1 huD),
    idealSweepMatrix_clean A hA G_mat hG_u hG_impl gap Q, ?_⟩
  have hD := (phase_word_adjoint_sub_le _ _ _).le.trans hR
  have hY := phase_word_mul_sub_le (U₁ := evalCliffordTWord y) y (List.ofFn f).flatten 0 (∑ r, φ r) hF.1
  have hYF := hY.trans (add_le_add le_rfl hF.2)
  have htotal := (phase_word_mul_sub_le (y ++ (List.ofFn f).flatten)
      (WUP.GeneralTomography.adjointCliffordTWord (List.ofFn w).flatten) (0 + ∑ r, φ r) (-(∑ r, φ r)) huD).trans
      (add_le_add hYF hD)
  simp only [zero_add, add_neg_cancel, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    one_smul, sub_self, norm_zero, Matrix.mul_assoc, two_mul] at htotal ⊢
  exact htotal

end
end WUP.ADAPTGradients

