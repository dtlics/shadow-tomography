import WUP.GeneralTomography.StructuralFiniteSim

/-! Positive-time rational simulation by reversing the negative-time word. -/
noncomputable section
namespace WUP.GeneralTomography.SynthesisWork
open BigOperators Matrix WUP.Foundations WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1400000

private lemma cancelAdj {X : Type} [Fintype X] [DecidableEq X]
    {U : Matrix X X ℂ} (hu : U ∈ Matrix.unitaryGroup X ℂ) (x : EuclideanSpace ℂ X) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) U (Matrix.toEuclideanCLM (𝕜 := ℂ) Uᴴ x) = x := by
  have h : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hu
  ext i
  simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

private lemma cleanAdj {W X Y : Type} [Fintype W] [DecidableEq W] [Zero W]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (V : Matrix (W × X) (W × X) ℂ) (hV : V ∈ Matrix.unitaryGroup (W × X) ℂ)
    (U : Matrix X X ℂ) (hU : U ∈ Matrix.unitaryGroup X ℂ)
    (ε : ℝ) (h : ∀ x : EuclideanSpace ℂ (X × Y), ‖x‖ = 1 →
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef V) (embedClean x) -
        embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef U) x)‖ ≤ ε)
    (x : EuclideanSpace ℂ (X × Y)) (hx : ‖x‖ = 1) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef Vᴴ) (embedClean x) -
        embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef Uᴴ) x)‖ ≤ ε := by
  have h1 : liftWorkRef (ref := Y) Vᴴ = (liftWorkRef (ref := Y) V)ᴴ := by
    ext ⟨b,i,j⟩ ⟨c,k,l⟩
    by_cases e : j = l <;> simp [liftWorkRef, Matrix.conjTranspose_apply, e, eq_comm]
  have h2 : liftRef (ref := Y) Uᴴ = (liftRef (ref := Y) U)ᴴ := by
    ext ⟨i,j⟩ ⟨k,l⟩
    by_cases e : j = l <;> simp [liftRef, Matrix.conjTranspose_apply, e, eq_comm]
  have hu := liftRef_unitary (ref := Y) hU
  have hv := liftWorkRef_unitary (ref := Y) hV
  have hn : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef U)ᴴ x‖ = 1 := by
    rw [← unitary_mulVec_norm hu, cancelAdj hu, hx]
  have h' := h _ hn
  rw [cancelAdj hu] at h'
  rw [h1,h2,← unitary_mulVec_norm hv, map_sub, cancelAdj hv, norm_sub_rev]
  exact h'

theorem eval_finiteSimAdj {m a d : ℕ} (p_g : ℕ) (hp_g : 1 ≤ p_g)
    (num J : ℕ) (hnum : 0 < num) (hJ : 0 < J) (r : ℕ) (hr : 1 ≤ r) (hx : |(-(num:ℝ) / J) / (r : ℝ)| ≤ 1 / 2)
    (w_ctrl : List (CliffordTGate (h6Total (h7QLen m) m a d)))
    (U_A : Matrix (QubitVec (a + d)) (QubitVec (a + d)) ℂ)
    (hU : U_A ∈ Matrix.unitaryGroup (QubitVec (a + d)) ℂ)
    (A : HermitianMat (QubitVec d) ℂ)
    (hA : zeroBlock (fun p q : QubitVec a × QubitVec d =>
      U_A (splitAddEquiv a d p) (splitAddEquiv a d q)) = A.mat)
    (G_ctrl : ℕ) (hG : w_ctrl.length ≤ G_ctrl)
    (δ_u : ℝ) (hδ : 0 ≤ δ_u)
    (herr_u : ∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_ctrl -
        ctrlEmbeddedMat (h6En (h7QLen m) m a d) (h6ShDataEmb (h7QLen m) m a d) U_A‖ ≤ δ_u) :
    let w_sim := adjointCliffordTWord (finiteSim p_g num J r w_ctrl)
    w_sim.length ≤
      r * (3 * (m * (G_ctrl + 120 * h7QLen m + 108 * a + 31 * counterBits m + 28) +
        2 * (2 ^ h7QLen m * (finiteGateCount 2 p_g + 108 * h7QLen m + 12)) +
        54 * h7QLen m + 8) + 2 * (108 * h7CoreAncCount m a + 16)) ∧
    h7Total m a d = h7AncCount m a + d ∧
    ∃ φ : ℝ,
      ∀ (ref : Type) [Fintype ref] [DecidableEq ref]
        (ψ : EuclideanSpace ℂ (QubitVec d × ref)), ‖ψ‖ = 1 →
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
            (liftWorkRef (ref := ref) (reindexMat (h7FullVecEquiv m a d)
              (Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_sim)))
            (embedClean ψ) -
          embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ)
            (liftRef (ref := ref) (unitaryEvol A ((num:ℝ) / J))) ψ)‖ ≤
          3 * (r : ℝ) * ((m : ℝ) * δ_u + 2 * ((2 : ℝ) ^ h7QLen m * (2 : ℝ) ^ (-(p_g : ℝ)))) +
          (r : ℝ) * Real.sqrt (16 * (2 : ℝ) ^ (-(m : ℤ))) := by
  have hs := eval_finiteSim p_g hp_g num J hnum hJ r hr hx w_ctrl U_A hU A hA G_ctrl hG δ_u hδ herr_u
  obtain ⟨φ,hφ⟩ := hs.2.2
  intro w_sim
  refine ⟨by unfold w_sim; rw [adjointCliffordTWord_length]; exact hs.1, hs.2.1, -φ, ?_⟩
  intro ref _ _ ψ hψ
  let V := evalCliffordTWord (finiteSim p_g num J r w_ctrl)
  let z := Complex.exp (Complex.I * (φ : ℂ))
  have hu : z • V ∈ Matrix.unitaryGroup _ ℂ := by
    have hv := Matrix.mem_unitaryGroup_iff'.mp (evalCliffordTWord_mem_unitary (finiteSim p_g num J r w_ctrl))
    rw [Matrix.mem_unitaryGroup_iff', star_smul, smul_mul_smul_comm]
    have he : star z * z = 1 := by
      unfold z
      rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      simp
    rw [he, one_smul]
    exact hv
  have ha := cleanAdj _ (reindexMat_mem_unitary (h7FullVecEquiv m a d) hu)
    _ (unitaryEvol_unitary A (-(num:ℝ)/J)) _ (hφ ref) ψ hψ
  have he : (reindexMat (h7FullVecEquiv m a d) (z • V))ᴴ =
      reindexMat (h7FullVecEquiv m a d)
        (Complex.exp (Complex.I * ((-φ:ℝ):ℂ)) • evalCliffordTWord w_sim) := by
    ext i j
    simp [w_sim, evalCliffordTWord_adjoint, reindexMat, Matrix.conjTranspose_apply,
      z, V, ← Complex.exp_conj]
  rw [he, unitaryEvol_conjTranspose, neg_div, neg_neg] at ha
  exact ha

end WUP.GeneralTomography.SynthesisWork

