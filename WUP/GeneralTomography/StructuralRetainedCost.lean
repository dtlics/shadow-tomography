import WUP.GeneralTomography.SharpRetainedH3
import WUP.GeneralTomography.CompiledCleanSim
import WUP.FeedbackInfo.Rates

noncomputable section
namespace WUP.GeneralTomography

open BigOperators Matrix WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator Kronecker
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

def retainedSimGates (fsk : FiniteSynthSpec) (p r m a G : ℕ) : ℕ :=
  r * (3 * (m * (G + 120 * h7QLen m + 108 * a + 31 * counterBits m + 28) +
    2 * (2 ^ h7QLen m * (fsk.gateCount 2 p + 108 * h7QLen m + 12)) +
    54 * h7QLen m + 8) + 2 * (108 * h7CoreAncCount m a + 16))

def retainedSimErr (p r m : ℕ) (δ : ℝ) : ℝ :=
  3 * (r : ℝ) * ((m : ℝ) * δ + 2 * ((2 : ℝ) ^ h7QLen m * (2 : ℝ) ^ (-(p : ℝ)))) +
    (r : ℝ) * Real.sqrt (16 * (2 : ℝ) ^ (-(m : ℤ)))

variable {D : Type} {d m a k : ℕ}

def RetainedSimInput [Fintype D] [DecidableEq D] (e : D ≃ QubitVec d)
    (U : Matrix D D ℂ) (m a r G : ℕ) (δ : ℝ) : Prop :=
  ∃ (w : List (CliffordTGate (h6Total (h7QLen m) m a d)))
    (U_A : Matrix (QubitVec (a + d)) (QubitVec (a + d)) ℂ)
    (A : HermitianMat (QubitVec d) ℂ) (t : ℝ),
    |t / (r : ℝ)| ≤ 1 / 2 ∧
    U_A ∈ Matrix.unitaryGroup (QubitVec (a + d)) ℂ ∧
    zeroBlock (fun p q : QubitVec a × QubitVec d =>
      U_A (splitAddEquiv a d p) (splitAddEquiv a d q)) = A.mat ∧
    w.length ≤ G ∧
    (∃ φ : ℝ, ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w -
        ctrlEmbeddedMat (h6En (h7QLen m) m a d) (h6ShDataEmb (h7QLen m) m a d) U_A‖ ≤ δ) ∧
    reindexMat e (unitaryEvol A t) = U

def retainedSimEquiv (e : D ≃ QubitVec d) (m a : ℕ) :
    QubitVec (h7AncCount m a) × D ≃ QubitVec (h7Total m a d) :=
  (Equiv.prodCongr (Equiv.refl _) e).trans (h7FullVecEquiv m a d)

def retainedSimEval (e : D ≃ QubitVec d)
    (words : Fin k → List (CliffordTGate (h7Total m a d))) (phase : Fin k → ℝ) (j : Fin k) :=
  reindexMat (retainedSimEquiv e m a)
    (Complex.exp (Complex.I * (phase j : ℂ)) • evalCliffordTWord (words j))

lemma retainedSimEval_unitary [Fintype D] [DecidableEq D] (e : D ≃ QubitVec d)
    (words : Fin k → List (CliffordTGate (h7Total m a d))) (phase : Fin k → ℝ) (j : Fin k) :
    retainedSimEval e words phase j ∈ Matrix.unitaryGroup _ ℂ := by
  refine reindexMat_mem_unitary (retainedSimEquiv e m a) ?_
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have h1 : star (Complex.exp (Complex.I * (phase j : ℂ))) * Complex.exp (Complex.I * (phase j : ℂ)) = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.norm_exp_I_mul_ofReal, one_pow, Complex.ofReal_one]
  rw [h1, one_smul]
  exact (Matrix.mem_unitaryGroup_iff').mp (evalCliffordTWord_mem_unitary _)

private lemma retainedSimPulse [Fintype D] [DecidableEq D] {dQ : ℕ} (e : D ≃ QubitVec dQ)
    (U_vhat : Matrix D D ℂ) (fsk : FiniteSynthSpec) (p r m a G : ℕ)
    (hp : 1 ≤ p) (hr : 1 ≤ r) (δ ξ_sim : ℝ) (hδ : 0 ≤ δ) (hξ : 0 ≤ ξ_sim)
    (hbudget : retainedSimErr p r m δ ≤ ξ_sim)
    (henc : U_vhat = 1 ∨ RetainedSimInput e U_vhat m a r G δ) :
    ∃ (word : List (CliffordTGate (h7Total m a dQ))) (phase : ℝ),
      word.length ≤ retainedSimGates fsk p r m a G ∧
      let V_sim := reindexMat (retainedSimEquiv e m a)
        (Complex.exp (Complex.I * (phase : ℂ)) • evalCliffordTWord word)
      ∀ ψ : EuclideanSpace ℂ D, ‖ψ‖ = 1 →
      let φ_in : EuclideanSpace ℂ (QubitVec (h7AncCount m a) × D) :=
        WithLp.toLp 2 (fun p => if p.1 = 0 then ψ.ofLp p.2 else 0)
      let φ_c := Matrix.toEuclideanCLM (𝕜 := ℂ) V_sim φ_in
      let φ_i : EuclideanSpace ℂ (QubitVec (h7AncCount m a) × D) :=
        WithLp.toLp 2 (fun p => if p.1 = 0 then (Matrix.toEuclideanCLM (𝕜 := ℂ) U_vhat ψ).ofLp p.2 else 0)
      ‖φ_c - φ_i‖ ≤ ξ_sim := by
  rcases henc with h | ⟨w, U_A, H_norm, t_sim, hx, hU, hA, hG, herr, hEvol_norm⟩
  · subst U_vhat
    refine ⟨[], 0, Nat.zero_le _, ?_⟩
    have hone : reindexMat (retainedSimEquiv e m a) (1 : Matrix _ _ ℂ) = 1 := by
      ext i j
      simp [reindexMat, Matrix.one_apply]
    intro V_sim ψ _ φ_in φ_c φ_i
    have hz : φ_c - φ_i = 0 := by
      ext ⟨x,y⟩
      simp [φ_c, φ_i, φ_in, V_sim, evalCliffordTWord, hone]
    rw [hz, norm_zero]
    exact hξ
  obtain ⟨hL, _, φ_sim, hφ_sim⟩ :=
    evalCliffordTWord_compiledCleanSim fsk p hp t_sim r hr hx w U_A hU H_norm hA G hG δ hδ herr
  let w_sim := compiledCleanSimWord fsk p t_sim r w
  let V_sim := reindexMat (retainedSimEquiv e m a)
    (Complex.exp (Complex.I * (φ_sim : ℂ)) • evalCliffordTWord w_sim)
  have hvec_err : ∀ ψ : EuclideanSpace ℂ D, ‖ψ‖ = 1 →
      let φ_in : EuclideanSpace ℂ (QubitVec (h7AncCount m a) × D) :=
        WithLp.toLp 2 (fun p => if p.1 = 0 then ψ.ofLp p.2 else 0)
      let φ_c := Matrix.toEuclideanCLM (𝕜 := ℂ) V_sim φ_in
      let φ_i : EuclideanSpace ℂ (QubitVec (h7AncCount m a) × D) :=
        WithLp.toLp 2 (fun p => if p.1 = 0 then (Matrix.toEuclideanCLM (𝕜 := ℂ) U_vhat ψ).ofLp p.2 else 0)
      ‖φ_c - φ_i‖ ≤ ξ_sim := by
    intro ψ hψ φ_in φ_c φ_i
    let ψ_ref : EuclideanSpace ℂ (QubitVec dQ × Unit) :=
      WithLp.toLp 2 (fun p => ψ.ofLp ((e).symm p.1))
    have hψ_ref : ‖ψ_ref‖ = 1 := by
      have hsq : ‖ψ_ref‖ ^ 2 = ‖ψ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_unique]
        exact Equiv.sum_comp (e).symm (fun p => ‖ψ.ofLp p‖ ^ 2)
      rw [hψ, one_pow] at hsq
      nlinarith [norm_nonneg ψ_ref]
    have h1 := hφ_sim Unit ψ_ref hψ_ref
    have hnorm_eq : ‖φ_c - φ_i‖ =
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
            (liftWorkRef (ref := Unit) (reindexMat (h7FullVecEquiv m a dQ)
              (Complex.exp (Complex.I * (φ_sim : ℂ)) • evalCliffordTWord w_sim)))
            (embedClean ψ_ref) -
          embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ)
            (liftRef (ref := Unit) (unitaryEvol H_norm t_sim)) ψ_ref)‖ := by
      have hsq : ‖φ_c - φ_i‖ ^ 2 =
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
              (liftWorkRef (ref := Unit) (reindexMat (h7FullVecEquiv m a dQ)
                (Complex.exp (Complex.I * (φ_sim : ℂ)) • evalCliffordTWord w_sim)))
              (embedClean ψ_ref) -
            embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ)
              (liftRef (ref := Unit) (unitaryEvol H_norm t_sim)) ψ_ref)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun av _ => ?_
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_unique]
        rw [← Equiv.sum_comp (e)]
        refine Finset.sum_congr rfl fun d _ => ?_
        congr 2
        change φ_c.ofLp (av, d) - φ_i.ofLp (av, d) =
          (Matrix.toEuclideanCLM (𝕜 := ℂ)
            (liftWorkRef (ref := Unit) (reindexMat (h7FullVecEquiv m a dQ)
              (Complex.exp (Complex.I * (φ_sim : ℂ)) • evalCliffordTWord w_sim)))
            (embedClean ψ_ref)).ofLp (av, (e d, Unit.unit)) -
          (embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ)
            (liftRef (ref := Unit) (unitaryEvol H_norm t_sim)) ψ_ref)).ofLp (av, (e d, Unit.unit))
        congr 1
        · simp only [φ_c, φ_in, V_sim, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
            reindexMat, liftWorkRef, embedClean, Matrix.of_apply, Fintype.sum_prod_type,
            Fintype.sum_unique, ψ_ref]
          rw [Finset.sum_eq_single (0 : QubitVec (h7AncCount m a)),
            Finset.sum_eq_single (0 : QubitVec (h7AncCount m a))]
          · simp only [↓reduceIte, Equiv.symm_apply_apply]
            rw [← Equiv.sum_comp (e)]
            refine Finset.sum_congr rfl fun d' _ => ?_
            simp only [Equiv.symm_apply_apply]
            rfl
          · intro w _ hw; refine Finset.sum_eq_zero fun _ _ => by simp [hw]
          · simp
          · intro w _ hw; refine Finset.sum_eq_zero fun _ _ => by simp [hw]
          · simp
        · by_cases ha : av = 0
          · subst ha
            simp only [φ_i, embedClean, ↓reduceIte, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec,
              dotProduct, liftRef, Matrix.of_apply, Fintype.sum_prod_type, Fintype.sum_unique, ψ_ref]
            rw [← Equiv.sum_comp (e)]
            refine Finset.sum_congr rfl fun d' _ => ?_
            simp only [Equiv.symm_apply_apply]
            congr 1
            have hu := congrFun (congrFun hEvol_norm d) d'
            simpa [reindexMat] using hu.symm
          · simp [φ_i, embedClean, ha]
      nlinarith [norm_nonneg (φ_c - φ_i),
        norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ)
            (liftWorkRef (ref := Unit) (reindexMat (h7FullVecEquiv m a dQ)
              (Complex.exp (Complex.I * (φ_sim : ℂ)) • evalCliffordTWord w_sim)))
            (embedClean ψ_ref) -
          embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ)
            (liftRef (ref := Unit) (unitaryEvol H_norm t_sim)) ψ_ref))]
    exact hnorm_eq.le.trans (h1.trans hbudget)
  exact ⟨w_sim, φ_sim, hL, hvec_err⟩

theorem retainedSimSeq_tvDist_le {X B_bank Y : Type} [Fintype X] [DecidableEq X]
    [Fintype B_bank] [DecidableEq B_bank] [Fintype Y]
    (e : X × (B_bank × B_bank) ≃ QubitVec d) (ψ : Ket B_bank)
    (U : Fin k → Matrix (X × (B_bank × B_bank)) (X × (B_bank × B_bank)) ℂ)
    (hU : ∀ j, U j ∈ Matrix.unitaryGroup _ ℂ)
    (fsk : FiniteSynthSpec) (p r m a G : ℕ)
    (hp : 1 ≤ p) (hr : 1 ≤ r) (δ ξ : ℝ) (hδ : 0 ≤ δ) (hξ : 0 ≤ ξ)
    (hbudget : retainedSimErr p r m δ ≤ ξ)
    (henc : ∀ j, U j = 1 ∨ RetainedSimInput e (U j) m a r G δ) :
    ∃ (words : Fin k → List (CliffordTGate (h7Total m a d))) (phase : Fin k → ℝ),
      (∀ j, (words j).length ≤ retainedSimGates fsk p r m a G) ∧
      ∀ (Λ : POVM Y (X × B_bank)) (ρ : MState (X × B_bank)),
        tvDist ((cleanTwoBankSeqPOVM ψ k (retainedSimEval e words phase)
          (retainedSimEval_unitary e words phase) Λ).measure ρ)
          ((idealTwoBankSeqPOVM ψ k U hU Λ).measure ρ) ≤ k * ξ := by
  choose words phase hlen herr using fun j =>
    retainedSimPulse e (U j) fsk p r m a G hp hr δ ξ hδ hξ hbudget (henc j)
  refine ⟨words, phase, hlen, fun Λ ρ => ?_⟩
  simpa using cleanTwoBankSeq_tvDist_le ψ k (retainedSimEval e words phase)
    (retainedSimEval_unitary e words phase) U hU (fun _ => ξ) (fun _ => hξ) herr Λ ρ

theorem retainedSimInput_of_encoding [Fintype D] [DecidableEq D] (e : D ≃ QubitVec d)
    (H : HermitianMat D ℂ) (α t : ℝ) (m a r G : ℕ) (δ : ℝ)
    (hα : 0 < α) (hr : 1 ≤ r) (hrt : 2 * |t * α| ≤ r)
    (U_A : Matrix (QubitVec (a + d)) (QubitVec (a + d)) ℂ)
    (hU : U_A ∈ Matrix.unitaryGroup _ ℂ)
    (hA : zeroBlock (fun p q : QubitVec a × QubitVec d =>
      U_A (splitAddEquiv a d p) (splitAddEquiv a d q)) =
      (α : ℂ)⁻¹ • reindexMat e.symm H.mat)
    (hw : ∀ {N : ℕ} (ctrl : Fin N) (emb : Fin (a + d) ↪ Fin N), (∀ i, ctrl ≠ emb i) →
      ∃ word : List (CliffordTGate N), word.length ≤ G ∧ ∃ φ : ℝ,
        ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord word -
          ctrlEmbeddedMat ctrl emb U_A‖ ≤ δ) :
    RetainedSimInput e (unitaryEvol H t) m a r G δ := by
  let A : HermitianMat (QubitVec d) ℂ :=
    ⟨reindexMat e.symm (α⁻¹ • H).mat, by
      show (reindexMat e.symm _)ᴴ = _
      rw [← reindexMat_conjTranspose]
      exact congrArg (reindexMat e.symm) (α⁻¹ • H).H⟩
  obtain ⟨w, hg, herr⟩ := hw _ _ (h6En_ne_shData (h7QLen m) m a d)
  refine ⟨w, U_A, A, t * α, ?_, hU, ?_, hg, herr, ?_⟩
  · have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    rw [abs_div, abs_of_pos hr', div_le_iff₀ hr']
    linarith
  · rw [hA]
    ext x y
    simp [A, HermitianMat.mat_smul, reindexMat, Complex.real_smul]
  · have hconj : unitaryEvol A (t * α) =
        reindexMat e.symm (unitaryEvol (α⁻¹ • H) (t * α)) := by
      ext x y
      exact WUP.FeedbackInfo.unitaryEvol_reindex e.symm A (α⁻¹ • H) (fun _ _ => rfl) _ x y
    rw [hconj, unitaryEvol_scale_eq H hα.ne']
    ext x y
    simp [reindexMat]

lemma retainedSimGates_le (fsk : FiniteSynthSpec) (p r m a G : ℕ) (hm : 1 ≤ m) :
    retainedSimGates fsk p r m a G ≤
      2 ^ 16 * r * m * (G + a + m + fsk.gateCount 2 p) := by
  have hclog (n : ℕ) : Nat.clog 2 n ≤ n :=
    (Nat.clog_le_iff_le_pow one_lt_two).mpr (Nat.le_of_lt Nat.lt_two_pow_self)
  have hq : h7QLen m ≤ 3 * m := (hclog _).trans (by omega)
  have hc : counterBits m ≤ 2 * m := (hclog _).trans (by omega)
  have he : 2 ^ h7QLen m ≤ 6 * m := (h7QLen_pow_le m).trans (by omega)
  have ha : h7CoreAncCount m a ≤ 23 * m + 2 * a := by
    unfold h7CoreAncCount h6WorkQubits
    omega
  unfold retainedSimGates
  rw [show 2 ^ 16 * r * m * (G + a + m + fsk.gateCount 2 p) =
    r * (65536 * m * (G + a + m + fsk.gateCount 2 p)) by ring]
  apply Nat.mul_le_mul_left
  have h1 := Nat.mul_le_mul_right (fsk.gateCount 2 p + 108 * h7QLen m + 12) he
  have h2 := Nat.mul_le_mul_left m hq
  have h3 := Nat.mul_le_mul_left m hc
  have h4 := Nat.mul_le_mul_right a hm
  nlinarith [Nat.mul_le_mul_left m hm]

end WUP.GeneralTomography
