import WUP.GeneralTomography.StructuralSynthesisWork

/-! Clean Hamiltonian simulation with finite Taylor weights. The proof follows
CompiledCleanSim, bounding the two finite preparations directly against the
ideal preparation and retaining the original OAA and truncation estimates. -/
noncomputable section
namespace WUP.GeneralTomography.SynthesisWork
open BigOperators Matrix WUP.Foundations WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

private lemma ite_pos' {α : Type} {p : Prop} [Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by
  split_ifs; rfl

private lemma ite_neg' {α : Type} {p : Prop} [Decidable p] (h : ¬p) (a b : α) :
    (if p then a else b) = b := by
  split_ifs; rfl

/-- Helper: `sgnPhaseWord x ctrl ++ w_ctrl` approximates `ctrlEmbeddedMat ctrl emb (c • U_A)`. -/
private lemma evalCliffordTWord_sgnPhase_append {N d : ℕ} (x : ℝ) (ctrl : Fin N)
    (emb : Fin d ↪ Fin N)
    (w_ctrl : List (CliffordTGate N)) (U : Matrix (QubitVec d) (QubitVec d) ℂ)
    (δ_u : ℝ) (φ : ℝ)
    (herr : ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_ctrl -
      ctrlEmbeddedMat ctrl emb U‖ ≤ δ_u) :
    let c : ℂ := if 0 ≤ x then -Complex.I else Complex.I
    ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord (sgnPhaseWord x ctrl ++ w_ctrl) -
      ctrlEmbeddedMat ctrl emb (c • U)‖ ≤ δ_u := by
  intro c
  have hdiag_u : evalCliffordTWord (sgnPhaseWord x ctrl) ∈ Matrix.unitaryGroup (QubitVec N) ℂ :=
    evalCliffordTWord_mem_unitary _
  have hmul_eq : evalCliffordTWord (sgnPhaseWord x ctrl) * ctrlEmbeddedMat ctrl emb U =
      ctrlEmbeddedMat ctrl emb (c • U) := by
    rw [evalCliffordTWord_sgnPhase]
    ext y z
    rw [Matrix.diagonal_mul]
    by_cases hyz : y ctrl = 1 ∧ z ctrl = 1
    · simp only [ctrlEmbeddedMat, hyz, and_self, ↓reduceIte, c, ← liftSubsetMat_smul,
        Matrix.smul_apply, smul_eq_mul]
    · simp only [ctrlEmbeddedMat, hyz, ↓reduceIte]
      by_cases hy : y = z
      · subst hy
        have hnot1 : y ctrl ≠ 1 := fun h => hyz ⟨h, h⟩
        simp [hnot1]
      · simp [hy]
  rw [evalCliffordTWord_append, ← mul_smul_comm, ← hmul_eq, ← mul_sub]
  calc ‖evalCliffordTWord (sgnPhaseWord x ctrl) *
          (Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_ctrl -
            ctrlEmbeddedMat ctrl emb U)‖
      ≤ ‖evalCliffordTWord (sgnPhaseWord x ctrl)‖ *
          ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_ctrl -
            ctrlEmbeddedMat ctrl emb U‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ 1 * δ_u := mul_le_mul (unitary_l2_opNorm_le_one hdiag_u) herr (norm_nonneg _) zero_le_one
    _ = δ_u := one_mul _

/-- Generic OAA 1-step and `r`-repetition compilation error bound (polymorphic in `N`, avoiding
    term unfolding during telescoping). -/
private lemma phase_word_oaa_rep_le {N : ℕ} (w_W w_R : List (CliffordTGate N))
    (W : Matrix (QubitVec N) (QubitVec N) ℂ) (hW : W ∈ Matrix.unitaryGroup (QubitVec N) ℂ)
    (δ_W : ℝ) (φ_W : ℝ)
    (hW_err : ‖Complex.exp (Complex.I * (φ_W : ℂ)) • evalCliffordTWord w_W - W‖ ≤ δ_W) (r : ℕ) :
    let R : Matrix (QubitVec N) (QubitVec N) ℂ := evalCliffordTWord w_R
    let w_step := w_W ++ w_R ++ adjointCliffordTWord w_W ++ w_R ++ w_W
    let V_step := (-W) * R * Wᴴ * R * W
    ∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord (List.replicate r w_step).flatten -
        V_step ^ r‖ ≤ 3 * (r : ℝ) * δ_W := by
  intro R w_step V_step
  have hR_u : R ∈ Matrix.unitaryGroup (QubitVec N) ℂ := evalCliffordTWord_mem_unitary w_R
  have hW_adj_u : Wᴴ ∈ Matrix.unitaryGroup (QubitVec N) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    exact (Matrix.mem_unitaryGroup_iff').mp hW
  have hR0 : ‖Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) • evalCliffordTWord w_R - R‖ = 0 := by
    simp [R]
  have hW_adj_err : ‖Complex.exp (Complex.I * ((-φ_W : ℝ) : ℂ)) •
      evalCliffordTWord (adjointCliffordTWord w_W) - Wᴴ‖ ≤ δ_W :=
    (phase_word_adjoint_sub_le w_W φ_W W).le.trans hW_err
  have h1 := phase_word_mul_sub_le (U₁ := W) (U₂ := R) w_W w_R φ_W 0 hR_u
  have h2 := phase_word_mul_sub_le (U₁ := W * R) (U₂ := Wᴴ) (w_W ++ w_R) (adjointCliffordTWord w_W) (φ_W + 0) (-φ_W) hW_adj_u
  have h3 := phase_word_mul_sub_le (U₁ := W * R * Wᴴ) (U₂ := R) (w_W ++ w_R ++ adjointCliffordTWord w_W) w_R (φ_W + 0 + -φ_W) 0 hR_u
  have h4 := phase_word_mul_sub_le (U₁ := W * R * Wᴴ * R) (U₂ := W) (w_W ++ w_R ++ adjointCliffordTWord w_W ++ w_R) w_W
    (φ_W + 0 + -φ_W + 0) φ_W hW
  have hstep_pos : ‖Complex.exp (Complex.I * (((φ_W + 0 + -φ_W + 0 + φ_W : ℝ)) : ℂ)) •
      evalCliffordTWord w_step - W * R * Wᴴ * R * W‖ ≤ 3 * δ_W := by
    dsimp only [w_step]; linarith
  set φ_s : ℝ := (φ_W + 0 + -φ_W + 0 + φ_W) + Real.pi
  have hstep_neg : ‖Complex.exp (Complex.I * (φ_s : ℂ)) • evalCliffordTWord w_step - V_step‖ ≤ 3 * δ_W := by
    have hexp : Complex.exp (Complex.I * (φ_s : ℂ)) =
        (-1 : ℂ) * Complex.exp (Complex.I * (((φ_W + 0 + -φ_W + 0 + φ_W : ℝ)) : ℂ)) := by
      dsimp only [φ_s]; push_cast
      rw [mul_add, Complex.exp_add, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]; ring
    have hv : V_step = (-1 : ℂ) • (W * R * Wᴴ * R * W) := by simp [V_step]
    rw [hexp, hv, mul_smul, ← smul_sub, norm_smul, norm_neg, norm_one, one_mul]
    exact hstep_pos
  have hV_u : V_step ∈ Matrix.unitaryGroup (QubitVec N) ℂ := by
    have hprod_u : W * R * Wᴴ * R * W ∈ Matrix.unitaryGroup (QubitVec N) ℂ :=
      Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _
        (Submonoid.mul_mem _ hW hR_u) hW_adj_u) hR_u) hW
    have hv : V_step = (-1 : ℂ) • (W * R * Wᴴ * R * W) := by simp [V_step]
    rw [hv, Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have h1 : (star (-1 : ℂ) * (-1 : ℂ)) = 1 := by simp
    rw [h1, one_smul]
    exact (Matrix.mem_unitaryGroup_iff').mp hprod_u
  have hind : ∀ k : ℕ, ∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord (List.replicate k w_step).flatten -
        V_step ^ k‖ ≤ 3 * (k : ℝ) * δ_W := by
    intro k; induction k with
    | zero => exact ⟨0, by simp [evalCliffordTWord]⟩
    | succ k ih =>
        obtain ⟨φ_k, hφ_k⟩ := ih
        refine ⟨φ_s + φ_k, ?_⟩
        rw [List.replicate_succ, List.flatten_cons, pow_succ']
        have hm := phase_word_mul_sub_le (U₁ := V_step) (U₂ := V_step ^ k)
          w_step (List.replicate k w_step).flatten φ_s φ_k
          (Submonoid.pow_mem _ hV_u k)
        have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
        rw [hcast]; linarith
  exact hind r

private lemma finite_core_error {m a d : ℕ} (p_g : ℕ) (hp_g : 1 ≤ p_g)
    (num den : ℕ) (hden : 0 < den) {x : ℝ} (hx' : |x| = (num:ℝ) / den) (hx : |x| ≤ 1 / 2)
    (w_ctrl : List (CliffordTGate (h6Total (h7QLen m) m a d)))
    (U_A : Matrix (QubitVec (a + d)) (QubitVec (a + d)) ℂ)
    (hU : U_A ∈ Matrix.unitaryGroup (QubitVec (a + d)) ℂ)
    (δ_u : ℝ) (hδ : 0 ≤ δ_u)
    (herr_u : ∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_ctrl -
        ctrlEmbeddedMat (h6En (h7QLen m) m a d) (h6ShDataEmb (h7QLen m) m a d) U_A‖ ≤ δ_u) :
    (∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord (adjointCliffordTWord (finiteTaylor p_g m a d num den) ++ h7H6Word x w_ctrl ++ h7JunkWord m a d ++ finiteTaylor p_g m a d num den) -
        taylorLCUCoreTarget unconditionalFiniteSynthSpec p_g x U_A‖ ≤
        (m : ℝ) * δ_u + 2 * ((2 : ℝ) ^ h7QLen m * (2 : ℝ) ^ (-(p_g : ℝ)))) := by
  classical
  set c : ℂ := if 0 ≤ x then -Complex.I else Complex.I
  have hc_star : star c * c = 1 := by
    dsimp only [c]; split_ifs <;> simp
  have hcU_mem : c • U_A ∈ Matrix.unitaryGroup (QubitVec (a + d)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hU ⊢
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc_star, one_smul, hU]
  have hprep_eval := evalCliffordTWord_binaryTreePrep unconditionalFiniteSynthSpec p_g hp_g
    (h7CoreLenEmb m a d) (h7PrepAncEmb m a d) (h7PrepFlag m a d)
    (h7CoreLenEmb m a d).injective (h7PrepAncEmb m a d).injective
    (offsetEmb_disj _ _ (Or.inl (by unfold h6Total; omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by unfold h6Total; omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (taylorAmpVec x m) (taylorAmpVec_nonneg x m) (taylorAmpVec_sq_sum hx m)
  have hfp := finitePrep_spec p_g
    (h7CoreLenEmb m a d) (h7PrepAncEmb m a d) (h7PrepFlag m a d)
    (h7CoreLenEmb m a d).injective (h7PrepAncEmb m a d).injective
    (offsetEmb_disj _ _ (Or.inl (by unfold h6Total; omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by unfold h6Total; omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (taylorPrepWeight m num den) hp_g (taylorAmpVec x m) _ (taylorPrepWeight_spec m num den hden hx' hx)
  obtain ⟨φ_u, hφ_u⟩ := herr_u
  have hh6_raw := evalCliffordTWord_compiledCtrlReusableProd (h7QLen_gt_m m)
    (fun _ : Fin m => sgnPhaseWord x (h6En (h7QLen m) m a d) ++ w_ctrl)
    (fun _ : Fin m => c • U_A) (fun _ => hcU_mem)
    (2 + w_ctrl.length) (fun _ => by simp [sgnPhaseWord_length])
    δ_u hδ (fun _ => ⟨φ_u, evalCliffordTWord_sgnPhase_append x _ _ w_ctrl U_A δ_u φ_u hφ_u⟩)
  -- Lift H.6 target & error onto `h7CoreTotal m a d` via `h7CoreH6Emb`
  set U_h6_sub := compiledCtrlReusableProdTarget (h7QLen_gt_m m) (fun _ : Fin m => c • U_A)
  have hU_h6_emb_u : liftSubsetMat (h7CoreH6Emb m a d) U_h6_sub ∈
      Matrix.unitaryGroup (QubitVec (h7CoreTotal m a d)) ℂ :=
    liftSubsetMat_mem_unitary (h7CoreH6Emb m a d) hh6_raw.2.1
  have hU_h6_emb_err : ∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord (h7H6Word x w_ctrl) -
        liftSubsetMat (h7CoreH6Emb m a d) U_h6_sub‖ ≤ (m : ℝ) * δ_u := by
    obtain ⟨φ, hφ⟩ := hh6_raw.2.2.1
    refine ⟨φ, ?_⟩
    rw [h7H6Word, evalCliffordTWord_embed, liftSubsetMat_smul, liftSubsetMat_sub]
    exact (liftSubsetMat_l2_opNorm_le _ _).trans hφ
  have hjunk_u : evalCliffordTWord (h7JunkWord m a d) ∈
      Matrix.unitaryGroup (QubitVec (h7CoreTotal m a d)) ℂ :=
    evalCliffordTWord_mem_unitary _
  have hprep_adj_u : (h7PrepTarget unconditionalFiniteSynthSpec p_g m a d x)ᴴ ∈
      Matrix.unitaryGroup (QubitVec (h7CoreTotal m a d)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    exact (Matrix.mem_unitaryGroup_iff').mp hprep_eval.1
  have hprep_adj_err : ∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) •
          evalCliffordTWord (adjointCliffordTWord (finiteTaylor p_g m a d num den)) -
        (h7PrepTarget unconditionalFiniteSynthSpec p_g m a d x)ᴴ‖ ≤ (2 : ℝ) ^ h7QLen m * (2 : ℝ) ^ (-(p_g : ℝ)) := by
    obtain ⟨φ, hφ⟩ := hfp.2.2
    exact ⟨-φ, (phase_word_adjoint_sub_le _ _ _).le.trans hφ⟩
  -- Telescope the 4 factors of `taylorLCUCoreWord`!
  set ε_p : ℝ := (2 : ℝ) ^ h7QLen m * (2 : ℝ) ^ (-(p_g : ℝ))
  let steps : List (List (CliffordTGate (h7CoreTotal m a d)) ×
      Matrix (QubitVec (h7CoreTotal m a d)) (QubitVec (h7CoreTotal m a d)) ℂ × ℝ) :=
    [(adjointCliffordTWord (finiteTaylor p_g m a d num den), (h7PrepTarget unconditionalFiniteSynthSpec p_g m a d x)ᴴ, ε_p),
     (h7H6Word x w_ctrl, liftSubsetMat (h7CoreH6Emb m a d) U_h6_sub, (m : ℝ) * δ_u),
     (h7JunkWord m a d, evalCliffordTWord (h7JunkWord m a d), 0),
     (finiteTaylor p_g m a d num den, h7PrepTarget unconditionalFiniteSynthSpec p_g m a d x, ε_p)]
  have htel := list_word_compile_telescope steps fun s hs => by
    simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact ⟨hprep_adj_u, hprep_adj_err⟩
    · exact ⟨hU_h6_emb_u, hU_h6_emb_err⟩
    · exact ⟨hjunk_u, ⟨0, by simp⟩⟩
    · exact ⟨hprep_eval.1, hfp.2.2⟩
  have hprod_eq : (steps.map (fun s => s.2.1)).prod = taylorLCUCoreTarget unconditionalFiniteSynthSpec p_g x U_A := by
    simp [steps, taylorLCUCoreTarget, U_h6_sub, c, Matrix.mul_assoc]
  have hword_eq : steps.flatMap Prod.fst = adjointCliffordTWord (finiteTaylor p_g m a d num den) ++ h7H6Word x w_ctrl ++ h7JunkWord m a d ++ finiteTaylor p_g m a d num den := by
    simp [steps, List.append_assoc]
  have hsum_eq : (steps.map (fun s => s.2.2)).sum = (m : ℝ) * δ_u + 2 * ε_p := by
    simp [steps]; ring
  rw [hprod_eq, hword_eq, hsum_eq] at htel
  exact htel.2

/-- H.7 for the concrete finite-weight word with a negative rational time. -/
theorem eval_finiteSim {m a d : ℕ} (p_g : ℕ) (hp_g : 1 ≤ p_g)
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
    let w_sim := finiteSim p_g num J r w_ctrl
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
            (liftRef (ref := ref) (unitaryEvol A (-(num:ℝ) / J))) ψ)‖ ≤
          3 * (r : ℝ) * ((m : ℝ) * δ_u + 2 * ((2 : ℝ) ^ h7QLen m * (2 : ℝ) ^ (-(p_g : ℝ)))) +
          (r : ℝ) * Real.sqrt (16 * (2 : ℝ) ^ (-(m : ℤ))) := by
  classical
  refine ⟨finiteSim_length_le p_g hp_g num J r w_ctrl G_ctrl hG, h7Total_eq m a d, ?_⟩
  set x : ℝ := (-(num:ℝ) / J) / (r : ℝ)
  set δ_W : ℝ := (m : ℝ) * δ_u + 2 * ((2 : ℝ) ^ h7QLen m * (2 : ℝ) ^ (-(p_g : ℝ)))
  have hcore := evalCliffordTWord_taylorLCUCore unconditionalFiniteSynthSpec p_g hp_g hx w_ctrl U_A hU A hA δ_u hδ herr_u
  have hxneg : x < 0 := by unfold x; rw [neg_div, neg_div]; exact neg_neg_of_pos (by positivity)
  have hxrat : |x| = (num:ℝ) / ((J*r:ℕ):ℝ) := by
    rw [abs_of_neg hxneg]
    unfold x
    rw [neg_div, neg_div, neg_neg, div_div, Nat.cast_mul]
  have hs : negativeSignal w_ctrl = h7H6Word x w_ctrl := by
    simp only [negativeSignal, h7H6Word, sgnPhaseWord, ite_eq_right hxneg.not_ge]
  let P := finiteTaylor p_g m a d num (J*r)
  let coreWord := adjointCliffordTWord P ++ negativeSignal w_ctrl ++ h7JunkWord m a d ++ P
  have herrCore : ∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord coreWord -
        taylorLCUCoreTarget unconditionalFiniteSynthSpec p_g x U_A‖ ≤ δ_W := by
    unfold coreWord
    rw [hs]
    exact finite_core_error p_g hp_g num (J*r) (by positivity) hxrat hx w_ctrl U_A hU δ_u hδ herr_u
  set W_core := taylorLCUCoreTarget unconditionalFiniteSynthSpec p_g x U_A
  set W_full : Matrix (QubitVec (h7Total m a d)) (QubitVec (h7Total m a d)) ℂ :=
    liftSubsetMat (h7CoreEmb m a d) W_core
  set R_full : Matrix (QubitVec (h7Total m a d)) (QubitVec (h7Total m a d)) ℂ :=
    evalCliffordTWord (h7ReflectWord m a d)
  set V_step_full : Matrix (QubitVec (h7Total m a d)) (QubitVec (h7Total m a d)) ℂ :=
    (-W_full) * R_full * W_fullᴴ * R_full * W_full
  have hW_full_u : W_full ∈ Matrix.unitaryGroup (QubitVec (h7Total m a d)) ℂ :=
    liftSubsetMat_mem_unitary _ hcore.1
  have hW_full_err : ∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) •
          evalCliffordTWord (embedCliffordTWord (h7CoreEmb m a d) coreWord) -
        W_full‖ ≤ δ_W := by
    obtain ⟨φ, hφ⟩ := herrCore
    refine ⟨φ, ?_⟩
    rw [evalCliffordTWord_embed, liftSubsetMat_smul, liftSubsetMat_sub]
    exact (liftSubsetMat_l2_opNorm_le _ _).trans hφ
  obtain ⟨φ_W, hφ_W⟩ := hW_full_err
  obtain ⟨φ_tot, hφ_tot⟩ := phase_word_oaa_rep_le
    (embedCliffordTWord (h7CoreEmb m a d) coreWord)
    (h7ReflectWord m a d) W_full hW_full_u δ_W φ_W hφ_W r
  refine ⟨φ_tot, ?_⟩
  -- Core OAA analysis via `oblivious_aa_cubic_block` + `clean_step_vec_error` + `clean_iter_vec_error`!
  set W_core_mat : Matrix (QubitVec (h7CoreAncCount m a) × QubitVec d)
      (QubitVec (h7CoreAncCount m a) × QubitVec d) ℂ :=
    reindexMat (h7CoreVecEquiv m a d) W_core
  have hW_core_u : W_core_mat ∈
      Matrix.unitaryGroup (QubitVec (h7CoreAncCount m a) × QubitVec d) ℂ :=
    reindexMat_mem_unitary _ hcore.1
  have hAnorm : ‖A.mat‖ ≤ 1 := by
    rw [← hA]
    have hU_split : (Matrix.of fun p q : QubitVec a × QubitVec d =>
        U_A (splitAddEquiv a d p) (splitAddEquiv a d q)) ∈
        Matrix.unitaryGroup (QubitVec a × QubitVec d) ℂ :=
      reindexMat_mem_unitary (splitAddEquiv a d) hU
    exact zeroBlock_norm_le_one hU_split
  have hUx_u : unitaryEvol A x ∈ Matrix.unitaryGroup (QubitVec d) ℂ := unitaryEvol_unitary A x
  have htrunc : ‖zeroBlock W_core_mat - (1 / 2 : ℂ) • unitaryEvol A x‖ ≤ (2 : ℝ) ^ (-(m : ℤ) - 1) := by
    rw [hcore.2.2]
    exact taylor_truncation_error A hAnorm hx m
  have hoaa := oblivious_aa_cubic_block hW_core_u hUx_u
  set V_step_core : Matrix (QubitVec (h7CoreAncCount m a) × QubitVec d)
      (QubitVec (h7CoreAncCount m a) × QubitVec d) ℂ :=
    (-W_core_mat) * cleanReflect * W_core_matᴴ * cleanReflect * W_core_mat
  have hV_core_u : V_step_core ∈
      Matrix.unitaryGroup (QubitVec (h7CoreAncCount m a) × QubitVec d) ℂ := hoaa.1
  have hblock : ‖zeroBlock V_step_core - unitaryEvol A x‖ ≤ 8 * (2 : ℝ) ^ (-(m : ℤ)) :=
    (hoaa.2.2.2 m htrunc).1.trans (hoaa.2.2.2 m htrunc).2
  -- Show `V_step_full` preserves `h7MczClean` and acts identically to `V_step_core` on it!
  let mczClean (v : QubitVec (h7Total m a d)) : Prop :=
    (∀ s, v (h7MczAncEmb m a d s) = 0) ∧ v (h7MczFlag m a d) = 0
  have hcore_compl : ∀ u : Fin (h7Total m a d),
      u ∉ Set.range (h7CoreEmb m a d) ↔
        (∃ s, u = h7MczAncEmb m a d s) ∨ u = h7MczFlag m a d := by
    intro u; constructor
    · intro hu
      have hge : h7CoreTotal m a d ≤ u.val := by
        by_contra hlt; apply hu
        exact ⟨⟨u.val, by omega⟩, Fin.ext (by rw [offsetEmb_apply]; simp)⟩
      have hlt := u.isLt; unfold h7Total at hlt
      by_cases hs : u.val < h7CoreTotal m a d + h7CoreAncCount m a
      · left; exact ⟨⟨u.val - h7CoreTotal m a d, by omega⟩, Fin.ext (by rw [offsetEmb_apply]; dsimp only; omega)⟩
      · right; exact Fin.ext (by dsimp only; omega)
    · rintro (⟨s, rfl⟩ | rfl) ⟨c, hc⟩
      · exact offsetEmb_disj _ _ (Or.inl (by omega)) c s hc
      · exact (offsetEmb_ne_wire _ _ (Or.inr (by omega)) c) hc.symm
  -- Restrict any `v` to `h7CoreTotal` and back with zero MCZ wires
  let toCore (v : QubitVec (h7Total m a d)) : QubitVec (h7CoreTotal m a d) :=
    fun r => v (h7CoreEmb m a d r)
  let ofCore (vc : QubitVec (h7CoreTotal m a d)) : QubitVec (h7Total m a d) := fun u =>
    if h : u.val < h7CoreTotal m a d then vc ⟨u.val, h⟩ else 0
  have htoCore_ofCore : ∀ vc, toCore (ofCore vc) = vc := fun vc => funext fun r => by
    have hlt : (h7CoreEmb m a d r).val < h7CoreTotal m a d := by rw [offsetEmb_apply]; simp
    simp only [toCore, ofCore, hlt, ↓reduceDIte]
    congr 1; apply Fin.ext; rw [offsetEmb_apply]; simp
  have hofCore_clean : ∀ vc, mczClean (ofCore vc) := fun vc =>
    ⟨fun s => by
      have hnot : ¬ (h7MczAncEmb m a d s).val < h7CoreTotal m a d := by rw [offsetEmb_apply]; omega
      simp [ofCore, hnot],
     by have hnot : ¬ (h7MczFlag m a d).val < h7CoreTotal m a d := by dsimp only; omega
        simp [ofCore, hnot]⟩
  have hclean_eq_ofCore : ∀ v, mczClean v → v = ofCore (toCore v) := fun v hv => funext fun u => by
    by_cases hlt : u.val < h7CoreTotal m a d
    · simp only [ofCore, hlt, ↓reduceDIte, toCore]
      congr 1; apply Fin.ext; rw [offsetEmb_apply]; simp
    · simp only [ofCore, hlt, ↓reduceDIte]
      have hnot : u ∉ Set.range (h7CoreEmb m a d) := fun ⟨c, hc⟩ => by
        have := congrArg Fin.val hc; rw [offsetEmb_apply] at this; have := c.isLt; omega
      rcases (hcore_compl u).mp hnot with ⟨s, rfl⟩ | rfl
      · exact hv.1 s
      · exact hv.2
  have hofCore_inj : Function.Injective ofCore := fun v₁ v₂ h => by
    rw [← htoCore_ofCore v₁, ← htoCore_ofCore v₂, h]
  -- Action of `W_full`, `W_fullᴴ`, `R_full` on `mczClean` inputs!
  have hW_act : ∀ (M : Matrix (QubitVec (h7CoreTotal m a d)) (QubitVec (h7CoreTotal m a d)) ℂ)
      (y x : QubitVec (h7Total m a d)), mczClean x →
      liftSubsetMat (h7CoreEmb m a d) M y x =
        if mczClean y then M (toCore y) (toCore x) else 0 := fun M y x hx_cl => by
    simp only [liftSubsetMat]
    have hiff : (∀ u, u ∉ Set.range (h7CoreEmb m a d) → y u = x u) ↔ mczClean y := by
      constructor
      · intro h
        refine ⟨fun s => ?_, ?_⟩
        · rw [h _ ((hcore_compl _).mpr (Or.inl ⟨s, rfl⟩))]; exact hx_cl.1 s
        · rw [h _ ((hcore_compl _).mpr (Or.inr rfl))]; exact hx_cl.2
      · intro hy u hu
        rcases (hcore_compl u).mp hu with ⟨s, rfl⟩ | rfl
        · rw [hy.1 s, hx_cl.1 s]
        · rw [hy.2, hx_cl.2]
    by_cases hy : mczClean y
    · rw [ite_pos' (hiff.mpr hy), ite_pos' hy]
    · rw [ite_neg' (mt hiff.mp hy), ite_neg' hy]
  have hR_act : ∀ y x : QubitVec (h7Total m a d), mczClean x →
      R_full y x =
        if mczClean y then
          cleanReflect ((h7CoreVecEquiv m a d).symm (toCore y))
            ((h7CoreVecEquiv m a d).symm (toCore x))
        else 0 := fun y x hx_cl => by
    rw [show R_full = evalCliffordTWord (h7ReflectWord m a d) from rfl, h7ReflectWord,
      evalCliffordTWord_mczAllZero (h7CoreAncCount m a) (h7CoreAncEmb m a d) (h7MczAncEmb m a d)
        (h7MczFlag m a d) _ _ _ (fun r => by
          intro h; have := congrArg Fin.val h
          change (h7MczFlag m a d).val = (h7CoreEmb m a d (h7CoreWireEquiv m a d (.inl r))).val at this
          rw [offsetEmb_apply] at this; dsimp only at this
          have hr := (h7CoreWireEquiv m a d (.inl r)).isLt; omega) x y hx_cl.1 hx_cl.2]
    by_cases hyx : y = x
    · subst hyx
      rw [ite_pos' rfl, ite_pos' hx_cl]
      simp only [cleanReflect, Matrix.of_apply, ↓reduceIte]
      have hall_iff : (∀ r : Fin (h7CoreAncCount m a), y (h7CoreAncEmb m a d r) = 0) ↔
          ((h7CoreVecEquiv m a d).symm (toCore y)).1 = 0 := by
        constructor
        · intro h; funext r; exact h r
        · intro h r; exact congrFun h r
      by_cases h0 : ((h7CoreVecEquiv m a d).symm (toCore y)).1 = 0
      · rw [ite_pos' (hall_iff.mpr h0), ite_pos' h0]
      · rw [ite_neg' (mt hall_iff.mp h0), ite_neg' h0]
    · rw [ite_neg' hyx]
      by_cases hy_cl : mczClean y
      · rw [ite_pos' hy_cl]
        have hne_c : (h7CoreVecEquiv m a d).symm (toCore y) ≠ (h7CoreVecEquiv m a d).symm (toCore x) := by
          intro h; apply hyx
          have h1 := (h7CoreVecEquiv m a d).symm.injective h
          rw [hclean_eq_ofCore y hy_cl, hclean_eq_ofCore x hx_cl, h1]
        simp [cleanReflect, hne_c]
      · rw [ite_neg' hy_cl]
  -- Helper: matrix product of two `mczClean`-preserving operators matches their `core` product!
  have hmul_clean : ∀ (A₁ A₂ : Matrix (QubitVec (h7Total m a d)) (QubitVec (h7Total m a d)) ℂ)
      (B₁ B₂ : Matrix (QubitVec (h7CoreAncCount m a) × QubitVec d)
        (QubitVec (h7CoreAncCount m a) × QubitVec d) ℂ),
      (∀ y x, mczClean x → A₁ y x = if mczClean y then
        B₁ ((h7CoreVecEquiv m a d).symm (toCore y)) ((h7CoreVecEquiv m a d).symm (toCore x)) else 0) →
      (∀ y x, mczClean x → A₂ y x = if mczClean y then
        B₂ ((h7CoreVecEquiv m a d).symm (toCore y)) ((h7CoreVecEquiv m a d).symm (toCore x)) else 0) →
      ∀ y x, mczClean x → (A₁ * A₂) y x = if mczClean y then
        (B₁ * B₂) ((h7CoreVecEquiv m a d).symm (toCore y)) ((h7CoreVecEquiv m a d).symm (toCore x)) else 0 := by
    intro A₁ A₂ B₁ B₂ hA₁ hA₂ y x hx_cl
    rw [Matrix.mul_apply]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ofCore)) (fun z _ hz => by
      have hnot : ¬ mczClean z := fun hcl => hz (Finset.mem_image.mpr ⟨toCore z, Finset.mem_univ _,
        (hclean_eq_ofCore z hcl).symm⟩)
      rw [hA₂ z x hx_cl, ite_neg' hnot, mul_zero])]
    rw [Finset.sum_image (fun _ _ _ _ h => hofCore_inj h)]
    by_cases hy_cl : mczClean y
    · rw [ite_pos' hy_cl, Matrix.mul_apply]
      conv_rhs => rw [← Equiv.sum_comp (h7CoreVecEquiv m a d).symm]
      refine Finset.sum_congr rfl fun vc _ => ?_
      rw [hA₁ y (ofCore vc) (hofCore_clean vc), hA₂ (ofCore vc) x hx_cl,
        ite_pos' hy_cl, ite_pos' (hofCore_clean vc), htoCore_ofCore]
    · rw [ite_neg' hy_cl]
      refine Finset.sum_eq_zero fun vc _ => ?_
      rw [hA₁ y (ofCore vc) (hofCore_clean vc), ite_neg' hy_cl, zero_mul]
  have hW_clean : ∀ y x, mczClean x →
      W_full y x = if mczClean y then
        W_core_mat ((h7CoreVecEquiv m a d).symm (toCore y)) ((h7CoreVecEquiv m a d).symm (toCore x)) else 0 :=
    fun y x hx_cl => by
      change liftSubsetMat (h7CoreEmb m a d) W_core y x = _
      rw [hW_act W_core y x hx_cl]
      simp [W_core_mat, reindexMat]
  have hW_neg_clean : ∀ y x, mczClean x →
      (-W_full) y x = if mczClean y then
        (-W_core_mat) ((h7CoreVecEquiv m a d).symm (toCore y)) ((h7CoreVecEquiv m a d).symm (toCore x)) else 0 :=
    fun y x hx_cl => by
      simp only [Matrix.neg_apply, hW_clean y x hx_cl]; split_ifs <;> simp
  have hW_adj_clean : ∀ y x, mczClean x →
      W_fullᴴ y x = if mczClean y then
        W_core_matᴴ ((h7CoreVecEquiv m a d).symm (toCore y)) ((h7CoreVecEquiv m a d).symm (toCore x)) else 0 :=
    fun y x hx_cl => by
      have hadj : W_fullᴴ = liftSubsetMat (h7CoreEmb m a d) W_coreᴴ :=
        liftSubsetMat_conjTranspose (h7CoreEmb m a d) W_core
      rw [hadj, hW_act W_coreᴴ y x hx_cl]
      simp [W_core_mat, reindexMat]
  have hstep_clean : ∀ y x, mczClean x →
      V_step_full y x = if mczClean y then
        V_step_core ((h7CoreVecEquiv m a d).symm (toCore y)) ((h7CoreVecEquiv m a d).symm (toCore x)) else 0 := by
    have h1 := hmul_clean (-W_full) R_full (-W_core_mat) cleanReflect hW_neg_clean hR_act
    have h2 := hmul_clean ((-W_full) * R_full) W_fullᴴ ((-W_core_mat) * cleanReflect) W_core_matᴴ h1 hW_adj_clean
    have h3 := hmul_clean (((-W_full) * R_full) * W_fullᴴ) R_full
      (((-W_core_mat) * cleanReflect) * W_core_matᴴ) cleanReflect h2 hR_act
    exact hmul_clean ((((-W_full) * R_full) * W_fullᴴ) * R_full) W_full
      (((((-W_core_mat) * cleanReflect) * W_core_matᴴ) * cleanReflect)) W_core_mat h3 hW_clean
  -- Induction on `k` for `(V_step_full ^ k)`!
  have hpow_clean : ∀ (k : ℕ) (y x : QubitVec (h7Total m a d)), mczClean x →
      (V_step_full ^ k) y x = if mczClean y then
        (V_step_core ^ k) ((h7CoreVecEquiv m a d).symm (toCore y))
          ((h7CoreVecEquiv m a d).symm (toCore x))
      else 0 := by
    intro k; induction k with
    | zero =>
        intro y x hx_cl
        simp only [pow_zero, Matrix.one_apply]
        by_cases hyx : y = x
        · subst hyx; rw [ite_pos' rfl, ite_pos' hx_cl, ite_pos' rfl]
        · rw [ite_neg' hyx]
          by_cases hy_cl : mczClean y
          · rw [ite_pos' hy_cl]
            have hne : (h7CoreVecEquiv m a d).symm (toCore y) ≠ (h7CoreVecEquiv m a d).symm (toCore x) := by
              intro h; apply hyx
              have h1 := (h7CoreVecEquiv m a d).symm.injective h
              rw [hclean_eq_ofCore y hy_cl, hclean_eq_ofCore x hx_cl, h1]
            rw [ite_neg' hne]
          · rw [ite_neg' hy_cl]
    | succ k ih =>
        intro y x hx_cl
        rw [pow_succ', pow_succ']
        exact hmul_clean V_step_full (V_step_full ^ k) V_step_core (V_step_core ^ k)
          hstep_clean ih y x hx_cl
  -- Connect `(unitaryEvol A x) ^ r = unitaryEvol A (-(num:ℝ) / J)`!
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hUx_pow : (unitaryEvol A x) ^ r = unitaryEvol A (-(num:ℝ) / J) := by
    have hpow_gen : ∀ k : ℕ, (unitaryEvol A x) ^ k = unitaryEvol A ((k : ℝ) * x) := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ih, ← unitaryEvol_add]; congr 1; push_cast; ring
    rw [hpow_gen r]; congr 1; dsimp only [x]; exact mul_div_cancel₀ (-(num:ℝ) / J) hr_pos.ne'
  -- Now prove the vector error bound for any `ref` and unit vector `ψ`!
  intro ref _ _ ψ hψ
  set V_comp_split := reindexMat (h7FullVecEquiv m a d)
    (Complex.exp (Complex.I * (φ_tot : ℂ)) • evalCliffordTWord (finiteSim p_g num J r w_ctrl))
  set V_targ_split := reindexMat (h7FullVecEquiv m a d) (V_step_full ^ r)
  set v_comp := Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := ref) V_comp_split) (embedClean ψ)
  set v_targ := Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := ref) V_targ_split) (embedClean ψ)
  set v_id := embedClean (w := QubitVec (h7AncCount m a))
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := ref) (unitaryEvol A (-(num:ℝ) / J))) ψ)
  -- Part A: Synthesis error `‖v_comp - v_targ‖ ≤ 3 * r * δ_W`
  have hpartA : ‖v_comp - v_targ‖ ≤ 3 * (r : ℝ) * δ_W := by
    have hdiff : v_comp - v_targ =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := ref) (V_comp_split - V_targ_split))
          (embedClean ψ) := by
      ext ⟨a₁, d₁, r₁⟩
      simp only [v_comp, v_targ, PiLp.sub_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
        liftWorkRef, Matrix.of_apply, Matrix.sub_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
    rw [hdiff]
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := ref) (V_comp_split - V_targ_split))
            (embedClean ψ)‖
        ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := ref) (V_comp_split - V_targ_split))‖ *
            ‖embedClean (w := QubitVec (h7AncCount m a)) ψ‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖liftWorkRef (ref := ref) (V_comp_split - V_targ_split)‖ * 1 := by
          rw [Matrix.l2_opNorm_toEuclideanCLM, embedClean_norm, hψ]
      _ ≤ ‖V_comp_split - V_targ_split‖ := by rw [mul_one]; exact liftWorkRef_opNorm_le _
      _ ≤ ‖Complex.exp (Complex.I * (φ_tot : ℂ)) • evalCliffordTWord (finiteSim p_g num J r w_ctrl) -
            V_step_full ^ r‖ := by
          rw [← reindexMat_sub]; exact reindexMat_l2_opNorm_le _ _
      _ ≤ 3 * (r : ℝ) * δ_W := hφ_tot
  -- Part B: Clean-sim OAA/Taylor error `‖v_targ - v_id‖ = ‖core_targ - core_id‖ ≤ r * √(16 * 2^(-m))`
  have hpartB : ‖v_targ - v_id‖ ≤ (r : ℝ) * Real.sqrt (16 * (2 : ℝ) ^ (-(m : ℤ))) := by
    -- Relate `v_targ - v_id` norm to `V_step_core ^ r` norm!
    set v_core := Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := ref) (V_step_core ^ r)) (embedClean ψ)
    set v_core_id := embedClean (w := QubitVec (h7CoreAncCount m a))
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := ref) (unitaryEvol A (-(num:ℝ) / J))) ψ)
    have hnorm_eq : ‖v_targ - v_id‖ = ‖v_core - v_core_id‖ := by
      have hsq : ‖v_targ - v_id‖ ^ 2 = ‖v_core - v_core_id‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        -- Map `ac : QubitVec (h7CoreAncCount m a)` into `af : QubitVec (h7AncCount m a)` padded with 0s
        let padAnc (ac : QubitVec (h7CoreAncCount m a)) : QubitVec (h7AncCount m a) := fun s =>
          if h : s.val < h7CoreAncCount m a then ac ⟨s.val, h⟩ else 0
        have hpad_inj : Function.Injective padAnc := fun a₁ a₂ h => funext fun s => by
          have := congrFun h ⟨s.val, by have := s.isLt; unfold h7AncCount; omega⟩
          simpa [padAnc, s.isLt] using this
        have hpad_0 : padAnc 0 = 0 := funext fun s => by simp [padAnc]
        -- Check `h7FullVecEquiv (af, dv)` has `mczClean ↔ af ∈ range padAnc`!
        have hmcz_iff : ∀ (af : QubitVec (h7AncCount m a)) (dv : QubitVec d),
            mczClean (h7FullVecEquiv m a d (af, dv)) ↔
              ∀ s : Fin (h7AncCount m a), h7CoreAncCount m a ≤ s.val → af s = 0 := by
          intro af dv
          constructor
          · intro hcl s hs
            have hu_eq : h7FullWireEquiv m a d (.inl s) =
                ⟨h7CoreTotal m a d + (s.val - h7CoreAncCount m a), by
                  have := s.isLt; unfold h7Total h7AncCount at *; omega⟩ := by
              simp [h7FullWireEquiv, show ¬ s.val < h7CoreAncCount m a by omega]
            have hval : h7FullVecEquiv m a d (af, dv) (h7FullWireEquiv m a d (.inl s)) = af s := by
              simp [h7FullVecEquiv]
            rw [← hval, hu_eq]
            by_cases hlt : s.val - h7CoreAncCount m a < h7CoreAncCount m a
            · have h1 := hcl.1 ⟨s.val - h7CoreAncCount m a, hlt⟩
              convert h1 using 2; apply Fin.ext; rw [offsetEmb_apply]
            · have h2 := hcl.2
              convert h2 using 2; apply Fin.ext; dsimp only; have := s.isLt; unfold h7AncCount at *; omega
          · intro h0
            refine ⟨fun s => ?_, ?_⟩
            · let sf : Fin (h7AncCount m a) := ⟨h7CoreAncCount m a + s.val, by
                have := s.isLt; unfold h7AncCount; omega⟩
              have hu : h7MczAncEmb m a d s = h7FullWireEquiv m a d (.inl sf) := by
                apply Fin.ext; simp [h7FullWireEquiv, sf, offsetEmb_apply]
              rw [hu]; simp only [h7FullVecEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
              exact h0 sf (by dsimp only [sf]; omega)
            · let sf : Fin (h7AncCount m a) := ⟨h7CoreAncCount m a + h7CoreAncCount m a, by
                unfold h7AncCount; omega⟩
              have hu : h7MczFlag m a d = h7FullWireEquiv m a d (.inl sf) := by
                apply Fin.ext; simp [h7FullWireEquiv, sf]
              rw [hu]; simp only [h7FullVecEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
              exact h0 sf (by dsimp only [sf]; omega)
        have htoCore_pad : ∀ (ac : QubitVec (h7CoreAncCount m a)) (dv : QubitVec d),
            (h7CoreVecEquiv m a d).symm (toCore (h7FullVecEquiv m a d (padAnc ac, dv))) = (ac, dv) := by
          intro ac dv
          ext r
          · simp only [h7CoreVecEquiv, Equiv.coe_fn_symm_mk, toCore]
            have h1 : h7CoreEmb m a d (h7CoreWireEquiv m a d (.inl r)) =
                h7FullWireEquiv m a d (.inl ⟨r.val, by have := r.isLt; unfold h7AncCount; omega⟩) := by
              simp [h7FullWireEquiv, r.isLt]
            rw [h1]; simp [h7FullVecEquiv, padAnc, r.isLt]
          · simp only [h7CoreVecEquiv, Equiv.coe_fn_symm_mk, toCore]
            have h1 : h7CoreEmb m a d (h7CoreWireEquiv m a d (.inr r)) =
                h7FullWireEquiv m a d (.inr r) := rfl
            rw [h1]; simp [h7FullVecEquiv]
        -- Entry equality for `v_targ` and `v_id`
        have hentry : ∀ (af : QubitVec (h7AncCount m a)) (dv : QubitVec d) (rf : ref),
            (v_targ - v_id).ofLp (af, (dv, rf)) =
            if h : ∀ s : Fin (h7AncCount m a), h7CoreAncCount m a ≤ s.val → af s = 0 then
              (v_core - v_core_id).ofLp
                ((fun r : Fin (h7CoreAncCount m a) => af ⟨r.val, by have := r.isLt; unfold h7AncCount; omega⟩),
                 (dv, rf))
            else 0 := by
          intro af dv rf
          have hvtarg : v_targ.ofLp (af, (dv, rf)) =
              ∑ dv' : QubitVec d,
                (V_step_full ^ r) (h7FullVecEquiv m a d (af, dv)) (h7FullVecEquiv m a d (0, dv')) *
                  ψ.ofLp (dv', rf) := by
            simp only [v_targ, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
              liftWorkRef, Matrix.of_apply, embedClean, Fintype.sum_prod_type]
            rw [Finset.sum_eq_single (0 : QubitVec (h7AncCount m a))]
            · refine Finset.sum_congr rfl fun dv' _ => ?_
              rw [Finset.sum_eq_single rf]
              · simp [V_targ_split, reindexMat]
              · intro rf' _ hrf'; simp [Ne.symm hrf']
              · simp
            · intro b _ hb; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hb]
            · simp
          have hvcore : ∀ ac : QubitVec (h7CoreAncCount m a),
              v_core.ofLp (ac, (dv, rf)) =
              ∑ dv' : QubitVec d,
                (V_step_core ^ r) (ac, dv) (0, dv') * ψ.ofLp (dv', rf) := fun ac => by
            simp only [v_core, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
              liftWorkRef, Matrix.of_apply, embedClean, Fintype.sum_prod_type]
            rw [Finset.sum_eq_single (0 : QubitVec (h7CoreAncCount m a))]
            · refine Finset.sum_congr rfl fun dv' _ => ?_
              rw [Finset.sum_eq_single rf]
              · simp
              · intro rf' _ hrf'; simp [Ne.symm hrf']
              · simp
            · intro b _ hb; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hb]
            · simp
          simp only [PiLp.sub_apply, hvtarg]
          by_cases hcl : ∀ s : Fin (h7AncCount m a), h7CoreAncCount m a ≤ s.val → af s = 0
          · rw [dite_eq_left_of_eq_true (eq_true hcl)]
            let ac : QubitVec (h7CoreAncCount m a) := fun r => af ⟨r.val, by have := r.isLt; unfold h7AncCount; omega⟩
            have haf_eq : af = padAnc ac := funext fun s => by
              simp only [padAnc, ac]
              split_ifs with hs
              · rfl
              · exact hcl s (by omega)
            rw [hvcore ac]
            have hsum_eq : (∑ dv' : QubitVec d,
                (V_step_full ^ r) (h7FullVecEquiv m a d (af, dv)) (h7FullVecEquiv m a d (0, dv')) * ψ.ofLp (dv', rf)) =
                ∑ dv' : QubitVec d, (V_step_core ^ r) (ac, dv) (0, dv') * ψ.ofLp (dv', rf) := by
              refine Finset.sum_congr rfl fun dv' _ => ?_
              have hx_cl : mczClean (h7FullVecEquiv m a d (0, dv')) := (hmcz_iff 0 dv').mpr (fun _ _ => rfl)
              have hy_cl : mczClean (h7FullVecEquiv m a d (af, dv)) := (hmcz_iff af dv).mpr hcl
              rw [hpow_clean r _ _ hx_cl, ite_pos' hy_cl, haf_eq, htoCore_pad ac dv, ← hpad_0, htoCore_pad 0 dv']
            rw [hsum_eq]
            have hid_eq : v_id.ofLp (af, (dv, rf)) = v_core_id.ofLp (ac, (dv, rf)) := by
              simp only [v_id, v_core_id, embedClean]
              have h0_iff : af = 0 ↔ ac = 0 := by
                rw [haf_eq, ← hpad_0]; exact hpad_inj.eq_iff
              by_cases h0 : ac = 0
              · rw [ite_pos' (h0_iff.mpr h0), ite_pos' h0]
              · rw [ite_neg' (mt h0_iff.mp h0), ite_neg' h0]
            rw [hid_eq]
          · rw [dite_eq_right_of_eq_false (eq_false hcl)]
            have hsum0 : ∑ dv' : QubitVec d,
                (V_step_full ^ r) (h7FullVecEquiv m a d (af, dv)) (h7FullVecEquiv m a d (0, dv')) * ψ.ofLp (dv', rf) = 0 :=
              Finset.sum_eq_zero fun dv' _ => by
                have hx_cl : mczClean (h7FullVecEquiv m a d (0, dv')) := (hmcz_iff 0 dv').mpr (fun _ _ => rfl)
                have hy_ncl : ¬ mczClean (h7FullVecEquiv m a d (af, dv)) := mt (hmcz_iff af dv).mp hcl
                rw [hpow_clean r _ _ hx_cl, ite_neg' hy_ncl, zero_mul]
            have haf_ne0 : af ≠ 0 := fun h => hcl fun s _ => congrFun h s
            rw [hsum0]; simp [v_id, embedClean, haf_ne0]
        -- Collapse outer sum over `af` to `Finset.univ.image padAnc`!
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image padAnc)) (fun af _ haf => by
          have hnot : ¬ (∀ s : Fin (h7AncCount m a), h7CoreAncCount m a ≤ s.val → af s = 0) := by
            intro hok; apply haf; rw [Finset.mem_image]
            refine ⟨fun r => af ⟨r.val, by have := r.isLt; unfold h7AncCount; omega⟩, Finset.mem_univ _,
              funext fun s => by simp only [padAnc]; split_ifs with hs; rfl; exact (hok s (by omega)).symm⟩
          refine Finset.sum_eq_zero fun dv _ => Finset.sum_eq_zero fun rf _ => ?_
          rw [hentry af dv rf, dite_eq_right_of_eq_false (eq_false hnot)]; simp)]
        rw [Finset.sum_image (fun _ _ _ _ h => hpad_inj h)]
        refine Finset.sum_congr rfl fun ac _ => Finset.sum_congr rfl fun dv _ =>
          Finset.sum_congr rfl fun rf _ => ?_
        have hok : ∀ s : Fin (h7AncCount m a), h7CoreAncCount m a ≤ s.val → padAnc ac s = 0 := fun s hs => by
          simp [padAnc, show ¬ s.val < h7CoreAncCount m a by omega]
        rw [hentry (padAnc ac) dv rf, dite_eq_left_of_eq_true (eq_true hok)]
        have hac : (fun r : Fin (h7CoreAncCount m a) =>
            padAnc ac ⟨r.val, by have := r.isLt; unfold h7AncCount; omega⟩) = ac :=
          funext fun r => by simp [padAnc, r.isLt]
        rw [hac]
      nlinarith [norm_nonneg (v_targ - v_id), norm_nonneg (v_core - v_core_id)]
    rw [hnorm_eq]
    have hstep_err : ∀ φ : EuclideanSpace ℂ (QubitVec d × ref), ‖φ‖ = 1 →
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := ref) V_step_core) (embedClean φ) -
          embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := ref) (unitaryEvol A x)) φ)‖ ≤
        Real.sqrt (16 * (2 : ℝ) ^ (-(m : ℤ))) := by
      intro φ hφ
      have hsq := clean_step_vec_error (ref := ref) hV_core_u hUx_u hblock φ hφ
      have hsq' : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := ref) V_step_core) (embedClean φ) -
          embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := ref) (unitaryEvol A x)) φ)‖ ^ 2 ≤
          16 * (2 : ℝ) ^ (-(m : ℤ)) := by linarith
      exact Real.le_sqrt_of_sq_le hsq'
    have htot := clean_iter_vec_error hV_core_u hUx_u hstep_err r ψ hψ
    rw [hUx_pow] at htot
    exact htot
  -- Triangle inequality: `‖v_comp - v_id‖ ≤ ‖v_comp - v_targ‖ + ‖v_targ - v_id‖`
  calc ‖v_comp - v_id‖ ≤ ‖v_comp - v_targ‖ + ‖v_targ - v_id‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 3 * (r : ℝ) * δ_W + (r : ℝ) * Real.sqrt (16 * (2 : ℝ) ^ (-(m : ℤ))) := add_le_add hpartA hpartB

end WUP.GeneralTomography.SynthesisWork

