import WUP.GeneralTomography.StructuralFiniteRetainedInput
import WUP.GeneralTomography.StructuralFiniteSim
import WUP.GeneralTomography.StructuralRetainedCounts

noncomputable section
namespace WUP.GeneralTomography
open BigOperators Matrix WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding SynthesisWork
open scoped Matrix.Norms.L2Operator Kronecker
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {D : Type} {d m a k : ℕ}

def finiteRetainedWorkCap (p m G Bctrl L : ℕ) : ℕ :=
  G * retainedUnitCap p Bctrl +
    prepWorkCap p (h7QLen m) (1 + m * (L + Nat.clog 2 m))

/-- Every non-idle pulse is exactly the reusable simulation word constructed from
a traced control and integer Taylor weights for a bounded rational step. -/
def FiniteRetainedGenerated (p r G Bctrl L : ℕ) (δ : ℝ)
    (word : List (CliffordTGate (h7Total m a d))) : Prop :=
  word = [] ∨
  ∃ (num den : ℕ) (w : List (CliffordTGate (h6Total (h7QLen m) m a d)))
    (U : Matrix (QubitVec (a+d)) (QubitVec (a+d)) ℂ) (t : ℕ),
    0 < num ∧ 0 < den ∧ Nat.clog 2 (den*r) ≤ L ∧
    |(-(num:ℝ) / den) / (r : ℝ)| ≤ 1 / 2 ∧
    word = finiteSim p num den r w ∧
    FiniteTrace p Bctrl G δ
      (ctrlEmbeddedMat (h6En (h7QLen m) m a d) (h6ShDataEmb (h7QLen m) m a d) U) w t ∧
    t + prepWork p (taylorPrepWeight m num (den*r)) ≤ finiteRetainedWorkCap p m G Bctrl L

def FiniteRetainedGeneratedFor [Fintype D] [DecidableEq D] (e : D ≃ QubitVec d) (target : Matrix D D ℂ) (p r G Bctrl L : ℕ) (δ : ℝ)
    (word : List (CliffordTGate (h7Total m a d))) : Prop :=
  (target = 1 ∧ word = []) ∨
  ∃ (num den : ℕ) (w : List (CliffordTGate (h6Total (h7QLen m) m a d)))
    (U : Matrix (QubitVec (a+d)) (QubitVec (a+d)) ℂ) (A : HermitianMat (QubitVec d) ℂ) (t : ℕ),
    0 < num ∧ 0 < den ∧ Nat.clog 2 (den*r) ≤ L ∧
    |(-(num:ℝ) / den) / (r : ℝ)| ≤ 1 / 2 ∧
    U ∈ Matrix.unitaryGroup _ ℂ ∧
    zeroBlock (fun p q : QubitVec a × QubitVec d =>
      U (splitAddEquiv a d p) (splitAddEquiv a d q)) = A.mat ∧
    reindexMat e (unitaryEvol A (-(num:ℝ) / den)) = target ∧
    word = finiteSim p num den r w ∧
    FiniteTrace p Bctrl G δ
      (ctrlEmbeddedMat (h6En (h7QLen m) m a d) (h6ShDataEmb (h7QLen m) m a d) U) w t ∧
    t + prepWork p (taylorPrepWeight m num (den*r)) ≤ finiteRetainedWorkCap p m G Bctrl L

theorem FiniteRetainedGeneratedFor.generated [Fintype D] [DecidableEq D]
    {e : D ≃ QubitVec d} {target : Matrix D D ℂ} {p r G Bctrl L : ℕ} {δ : ℝ}
    {word : List (CliffordTGate (h7Total m a d))}
    (h : FiniteRetainedGeneratedFor (m:=m) (a:=a) e target p r G Bctrl L δ word) :
    FiniteRetainedGenerated (m:=m) (a:=a) (d:=d) p r G Bctrl L δ word := by
  rcases h with h | ⟨num,den,w,U,A,t,hn,hd,hL,hx,_,_,_,hrest⟩
  · exact Or.inl h.2
  exact Or.inr ⟨num,den,w,U,t,hn,hd,hL,hx,hrest⟩

private lemma finiteRetainedSimPulse [Fintype D] [DecidableEq D] {dQ : ℕ} (e : D ≃ QubitVec dQ)
    (U_vhat : Matrix D D ℂ) (p r m a G Bctrl L : ℕ)
    (hp : 1 ≤ p) (hr : 1 ≤ r) (δ ξ_sim : ℝ) (hδ : 0 ≤ δ) (hξ : 0 ≤ ξ_sim)
    (hbudget : retainedSimErr p r m δ ≤ ξ_sim)
    (henc : U_vhat = 1 ∨ ∃ num den, Nat.clog 2 (den*r) ≤ L ∧ FiniteRetainedSimInput e U_vhat m a r G δ num den p Bctrl) :
    ∃ (word : List (CliffordTGate (h7Total m a dQ))) (phase : ℝ),
      word.length ≤ retainedSimGates unconditionalFiniteSynthSpec p r m a G ∧
      FiniteRetainedGeneratedFor (m:=m) (a:=a) e U_vhat p r G Bctrl L δ word ∧
      let V_sim := reindexMat (retainedSimEquiv e m a)
        (Complex.exp (Complex.I * (phase : ℂ)) • evalCliffordTWord word)
      ∀ ψ : EuclideanSpace ℂ D, ‖ψ‖ = 1 →
      let φ_in : EuclideanSpace ℂ (QubitVec (h7AncCount m a) × D) :=
        WithLp.toLp 2 (fun p => if p.1 = 0 then ψ.ofLp p.2 else 0)
      let φ_c := Matrix.toEuclideanCLM (𝕜 := ℂ) V_sim φ_in
      let φ_i : EuclideanSpace ℂ (QubitVec (h7AncCount m a) × D) :=
        WithLp.toLp 2 (fun p => if p.1 = 0 then (Matrix.toEuclideanCLM (𝕜 := ℂ) U_vhat ψ).ofLp p.2 else 0)
      ‖φ_c - φ_i‖ ≤ ξ_sim := by
  rcases henc with h | ⟨num, den, hdenL, w, U_A, H_norm, hnum, hden, hx, hU, hA, hgen, hEvol_norm⟩
  · subst U_vhat
    refine ⟨[], 0, Nat.zero_le _, Or.inl ⟨rfl,rfl⟩, ?_⟩
    have hone : reindexMat (retainedSimEquiv e m a) (1 : Matrix _ _ ℂ) = 1 := by
      ext i j
      simp [reindexMat, Matrix.one_apply]
    intro V_sim ψ _ φ_in φ_c φ_i
    have hz : φ_c - φ_i = 0 := by
      ext ⟨x,y⟩
      simp [φ_c, φ_i, φ_in, V_sim, evalCliffordTWord, hone]
    rw [hz, norm_zero]
    exact hξ
  obtain ⟨hG, herr⟩ := hgen.sound
  let t_sim : ℝ := -(num:ℝ) / den
  obtain ⟨hL, _, φ_sim, hφ_sim⟩ :=
    eval_finiteSim p hp num den hnum hden r hr hx w U_A hU H_norm hA G hG δ hδ herr
  let w_sim := finiteSim p num den r w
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
          · simp only [↓reduceIte]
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
  refine ⟨w_sim, φ_sim, hL, Or.inr ?_, hvec_err⟩
  obtain ⟨t, ht, hcost⟩ := hgen.work
  refine ⟨num, den, w, U_A, H_norm, t, hnum, hden, hdenL, hx, hU, hA, hEvol_norm, rfl, ht, Nat.add_le_add hcost ?_⟩
  have hxrat : |(-(num:ℝ) / den) / (r : ℝ)| = (num:ℝ) / ((den*r:ℕ):ℝ) := by
    rw [neg_div, neg_div, abs_neg, abs_of_pos (by positivity), div_div, Nat.cast_mul]
  obtain ⟨_, _, _, hT⟩ := taylorPrepWeight_spec m num (den*r) (by positivity) hxrat hx
  exact prepWork_le p hp _ _ (hT.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left m (Nat.add_le_add_right hdenL _)) _))


theorem finiteRetainedSimSeq_tvDist_le {X B_bank Y : Type} [Fintype X] [DecidableEq X]
    [Fintype B_bank] [DecidableEq B_bank] [Fintype Y]
    (e : X × (B_bank × B_bank) ≃ QubitVec d) (ψ : Ket B_bank)
    (U : Fin k → Matrix (X × (B_bank × B_bank)) (X × (B_bank × B_bank)) ℂ)
    (hU : ∀ j, U j ∈ Matrix.unitaryGroup _ ℂ)
    (p r m a G Bctrl L : ℕ)
    (hp : 1 ≤ p) (hr : 1 ≤ r) (δ ξ : ℝ) (hδ : 0 ≤ δ) (hξ : 0 ≤ ξ)
    (hbudget : retainedSimErr p r m δ ≤ ξ)
    (henc : ∀ j, U j = 1 ∨ ∃ num den, Nat.clog 2 (den*r) ≤ L ∧ FiniteRetainedSimInput e (U j) m a r G δ num den p Bctrl) :
    ∃ (words : Fin k → List (CliffordTGate (h7Total m a d))) (phase : Fin k → ℝ),
      (∀ j, (words j).length ≤ retainedSimGates unconditionalFiniteSynthSpec p r m a G) ∧
      (∀ i, FiniteRetainedGeneratedFor (m:=m) (a:=a) e (U i) p r G Bctrl L δ (words i)) ∧
      ∀ (Λ : POVM Y (X × B_bank)) (ρ : MState (X × B_bank)),
        tvDist ((cleanTwoBankSeqPOVM ψ k (retainedSimEval e words phase)
          (retainedSimEval_unitary e words phase) Λ).measure ρ)
          ((idealTwoBankSeqPOVM ψ k U hU Λ).measure ρ) ≤ k * ξ := by
  choose words phase hlen hgen herr using fun j =>
    finiteRetainedSimPulse e (U j) p r m a G Bctrl L hp hr δ ξ hδ hξ hbudget (henc j)
  refine ⟨words, phase, hlen, hgen, fun Λ ρ => ?_⟩
  simpa using cleanTwoBankSeq_tvDist_le ψ k (retainedSimEval e words phase)
    (retainedSimEval_unitary e words phase) U hU (fun _ => ξ) (fun _ => hξ) herr Λ ρ

private lemma finiteRetainedInit_law {B h M P : ℕ} {R Y : Type}
    [Fintype R] [DecidableEq R] [Fintype Y]
    (Λ : POVM Y ((Fin B → Fin h → R) × BankBits M P)) (ω : MState R) :
    (pullbackPOVM_equiv (retainedDomEquiv B h R)
      (ancillaUnitaryPullbackPOVM 1 (one_mem _) (zeroBankKet M P) Λ)).measure
      (ω ⊗ᴹ^ (B*h)) =
    Λ.measure (productMState (productMState ω h) B ⊗ᴹ MState.pure (zeroBankKet M P)) := by
  rw [pullbackPOVM_equiv_measure _ _ _ (productMState (productMState ω h) B)
    (fun x y => tensorPow_block_entry ω B h x y)]
  have hid : ∀ ρ : MState ((Fin B → Fin h → R) × BankBits M P),
      mstateConj 1 (one_mem _) ρ = ρ := by
    intro ρ
    apply MState.ext_m
    rw [mstateConj_m, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
  ext y
  rw [ancillaUnitaryPullbackPOVM_measure, hid]

theorem finiteRetainedCounts_cert {n K M B h T : ℕ} (P N : ℕ)
    (Rbar : Fin M → HermitianMat (Fin h → Fin K → QubitVec n) ℂ)
    (b_star : ℝ) (p_bits : ℕ) (p r m a G Bctrl L : ℕ)
    (hp : 1 ≤ p) (hr : 1 ≤ r) (δ ξ : ℝ) (hδ : 0 ≤ δ) (hξ : 0 ≤ ξ)
    (hbudget : retainedSimErr p r m δ ≤ ξ / (6 * (T : ℝ)))
    (henc : ∀ (c : Fin (2 ^ (T * p_bits))) (j : Fin T) (i : Fin (j.val + 1)),
      retainedPulse B P N Rbar b_star p_bits c j i = 1 ∨
      ∃ num den, Nat.clog 2 (den*r) ≤ L ∧ FiniteRetainedSimInput (retainedDataEquiv (retainedBatchEquiv B h K n) M P)
        (retainedPulse B P N Rbar b_star p_bits c j i) m a r G δ num den p Bctrl) :
    ∃ Λ : Fin (2 ^ (T * p_bits)) → Fin T →
        POVM (Fin M → Fin (N + 1)) (Fin (B * h) → Fin K → QubitVec n),
      (∀ c j, ResetCert
        ((Equiv.piCongrRight fun _ => retainedFlatEquiv K n).trans (retainedFlatEquiv (B*h) (K*n)))
        (Λ c j) (T * retainedSimGates unconditionalFiniteSynthSpec p r m a G)
        (h7Total m a (B*h*(K*n) + ((M+P)+(M+P))))
        (T * (h7AncCount m a + (M+P)) + (B*h*(K*n) + (M+P)))) ∧
      (∀ c (j : Fin T), ∃ (words : Fin (j.val + 1) →
          List (CliffordTGate (h7Total m a (B*h*(K*n) + ((M+P)+(M+P))))))
          (phase : Fin (j.val + 1) → ℝ),
        (∀ i, (words i).length ≤ retainedSimGates unconditionalFiniteSynthSpec p r m a G) ∧
        (∀ i, FiniteRetainedGeneratedFor (m:=m) (a:=a) (retainedDataEquiv (retainedBatchEquiv B h K n) M P)
          (retainedPulse B P N Rbar b_star p_bits c j i)
          p r G Bctrl L δ (words i)) ∧
        Λ c j = pullbackPOVM_equiv (retainedDomEquiv B h (Fin K → QubitVec n))
          (ancillaUnitaryPullbackPOVM 1 (one_mem _) (zeroBankKet M P)
            (cleanTwoBankSeqPOVM (zeroBankKet M P) (j.val + 1)
              (retainedSimEval (retainedDataEquiv (retainedBatchEquiv B h K n) M P) words phase)
              (retainedSimEval_unitary _ _ _) (compBankReadoutPOVM M P N)))) ∧
      ∀ (ω : MState (Fin K → QubitVec n)) c j,
        tvDist ((Λ c j).measure (ω ⊗ᴹ^ (B*h)))
          (structuralIdealCountLaw P N Rbar b_star
            (productMState (productMState ω h) B) p_bits c j) ≤ ξ / 6 := by
  let e := retainedDataEquiv (retainedBatchEquiv B h K n) M P
  let F := retainedDomEquiv B h (Fin K → QubitVec n)
  let E := (Equiv.piCongrRight fun _ : Fin (B*h) => retainedFlatEquiv K n).trans
    (retainedFlatEquiv (B*h) (K*n))
  choose words phase hlen hgen herr using fun c (j : Fin T) =>
    finiteRetainedSimSeq_tvDist_le (Y := Fin M → Fin (N+1)) e (zeroBankKet M P)
      (retainedPulse B P N Rbar b_star p_bits c j) (fun _ => unitaryEvol_unitary _ _)
      p r m a G Bctrl L hp hr δ (ξ / (6 * (T : ℝ))) hδ (by positivity) hbudget (henc c j)
  let L := fun c (j : Fin T) =>
    cleanTwoBankSeqPOVM (zeroBankKet M P) (j.val + 1)
      (retainedSimEval e (words c j) (phase c j)) (retainedSimEval_unitary _ _ _)
      (compBankReadoutPOVM M P N)
  refine ⟨fun c j => pullbackPOVM_equiv F
    (ancillaUnitaryPullbackPOVM 1 (one_mem _) (zeroBankKet M P) (L c j)), ?_,
    fun c j => ⟨words c j, phase c j, hlen c j, hgen c j, rfl⟩, ?_⟩
  · intro c j
    exact ResetEffects.mono (retainedMeasure_cert M P N F E (words c j) (phase c j) (hlen c j))
      (Nat.mul_le_mul_right _ j.isLt) le_rfl
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ j.isLt) _)
  · intro ω c j
    dsimp only [F]
    rw [finiteRetainedInit_law]
    refine (herr c j (compBankReadoutPOVM M P N)
      (productMState (productMState ω h) B ⊗ᴹ MState.pure (zeroBankKet M P))).trans ?_
    have ht : 0 < (T : ℝ) := by exact_mod_cast (Nat.zero_le j.val).trans_lt j.isLt
    calc
      _ ≤ (T : ℝ) * (ξ / (6 * (T : ℝ))) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr j.isLt) (by positivity)
      _ = ξ / 6 := by field_simp

end WUP.GeneralTomography
