import WUP.FermionicPool.Table3Empirical
import WUP.FermionicPool.Table3Row12FullList

/-! Random-matching schedules with the signed samples retained for fixed-point readout. -/
noncomputable section

namespace WUP.FermionicPool

open BigOperators Matrix WUP.Foundations
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

set_option maxHeartbeats 1600000

/-- The concentration argument of `randomMatchingSched_ub`, retaining its specific
schedule. The public existential alone cannot identify which samples were used. -/
theorem randomMatchingSched_explicit_ub {n : ℕ} (hn : 2 ≤ n)
    (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let L := H.lambdaH / ε
    ∃ N : ℕ,
      (N : ℝ) ≤ 256 * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ) ∧
      (randomMatchingSched H hlam N).Bounded N ((2 * n) ^ 3 + 1) (16 * (2 * n) ^ 4 * (N + 1)) ∧
      ∀ ρ : MState (QubitVec n),
        probEvent ((randomMatchingSched H hlam N).toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ∀ T : Finset (Fin (2 * n)), (T.card = 2 ∨ T.card = 4) →
            |(AdaptiveBatchProtocol.transcriptOut t) T -
              gradVal H.mat ρ (majoranaWordHerm n T)| ≤ ε / 2) ≥ 1 - δ := by
  intro L
  have hn_pos : (0 : ℝ) < n := by positivity
  have h2n : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let N : ℕ := Nat.ceil (160 * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ))
  have hN_ge : 160 * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ) ≤ (N : ℝ) := Nat.le_ceil _
  have hN_le : (N : ℝ) ≤ 256 * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ) := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ 160 * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ) by
      have := paperLog_pos ((n : ℝ) / δ); positivity)
    have h1 : 1 ≤ (n : ℝ) ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ) := by
      have hpl := paperLog_ge_one ((n : ℝ) / δ)
      have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have hL2 : (1 : ℝ) ≤ L ^ 2 := by nlinarith
      have h12 : (1 : ℝ) ≤ (n : ℝ) ^ 2 * L ^ 2 := by nlinarith
      nlinarith
    linarith
  refine ⟨N, hN_le,
    (randomMatchingSched_bounded H hlam N).mono le_rfl (by
      have h1 : 2 * n ≤ (2 * n) ^ 3 := by
        calc 2 * n = (2 * n) * 1 := by ring
          _ ≤ (2 * n) * (2 * n) ^ 2 := Nat.mul_le_mul_left _ (Nat.one_le_pow 2 (2 * n) (by omega))
          _ = (2 * n) ^ 3 := by ring
      omega) le_rfl, ?_⟩
  intro ρ
  rw [probEvent_protocol_eq (randomMatchingSched_toIdeal H hlam N) _
      (fun est : Finset (Fin (2 * n)) → ℝ =>
        ∀ T : Finset (Fin (2 * n)), (T.card = 2 ∨ T.card = 4) →
          |est T - gradVal H.mat ρ (majoranaWordHerm n T)| ≤ ε / 2)]
  let allT : Finset (Finset (Fin (2 * n))) :=
    Finset.univ.filter (fun T : Finset (Fin (2 * n)) => T.card = 2 ∨ T.card = 4)
  have hallT_card : (allT.card : ℝ) ≤ (2 * (n : ℝ)) ^ 4 := by
    have hsub : allT ⊆ Finset.powersetCard 2 Finset.univ ∪ Finset.powersetCard 4 Finset.univ := by
      intro T hT
      simp only [allT, Finset.mem_filter, Finset.mem_univ, true_and] at hT
      rcases hT with h2 | h4
      · exact Finset.mem_union_left _ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h4⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hle
    have hc2 : (2 * n).choose 2 ≤ (2 * n) ^ 2 := by
      calc (2 * n).choose 2 = n * (2 * n - 1) := by
            rw [Nat.choose_two_right, mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
        _ ≤ (2 * n) * (2 * n) := Nat.mul_le_mul (by omega) (by omega)
        _ = (2 * n) ^ 2 := by ring
    have hc4 : 24 * (2 * n).choose 4 ≤ (2 * n) ^ 4 := by
      have hdesc := Nat.descFactorial_eq_factorial_mul_choose (2 * n) 4
      have h4f : Nat.factorial 4 = 24 := by decide
      rw [h4f] at hdesc; rw [← hdesc]
      exact Nat.descFactorial_le_pow (2 * n) 4
    have hsum_le : (2 * n).choose 2 + (2 * n).choose 4 ≤ (2 * n) ^ 4 := by
      have h2le4 : (2 * n) ^ 2 * 16 ≤ (2 * n) ^ 4 := by
        have : 16 ≤ (2 * n) ^ 2 := by nlinarith
        nlinarith
      omega
    exact_mod_cast (hle.trans hsum_le)
  rw [ge_iff_le]
  have hcompl : 1 - probEvent (AdaptiveBatchProtocol.transcriptLaw (randomMatchingProtocol H hlam N)
      (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => ∀ T : Finset (Fin (2 * n)), (T.card = 2 ∨ T.card = 4) →
        |(AdaptiveBatchProtocol.transcriptOut t) T - gradVal H.mat ρ (majoranaWordHerm n T)| ≤ ε / 2) =
      probEvent (AdaptiveBatchProtocol.transcriptLaw (randomMatchingProtocol H hlam N)
        (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => ∃ T ∈ allT, ε / 2 < |(AdaptiveBatchProtocol.transcriptOut t) T -
        gradVal H.mat ρ (majoranaWordHerm n T)|) := by
    rw [← probEvent_compl]
    congr 1; funext t; apply propext
    simp only [allT, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le]
    exact exists_congr fun T => ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩
  suffices hbad : probEvent (AdaptiveBatchProtocol.transcriptLaw (randomMatchingProtocol H hlam N)
      (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => ∃ T ∈ allT, ε / 2 < |(AdaptiveBatchProtocol.transcriptOut t) T -
        gradVal H.mat ρ (majoranaWordHerm n T)|) ≤ δ by linarith
  refine (probEvent_biUnion_le _ allT _).trans ?_
  have hperT : ∀ T ∈ allT,
      probEvent (AdaptiveBatchProtocol.transcriptLaw (randomMatchingProtocol H hlam N)
        (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => ε / 2 < |(AdaptiveBatchProtocol.transcriptOut t) T -
          gradVal H.mat ρ (majoranaWordHerm n T)|) ≤ δ / (2 * (n : ℝ)) ^ 4 := by
    intro T hT
    have hTcard : T.card = 2 ∨ T.card = 4 := (Finset.mem_filter.mp hT).2
    unfold randomMatchingProtocol
    dsimp only
    let m := Fintype.card ((Equiv.Perm (Fin (2 * n)) × (H.ι × Bool)) × (Fin n → Bool))
    let eOut : Fin m ≃ (Equiv.Perm (Fin (2 * n)) × (H.ι × Bool)) × (Fin n → Bool) :=
      (Fintype.equivFin _).symm
    rw [probEvent_protocolMap (E := fun est : Finset (Fin (2 * n)) → ℝ =>
        ε / 2 < |est T - gradVal H.mat ρ (majoranaWordHerm n T)|),
      probEvent_protocolSeqSteps (E := fun outcomes : Fin N → Fin m =>
        ε / 2 < |(let hits := Finset.univ.filter (fun t : Fin N => permCovers (eOut (outcomes t)).1.1 T)
          if hits.card = 0 then 0
          else H.lambdaH * (hits.card : ℝ)⁻¹ *
            ∑ t ∈ hits, (if (eOut (outcomes t)).1.2.2 then (1 : ℝ) else -1) *
              matchingReadout (eOut (outcomes t)).1.1 T (eOut (outcomes t)).2) -
          gradVal H.mat ρ (majoranaWordHerm n T)|)]
    let stepCondDist : Equiv.Perm (Fin (2 * n)) → ProbDistribution ((H.ι × Bool) × (Fin n → Bool)) :=
      fun π => probBind (probBind (objectiveTermDist H hlam) fun _ => fairBoolDist)
        (fun ab => (matchingPOVM n π).measure
          (reversedShiftState (majoranaWordHerm n (H.supp ab.1))
            (if ab.2 then FermionicObjective.coeffSign (H.coeff ab.1)
             else -FermionicObjective.coeffSign (H.coeff ab.1)) ρ))
    have hcond_mean : ∀ π : Equiv.Perm (Fin (2 * n)), permCovers π T →
        probExpect (stepCondDist π)
          (fun r => (if r.1.2 then (1 : ℝ) else -1) * matchingReadout π T r.2) =
          gradVal H.mat ρ (majoranaWordHerm n T) / H.lambdaH := by
      intro π hcov
      dsimp [stepCondDist]
      rw [probExpect_bind, probExpect_bind]
      have hinner : ∀ a : H.ι, ∀ b : Bool,
          probExpect ((matchingPOVM n π).measure
            (reversedShiftState (majoranaWordHerm n (H.supp a))
              (if b then FermionicObjective.coeffSign (H.coeff a)
               else -FermionicObjective.coeffSign (H.coeff a)) ρ))
            (fun y => (if b then (1 : ℝ) else -1) * matchingReadout π T y) =
          (if b then (1 : ℝ) else -1) *
            (reversedShiftState (majoranaWordHerm n (H.supp a))
              (if b then FermionicObjective.coeffSign (H.coeff a)
               else -FermionicObjective.coeffSign (H.coeff a)) ρ).exp_val (majoranaWordHerm n T) := by
        intro a b; rw [probExpect_smul, matchingReadout_expect π T hcov]
      simp_rw [hinner]
      have hfair : ∀ a : H.ι,
          probExpect fairBoolDist (fun b =>
            (if b then (1 : ℝ) else -1) *
              (reversedShiftState (majoranaWordHerm n (H.supp a))
                (if b then FermionicObjective.coeffSign (H.coeff a)
                 else -FermionicObjective.coeffSign (H.coeff a)) ρ).exp_val (majoranaWordHerm n T)) =
          FermionicObjective.coeffSign (H.coeff a) *
            gradVal (majoranaWordHerm n (H.supp a)) ρ (majoranaWordHerm n T) := by
        intro a
        have ht : (fairBoolDist true : ℝ) = 1 / 2 := rfl
        have hf : (fairBoolDist false : ℝ) = 1 / 2 := rfl
        simp only [probExpect, Fintype.sum_bool, ht, hf, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul]
        have hca : majoranaWord n (H.supp a) * majoranaWord n T =
            majoranaWord n T * majoranaWord n (H.supp a) ∨
            majoranaWord n (H.supp a) * majoranaWord n T =
            -(majoranaWord n T * majoranaWord n (H.supp a)) := by
          rcases Nat.even_or_odd (H.supp a ∩ T).card with hev | hodd
          · exact Or.inl (majoranaWord_even_comm (Or.inl (H.supp_even a)) hev)
          · exact Or.inr (majoranaWord_even_anticomm (Or.inl (H.supp_even a)) hodd)
        have hshift := gradVal_single_involution_shift (majoranaWordHerm n (H.supp a))
          (majoranaWordHerm n T) (majoranaWord_sq_one n (H.supp a))
          (FermionicObjective.coeffSign_cases (H.coeff a)) ρ hca
        linarith
      simp_rw [hfair]
      have hobj : ∀ a : H.ι, (objectiveTermDist H hlam a : ℝ) = |H.coeff a| / H.lambdaH := fun _ => rfl
      simp only [probExpect, hobj]
      have hsum_grad : ∑ a : H.ι, |H.coeff a| / H.lambdaH *
          (FermionicObjective.coeffSign (H.coeff a) *
            gradVal (majoranaWordHerm n (H.supp a)) ρ (majoranaWordHerm n T)) =
          (∑ a : H.ι, H.coeff a * gradVal (majoranaWordHerm n (H.supp a)) ρ (majoranaWordHerm n T)) /
            H.lambdaH := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => ?_
        have habs := FermionicObjective.abs_mul_coeffSign (H.coeff a)
        calc |H.coeff a| / H.lambdaH * (FermionicObjective.coeffSign (H.coeff a) *
              gradVal (majoranaWordHerm n (H.supp a)) ρ (majoranaWordHerm n T))
            = (|H.coeff a| * FermionicObjective.coeffSign (H.coeff a)) *
              gradVal (majoranaWordHerm n (H.supp a)) ρ (majoranaWordHerm n T) / H.lambdaH := by ring
          _ = H.coeff a * gradVal (majoranaWordHerm n (H.supp a)) ρ (majoranaWordHerm n T) /
              H.lambdaH := by rw [habs]
      rw [hsum_grad]; congr 1
      unfold gradVal FermionicObjective.mat
      have hmat : (∑ a : H.ι, H.coeff a • majoranaWordHerm n (H.supp a)).mat =
          ∑ a : H.ι, (H.coeff a : ℂ) • majoranaWord n (H.supp a) := by
        simp [HermitianMat.mat_finset_sum]
      rw [hmat, majoranaWordHerm_mat, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
        Finset.mul_sum, Finset.smul_sum, Matrix.trace_sum, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, Matrix.mul_smul, smul_smul,
        mul_comm (Complex.I / 2 : ℂ) (H.coeff a : ℂ), ← smul_smul, Matrix.trace_smul]
      simp
    let eProd : (Fin N → Fin m) ≃
        (Fin N → Equiv.Perm (Fin (2 * n))) × (Fin N → (H.ι × Bool) × (Fin n → Bool)) :=
      { toFun := fun x => (fun t => (eOut (x t)).1.1, fun t => ((eOut (x t)).1.2, (eOut (x t)).2))
        invFun := fun pr t => eOut.symm ((pr.1 t, (pr.2 t).1), (pr.2 t).2)
        left_inv := fun x => by funext t; simp
        right_inv := fun ⟨πs, rs⟩ => by ext t <;> simp }
    let pPerm : ProbDistribution (Fin N → Equiv.Perm (Fin (2 * n))) :=
      probProdPi (fun _ : Fin N => uniformPermDist n)
    let pJointN : ProbDistribution ((Fin N → Equiv.Perm (Fin (2 * n))) ×
        (Fin N → (H.ι × Bool) × (Fin n → Bool))) :=
      probBind pPerm (fun πs => probProdPi (fun t : Fin N => stepCondDist (πs t)))
    have hlaw_eq : ∀ x : Fin N → Fin m,
        (probProdPi (fun _ : Fin N => (randomMatchingPOVM H hlam).measure (ρ ⊗ᴹ^ 1)) x : ℝ) =
        (pJointN (eProd x) : ℝ) := by
      intro x
      have hpair : eProd x = ((eProd x).1, (eProd x).2) := rfl
      have hb : (pJointN (eProd x) : ℝ) =
          (pPerm (eProd x).1 : ℝ) * (probProdPi (fun t : Fin N => stepCondDist ((eProd x).1 t)) (eProd x).2 : ℝ) := by
        rw [hpair]; exact probBind_apply pPerm (fun πs => probProdPi fun t => stepCondDist (πs t)) _ _
      rw [hb, probProdPi_apply, probProdPi_apply, probProdPi_apply, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun t _ => ?_
      have hm1 := randomizedSinglePOVM_measure_eq
        (probBind (uniformPermDist n) fun _ => probBind (objectiveTermDist H hlam) fun _ => fairBoolDist)
        (fun cfg => ⟨reversedShiftUnitary (majoranaWordHerm n (H.supp cfg.2.1))
          (if cfg.2.2 then FermionicObjective.coeffSign (H.coeff cfg.2.1)
           else -FermionicObjective.coeffSign (H.coeff cfg.2.1)), unitaryEvol_unitary _ _⟩)
        (fun cfg => matchingPOVM n cfg.1) ρ (x t)
      change ((randomMatchingPOVM H hlam).measure (ρ ⊗ᴹ^ 1) (x t) : ℝ) = _
      rw [randomMatchingPOVM, hm1]
      set z := eOut (x t)
      have hLHS : ((probBind (probBind (uniformPermDist n) fun _ =>
          probBind (objectiveTermDist H hlam) fun _ => fairBoolDist)
          (fun a => (matchingPOVM n a.1).measure
            (ρ.uConj ⟨reversedShiftUnitary (majoranaWordHerm n (H.supp a.2.1))
              (if a.2.2 then FermionicObjective.coeffSign (H.coeff a.2.1)
               else -FermionicObjective.coeffSign (H.coeff a.2.1)), unitaryEvol_unitary _ _⟩))) z : ℝ) =
          (uniformPermDist n z.1.1 : ℝ) *
            ((probBind (objectiveTermDist H hlam) fun _ => fairBoolDist) z.1.2 : ℝ) *
            ((matchingPOVM n z.1.1).measure
              (reversedShiftState (majoranaWordHerm n (H.supp z.1.2.1))
                (if z.1.2.2 then FermionicObjective.coeffSign (H.coeff z.1.2.1)
                 else -FermionicObjective.coeffSign (H.coeff z.1.2.1)) ρ) z.2 : ℝ) := by
        have h1 : (z : (Equiv.Perm (Fin (2 * n)) × H.ι × Bool) × (Fin n → Bool)) = (z.1, z.2) := rfl
        have h2 : z.1 = (z.1.1, z.1.2) := rfl
        conv_lhs => rw [h1, probBind_apply, h2, probBind_apply]
        rfl
      have hRHS : (uniformPermDist n ((eProd x).1 t) : ℝ) * (stepCondDist ((eProd x).1 t) ((eProd x).2 t) : ℝ) =
          (uniformPermDist n z.1.1 : ℝ) *
            (((probBind (objectiveTermDist H hlam) fun _ => fairBoolDist) z.1.2 : ℝ) *
            ((matchingPOVM n z.1.1).measure
              (reversedShiftState (majoranaWordHerm n (H.supp z.1.2.1))
                (if z.1.2.2 then FermionicObjective.coeffSign (H.coeff z.1.2.1)
                 else -FermionicObjective.coeffSign (H.coeff z.1.2.1)) ρ) z.2 : ℝ)) := by
        dsimp only [eProd, Equiv.coe_fn_mk, stepCondDist]
        change (uniformPermDist n z.1.1 : ℝ) * ((probBind _ _) (z.1.2, z.2) : ℝ) = _
        rw [probBind_apply]
      rw [hLHS, hRHS]; ring
    have hev_eq : probEvent (probProdPi (fun _ : Fin N => (randomMatchingPOVM H hlam).measure (ρ ⊗ᴹ^ 1)))
        (fun outcomes => ε / 2 <
          |(let hits := Finset.univ.filter (fun t : Fin N => permCovers (eOut (outcomes t)).1.1 T)
            if hits.card = 0 then 0
            else H.lambdaH * (hits.card : ℝ)⁻¹ *
              ∑ t ∈ hits, (if (eOut (outcomes t)).1.2.2 then (1 : ℝ) else -1) *
                matchingReadout (eOut (outcomes t)).1.1 T (eOut (outcomes t)).2) -
            gradVal H.mat ρ (majoranaWordHerm n T)|) =
        probExpect pPerm (fun πs =>
          let hits := Finset.univ.filter (fun t : Fin N => permCovers (πs t) T)
          probEvent (probProdPi (fun t : Fin N => stepCondDist (πs t)))
            (fun rs => ε / 2 <
              |(if hits.card = 0 then 0
                else H.lambdaH * (hits.card : ℝ)⁻¹ *
                  ∑ t ∈ hits, (if (rs t).1.2 then (1 : ℝ) else -1) *
                    matchingReadout (πs t) T (rs t).2) -
                gradVal H.mat ρ (majoranaWordHerm n T)|)) := by
      rw [probEvent_eq_expect]; unfold probExpect; simp_rw [hlaw_eq]
      let gJoint : ((Fin N → Equiv.Perm (Fin (2 * n))) × (Fin N → (H.ι × Bool) × (Fin n → Bool))) → ℝ :=
        fun pr =>
          (pJointN pr : ℝ) *
            (if ε / 2 <
              |(let hits := Finset.univ.filter (fun t : Fin N => permCovers (pr.1 t) T)
                if hits.card = 0 then 0
                else H.lambdaH * (hits.card : ℝ)⁻¹ *
                  ∑ t ∈ hits, (if (pr.2 t).1.2 then (1 : ℝ) else -1) *
                    matchingReadout (pr.1 t) T (pr.2 t).2) -
                gradVal H.mat ρ (majoranaWordHerm n T)| then (1 : ℝ) else 0)
      have hcomp : (∑ x : Fin N → Fin m, gJoint (eProd x)) = ∑ pr, gJoint pr :=
        Equiv.sum_comp eProd gJoint
      change (∑ x : Fin N → Fin m, gJoint (eProd x)) = _
      rw [hcomp]; change probExpect pJointN _ = _; rw [probExpect_bind]
      refine congrArg _ (funext fun πs => ?_); rw [probEvent_eq_expect]
    change probEvent (probProdPi (fun _ : Fin N => (randomMatchingPOVM H hlam).measure (ρ ⊗ᴹ^ 1))) _ ≤ _
    rw [hev_eq]
    set pT := probEvent (uniformPermDist n) (fun π => permCovers π T)
    have hpT_ge : 3 / (4 * (n : ℝ) ^ 2) ≤ pT := by
      rcases hTcard with h2 | h4
      · rw [show pT = 1 / (2 * (n : ℝ) - 1) from (uniformPerm_covers_prob hn T).1 h2]
        rw [div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith
      · rw [show pT = 3 / ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3)) from
          (uniformPerm_covers_prob hn T).2 h4]
        have hden : (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
        have hpos1 : 0 < (2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 3) := by nlinarith
        exact div_le_div_of_nonneg_left (by norm_num) hpos1 hden
    set μhits : ℝ := (N : ℝ) * pT
    have hμ_ge : 120 * L ^ 2 * paperLog ((n : ℝ) / δ) ≤ μhits := by
      dsimp [μhits]
      calc 120 * L ^ 2 * paperLog ((n : ℝ) / δ)
          = (160 * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ)) * (3 / (4 * (n : ℝ) ^ 2)) := by
            field_simp [hn_pos.ne']; ring
        _ ≤ (N : ℝ) * pT := mul_le_mul hN_ge hpT_ge (by positivity) (by positivity)
    have hpl_ge : 1 ≤ paperLog ((n : ℝ) / δ) := paperLog_ge_one _
    have hlog7 : Real.log (4 * (2 * (n : ℝ)) ^ 4 / δ) ≤ 7 * paperLog ((n : ℝ) / δ) := by
      have h1 : 4 * (2 * (n : ℝ)) ^ 4 / δ ≤ ((n : ℝ) / δ) ^ 10 := by
        have hnd : (2 : ℝ) ≤ (n : ℝ) / δ := by rw [le_div_iff₀ hδ0]; nlinarith only [h2n, hδ0, hδ1]
        have h64 : (64 : ℝ) ≤ ((n : ℝ) / δ) ^ 6 :=
          (by norm_num : (64 : ℝ) = 2 ^ 6).le.trans (pow_le_pow_left₀ (by norm_num) hnd 6)
        have h4 : (n : ℝ) ^ 4 / δ ≤ ((n : ℝ) / δ) ^ 4 := by
          rw [div_pow]; apply div_le_div_of_nonneg_left (pow_nonneg hn_pos.le 4) (pow_pos hδ0 4)
          have hle1 : δ ^ 3 ≤ 1 := pow_le_one₀ hδ0.le hδ1.le; nlinarith only [hle1, hδ0]
        calc 4 * (2 * (n : ℝ)) ^ 4 / δ = 64 * ((n : ℝ) ^ 4 / δ) := by ring
          _ ≤ ((n : ℝ) / δ) ^ 6 * ((n : ℝ) / δ) ^ 4 :=
              mul_le_mul h64 h4 (div_nonneg (pow_nonneg hn_pos.le 4) hδ0.le)
                (pow_nonneg (div_nonneg hn_pos.le hδ0.le) 6)
          _ = ((n : ℝ) / δ) ^ 10 := by ring
      have hln2 : Real.log 2 ≤ 7 / 10 := log_two_le_seven_tenths
      calc Real.log (4 * (2 * (n : ℝ)) ^ 4 / δ)
          ≤ Real.log (((n : ℝ) / δ) ^ 10) := Real.log_le_log (by positivity) h1
        _ = 10 * Real.log ((n : ℝ) / δ) := Real.log_pow _ 10
        _ ≤ 10 * (paperLog ((n : ℝ) / δ) * Real.log 2) :=
            mul_le_mul_of_nonneg_left log_le_paperLog_mul_log_two (by norm_num)
        _ ≤ 7 * paperLog ((n : ℝ) / δ) := by nlinarith only [hln2, paperLog_pos ((n : ℝ) / δ)]
    have hLpos : 0 < L := div_pos hlam hε
    have hhoeff_good : ∀ πs : Fin N → Equiv.Perm (Fin (2 * n)),
        (1 / 2 : ℝ) * μhits < ((Finset.univ.filter (fun t : Fin N => permCovers (πs t) T)).card : ℝ) →
        probEvent (probProdPi (fun t : Fin N => stepCondDist (πs t)))
          (fun rs => ε / 2 <
            |(if (Finset.univ.filter (fun t : Fin N => permCovers (πs t) T)).card = 0 then 0
              else H.lambdaH * ((Finset.univ.filter (fun t : Fin N => permCovers (πs t) T)).card : ℝ)⁻¹ *
                ∑ t ∈ Finset.univ.filter (fun t : Fin N => permCovers (πs t) T),
                  (if (rs t).1.2 then (1 : ℝ) else -1) * matchingReadout (πs t) T (rs t).2) -
              gradVal H.mat ρ (majoranaWordHerm n T)|) ≤
          δ / (2 * (2 * (n : ℝ)) ^ 4) := by
      intro πs hhits
      set hits := Finset.univ.filter (fun t : Fin N => permCovers (πs t) T)
      have hhits_pos : 0 < hits.card :=
        (Nat.cast_pos (α := ℝ)).mp (lt_trans (by nlinarith only [hμ_ge, hL, hpl_ge]) hhits)
      have hne0 : hits.card ≠ 0 := hhits_pos.ne'
      have hmono : probEvent (probProdPi (fun t : Fin N => stepCondDist (πs t)))
          (fun rs => ε / 2 <
            |(if hits.card = 0 then 0
              else H.lambdaH * (hits.card : ℝ)⁻¹ *
                ∑ t ∈ hits, (if (rs t).1.2 then (1 : ℝ) else -1) * matchingReadout (πs t) T (rs t).2) -
              gradVal H.mat ρ (majoranaWordHerm n T)|) ≤
          probEvent (probProdPi (fun t : Fin N => stepCondDist (πs t)))
            (fun rs => 1 / (2 * L) ≤
              |(hits.card : ℝ)⁻¹ *
                (∑ t ∈ hits, (if (rs t).1.2 then (1 : ℝ) else -1) * matchingReadout (πs t) T (rs t).2) -
                gradVal H.mat ρ (majoranaWordHerm n T) / H.lambdaH|) := by
        apply probEvent_mono; intro rs hrs
        simp only [hne0, ↓reduceIte] at hrs
        have hfac : H.lambdaH * (hits.card : ℝ)⁻¹ *
            (∑ t ∈ hits, (if (rs t).1.2 then (1 : ℝ) else -1) * matchingReadout (πs t) T (rs t).2) -
            gradVal H.mat ρ (majoranaWordHerm n T) =
            H.lambdaH * ((hits.card : ℝ)⁻¹ *
              (∑ t ∈ hits, (if (rs t).1.2 then (1 : ℝ) else -1) * matchingReadout (πs t) T (rs t).2) -
              gradVal H.mat ρ (majoranaWordHerm n T) / H.lambdaH) := by field_simp [hlam.ne']
        rw [hfac, abs_mul, abs_of_pos hlam] at hrs
        have hLdef : 1 / (2 * L) = (ε / 2) / H.lambdaH := by dsimp [L]; field_simp [hε.ne', hlam.ne']
        rw [hLdef, div_le_iff₀' hlam]; exact hrs.le
      refine hmono.trans ?_
      have hh := hoeffding_subset_avg (fun t : Fin N => stepCondDist (πs t))
        (fun t r => (if r.1.2 then (1 : ℝ) else -1) * matchingReadout (πs t) T r.2)
        hits hhits_pos
        (fun t _ r => by
          have hb := matchingReadout_bounds (πs t) T r.2
          cases r.1.2 <;> simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_mul] <;>
            constructor <;> linarith only [hb.1, hb.2])
        (fun t ht => hcond_mean (πs t) (Finset.mem_filter.mp ht).2)
        (τ := 1 / (2 * L)) (by positivity)
      refine hh.trans ?_
      have hexp_arg : -((hits.card : ℝ) * (1 / (2 * L)) ^ 2 / 2) ≤
          -Real.log (4 * (2 * (n : ℝ)) ^ 4 / δ) := by
        have h1 : (1 / 2 : ℝ) * (120 * L ^ 2 * paperLog ((n : ℝ) / δ)) ≤ (hits.card : ℝ) := by
          linarith only [hhits, hμ_ge]
        have h2 : 7.5 * paperLog ((n : ℝ) / δ) ≤ (hits.card : ℝ) * (1 / (2 * L)) ^ 2 / 2 := by
          have hsimp : (1 / 2 : ℝ) * (120 * L ^ 2 * paperLog ((n : ℝ) / δ)) * ((1 / (2 * L)) ^ 2 / 2) =
              7.5 * paperLog ((n : ℝ) / δ) := by field_simp [hLpos.ne']; ring
          have hmul := mul_le_mul_of_nonneg_right h1 (div_nonneg (sq_nonneg (1 / (2 * L))) zero_le_two)
          linarith only [hmul, hsimp]
        linarith only [h2, hlog7, paperLog_pos ((n : ℝ) / δ)]
      calc 2 * Real.exp (-(hits.card : ℝ) * (1 / (2 * L)) ^ 2 / 2)
          ≤ 2 * Real.exp (-Real.log (4 * (2 * (n : ℝ)) ^ 4 / δ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hexp_arg])) zero_le_two
        _ = 2 * (4 * (2 * (n : ℝ)) ^ 4 / δ)⁻¹ := by
            rw [Real.exp_neg, Real.exp_log (by positivity)]
        _ = δ / (2 * (2 * (n : ℝ)) ^ 4) := by field_simp [hδ0.ne', hn_pos.ne']; ring
    have hchern : probEvent pPerm (fun πs =>
        ((Finset.univ.filter (fun t : Fin N => permCovers (πs t) T)).card : ℝ) ≤ (1 / 2 : ℝ) * μhits) ≤
        δ / (2 * (2 * (n : ℝ)) ^ 4) := by
      let X : ∀ _ : Fin N, Equiv.Perm (Fin (2 * n)) → ℝ := fun _ π => if permCovers π T then 1 else 0
      have hch := chernoff_lower_tail (fun _ : Fin N => uniformPermDist n) X
        (fun _ π => by dsimp [X]; split_ifs <;> simp) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      have hμ_eq : ∑ _t : Fin N, probExpect (uniformPermDist n) (fun π => if permCovers π T then (1 : ℝ) else 0) =
          μhits := by
        simp_rw [← probEvent_eq_expect]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsum_eq : ∀ πs : Fin N → Equiv.Perm (Fin (2 * n)),
          ∑ t : Fin N, X t (πs t) =
            ((Finset.univ.filter (fun t : Fin N => permCovers (πs t) T)).card : ℝ) := by
        intro πs; dsimp only [X]; rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
      have hev_ch : probEvent pPerm (fun πs =>
          ((Finset.univ.filter (fun t : Fin N => permCovers (πs t) T)).card : ℝ) ≤ (1 / 2 : ℝ) * μhits) =
          probEvent (probProdPi (fun _ : Fin N => uniformPermDist n))
            (fun πs => ∑ t : Fin N, X t (πs t) ≤ (1 - 1 / 2) * ∑ t : Fin N, probExpect (uniformPermDist n) (X t)) := by
        congr 1; funext πs; rw [hsum_eq, hμ_eq]; norm_num
      rw [hev_ch]; refine hch.trans ?_; rw [hμ_eq]
      have hexp_le : -((1 / 2 : ℝ) ^ 2) * μhits / 2 ≤ -Real.log (2 * (2 * (n : ℝ)) ^ 4 / δ) := by
        have h1 : (1 / 8 : ℝ) * μhits ≥ 15 * paperLog ((n : ℝ) / δ) := by
          have hL1 : 1 ≤ L ^ 2 := by nlinarith
          nlinarith [paperLog_pos ((n : ℝ) / δ)]
        have h2 : Real.log (2 * (2 * (n : ℝ)) ^ 4 / δ) ≤ Real.log (4 * (2 * (n : ℝ)) ^ 4 / δ) :=
          Real.log_le_log (by positivity) (div_le_div_of_nonneg_right
            (by linarith only [pow_nonneg (mul_nonneg zero_le_two hn_pos.le) 4]) hδ0.le)
        linarith only [h1, h2, hlog7, hpl_ge]
      calc Real.exp (-((1 / 2 : ℝ) ^ 2) * μhits / 2)
          ≤ Real.exp (-Real.log (2 * (2 * (n : ℝ)) ^ 4 / δ)) := Real.exp_le_exp.mpr hexp_le
        _ = (2 * (2 * (n : ℝ)) ^ 4 / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
        _ = δ / (2 * (2 * (n : ℝ)) ^ 4) := by field_simp [hδ0.ne', hn_pos.ne']
    have hper_nonneg : (0 : ℝ) ≤ δ / (2 * (2 * (n : ℝ)) ^ 4) := by positivity
    calc probExpect pPerm (fun πs => _)
        ≤ probExpect pPerm (fun πs =>
            (if ((Finset.univ.filter (fun t : Fin N => permCovers (πs t) T)).card : ℝ) ≤ (1 / 2 : ℝ) * μhits
              then (1 : ℝ) else 0) + δ / (2 * (2 * (n : ℝ)) ^ 4)) := by
          apply probExpect_mono; intro πs; split_ifs with hlow
          · exact (probEvent_le_one _ _).trans (by linarith only [hper_nonneg])
          · push Not at hlow; rw [zero_add]; exact hhoeff_good πs hlow
      _ = probEvent pPerm (fun πs =>
            ((Finset.univ.filter (fun t : Fin N => permCovers (πs t) T)).card : ℝ) ≤ (1 / 2 : ℝ) * μhits) +
          δ / (2 * (2 * (n : ℝ)) ^ 4) := by rw [probExpect_add, probExpect_const, ← probEvent_eq_expect]
      _ ≤ δ / (2 * (2 * (n : ℝ)) ^ 4) + δ / (2 * (2 * (n : ℝ)) ^ 4) := add_le_add hchern le_rfl
      _ = δ / (2 * (n : ℝ)) ^ 4 := by ring
  calc ∑ T ∈ allT, _ ≤ ∑ _T ∈ allT, (δ / (2 * (n : ℝ)) ^ 4) := Finset.sum_le_sum hperT
    _ = (allT.card : ℝ) * (δ / (2 * (n : ℝ)) ^ 4) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (n : ℝ)) ^ 4 * (δ / (2 * (n : ℝ)) ^ 4) := mul_le_mul_of_nonneg_right hallT_card (by positivity)
    _ = δ := by field_simp [hn_pos.ne']


private lemma coveredReadout_sign {n : ℕ} (π : Equiv.Perm (Fin (2 * n)))
    (T : Finset (Fin (2 * n))) (y : Fin n → Bool) (h : permCovers π T) :
    matchingReadout π T y = 1 ∨ matchingReadout π T y = -1 := by
  unfold matchingReadout
  split_ifs with h2 h4
  · dsimp only
    cases y (Classical.choose h2) <;> norm_num
  · dsimp only
    have hspec := Classical.choose_spec (Classical.choose_spec h4)
    have hs := (Classical.choose_spec (permPair_mul_sign π (ne_of_lt hspec.1))).1
    rcases hs with hs1 | hs1 <;> rw [hs1] <;>
      cases y (Classical.choose h4) <;> cases y (Classical.choose (Classical.choose_spec h4)) <;>
      norm_num
  · exact False.elim (h.elim h2 h4)

/-- Keep one Boolean per actual hit, indexed by the finite set of covered shots. -/
private def matchingHits {N : ℕ} (hits : Finset (Fin N)) (f : Fin N → ℝ) :
    EmpiricalScore (2 * N) where
  count := hits.card
  le := by
    have h := Finset.card_le_univ hits
    rw [Fintype.card_fin] at h
    omega
  pos i := decide (f (((Fintype.equivFinOfCardEq (Fintype.card_coe hits)).symm i).val) = 1)

private lemma matchingHits_mean {N : ℕ} (hits : Finset (Fin N)) (f : Fin N → ℝ)
    (h : ∀ t ∈ hits, f t = 1 ∨ f t = -1) :
    (matchingHits hits f).mean = (hits.card : ℝ)⁻¹ * ∑ t ∈ hits, f t := by
  unfold EmpiricalScore.mean
  dsimp only [matchingHits]
  apply congrArg (fun x : ℝ => (hits.card : ℝ)⁻¹ * x)
  let e : Fin hits.card ≃ hits := (Fintype.equivFinOfCardEq (Fintype.card_coe hits)).symm
  refine Finset.sum_bij (fun i _ => (e i).val)
    (fun i _ => (e i).property)
    (fun i _ j _ he => e.injective (Subtype.ext he)) ?_ ?_
  · intro t ht
    exact ⟨e.symm ⟨t, ht⟩, Finset.mem_univ _, by rw [e.apply_symm_apply]⟩
  · intro i _
    change (if decide (f (e i).val = 1) then (1 : ℝ) else -1) = f (e i).val
    rcases h _ (e i).property with hp | hp <;> rw [hp] <;> norm_num

private abbrev MatchOutcomes {n : ℕ} (H : FermionicObjective n) (N : ℕ) :=
  Fin N → Fin (Fintype.card ((Equiv.Perm (Fin (2 * n)) × (H.ι × Bool)) × (Fin n → Bool)))

private def matchingScores {n N : ℕ} (H : FermionicObjective n)
    (outcomes : MatchOutcomes H N) : Rows12Scores (2 * N) n := fun T j =>
  let eOut := (Fintype.equivFin ((Equiv.Perm (Fin (2 * n)) × (H.ι × Bool)) × (Fin n → Bool))).symm
  let hits := Finset.univ.filter (fun t : Fin N => permCovers (eOut (outcomes t)).1.1 T.val)
  if j = 0 then
    matchingHits hits fun t =>
      (if (eOut (outcomes t)).1.2.2 then (1 : ℝ) else -1) *
        matchingReadout (eOut (outcomes t)).1.1 T.val (eOut (outcomes t)).2
  else ⟨0, Nat.zero_le _, Fin.elim0⟩

private lemma matchingScores_eq {n N : ℕ} (H : FermionicObjective n)
    (outcomes : MatchOutcomes H N) (T : PreloadWord n) :
    let eOut := (Fintype.equivFin ((Equiv.Perm (Fin (2 * n)) × (H.ι × Bool)) × (Fin n → Bool))).symm
    let hits := Finset.univ.filter (fun t : Fin N => permCovers (eOut (outcomes t)).1.1 T.val)
    scoreEstimate H true (matchingScores H outcomes) T =
      if hits.card = 0 then 0
      else H.lambdaH * (hits.card : ℝ)⁻¹ *
        ∑ t ∈ hits, (if (eOut (outcomes t)).1.2.2 then (1 : ℝ) else -1) *
          matchingReadout (eOut (outcomes t)).1.1 T.val (eOut (outcomes t)).2 := by
  intro eOut hits
  let f : Fin N → ℝ := fun t =>
    (if (eOut (outcomes t)).1.2.2 then (1 : ℝ) else -1) *
      matchingReadout (eOut (outcomes t)).1.1 T.val (eOut (outcomes t)).2
  have hf : ∀ t ∈ hits, f t = 1 ∨ f t = -1 := by
    intro t ht
    have hs := coveredReadout_sign _ T.val (eOut (outcomes t)).2 (Finset.mem_filter.mp ht).2
    dsimp only [f]
    rcases hs with h | h <;> rw [h] <;> split <;> norm_num
  have he : scoreEstimate H true (matchingScores H outcomes) T =
      H.lambdaH * (matchingHits hits f).mean := by
    unfold scoreEstimate
    rw [Finset.sum_eq_single (0 : Fin 4)]
    · simp only [scoreWeight, ↓reduceIte]
      rfl
    · intro j _ hj
      simp [scoreWeight, hj]
    · simp
  rw [he, matchingHits_mean hits f hf]
  split_ifs with hz
  · simp [hz]
  · rw [← mul_assoc]

/-- Matching concentration for the actual signed samples used by the fixed-point decoder.
Only slot zero has nonzero weight. A word with no covering shots has score zero. -/
theorem randomMatchingEmpirical_ub {n : ℕ} (hn : 2 ≤ n)
    (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let L := H.lambdaH / ε
    ∃ (N : ℕ) (S : Table3Schedule H (Rows12Scores (2 * N) n) 1),
      (N : ℝ) ≤ 256 * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ) ∧
      S.Bounded N ((2 * n) ^ 3 + 1) (16 * (2 * n) ^ 4 * (N + 1)) ∧
      ∀ ρ : MState (QubitVec n),
        probEvent (S.toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ∀ T : PreloadWord n,
            |scoreEstimate H true (AdaptiveBatchProtocol.transcriptOut t) T -
              gradVal H.mat ρ (majoranaWordHerm n T.val)| ≤ ε / 2) ≥ 1 - δ := by
  intro L
  obtain ⟨N, hN, _, hgood⟩ := randomMatchingSched_explicit_ub hn H hlam hε hL hδ0 hδ1
  let raw := Table3Schedule.schedSeqMatchSteps H hlam N
  let cost := 16 * (2 * n) ^ 4 * (N + 1)
  refine ⟨N, Table3Schedule.schedMap (matchingScores H) cost raw, hN, ?_, ?_⟩
  · have hn3 : 2 * n ≤ (2 * n) ^ 3 := by
      calc 2 * n = (2 * n) * 1 := by ring
        _ ≤ (2 * n) * (2 * n) ^ 2 := Nat.mul_le_mul_left _ (Nat.one_le_pow 2 (2 * n) (by omega))
        _ = (2 * n) ^ 3 := by ring
    exact (Table3Schedule.schedMap_bounded (matchingScores H) cost
      (Table3Schedule.schedSeqMatchSteps_bounded H hlam N)).mono le_rfl (by omega) (by simp [cost])
  intro ρ
  specialize hgood ρ
  unfold randomMatchingSched at hgood
  dsimp only at hgood
  rw [probEvent_protocol_eq (Table3Schedule.schedMap_toIdeal _ _ _) _
      (fun est : Finset (Fin (2 * n)) → ℝ =>
        ∀ T : Finset (Fin (2 * n)), (T.card = 2 ∨ T.card = 4) →
          |est T - gradVal H.mat ρ (majoranaWordHerm n T)| ≤ ε / 2),
    probEvent_protocolMap (E := fun est : Finset (Fin (2 * n)) → ℝ =>
        ∀ T : Finset (Fin (2 * n)), (T.card = 2 ∨ T.card = 4) →
          |est T - gradVal H.mat ρ (majoranaWordHerm n T)| ≤ ε / 2)] at hgood
  rw [probEvent_protocol_eq (Table3Schedule.schedMap_toIdeal _ _ _) _
      (fun s : Rows12Scores (2 * N) n => ∀ T : PreloadWord n,
        |scoreEstimate H true s T - gradVal H.mat ρ (majoranaWordHerm n T.val)| ≤ ε / 2),
    probEvent_protocolMap (E := fun s : Rows12Scores (2 * N) n => ∀ T : PreloadWord n,
        |scoreEstimate H true s T - gradVal H.mat ρ (majoranaWordHerm n T.val)| ≤ ε / 2)]
  refine hgood.trans (probEvent_mono _ fun t ht T => ?_)
  rw [matchingScores_eq]
  exact ht T.val T.property

end WUP.FermionicPool
