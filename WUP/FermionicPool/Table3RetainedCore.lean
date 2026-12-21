import WUP.FermionicPool.Table3RetainedDispatch
import WUP.FermionicPool.Table3MedianLayout
import WUP.FermionicPool.Table3Argmax
import WUP.FermionicPool.Table3GenerationCost
import WUP.FermionicPool.Table3ShotsBase

/-! # Table 3, retained row
The preparation draw uses the charged SRam CDF program on supplied dyadic weights.
-/

noncomputable section
namespace WUP.FermionicPool
open BigOperators Finset Matrix WUP.Foundations WUP.ADAPTGradients WUP.GeneralTomography
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

def row3Draw (D p : ℕ) : SRamProg 24 (2 * D + 1) (p + 2 * D + 2) :=
  sramBuildAndSampleCDF D 0 D p reg0 reg1 reg2 reg3 reg4 reg5 reg6 reg7 reg8 reg9 reg10

lemma row3Draw_cost (D p : ℕ) :
    sramMaxCoins (row3Draw D p) = p ∧
    sramWorstBitOps (row3Draw D p) ≤ 128 * (p + 2 * D + 2) ^ 2 := by
  unfold row3Draw
  refine ⟨sramBuildAndSampleCDF_maxCoins .., ?_⟩
  apply (sramBuildAndSampleCDF_worstBitOps_le ..).trans
  have hc : ∀ t : ℕ, Nat.clog 2 t ≤ t := fun _ =>
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
  have h1 : Nat.clog 2 (max 2 D) ≤ D + 2 := (hc _).trans (by omega)
  have h2 : sramMemOpCost (2 * D + 1) (p + 2 * D + 2) ≤ 2 * (p + 2 * D + 2) := by
    unfold sramMemOpCost sramAddrWidth sramWordWidth
    have := hc (2 * D + 1)
    omega
  rw [show sramWordWidth (p + 2 * D + 2) = p + 2 * D + 2 by unfold sramWordWidth; omega]
  calc
    _ ≤ (24 * D + 25 * (D + 2) + 8 * p + 32) * (p + 2 * D + 2) +
        (2 * D + (D + 2) + 1) * (2 * (p + 2 * D + 2)) + p := by gcongr
    _ ≤ _ := by nlinarith

/-- A concrete realization of a supplied finite dyadic distribution. -/
def Row3DrawRealizes {α : Type} [Fintype α] (q : ProbDistribution α) (p : ℕ) : Prop :=
  let D := Fintype.card α
  ∃ (hD : 0 < D) (st : SRamState 24 (2 * D + 1) (p + 2 * D + 2)),
    st.coinIdx = 0 ∧
    (∀ coins, ((sramFinalState (row3Draw D p) coins st).regs reg7).val < D) ∧
    (∀ j : Fin D, (sramOutDistWith p (row3Draw D p) st
      (fun s => (⟨(s.regs reg7).val % D, Nat.mod_lt _ hD⟩ : Fin D)) j : ℝ) =
      (q ((Fintype.equivFin α).symm j) : ℝ)) ∧
    sramMaxCoins (row3Draw D p) = p ∧
    sramWorstBitOps (row3Draw D p) ≤ 128 * (p + 2 * D + 2) ^ 2

theorem row3Draw_realizes {α : Type} [Fintype α] (q : ProbDistribution α) (p : ℕ)
    (hq : ∀ a, ∃ k : ℕ, (q a : ℝ) = (k : ℝ) / (2 : ℝ) ^ p) :
    Row3DrawRealizes q p := by
  classical
  let D := Fintype.card α
  let e : Fin D ≃ α := (Fintype.equivFin α).symm
  choose k hk using hq
  have hs : (∑ i : Fin D, k (e i)) = 2 ^ p := by
    have h : (∑ i : Fin D, (q (e i) : ℝ)) = 1 :=
      (Equiv.sum_comp e (fun a => (q a : ℝ))).trans q.normalized
    simp_rw [hk] at h
    rw [← Finset.sum_div, div_eq_one_iff_eq (by positivity)] at h
    exact_mod_cast h
  have hD : 0 < D := by
    by_contra! h
    have he : (Finset.univ : Finset (Fin D)) = ∅ := by
      ext i
      have := i.isLt
      omega
    rw [he, Finset.sum_empty] at hs
    exact (by positivity : 0 < (2 : ℕ) ^ p).ne hs
  let W := p + 2 * D + 2
  have hW : 1 ≤ W := by unfold W; omega
  have hp : 2 ^ p < 2 ^ W := Nat.pow_lt_pow_right (by decide) (by unfold W; omega)
  have hM : 2 * D + 1 < 2 ^ W := lt_trans (by unfold W; omega : 2 * D + 1 < W) Nat.lt_two_pow_self
  let st : SRamState 24 (2 * D + 1) W :=
    ⟨fun _ => sramZero W, fun a =>
      if h : a.val < D then sramWrap W (k (e ⟨a.val, h⟩)) else sramZero W, 0⟩
  have hw : ∀ j : Fin D, (st.mem ⟨0 + j.val, by omega⟩).val = k (e j) := fun j => by
    have hk' : k (e j) ≤ 2 ^ p := by
      rw [← hs]
      exact Finset.single_le_sum (f := fun i => k (e i)) (fun _ _ => Nat.zero_le _) (mem_univ j)
    simp [st, j.isLt, Nat.mod_eq_of_lt (hk'.trans_lt hp)]
  have hsum : (∑ j : Fin D, (st.mem ⟨0 + j.val, by omega⟩).val) = 2 ^ p := by
    simp_rw [hw]; exact hs
  refine ⟨hD, st, rfl, ?_, ?_, row3Draw_cost D p⟩
  · intro coins
    exact (sramBuildAndSampleCDF_frame_nodup (rIdx := reg0) (rAcc := reg1)
      (rAddr := reg2) (rVal := reg3) (rOne := reg4) (rTarget := reg5) (rTmp := reg6)
      (rLo := reg7) (rHi := reg8) (rMid := reg9) (rCmp := reg10)
      (wBase := 0) (cBase := D) (p_bits := p) hW hD (by unfold W; omega)
      (by omega) (by omega) (by omega) hM (by omega) (by decide) coins st hsum hp).1
  intro j
  unfold row3Draw
  rw [sramBuildAndSampleCDF_dist_nodup hW hD (by unfold W; omega)
    (by omega) (by omega) (by omega) hM (by omega) (by decide) st hsum hp j,
    hw j, hk]
  simp [e]

namespace RetainedRow

/- The geometric and rounding estimates are adapted from the private proofs
in Table3StructuralCore. Here we keep circuit identity and the postprocessor
as part of the interface, and use a structural charge for the random draw. -/
lemma allWords_circuits {n : ℕ} (hn : 2 ≤ n) :
    ∃ (allWords : Finset (Finset (Fin (2 * n)))) (M : ℕ) (eWords : Fin M ≃ allWords)
      (C : Fin M → LocalGateCircuitDesc 0 (n + 1) (n + 1))
      (liftedObs : Fin M → HermitianMat (QubitVec (n + 1)) ℂ),
      1 ≤ M ∧ M ≤ 2 * (2 * n) ^ 4 ∧
      (∀ T : Finset (Fin (2 * n)), (T.card = 2 ∨ T.card = 4) → T ∈ allWords) ∧
      (∀ idx : Fin M, C idx = liftedMajoranaLocalCircuitDesc n (eWords idx).1) ∧
      (∀ idx : Fin M, liftedObs idx = liftFlagHerm (negYFlagOp (majoranaWordHerm n (eWords idx).1))) ∧
      (∀ idx : Fin M, ‖(liftedObs idx).mat‖ ≤ 1) ∧
      (∀ idx : Fin M, zeroBlock (evalLocalCircuit (C idx)) = (liftedObs idx).mat) := by
  let allWords : Finset (Finset (Fin (2 * n))) :=
    (Finset.univ : Finset (Fin (2 * n))).powersetCard 2 ∪
      (Finset.univ : Finset (Fin (2 * n))).powersetCard 4
  have hM1 : 1 ≤ allWords.card := by
    have hpair : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (2 * n))) ∈ allWords := by
      apply Finset.mem_union_left
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_pair (by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega)]
    exact Finset.card_pos.mpr ⟨_, hpair⟩
  have hM_le : allWords.card ≤ 2 * (2 * n) ^ 4 := by
    have h2 : ((Finset.univ : Finset (Fin (2 * n))).powersetCard 2).card ≤ (2 * n) ^ 4 := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      have hc : (2 * n).choose 2 ≤ (2 * n) ^ 2 := Nat.choose_le_pow (2 * n) 2
      have hsq : (2 * n) ^ 2 ≤ (2 * n) ^ 4 := by
        have h1 : 1 ≤ (2 * n) ^ 2 := Nat.one_le_pow 2 (2 * n) (by omega)
        calc (2 * n) ^ 2 = (2 * n) ^ 2 * 1 := by ring
          _ ≤ (2 * n) ^ 2 * (2 * n) ^ 2 := Nat.mul_le_mul_left _ h1
          _ = (2 * n) ^ 4 := by ring
      omega
    have h4 : ((Finset.univ : Finset (Fin (2 * n))).powersetCard 4).card ≤ (2 * n) ^ 4 := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact Nat.choose_le_pow (2 * n) 4
    exact (Finset.card_union_le _ _).trans (by omega)
  let eWords : Fin allWords.card ≃ allWords :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe allWords)).symm
  have hnorm : ∀ T : Finset (Fin (2 * n)),
      ‖(liftFlagHerm (negYFlagOp (majoranaWordHerm n T))).mat‖ ≤ 1 := fun T => by
    have hbase_u : (majoranaWordHerm n T).mat ∈ Matrix.unitaryGroup (QubitVec n) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, (majoranaWordHerm n T).H.eq]
      exact majoranaWord_sq_one n T
    exact ((liftFlagHerm_norm_le _).trans (negYFlagOp_norm_le _)).trans (unitary_l2_opNorm_le_one hbase_u)
  refine ⟨allWords, allWords.card, eWords,
    fun idx => liftedMajoranaLocalCircuitDesc n (eWords idx).1,
    fun idx => liftFlagHerm (negYFlagOp (majoranaWordHerm n (eWords idx).1)),
    hM1, hM_le, ?_, fun _ => rfl,
    fun _ => rfl, fun idx => hnorm (eWords idx).1,
    fun idx => zeroBlock_evalLocalCircuit_liftedMajorana n (eWords idx).1⟩
  intro T hTcard
  rcases hTcard with h2 | h4
  · exact Finset.mem_union_left _ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h2⟩)
  · exact Finset.mem_union_right _ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h4⟩)

lemma log_bounds {n M : ℕ} {δ : ℝ} (hn : 2 ≤ n) (hM1 : 1 ≤ M)
    (hM_le : M ≤ 2 * (2 * n) ^ 4) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    paperLog (M : ℝ) ≤ 9 * paperLog (n : ℝ) ∧
    paperLog ((M : ℝ) / (δ / 2)) ≤ 10 * paperLog ((n : ℝ) / δ) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hM_r : (M : ℝ) ≤ 32 * (n : ℝ) ^ 4 := by
    have h1 : (M : ℝ) ≤ 2 * (2 * (n : ℝ)) ^ 4 := by exact_mod_cast hM_le
    linarith only [h1, show 2 * (2 * (n : ℝ)) ^ 4 = 32 * (n : ℝ) ^ 4 by ring]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hlog32 : paperLog 32 = 5 := by
    rw [paperLog_eq_logb (by norm_num), show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]; norm_num
  have hlog64 : paperLog 64 = 6 := by
    rw [paperLog_eq_logb (by norm_num), show (64 : ℝ) = 2 ^ (6 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]; norm_num
  have hpln_ge1 : (1 : ℝ) ≤ paperLog (n : ℝ) := paperLog_ge_one _
  have hplM : paperLog (M : ℝ) ≤ 9 * paperLog (n : ℝ) := by
    have h1 := WUP.Foundations.paperLog_mono hM_pos hM_r
    have h2 := paperLog_mul_le (by norm_num : (1 : ℝ) ≤ 32) (one_le_pow₀ hn_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 4)
    have h3 : paperLog ((n : ℝ) ^ 4) ≤ 4 * paperLog (n : ℝ) := by
      simpa using paperLog_pow_le hn_ge1 4
    linarith only [h1, h2, h3, hlog32, hpln_ge1]
  have hplMd : paperLog ((M : ℝ) / (δ / 2)) ≤ 10 * paperLog ((n : ℝ) / δ) := by
    have hdiv_le : (M : ℝ) / (δ / 2) ≤ (64 * (n : ℝ) ^ 3) * ((n : ℝ) / δ) := by
      have hrew : (64 * (n : ℝ) ^ 3) * ((n : ℝ) / δ) = (32 * (n : ℝ) ^ 4) / (δ / 2) := by
        field_simp [hδ0.ne']; ring
      rw [hrew]
      exact div_le_div_of_nonneg_right hM_r (div_nonneg hδ0.le zero_le_two)
    have h1 := WUP.Foundations.paperLog_mono (div_pos hM_pos (div_pos hδ0 zero_lt_two)) hdiv_le
    have h64n3 : (1 : ℝ) ≤ 64 * (n : ℝ) ^ 3 := by
      have : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn_ge1
      linarith
    have hnd : (1 : ℝ) ≤ (n : ℝ) / δ := by rw [one_le_div hδ0]; linarith
    have h2 := paperLog_mul_le h64n3 hnd
    have h3 := paperLog_mul_le (by norm_num : (1 : ℝ) ≤ 64) (one_le_pow₀ hn_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 3)
    have h4 : paperLog ((n : ℝ) ^ 3) ≤ 3 * paperLog (n : ℝ) := by
      simpa using paperLog_pow_le hn_ge1 3
    have hmono_n : paperLog (n : ℝ) ≤ paperLog ((n : ℝ) / δ) :=
      WUP.Foundations.paperLog_mono (by linarith) (by rw [le_div_iff₀ hδ0]; nlinarith only [hn2, hδ0, hδ1])
    have hplnd_ge1 : (1 : ℝ) ≤ paperLog ((n : ℝ) / δ) := paperLog_ge_one _
    linarith only [h1, h2, h3, h4, hlog64, hmono_n, hplnd_ge1]
  exact ⟨hplM, hplMd⟩
lemma pauli_decomp {n : ℕ} (H : FermionicObjective n) (hlam : 0 < H.lambdaH) :
    ∃ (cP : Fin (Fintype.card H.ι) → ℝ) (PP : Fin (Fintype.card H.ι) → PauliString n),
      (∑ k : Fin (Fintype.card H.ι), |cP k| = H.lambdaH) ∧
      (0 < ∑ k : Fin (Fintype.card H.ι), |cP k|) ∧
      ((0 : ℝ) • (1 : HermitianMat (QubitVec n) ℂ) +
        ∑ k : Fin (Fintype.card H.ι), cP k • pauliHerm (PP k) = H.mat) := by
  classical
  have hH_terms : ∀ a : H.ι, ∃ (σ : ℝ) (P : PauliString n),
      (σ = 1 ∨ σ = -1) ∧ majoranaWord n (H.supp a) = (σ : ℂ) • pauliMat P :=
    fun a => majoranaWord_eq_sign_pauliMat n (H.supp a)
  choose σH PH hσH hWH using hH_terms
  let T_H := Fintype.card H.ι
  let eι : Fin T_H ≃ H.ι := (Fintype.equivFin H.ι).symm
  let cP : Fin T_H → ℝ := fun k => H.coeff (eι k) * σH (eι k)
  let PP : Fin T_H → PauliString n := fun k => PH (eι k)
  have hlam_eq : ∑ k : Fin T_H, |cP k| = H.lambdaH := by
    unfold cP FermionicObjective.lambdaH
    have habs : ∀ k : Fin T_H, |H.coeff (eι k) * σH (eι k)| = |H.coeff (eι k)| := fun k => by
      rw [abs_mul]; rcases hσH (eι k) with h1 | h1 <;> simp [h1]
    simp_rw [habs]
    exact Equiv.sum_comp eι (fun a => |H.coeff a|)
  have hlam_pos : 0 < ∑ k : Fin T_H, |cP k| := by rwa [hlam_eq]
  have hH_eq : (0 : ℝ) • (1 : HermitianMat (QubitVec n) ℂ) +
      ∑ k : Fin T_H, cP k • pauliHerm (PP k) = H.mat := by
    rw [zero_smul, zero_add]
    apply HermitianMat.ext_iff.mpr
    rw [HermitianMat.mat_finset_sum]
    simp only [FermionicObjective.mat, HermitianMat.mat_finset_sum, HermitianMat.mat_smul,
      pauliHerm_mat, majoranaWordHerm_mat]
    rw [← Equiv.sum_comp eι (fun a => H.coeff a • majoranaWord n (H.supp a))]
    refine Finset.sum_congr rfl fun k _ => ?_
    ext x y
    simp only [cP, PP, hWH (eι k), Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    push_cast; ring
  exact ⟨cP, PP, hlam_eq, hlam_pos, hH_eq⟩

lemma dyadic_slack_and_bits {T_H N_max : ℕ} {δ X C_copy : ℝ}
    (p : ProbDistribution (Bool × Fin T_H))
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hCN_pos : 0 < C_copy)
    (hX_ge1 : 1 ≤ X) (hTH_le_X : (T_H : ℝ) ≤ X) (hpld_le_X : paperLog (1 / δ) ≤ X)
    (hN_X7 : (N_max : ℝ) ≤ 48 * C_copy * X ^ 7) :
    ∃ (pBits : ℕ) (pDyad : ProbDistribution (Bool × Fin T_H)),
      (∀ bl, ∃ k : ℕ, (pDyad bl : ℝ) = (k : ℝ) / (2 : ℝ) ^ pBits) ∧
      (N_max : ℝ) * tvDist pDyad p ≤ δ / 2 ∧
      (pBits : ℝ) ≤ 100 * (C_copy + 1) * X := by
  let pBits : ℕ := Nat.clog 2 (Nat.ceil (2 * ((N_max : ℝ) + 1) * (2 * (T_H : ℝ) + 1) / δ)) + 1
  let pDyad : ProbDistribution (Bool × Fin T_H) := dyadicRoundDist p pBits
  refine ⟨pBits, pDyad, fun bl => let ⟨k, _, hk⟩ := dyadicRoundDist_is_dyadic p pBits bl; ⟨k, hk⟩, ?_, ?_⟩
  · have hcard : (Fintype.card (Bool × Fin T_H) : ℝ) = 2 * (T_H : ℝ) := by
      simp [Fintype.card_prod, Fintype.card_fin]
    have h1 := dyadicRoundDist_tvDist_le p pBits
    rw [hcard] at h1
    have hpow_ge : 2 * ((N_max : ℝ) + 1) * (2 * (T_H : ℝ) + 1) / δ ≤ (2 : ℝ) ^ pBits := by
      set A : ℝ := 2 * ((N_max : ℝ) + 1) * (2 * (T_H : ℝ) + 1) / δ
      have hA_le_c : A ≤ (Nat.ceil A : ℝ) := Nat.le_ceil A
      have hc_le_2 : (Nat.ceil A : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 (Nat.ceil A)) := by
        exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) (Nat.ceil A)
      have h2_le : (2 : ℝ) ^ (Nat.clog 2 (Nat.ceil A)) ≤ (2 : ℝ) ^ pBits := by
        dsimp only [pBits]; rw [pow_succ]; linarith [pow_nonneg (zero_le_two (α := ℝ)) (Nat.clog 2 (Nat.ceil A))]
      linarith only [hA_le_c, hc_le_2, h2_le]
    have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ pBits := pow_pos zero_lt_two pBits
    have hinv_le : (2 : ℝ) ^ (-(pBits : ℝ)) ≤ δ / (2 * ((N_max : ℝ) + 1) * (2 * (T_H : ℝ) + 1)) := by
      rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, ← one_div, div_le_div_iff₀ h2p_pos (by positivity)]
      rw [one_mul]
      have hmul := mul_le_mul_of_nonneg_left hpow_ge hδ0.le
      have hsimp : δ * (2 * ((N_max : ℝ) + 1) * (2 * (T_H : ℝ) + 1) / δ) =
          2 * ((N_max : ℝ) + 1) * (2 * (T_H : ℝ) + 1) := mul_div_cancel₀ _ hδ0.ne'
      linarith only [hmul, hsimp]
    calc (N_max : ℝ) * tvDist pDyad p
        ≤ (N_max : ℝ) * ((2 * (T_H : ℝ)) * (2 : ℝ) ^ (-(pBits : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg N_max)
      _ ≤ ((N_max : ℝ) + 1) * ((2 * (T_H : ℝ) + 1) * (δ / (2 * ((N_max : ℝ) + 1) * (2 * (T_H : ℝ) + 1)))) := by
          apply mul_le_mul (by linarith)
            (mul_le_mul (by linarith) hinv_le (Real.rpow_nonneg zero_le_two _) (by positivity))
            (by positivity) (by positivity)
      _ = δ / 2 := by
          have h1ne : (N_max : ℝ) + 1 ≠ 0 := by positivity
          have h2ne : 2 * (T_H : ℝ) + 1 ≠ 0 := by positivity
          field_simp [h1ne, h2ne]
  · dsimp only [pBits]
    rw [Nat.cast_add, Nat.cast_one]
    set A : ℝ := 2 * ((N_max : ℝ) + 1) * (2 * (T_H : ℝ) + 1) / δ
    have hA_ge2 : (2 : ℝ) ≤ A := by
      dsimp only [A]; rw [le_div_iff₀ hδ0]
      have h1 : (1 : ℝ) ≤ ((N_max : ℝ) + 1) * (2 * (T_H : ℝ) + 1) := by
        nlinarith only [Nat.cast_nonneg (α := ℝ) N_max, Nat.cast_nonneg (α := ℝ) T_H]
      nlinarith only [h1, hδ0, hδ1]
    have hceil_le : (Nat.ceil A : ℝ) ≤ 600 * (C_copy + 1) * X ^ 8 * (1 / δ) := by
      have h1 : (Nat.ceil A : ℝ) ≤ 2 * A := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ A), hA_ge2]
      have hN1 : (N_max : ℝ) + 1 ≤ 49 * (C_copy + 1) * X ^ 7 := by
        have h1X7 : (1 : ℝ) ≤ X ^ 7 := one_le_pow₀ hX_ge1
        nlinarith only [hN_X7, h1X7, hCN_pos]
      have hT1 : 2 * (T_H : ℝ) + 1 ≤ 3 * X := by linarith only [hTH_le_X, hX_ge1]
      have hA_le : A ≤ 294 * (C_copy + 1) * X ^ 8 * (1 / δ) := by
        dsimp only [A]; rw [div_eq_mul_inv, one_div]
        have hm := mul_le_mul (mul_le_mul_of_nonneg_left hN1 zero_le_two) hT1
          (by positivity) (by positivity)
        have hm2 := mul_le_mul_of_nonneg_right hm (inv_nonneg.mpr hδ0.le)
        linarith only [hm2, show 2 * (49 * (C_copy + 1) * X ^ 7) * (3 * X) * δ⁻¹ =
          294 * (C_copy + 1) * X ^ 8 * δ⁻¹ by ring]
      linarith only [h1, hA_le, show 2 * (294 * (C_copy + 1) * X ^ 8 * (1 / δ)) =
        588 * (C_copy + 1) * X ^ 8 * (1 / δ) by ring,
        show 0 ≤ (C_copy + 1) * X ^ 8 * (1 / δ) by positivity]
    have hclog := nat_clog2_le_paperLog_add_one (Nat.ceil A)
    have hmono := WUP.Foundations.paperLog_mono (lt_of_lt_of_le (by linarith : (0 : ℝ) < 2) (hA_ge2.trans (Nat.le_ceil A))) hceil_le
    have h1X8 : (1 : ℝ) ≤ X ^ 8 := one_le_pow₀ hX_ge1
    have hC1 : (1 : ℝ) ≤ C_copy + 1 := by linarith
    have h600 : (1 : ℝ) ≤ 600 * (C_copy + 1) * X ^ 8 := by nlinarith only [hC1, h1X8]
    have hm1 := paperLog_mul_le h600 (by rw [one_le_div hδ0]; exact hδ1.le : (1 : ℝ) ≤ 1 / δ)
    have hm2 := paperLog_mul_le (by nlinarith only [hC1] : (1 : ℝ) ≤ 600 * (C_copy + 1)) h1X8
    have hm3 := paperLog_mul_le (by norm_num : (1 : ℝ) ≤ 600) hC1
    have hlog600 : paperLog 600 ≤ 10 := by
      have h1 := WUP.Foundations.paperLog_mono (by norm_num : (0 : ℝ) < 600) (by norm_num : (600 : ℝ) ≤ 1024)
      have h2 : paperLog 1024 = 10 := by
        rw [paperLog_eq_logb (by norm_num), show (1024 : ℝ) = 2 ^ (10 : ℕ) by norm_num, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num)]; norm_num
      linarith only [h1, h2]
    have hplC := paperLog_le_two_mul hC1
    have hplX8 : paperLog (X ^ 8) ≤ 8 * paperLog X := by simpa using paperLog_pow_le hX_ge1 8
    have hplX := paperLog_le_two_mul hX_ge1
    have hC_le_CX : C_copy + 1 ≤ (C_copy + 1) * X := by nlinarith only [hC1, hX_ge1]
    have hX_le_CX : X ≤ (C_copy + 1) * X := by nlinarith only [hC1, hX_ge1]
    linarith only [hclog, hmono, hm1, hm2, hm3, hlog600, hplC, hplX8, hplX, hpld_le_X, hC_le_CX, hX_le_CX, hX_ge1]

lemma accuracy_core {n M B_r N_max prepG prepB postB : ℕ} {isOcc : Fin n → Bool}
    (chooseBest : (Fin M → ℝ) → ExcitationCandidate n isOcc)
    (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε δ η : ℝ} (hε : 0 < ε) (hη_eq : η = 1 / (4 * (H.lambdaH / ε)))
    (cP : Fin (Fintype.card H.ι) → ℝ) (PP : Fin (Fintype.card H.ι) → PauliString n)
    (hlam_eq : ∑ k : Fin (Fintype.card H.ι), |cP k| = H.lambdaH)
    (hlam_pos : 0 < ∑ k : Fin (Fintype.card H.ι), |cP k|)
    (hH_eq : (0 : ℝ) • (1 : HermitianMat (QubitVec n) ℂ) +
      ∑ k : Fin (Fintype.card H.ι), cP k • pauliHerm (PP k) = H.mat)
    (allWords : Finset (Finset (Fin (2 * n)))) (eWords : Fin M ≃ allWords)
    (hallMem : ∀ T : Finset (Fin (2 * n)), (T.card = 2 ∨ T.card = 4) → T ∈ allWords)
    (liftedObs : Fin M → HermitianMat (QubitVec (n + 1)) ℂ)
    (hlifted_eq : ∀ idx : Fin M, liftedObs idx = liftFlagHerm (negYFlagOp (majoranaWordHerm n (eWords idx).1)))
    (P_r : CostedBatchProtocol (QubitVec (n + 1)) (Fin M → ℝ) B_r)
    (hN_cap : ∀ τ₀ : P_r.toProtocol.Transcript, AdaptiveBatchProtocol.transcriptCopies τ₀ ≤ N_max)
    (pDyad : ProbDistribution (Bool × Fin (Fintype.card H.ι)))
    (htv_slack : (N_max : ℝ) * tvDist pDyad (revShiftJointDist cP hlam_pos) ≤ δ / 2)
    (hFail_raw : ∀ σ : MState (QubitVec (n + 1)),
      probEvent (P_r.transcriptLaw (AdaptiveBatchProtocol.iidSupply σ))
        (fun τ => ∃ i : Fin M, η < |CostedBatchProtocol.transcriptOut τ i - σ.exp_val (liftedObs i)|) ≤ δ / 2)
    (ρ : MState (QubitVec n)) :
    let wordEst : (Fin M → ℝ) → Finset (Fin (2 * n)) → ℝ := fun raw T =>
      if hT : T ∈ allWords then H.lambdaH * raw (eWords.symm ⟨T, hT⟩) else 0
    (∀ raw (c : ExcitationCandidate n isOcc), |signedExcGradOfWords (wordEst raw) c| ≤
      |signedExcGradOfWords (wordEst raw) (chooseBest raw)|) →
    let fOut : (Fin M → ℝ) → (ExcitationCandidate n isOcc → ℝ) × ExcitationCandidate n isOcc := fun raw =>
      let gEst := signedExcGradOfWords (wordEst raw)
      (gEst, chooseBest raw)
    let P_row3 := costedPullbackProtocol pDyad (revShiftFlagIso cP PP) (revShiftFlagIso_isometry cP PP)
      fOut prepG prepB postB P_r
    1 - δ ≤ probEvent (P_row3.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
      (∀ c : ExcitationCandidate n isOcc,
        |(CostedBatchProtocol.transcriptOut τ).1 c - c.grad H ρ| ≤ ε / 2) ∧
      (∀ c : ExcitationCandidate n isOcc,
        |c.grad H ρ| ≤ |((CostedBatchProtocol.transcriptOut τ).2).grad H ρ| + ε)) := by
  classical
  intro wordEst hbest fOut P_row3
  let Egood : (ExcitationCandidate n isOcc → ℝ) × ExcitationCandidate n isOcc → Prop := fun out =>
    (∀ c : ExcitationCandidate n isOcc, |out.1 c - c.grad H ρ| ≤ ε / 2) ∧
    (∀ c : ExcitationCandidate n isOcc, |c.grad H ρ| ≤ |(out.2).grad H ρ| + ε)
  have hto : P_row3.toProtocol =
      pullbackProtocol pDyad (revShiftFlagIso cP PP) (revShiftFlagIso_isometry cP PP) fOut P_r.toProtocol :=
    costedPullbackProtocol_toProtocol _ _ _ _ _ _ _ P_r
  change 1 - δ ≤ probEvent (P_row3.toProtocol.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
    (fun τ => Egood (AdaptiveBatchProtocol.transcriptOut τ))
  rw [probEvent_protocol_eq hto _ Egood]
  change 1 - δ ≤ protocolEventProb
    (pullbackProtocol pDyad (revShiftFlagIso cP PP) (revShiftFlagIso_isometry cP PP) fOut P_r.toProtocol) ρ Egood
  have hpert := pullbackProtocol_weight_perturb_le pDyad (revShiftJointDist cP hlam_pos)
    (revShiftFlagIso cP PP) (revShiftFlagIso_isometry cP PP) fOut P_r.toProtocol hN_cap ρ Egood
  have hlow := (abs_sub_le_iff.mp (hpert.trans htv_slack)).2
  have hideal : 1 - δ / 2 ≤ protocolEventProb
      (pullbackProtocol (revShiftJointDist cP hlam_pos) (revShiftFlagIso cP PP)
        (revShiftFlagIso_isometry cP PP) fOut P_r.toProtocol) ρ Egood := by
    rw [pullbackProtocol_event_prob, ← liftFlagState_revShiftFlagState_eq_isoMixture cP PP hlam_pos ρ]
    unfold protocolEventProb
    let sigmaFlag : MState (Qubit × QubitVec n) := revShiftFlagState cP PP hlam_pos ρ
    have hrev := direct_reverse_shift_identity (0 : ℝ) cP PP hlam_pos ρ
    have hSigma_exp : ∀ D : HermitianMat (QubitVec n) ℂ,
        sigmaFlag.exp_val (negYFlagOp D) = gradVal H.mat ρ D / H.lambdaH := by
      intro D
      have h2 := hrev.2.1 D
      rw [hH_eq, hlam_eq, gradDir_eq_gradVal] at h2
      exact h2
    have hsucc : 1 - δ / 2 ≤ probEvent (P_r.transcriptLaw (AdaptiveBatchProtocol.iidSupply (liftFlagState sigmaFlag)))
        (fun τ => ∀ idx : Fin M,
          |CostedBatchProtocol.transcriptOut τ idx - (liftFlagState sigmaFlag).exp_val (liftedObs idx)| ≤ η) := by
      have hf := hFail_raw (liftFlagState sigmaFlag)
      have hcompl : 1 - probEvent (P_r.transcriptLaw (AdaptiveBatchProtocol.iidSupply (liftFlagState sigmaFlag)))
          (fun τ => ∀ idx : Fin M,
            |CostedBatchProtocol.transcriptOut τ idx - (liftFlagState sigmaFlag).exp_val (liftedObs idx)| ≤ η) =
          probEvent (P_r.transcriptLaw (AdaptiveBatchProtocol.iidSupply (liftFlagState sigmaFlag)))
            (fun τ => ∃ idx : Fin M,
              η < |CostedBatchProtocol.transcriptOut τ idx - (liftFlagState sigmaFlag).exp_val (liftedObs idx)|) := by
        rw [← probEvent_compl]; congr 1; funext τ; apply propext
        simp only [not_forall, not_le]
      linarith only [hf, hcompl]
    refine hsucc.trans (probEvent_mono _ fun τ hraw => ?_)
    have hwords : ∀ T : Finset (Fin (2 * n)), (T.card = 2 ∨ T.card = 4) →
        |wordEst (AdaptiveBatchProtocol.transcriptOut τ) T - gradVal H.mat ρ (majoranaWordHerm n T)| ≤ ε / 4 := by
      intro T hTcard
      have hTmem : T ∈ allWords := hallMem T hTcard
      dsimp only [wordEst]
      rw [dite_eq_left hTmem]
      set idx := eWords.symm ⟨T, hTmem⟩
      have hTeq : (eWords idx).1 = T := congrArg Subtype.val (Equiv.apply_symm_apply eWords ⟨T, hTmem⟩)
      have hexp : (liftFlagState sigmaFlag).exp_val (liftedObs idx) =
          gradVal H.mat ρ (majoranaWordHerm n T) / H.lambdaH := by
        rw [hlifted_eq idx, hTeq, liftFlagState_exp_val]
        exact hSigma_exp (majoranaWordHerm n T)
      have hdiff : H.lambdaH * AdaptiveBatchProtocol.transcriptOut τ idx - gradVal H.mat ρ (majoranaWordHerm n T) =
          H.lambdaH * (AdaptiveBatchProtocol.transcriptOut τ idx - (liftFlagState sigmaFlag).exp_val (liftedObs idx)) := by
        rw [hexp]; field_simp [hlam.ne']
      rw [hdiff, abs_mul, abs_of_pos hlam]
      have hmul := mul_le_mul_of_nonneg_left (hraw idx) hlam.le
      have hsimp : H.lambdaH * η = ε / 4 := by
        rw [hη_eq]; field_simp [hlam.ne', hε.ne']
      linarith only [hmul, hsimp]
    have hlist : ∀ c : ExcitationCandidate n isOcc,
        |signedExcGradOfWords (wordEst (AdaptiveBatchProtocol.transcriptOut τ)) c - c.grad H ρ| ≤ ε / 2 := fun c => by
      have h := signedExcGradOfWords_err_le H ρ (wordEst (AdaptiveBatchProtocol.transcriptOut τ))
        (div_nonneg hε.le (by norm_num)) hwords c
      linarith only [h]
    refine ⟨hlist, ?_⟩
    intro c
    let raw := AdaptiveBatchProtocol.transcriptOut τ
    change |c.grad H ρ| ≤ |(chooseBest raw).grad H ρ| + ε
    have h1 := (abs_sub_abs_le_abs_sub _ _).trans (hlist (chooseBest raw))
    have h2 := abs_sub_abs_le_abs_sub (c.grad H ρ) (signedExcGradOfWords (wordEst raw) c)
    rw [abs_sub_comm (c.grad H ρ)] at h2
    linarith only [h1, h2.trans (hlist c), hbest raw c]
  linarith only [hlow, hideal]


open CostedBatchProtocol

def Grid {M : ℕ} (J : ℕ) (raw : Fin M → ℝ) (z : Fin M → ℤ) : Prop :=
  ∀ i, (z i).natAbs < 2 ^ (2 * J + J + 1) ∧
    (z i : ℝ) / (2 : ℝ) ^ (2 * J) = raw i

/-- Every transcript has a bounded dyadic code, including probability-zero leaves. -/
lemma median_grid {d : Type} [Fintype d] [DecidableEq d] {M J B : ℕ}
    (k : ℕ) (P : CostedBatchProtocol d (Fin J → PeelingSigns M) B) (ops : ℕ)
    (τ : (costedMedianAmp k P ops).Transcript) :
    ∃ z, Grid J (CostedBatchProtocol.transcriptOut τ) z := by
  let f := fun (runs : Fin (2 * k + 1) → Fin J → PeelingSigns M) i =>
    realMedian (fun r => peelingMidAt J (runs r) i)
  let Q := costedRepeat (2 * k + 1) P
  let g := fun a => (CostedBatchProtocol.halt (d := d) (B := B) (f a) ops 0)
  let runs := Q.transcriptOut (costedBindTranscriptEquiv Q g τ).1
  have ho : CostedBatchProtocol.transcriptOut τ = f runs := costedBind_transcriptOut Q g τ
  rw [ho]
  refine ⟨fun i => intWordToInt ((ctrlPeelingMedian M J k runs).val i), fun i =>
    ⟨?_, ctrlPeelingMedian_eq_realMedian M J k runs i⟩⟩
  let x := (ctrlPeelingMedian M J k runs).val i
  have h : wordToNat (intAbsWord (2 * J + J) x).val = (intWordToInt x).natAbs := by
    have h' := wordToNat_intAbsWord (2 * J + J) x
    rw [← Int.natCast_natAbs] at h'
    omega
  rw [← h]
  exact wordToNat_lt _

def width (C J : ℕ) := 42 * C + (2 * J + J + 1) + 5

def wordInt {n M : ℕ} {allWords : Finset (Finset (Fin (2 * n)))}
    (e : Fin M ≃ allWords) (z : Fin M → ℤ) (T : Finset (Fin (2 * n))) :=
  if h : T ∈ allWords then z (e.symm ⟨T, h⟩) else 0

def wordReal {n M : ℕ} {allWords : Finset (Finset (Fin (2 * n)))}
    (e : Fin M ≃ allWords) (lam : ℝ) (raw : Fin M → ℝ) (T : Finset (Fin (2 * n))) :=
  if h : T ∈ allWords then lam * raw (e.symm ⟨T, h⟩) else 0

lemma wordInt_fits {n M J : ℕ} {allWords : Finset (Finset (Fin (2 * n)))}
    (e : Fin M ≃ allWords) {raw : Fin M → ℝ} {z : Fin M → ℤ} (hz : Grid J raw z)
    (C : ℕ) (T : Finset (Fin (2 * n))) :
    32 * (wordInt e z T).natAbs < 2 ^ width C J := by
  have h : (wordInt e z T).natAbs < 2 ^ (2 * J + J + 1) := by
    unfold wordInt
    split
    · exact (hz _).1
    · simp
  calc
    _ < 2 ^ 5 * (2 ^ (2 * J + J + 1)) := Nat.mul_lt_mul_of_pos_left h (by decide)
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by unfold width; omega)

lemma decode_grad {n M J : ℕ} {isOcc : Fin n → Bool} {allWords : Finset (Finset (Fin (2 * n)))}
    (e : Fin M ≃ allWords) (lam : ℝ) {raw : Fin M → ℝ} {z : Fin M → ℤ} (hz : Grid J raw z)
    (c : ExcitationCandidate n isOcc) :
    signedExcGradOfWords (wordReal e lam raw) c =
      lam / (4 * (2 : ℝ) ^ (2 * J)) *
        ((∑ j : Fin c.numWords, excWordCoeffInt c j * wordInt e z (c.wordSupp j) : ℤ) : ℝ) := by
  unfold signedExcGradOfWords
  rw [Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Int.cast_mul, excWordCoeffInt_eq]
  unfold wordReal wordInt
  split
  · rw [← (hz _).2]
    ring
  · simp


lemma card_candidates {n : ℕ} (hn1 : 1 ≤ n) {isOcc : Fin n → Bool}
    (C : Finset (ExcitationCandidate n isOcc)) :
    C.card ≤ (2 * n) ^ 4 := by
  classical
  have hsub : C ⊆ Finset.univ.biUnion
      (fun j : Fin (2 * n) => Finset.univ.filter (fun c : ExcitationCandidate n isOcc => j ∈ c.majoranaIndices)) := by
    intro c _
    rcases c.majoranaIndices_nonempty with ⟨j, hj⟩
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hj⟩⟩
  have hcard : C.card ≤ (2 * n) ^ 4 := by
    calc C.card
        ≤ (Finset.univ.biUnion (fun j : Fin (2 * n) =>
            Finset.univ.filter (fun c : ExcitationCandidate n isOcc => j ∈ c.majoranaIndices))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ j : Fin (2 * n), (Finset.univ.filter (fun c : ExcitationCandidate n isOcc => j ∈ c.majoranaIndices)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin (2 * n), (2 * n ^ 3) :=
          Finset.sum_le_sum fun j _ => ExcitationCandidate.card_candidates_touching_le hn1 isOcc j
      _ = 2 * n * (2 * n ^ 3) := by simp [Finset.sum_const, smul_eq_mul]
      _ ≤ (2 * n) ^ 4 := by
          have h4 : 2 * n * (2 * n ^ 3) = 4 * n ^ 4 := by ring
          have h16 : (2 * n) ^ 4 = 16 * n ^ 4 := by ring
          omega
  exact hcard

lemma width_fits (C J : ℕ) : 42 * C < 2 ^ width C J :=
  lt_trans (by unfold width; omega : 42 * C < width C J) Nat.lt_two_pow_self

lemma levels_le {L : ℝ} (hL : 1 ≤ L) :
    (peelingLevels (min (1 / (4 * L)) (1 / 2)) : ℝ) ≤ 25 * L := by
  have h : 0 < L := by linarith
  have hη : 1 / (4 * L) ≤ (1 / 2 : ℝ) := one_div_le_one_div_of_le (by norm_num) (by linarith)
  rw [min_eq_left hη]
  have hb := peelingLevels_le_log (show 0 < 1 / (4 * L) by positivity) (by linarith)
  rw [one_div_one_div] at hb
  linarith only [hL, hb, logb_two_le_paperLog (4 * L), paperLog_le_two_mul (show 1 ≤ 4 * L by linarith)]

lemma draw_charge {C X : ℝ} {n D p : ℕ}
    (hC : 0 < C) (hX : 1 ≤ X) (hn : (n : ℝ) ≤ X)
    (hD : (D : ℝ) ≤ 2 * X) (hp : (p : ℝ) ≤ 100 * (C + 1) * X) :
    ((8 * n + 5 : ℕ) : ℝ) + (sramWorstBitOps (row3Draw D p) : ℝ) ≤
      2000000 * (C + 1) ^ 2 * X ^ 2 := by
  have hm : X ≤ (C + 1) * X := by nlinarith
  have hw : (p : ℝ) + 2 * D + 2 ≤ 106 * ((C + 1) * X) := by linarith
  have he : X ≤ ((C + 1) * X) ^ 2 := by nlinarith
  have h1 := pow_le_pow_left₀ (by positivity) hw 2
  have h2 : (sramWorstBitOps (row3Draw D p) : ℝ) ≤
      ((128 * (p + 2 * D + 2) ^ 2 : ℕ) : ℝ) := by exact_mod_cast (row3Draw_cost D p).2
  push_cast at h2 ⊢
  linarith only [h1, h2, he, hX, hn]


/-- Polynomial budget for the retained run, median, draws and signed reconstruction. -/
def budget (fsk : FiniteSynthSpec) (C X : ℝ) : ℝ :=
  let A := (2 : ℝ)^540 * max 1 fsk.constC * (2 : ℝ)^(100*fsk.polyDeg)
  let M := 32 * X ^ 4
  let S := 3 * X
  let J := 8 * (256 * X ^ 5)
  let U := 30 * X
  let K := 16 * X ^ 4
  let W := 42*K + 75*X + 6
  11 * U * (A * (M^2*S*(4*X) + M*S*(4*X)^2) *
    (2304*X^7) ^ (fsk.polyDeg+54)) +
  (J * (J * (3 * (6 * (2 * J) + 8))) + 64 * M * (11 * U)^2 * (J+1)^2) +
  (48*C*X^7*(2000000*(C+1)^2*X^2 + 300000*X^4)) +
  (K*(128*W^2 + 672*W + 42*(2*W)) + ((25*K+16)*W + (K+1)*(2*W)) + 42*K*(8*W))

lemma budget_polynomial (fsk : FiniteSynthSpec) (C : ℝ) :
    ∃ P : Polynomial ℝ, ∀ x : ℝ, P.eval x = budget fsk C x := by
  let A := Polynomial.C ((2 : ℝ)^540 * max 1 fsk.constC * (2 : ℝ)^(100*fsk.polyDeg))
  let X : Polynomial ℝ := Polynomial.X
  let M := 32 * X ^ 4
  let S := 3 * X
  let J := 8 * (256 * X ^ 5)
  let U := 30 * X
  let K := 16 * X ^ 4
  let W := 42*K + 75*X + 6
  refine ⟨11 * U * (A * (M^2*S*(4*X) + M*S*(4*X)^2) *
        (2304*X^7) ^ (fsk.polyDeg+54)) +
      (J * (J * (3 * (6 * (2 * J) + 8))) + 64 * M * (11 * U)^2 * (J+1)^2) +
      (48*(Polynomial.C C)*X^7*(2000000*((Polynomial.C C)+1)^2*X^2 + 300000*X^4)) +
      (K*(128*W^2 + 672*W + 42*(2*W)) + ((25*K+16)*W + (K+1)*(2*W)) + 42*K*(8*W)), ?_⟩
  intro x
  simp [budget, A, M, S, J, U, K, W, X]

lemma retained_work {n M : ℕ} {X L δ : ℝ} (fsk : FiniteSynthSpec)
    (hL : 1 ≤ L) (hLX : L ≤ X) (hn : (n : ℝ) ≤ X)
    (hM : 1 ≤ M) (hm : (M : ℝ) ≤ 32 * X ^ 4)
    (hu : paperLog ((M : ℝ) / (δ / 2)) ≤ 30 * X) :
    let η := 1 / (4 * L)
    11 * paperLog ((M : ℝ) / (δ / 2)) * retainedRunCost fsk (n + 1) M (n + 1) (min η (1/2)) +
      structuralAmpPost M (8 * paperLog ((M : ℝ) / η)) (δ/2) ≤
    let A := (2 : ℝ)^540 * max 1 fsk.constC * (2 : ℝ)^(100*fsk.polyDeg)
    let N := 32 * X ^ 4
    let S := 3 * X
    let J := 8 * (256 * X ^ 5)
    let U := 30 * X
    11 * U * (A * (N^2*S*(4*X) + N*S*(4*X)^2) * (2304*X^7) ^ (fsk.polyDeg+54)) +
      (J * (J * (3 * (6 * (2 * J) + 8))) + 64 * N * (11 * U)^2 * (J+1)^2) := by
  have hx : 1 ≤ X := hL.trans hLX
  have hp : 0 < X := zero_lt_one.trans_le hx
  have hl : 0 < L := zero_lt_one.trans_le hL
  have hmr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hn1 : ((n + 1 : ℕ) : ℝ) ≤ 3 * X := by push_cast; linarith
  have hn2 : ((n + 1 + 1 : ℕ) : ℝ) ≤ 3 * X := by push_cast; linarith
  have hlog : paperLog ((M : ℝ) * (4 * L)) ≤ 256 * X ^ 5 := by
    have h1 : 1 ≤ (M : ℝ) * (4 * L) := one_le_mul_of_one_le_of_one_le hmr (by linarith)
    calc
      _ ≤ _ := paperLog_le_two_mul h1
      _ ≤ 2 * ((32 * X ^ 4) * (4 * X)) := by gcongr
      _ = _ := by ring
  let t := (M : ℝ) * ((n + 1 + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * (4 * L)
  have ht : paperLog (max 2 t) ≤ 2304 * X ^ 7 := by
    have h1 : 1 ≤ max 2 t := le_max_of_le_left one_le_two
    have h2 : max 2 t ≤ 1152 * X ^ 7 := by
      refine max_le (by linarith only [one_le_pow₀ hx (n := 7)]) ?_
      unfold t
      calc
        _ ≤ (32 * X ^ 4) * (3 * X) * (3 * X) * (4 * X) := by gcongr
        _ = _ := by ring
    linarith only [paperLog_le_two_mul h1, h2]
  have hc : 0 < max 1 fsk.constC := zero_lt_one.trans_le (le_max_left _ _)
  have hη : 1 / (4 * L) ≤ (1 / 2 : ℝ) := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have pp := paperLog_pos ((M : ℝ) / (δ / 2))
  have pp' := paperLog_pos ((M : ℝ) * (4 * L))
  have pp'' := paperLog_pos (max 2 t)
  dsimp only [retainedRunCost, structuralAmpPost]
  rw [min_eq_left hη]
  simp only [div_eq_mul_inv, one_mul, inv_pow, inv_inv]
  simp only [div_eq_mul_inv] at hu pp
  gcongr



/-- A single RAM program for all histories. Each row reads the at most eight
median words required by that excitation, padding shorter rows with zeros. -/
def PostSpec {n M : ℕ} {isOcc : Fin n → Bool} {allWords : Finset (Finset (Fin (2 * n)))}
    (e : Fin M ≃ allWords) (lam : ℝ) (J : ℕ)
    (best : (Fin M → ℝ) → ExcitationCandidate n isOcc) (charge : ℕ) : Prop :=
  let C := Fintype.card (ExcitationCandidate n isOcc)
  let labels := (Fintype.equivFin (ExcitationCandidate n isOcc)).symm
  let W := width C J
  ∃ p : SRamProg 15 (42*C) W, sramMaxCoins p = 0 ∧ sramWorstBitOps p + 42*C*(8*W) = charge ∧
    (∃ code : Fin (42*C) → Cell M W, ∀ x : Fin M → BitWord (2*J+J+1),
      let load := loadLayout (by unfold W width; omega : 2*J+J+1 ≤ W) code x
      load.val = signedArgmaxFPInit W labels (wordInt e (fun i => intWordToInt (x i))) ∧
      load.steps ≤ 42*C*(8*W)) ∧
    ∀ raw z, Grid J raw z →
    let st := sramFinalState p (fun _ => false) (signedArgmaxFPInit W labels (wordInt e z))
    (∀ i, signedExcGradOfWords (wordReal e lam raw) (labels i) =
      lam / (4 * (2 : ℝ) ^ (2 * J)) * (signedArgmaxOut st i : ℝ)) ∧
    ∃ h : (st.regs 0).val < C, best raw = labels ⟨_, h⟩

lemma post_exists {n M : ℕ} {isOcc : Fin n → Bool} {allWords : Finset (Finset (Fin (2*n)))}
    (e : Fin M ≃ allWords) (lam : ℝ) (J : ℕ)
    (hall : ∀ T : Finset (Fin (2*n)), (T.card = 2 ∨ T.card = 4) → T ∈ allWords)
    (hne : (Finset.univ : Finset (ExcitationCandidate n isOcc)).Nonempty) :
    let C := Fintype.card (ExcitationCandidate n isOcc)
    ∃ (best : (Fin M → ℝ) → ExcitationCandidate n isOcc) (charge : ℕ),
      PostSpec e lam J best charge ∧ charge ≤ signedArgmaxCost C (width C J) + 42*C*(8*width C J) ∧
      ∀ raw (c : ExcitationCandidate n isOcc),
        |signedExcGradOfWords (wordReal e lam raw) c| ≤
        |signedExcGradOfWords (wordReal e lam raw) (best raw)| := by
  classical
  intro C
  let labels := (Fintype.equivFin (ExcitationCandidate n isOcc)).symm
  let W := width C J
  have hc : 1 ≤ C := by change 0 < C; simpa [C] using Finset.card_pos.mpr hne
  obtain ⟨p, hp, hcost, hex⟩ := realizedSignedGradAndArgmax_fp_uniform hc (width_fits C J) labels
  let out := fun z => sramFinalState p (fun _ => false) (signedArgmaxFPInit W labels (wordInt e z))
  let pick := fun z => labels ⟨((out z).regs 0).val % C, Nat.mod_lt _ hc⟩
  let best := fun raw : Fin M → ℝ =>
    if h : ∃ z, Grid J raw z then pick h.choose
    else argmaxCandidate hne (signedExcGradOfWords (wordReal e lam raw))
  have heq (raw z) (h : Grid J raw z) : best raw = pick z := by
    have hexz : ∃ z, Grid J raw z := ⟨z, h⟩
    unfold best
    rw [dite_eq_left hexz]
    congr 1
    funext i
    have hh := (hexz.choose_spec i).2.trans (h i).2.symm
    exact_mod_cast (div_left_inj' (by positivity : (2 : ℝ) ^ (2 * J) ≠ 0)).mp hh
  have hout (raw z) (h : Grid J raw z) (i : Fin C) :
      signedExcGradOfWords (wordReal e lam raw) (labels i) =
      lam / (4 * (2 : ℝ) ^ (2 * J)) * (signedArgmaxOut (out z) i : ℝ) := by
    have hs := (hex (wordInt e z) (fun T _ => wordInt_fits e h C T) (fun _ => false)).1 i
    unfold out
    rw [hs]
    exact decode_grad e lam h (labels i)
  have hload := loadLayout_exists (by unfold W width; omega : 2*J+J+1 ≤ W) labels (wordInt e)
    (fun T hT => ⟨e.symm ⟨T, hall T hT⟩, fun z => by simp [wordInt, hall T hT]⟩)
  refine ⟨best, _, ⟨p, hp, rfl, hload, ?_⟩, Nat.add_le_add_right hcost _, ?_⟩
  · intro raw z h
    obtain ⟨hreg, _⟩ := (hex (wordInt e z) (fun T _ => wordInt_fits e h C T) (fun _ => false)).2
    refine ⟨hout raw z h, hreg, ?_⟩
    rw [heq raw z h]
    unfold pick out
    exact congrArg labels (Fin.ext (Nat.mod_eq_of_lt hreg))
  · intro raw c
    by_cases h : ∃ z, Grid J raw z
    · obtain ⟨z, hz⟩ := h
      obtain ⟨hreg, hmax⟩ := (hex (wordInt e z) (fun T _ => wordInt_fits e hz C T) (fun _ => false)).2
      obtain ⟨i,rfl⟩ := labels.surjective c
      rw [heq raw z hz]
      change ((out z).regs 0).val < C at hreg
      unfold pick
      have hi : (⟨((out z).regs 0).val % C, Nat.mod_lt _ hc⟩ : Fin C) = ⟨_, hreg⟩ := Fin.ext (Nat.mod_eq_of_lt hreg)
      rw [hi, hout raw z hz, hout raw z hz, abs_mul, abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [← Int.cast_abs, ← Int.cast_abs, ← Int.natCast_natAbs, ← Int.natCast_natAbs]
      exact_mod_cast hmax i
    · unfold best
      rw [dite_eq_right h]
      exact argmaxList_max (fun a : ExcitationCandidate n isOcc => |signedExcGradOfWords (wordReal e lam raw) a|) _ (canonEnumList_ne_nil hne) c (canonEnumList_mem c)


lemma post_cost {C J : ℕ} {X : ℝ} (hx : 1 ≤ X)
    (hc : (C : ℝ) ≤ 16 * X ^ 4) (hj : (J : ℝ) ≤ 25 * X) :
    let K := 16 * X ^ 4
    let W := 42*K + 75*X + 6
    ((signedArgmaxCost C (width C J) + 42*C*(8*width C J) : ℕ) : ℝ) ≤
      K*(128*W^2 + 672*W + 42*(2*W)) + ((25*K+16)*W + (K+1)*(2*W)) + 42*K*(8*W) := by
  intro K W
  have hw : (sramWordWidth (width C J) : ℝ) ≤ W := by
    rw [sramWordWidth, max_eq_right (by unfold width; omega)]
    unfold width W K
    push_cast
    linarith
  have ha : sramAddrWidth (42 * C) ≤ sramWordWidth (width C J) := by
    have h : Nat.clog 2 (42*C) ≤ 42*C :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
    unfold sramAddrWidth sramWordWidth width
    omega
  have hm : (sramMemOpCost (42*C) (width C J) : ℝ) ≤ 2*W := by
    rw [sramMemOpCost, Nat.cast_add]
    linarith only [hw, (Nat.cast_le (α := ℝ)).mpr ha]
  have hk : 0 ≤ K := (Nat.cast_nonneg _).trans hc
  have hw0 : 0 ≤ W := (Nat.cast_nonneg _).trans hw
  have hwidth : (width C J : ℝ) ≤ W := (Nat.cast_le.mpr (le_max_right 1 _)).trans hw
  unfold signedArgmaxCost
  push_cast
  gcongr



def batchRaw : ℝ := 4 * retainedBatchCoeff
def copyRaw : ℝ := 44 * retainedCopyCoeff
def batchCoeff : ℝ := 104976 * batchRaw
def copyCoeff : ℝ := 1049760 * copyRaw
def spaceCoeff : ℝ := (2 : ℝ) ^ 181 * 10 ^ 8

/-- Single-pass implementation predicate at the lifted dimension. -/
abbrev RunPredicate (n : ℕ) :=
  ∀ {M B : ℕ} (T : Fin M → Finset (Fin (2*n))) (η : ℝ),
    CostedBatchProtocol (QubitVec (n + 1)) (Fin (peelingLevels η) → PeelingSigns M) B → ℕ → Prop


/-- The diagnostic observable occurs at a genuine index of the compiled pool. -/
def D4Index {n M : ℕ} {allWords : Finset (Finset (Fin (2*n)))}
    (hn : 2 ≤ n) (e : Fin M ≃ allWords) : Prop :=
  ∃ i : Fin M, (e i).1 = d4WordSupp hn ∧
    let A := (liftFlagHerm (negYFlagOp (majoranaWordHerm n (e i).1))).mat
    (∀ u : QubitVec (n + 1),
      (Finset.univ.filter (fun k : Fin (n + 1) => d4Flip012 u k ≠ u k)).card = 3 ∧
      ‖A (d4Flip012 u) u‖ = 1) ∧
    (¬ ∃ C : LocalGateCircuitDesc 0 (n + 1) 1, zeroBlock (evalLocalCircuit C) = A) ∧
    (liftedMajoranaLocalCircuitDesc n (e i).1).gates.length = n + 1 ∧
    zeroBlock (evalLocalCircuit (liftedMajoranaLocalCircuitDesc n (e i).1)) = A

lemma d4_index {n M : ℕ} {allWords : Finset (Finset (Fin (2*n)))}
    (hn : 2 ≤ n) (e : Fin M ≃ allWords)
    (hall : ∀ T : Finset (Fin (2*n)), (T.card = 2 ∨ T.card = 4) → T ∈ allWords) :
    D4Index hn e := by
  have hm : d4WordSupp hn ∈ allWords :=
    hall _ (Or.inl (Finset.card_pair (by intro h; have := congrArg Fin.val h; simp at this)))
  obtain ⟨i, hi⟩ := e.surjective ⟨d4WordSupp hn, hm⟩
  have h : (e i).1 = d4WordSupp hn := congrArg Subtype.val hi
  refine ⟨i, h, ?_⟩
  rw [h]
  exact regression_D4_three_wire_flip_and_S1_impossibility hn


/-- The objective decomposition, precision and draw, supplied circuits,
retained run, deterministic controller and returned protocol are coupled
through the same witnesses. -/
def Result {n : ℕ} (R : RunPredicate n) (work : Polynomial ℝ)
    (isOcc : Fin n → Bool) (H : FermionicObjective n) (ε δ : ℝ) : Prop :=
  let L := H.lambdaH / ε
  let X : ℝ := (n : ℝ) + (Fintype.card H.ι : ℝ) + L + paperLog (1 / δ)
  let η := 1 / (4 * L)
  let J := peelingLevels (min η (1/2))
  ∃ (allWords : Finset (Finset (Fin (2*n)))) (M : ℕ) (e : Fin M ≃ allWords)
    (B : ℕ) (Pone : CostedBatchProtocol (QubitVec (n+1)) (Fin J → PeelingSigns M) B)
    (c : Fin (Fintype.card H.ι) → ℝ) (P : Fin (Fintype.card H.ι) → PauliString n)
    (hc : 0 < ∑ k, |c k|) (p : ℕ) (q : ProbDistribution (Bool × Fin (Fintype.card H.ι)))
    (N post fee : ℕ) (best : (Fin M → ℝ) → ExcitationCandidate n isOcc),
    let k := structuralAmpIndex M (δ/2)
    let rawP := costedMedianAmp k Pone (structuralMedianCost M J k)
    let f := fun raw => (signedExcGradOfWords (isOcc := isOcc) (wordReal e H.lambdaH raw), best raw)
    let prep := sramWorstBitOps (row3Draw (Fintype.card (Bool × Fin (Fintype.card H.ι))) p) + sramWorstBitOps (dispatch n (Fintype.card (Bool × Fin (Fintype.card H.ι))))
    let A := costedPullbackProtocol q (revShiftFlagIso c P) (revShiftFlagIso_isometry c P)
      f (8*n+5) prep post rawP
    1 ≤ M ∧ M ≤ 2 * (2*n)^4 ∧ (∀ hn : 2 ≤ n, D4Index hn e) ∧
    (∀ T : Finset (Fin (2*n)), (T.card = 2 ∨ T.card = 4) → T ∈ allWords) ∧
    (∀ i : Fin M, (liftedMajoranaLocalCircuitDesc n (e i).1).gates.length = n+1 ∧
      zeroBlock (evalLocalCircuit (liftedMajoranaLocalCircuitDesc n (e i).1)) =
        (liftFlagHerm (negYFlagOp (majoranaWordHerm n (e i).1))).mat) ∧
    (∑ k, |c k| = H.lambdaH) ∧
    (∑ k, c k • pauliHerm (P k) = H.mat) ∧
    (∀ bl, IsPureClifford (revShiftFlagWord c P bl) ∧ (revShiftFlagWord c P bl).length ≤ 8*n+5 ∧
      ∃ φ : ℝ, ∀ v y, Complex.exp (Complex.I * (φ : ℂ)) *
        evalCliffordTWord (revShiftFlagWord c P bl) v (Fin.cons 0 y) = revShiftFlagIso c P bl v y) ∧
    (p : ℝ) ≤ 100 * (copyCoeff+1) * X ∧ Row3DrawRealizes q p ∧
    (let eLabel := (Fintype.equivFin (Bool × Fin (Fintype.card H.ι))).symm
     let D := Fintype.card (Bool × Fin (Fintype.card H.ι))
     let word := fun j : Fin D => revShiftFlagWord c P (eLabel j)
     sramMaxCoins (dispatch n D) = 0 ∧
     ∀ (j : Fin D) coins,
       let st := sramFinalState (dispatch n D) coins (dispatchInput word j)
       (st.regs reg11).val = (word j).length ∧
       readGateBuf st 0 (st.regs reg11).val (n+1) = word j) ∧
    (N : ℝ) * tvDist q (revShiftJointDist c hc) ≤ δ / 2 ∧
    (∀ t : rawP.Transcript, rawP.transcriptCopies t ≤ N) ∧
    R (fun i => (e i).1) (min η (1/2)) Pone fee ∧
    rawP = costedMap (structuralMedianOut M J k) (structuralMedianCost M J k) 0 (costedRepeat (2*k+1) Pone) ∧
    (∀ runs, (structuralMedian M J k runs).steps ≤ structuralMedianCost M J k) ∧
    (∀ t : rawP.Transcript, ∃ z, Grid J (rawP.transcriptOut t) z) ∧
    (∀ σ : MState (QubitVec (n+1)), 1 - δ / 2 ≤
      probEvent (rawP.transcriptLaw (AdaptiveBatchProtocol.iidSupply σ)) (fun t =>
        ∀ i, |rawP.transcriptOut t i -
          σ.exp_val (liftFlagHerm (negYFlagOp (majoranaWordHerm n (e i).1)))| ≤ η)) ∧
    PostSpec e H.lambdaH J best post ∧
    (B : ℝ) ≤ batchCoeff * L ^ 2 * paperLog n ^ 4 ∧
    (∀ t : A.Transcript, A.transcriptOracleCalls t = 0 ∧
      (A.transcriptCopies t : ℝ) ≤ copyCoeff * L ^ 2 * paperLog n ^ 4 * paperLog ((n : ℝ)/δ) ∧
      (A.transcriptPeakQubits t : ℝ) ≤ spaceCoeff * X ^ 7 ∧
      (A.transcriptWork t : ℝ) + ((2*k+1:ℕ):ℝ) * fee ≤ work.eval X) ∧
    ∀ ρ : MState (QubitVec n),
      1 - δ ≤ probEvent (A.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun t =>
        (∀ a, |(A.transcriptOut t).1 a - a.grad H ρ| ≤ ε / 2) ∧
        (∀ a : ExcitationCandidate n isOcc,
          |a.grad H ρ| ≤ |((A.transcriptOut t).2).grad H ρ| + ε))

lemma space_le {n M dataWidth extraAuxWidth pk : ℕ} {η L X : ℝ}
    (hM1 : 1 ≤ M) (hL_pos : 0 < L) (hη_eq : η = 1 / (4 * L))
    (hX_ge1 : 1 ≤ X) (hn_le_X : (n : ℝ) ≤ X) (hL_le_X : L ≤ X)
    (hM_X4 : (M : ℝ) ≤ 32 * X ^ 4) (hplM_18X : paperLog (M : ℝ) ≤ 18 * X)
    (hpk : pk ≤ dataWidth + extraAuxWidth)
    (hdata : (dataWidth : ℝ) ≤ (2 : ℝ) ^ (89 : ℕ) * (((n + 1 : ℕ) : ℝ) * (paperLog (M : ℝ)) ^ 4 / η ^ 2))
    (haux : (extraAuxWidth : ℝ) ≤ (2 : ℝ) ^ (181 : ℕ) * (((n + 1 : ℕ) : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / η))) :
    (pk : ℝ) ≤ spaceCoeff * X ^ 7 := by
  have hX_nn : (0 : ℝ) ≤ X := by linarith
  have hη_sq_inv : (1 : ℝ) / η ^ 2 = 16 * L ^ 2 := by rw [hη_eq]; field_simp [hL_pos.ne']; ring
  have hplMη_le : paperLog ((M : ℝ) / η) ≤ 18 * X := by
    have hdiv : (M : ℝ) / η = 4 * L * (M : ℝ) := by rw [hη_eq]; field_simp [hL_pos.ne']
    rw [hdiv]
    have h128 : 4 * L * (M : ℝ) ≤ 128 * X ^ 5 := by
      have hm := mul_le_mul_of_nonneg_left hM_X4 (by positivity : (0 : ℝ) ≤ 4 * L)
      have hm2 := mul_le_mul_of_nonneg_right hL_le_X (show (0 : ℝ) ≤ 128 * X ^ 4 by positivity)
      linarith only [hm, hm2, show 4 * L * (32 * X ^ 4) = L * (128 * X ^ 4) by ring,
        show X * (128 * X ^ 4) = 128 * X ^ 5 by ring]
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
    have hmono := WUP.Foundations.paperLog_mono (by positivity) h128
    have hmul := paperLog_mul_le (by norm_num : (1 : ℝ) ≤ 128) (one_le_pow₀ hX_ge1 : (1 : ℝ) ≤ X ^ 5)
    have hlog128 : paperLog 128 = 7 := by
      rw [paperLog_eq_logb (by norm_num), show (128 : ℝ) = 2 ^ (7 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]; norm_num
    have h5 : paperLog (X ^ 5) ≤ 5 * paperLog X := by simpa using paperLog_pow_le hX_ge1 5
    have hX2 : paperLog X ≤ 2 * X := paperLog_le_two_mul hX_ge1
    linarith only [hmono, hmul, hlog128, h5, hX2, hX_ge1]
  have hterm_data : ((n + 1 : ℕ) : ℝ) * (paperLog (M : ℝ)) ^ 4 / η ^ 2 ≤ 4 * 10 ^ 6 * X ^ 7 := by
    rw [div_eq_mul_inv, show (η ^ 2)⁻¹ = 1 / η ^ 2 by rw [one_div], hη_sq_inv]
    have hn1_le : ((n + 1 : ℕ) : ℝ) ≤ 2 * X := by push_cast; linarith only [hn_le_X, hX_ge1]
    have hpow4 : (paperLog (M : ℝ)) ^ 4 ≤ (18 * X) ^ 4 := pow_le_pow_left₀ (paperLog_pos _).le hplM_18X 4
    have hL2 : 16 * L ^ 2 ≤ 16 * X ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL_pos.le hL_le_X 2) (by norm_num)
    have hm1 := mul_le_mul hn1_le hpow4 (pow_nonneg (paperLog_pos _).le 4) (by positivity)
    have hm2 := mul_le_mul hm1 hL2 (by positivity) (by positivity)
    have hnn7 : 0 ≤ X ^ 7 := pow_nonneg hX_nn 7
    linarith only [hm2, hnn7,
      show (2 * X * (18 * X) ^ 4) * (16 * X ^ 2) = 3359232 * X ^ 7 by ring,
      show 4 * (10 : ℝ) ^ 6 * X ^ 7 = 4000000 * X ^ 7 by ring]
  have hterm_aux : ((n + 1 : ℕ) : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / η) ≤ 100 * X ^ 7 := by
    have hn1_le : ((n + 1 : ℕ) : ℝ) ≤ 2 * X := by push_cast; linarith only [hn_le_X, hX_ge1]
    have hX17 : X ≤ X ^ 7 := by
      have : X ^ 7 = X * X ^ 6 := by ring
      nlinarith only [this, one_le_pow₀ hX_ge1 (n := 6), hX_nn]
    have hX47 : X ^ 4 ≤ X ^ 7 := by
      have : X ^ 7 = X ^ 4 * X ^ 3 := by ring
      nlinarith only [this, one_le_pow₀ hX_ge1 (n := 3), pow_nonneg hX_nn 4]
    linarith only [hn1_le, hM_X4, hplMη_le, hX17, hX47, pow_nonneg hX_nn 7]
  have hpow181 : (2 : ℝ) ^ (181 : ℕ) ≤ (2 : ℝ) ^ (181 : ℕ) :=
    pow_le_pow_right₀ one_le_two (by decide)
  have hdata2 : (dataWidth : ℝ) ≤ (2 : ℝ) ^ (181 : ℕ) * (4 * 10 ^ 6 * X ^ 7) :=
    hdata.trans (mul_le_mul (pow_le_pow_right₀ one_le_two (by decide)) hterm_data (by positivity) (by positivity))
  have haux2 : (extraAuxWidth : ℝ) ≤ (2 : ℝ) ^ (181 : ℕ) * (100 * X ^ 7) :=
    haux.trans (mul_le_mul hpow181 hterm_aux
      (add_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (paperLog_pos _).le)
      (by positivity))
  have hpk_r : (pk : ℝ) ≤ (dataWidth : ℝ) + (extraAuxWidth : ℝ) := by exact_mod_cast hpk
  have hnn : 0 ≤ (2 : ℝ) ^ (181 : ℕ) * X ^ 7 := mul_nonneg (by positivity) (pow_nonneg hX_nn 7)
  unfold spaceCoeff
  linarith only [hpk_r, hdata2, haux2, hnn,
    show (2 : ℝ) ^ (181 : ℕ) * (4 * 10 ^ 6 * X ^ 7) = 4000000 * ((2 : ℝ) ^ (181 : ℕ) * X ^ 7) by ring,
    show (2 : ℝ) ^ (181 : ℕ) * (100 * X ^ 7) = 100 * ((2 : ℝ) ^ (181 : ℕ) * X ^ 7) by ring,
    show (2 : ℝ) ^ (181 : ℕ) * 10 ^ 8 * X ^ 7 = 100000000 * ((2 : ℝ) ^ (181 : ℕ) * X ^ 7) by ring]

def Interface (n A d : ℕ) (fsk : FiniteSynthSpec) (R : RunPredicate n) : Prop :=
  ∀ {M : ℕ} {η : ℝ}, 1 ≤ M → 0 < η → η ≤ 1 → 2 ≤ (M : ℝ) / η →
    ∀ (T : Fin M → Finset (Fin (2*n))) (C : Fin M → LocalGateCircuitDesc 0 (n + 1) (n + 1))
      (O : Fin M → HermitianMat (QubitVec (n + 1)) ℂ),
      (∀ i, C i = liftedMajoranaLocalCircuitDesc n (T i)) →
      (∀ i, O i = liftFlagHerm (negYFlagOp (majoranaWordHerm n (T i)))) →
      (∀ i, ‖(O i).mat‖ ≤ 1) →
      (∀ i, zeroBlock (evalLocalCircuit (C i)) = (O i).mat) →
      RetainedOneBounds fsk (n+1) O η (fun _ P =>
        ∃ fee, R T η P fee ∧ fee ≤ A * (generationSize n M η + 1)^d)

theorem compose {n : ℕ} (hn : 2 ≤ n) {isOcc : Fin n → Bool}
    (hne : (Finset.univ : Finset (ExcitationCandidate n isOcc)).Nonempty)
    (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (fsk : FiniteSynthSpec) (R : RunPredicate n) {A0 d0 : ℕ} (hengine : Interface n A0 d0 fsk R)
    (work : Polynomial ℝ) (hwork : ∀ x, work.eval x = budget fsk copyCoeff x) :
    Result R (work + generationBudget A0 d0) isOcc H ε δ := by
  classical
  unfold Result
  intro L X η J
  have hCBraw_pos : 0 < batchRaw := by unfold batchRaw retainedBatchCoeff; positivity
  have hCNraw_pos : 0 < copyRaw := by unfold copyRaw retainedCopyCoeff; positivity
  have hCB_pos : 0 < batchCoeff := by unfold batchCoeff; positivity
  have hCN_pos : 0 < copyCoeff := by unfold copyCoeff; positivity
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hL_pos : 0 < L := by linarith
  have hδ2_pos : 0 < δ / 2 := div_pos hδ0 zero_lt_two
  have hδ2_le1 : δ / 2 ≤ 1 := by linarith
  obtain ⟨cP, PP, hlam_eq, hlam_pos, hH_eq⟩ := pauli_decomp H hlam
  obtain ⟨allWords, M, eWords, C_circ, liftedObs, hM1, hM_le, hallMem, _hClen, hlifted_eq,
    hlifted_norm, hC_zb⟩ := allWords_circuits hn
  have hη0 : 0 < η := by dsimp [η]; positivity
  have hη1 : η ≤ 1 := by dsimp only [η]; rw [div_le_one (by positivity)]; linarith

  have hmin : min η (1/2) = η := min_eq_left (by
    unfold η
    exact one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hratio : 2 ≤ (M : ℝ) / min η (1/2) := by
    have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    rw [le_div_iff₀ (lt_min hη0 (by norm_num))]
    linarith only [hm, min_le_right η (1/2 : ℝ)]
  have hs := hengine hM1 (lt_min hη0 (by norm_num))
    ((min_le_left η _).trans hη1) hratio (fun i => (eWords i).1) C_circ liftedObs _hClen hlifted_eq hlifted_norm hC_zb
  obtain ⟨B_r,d,a,Pone,hRun,hB_raw,hData_raw,hAux_raw,hamp⟩ :=
    structural_retained_amplified hM1 hη0 hη1 hδ2_pos hδ2_le1 fsk liftedObs
      (fun _ P => ∃ fee, R (fun i => (eWords i).1) (min η (1/2)) P fee ∧
        fee ≤ A0 * (generationSize n M (min η (1/2)) + 1)^d0) hs
  obtain ⟨fee, hRun, hfee⟩ := hRun
  let k := structuralAmpIndex M (δ/2)
  let P_r := costedMedianAmp k Pone (structuralMedianCost M J k)
  obtain ⟨heq,hsteps,hCop_raw,_,hWork_raw,hPeak_raw,horacle,hsucc⟩ := hamp
  obtain ⟨hplM, hplMd⟩ := log_bounds hn hM1 hM_le hδ0 hδ1
  have hη_sq_inv : (1 : ℝ) / η ^ 2 = 16 * L ^ 2 := by
    dsimp only [η]; field_simp [hL_pos.ne']; ring
  have hB_bd : (B_r : ℝ) ≤ batchCoeff * L ^ 2 * (paperLog (n : ℝ)) ^ 4 := by
    have hB_raw' : (B_r : ℝ) ≤ batchRaw * (paperLog (M : ℝ)) ^ 4 / η ^ 2 := hB_raw
    have hpow4 : (paperLog (M : ℝ)) ^ 4 ≤ (9 * paperLog (n : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (paperLog_pos _).le hplM 4
    have hdiv : (paperLog (M : ℝ)) ^ 4 / η ^ 2 ≤ (9 * paperLog (n : ℝ)) ^ 4 * (16 * L ^ 2) := by
      rw [div_eq_mul_inv, show (η ^ 2)⁻¹ = 1 / η ^ 2 by rw [one_div], hη_sq_inv]
      exact mul_le_mul_of_nonneg_right hpow4 (by positivity)
    have hm := mul_le_mul_of_nonneg_left hdiv hCBraw_pos.le
    have hrew1 : batchRaw * ((paperLog (M : ℝ)) ^ 4 / η ^ 2) =
        batchRaw * (paperLog (M : ℝ)) ^ 4 / η ^ 2 := by ring
    have hrew2 : batchRaw * ((9 * paperLog (n : ℝ)) ^ 4 * (16 * L ^ 2)) =
        batchCoeff * L ^ 2 * (paperLog (n : ℝ)) ^ 4 := by unfold batchCoeff; ring
    linarith only [hB_raw', hm, hrew1, hrew2]
  have hCop_bd : ∀ τ₀ : P_r.Transcript,
      (CostedBatchProtocol.transcriptCopies τ₀ : ℝ) ≤
        copyCoeff * L ^ 2 * (paperLog (n : ℝ)) ^ 4 * paperLog ((n : ℝ) / δ) := by
    intro τ₀
    have hCop_raw' : (CostedBatchProtocol.transcriptCopies τ₀ : ℝ) ≤
        copyRaw * (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / (δ / 2)) / η ^ 2 := hCop_raw τ₀
    have hpow4 : (paperLog (M : ℝ)) ^ 4 ≤ (9 * paperLog (n : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (paperLog_pos _).le hplM 4
    have hprod : (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / (δ / 2)) / η ^ 2 ≤
        ((9 * paperLog (n : ℝ)) ^ 4 * (10 * paperLog ((n : ℝ) / δ))) * (16 * L ^ 2) := by
      rw [div_eq_mul_inv, show (η ^ 2)⁻¹ = 1 / η ^ 2 by rw [one_div], hη_sq_inv]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hpow4 hplMd (paperLog_pos _).le (pow_nonneg (by have := paperLog_pos (n : ℝ); positivity) 4))
        (by positivity)
    have hm := mul_le_mul_of_nonneg_left hprod hCNraw_pos.le
    have hrew1 : copyRaw * ((paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / (δ / 2)) / η ^ 2) =
        copyRaw * (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / (δ / 2)) / η ^ 2 := by ring
    have hrew2 : copyRaw * (((9 * paperLog (n : ℝ)) ^ 4 * (10 * paperLog ((n : ℝ) / δ))) * (16 * L ^ 2)) =
        copyCoeff * L ^ 2 * (paperLog (n : ℝ)) ^ 4 * paperLog ((n : ℝ) / δ) := by unfold copyCoeff; ring
    linarith only [hCop_raw', hm, hrew1, hrew2]
  have hpld_ge1 : (1 : ℝ) ≤ paperLog (1 / δ) := paperLog_ge_one _
  have hX_ge4 : (4 : ℝ) ≤ X := by dsimp only [X]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card H.ι)]
  have hX_ge1 : (1 : ℝ) ≤ X := by linarith
  have hn_le_X : (n : ℝ) ≤ X := by dsimp only [X]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card H.ι)]
  have hTH_le_X : (Fintype.card H.ι : ℝ) ≤ X := by dsimp only [X]; linarith
  have hL_le_X : L ≤ X := by dsimp only [X]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card H.ι)]
  have hpld_le_X : paperLog (1 / δ) ≤ X := by dsimp only [X]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card H.ι)]
  have hpln_le_2X : paperLog (n : ℝ) ≤ 2 * X :=
    (paperLog_le_two_mul (by linarith : (1 : ℝ) ≤ (n : ℝ))).trans (by linarith only [hn_le_X])
  have hplnd_le_3X : paperLog ((n : ℝ) / δ) ≤ 3 * X := by
    have hmul := paperLog_mul_le (by linarith : (1 : ℝ) ≤ (n : ℝ))
      (by rw [one_le_div hδ0]; exact hδ1.le : (1 : ℝ) ≤ 1 / δ)
    rw [mul_one_div] at hmul
    linarith only [hmul, hpln_le_2X, hpld_le_X]
  have hM_X4 : (M : ℝ) ≤ 32 * X ^ 4 := by
    have h1 : (M : ℝ) ≤ 32 * (n : ℝ) ^ 4 := by
      have h2 : (M : ℝ) ≤ 2 * (2 * (n : ℝ)) ^ 4 := by exact_mod_cast hM_le
      linarith only [h2, show 2 * (2 * (n : ℝ)) ^ 4 = 32 * (n : ℝ) ^ 4 by ring]
    have hn4 : (n : ℝ) ^ 4 ≤ X ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le_X 4
    linarith only [h1, hn4]
  obtain ⟨N_max, hN_cap, hN_le_real⟩ : ∃ N_max : ℕ,
      (∀ τ₀ : P_r.toProtocol.Transcript, AdaptiveBatchProtocol.transcriptCopies τ₀ ≤ N_max) ∧
      (N_max : ℝ) ≤ copyCoeff * L ^ 2 * (paperLog (n : ℝ)) ^ 4 * paperLog ((n : ℝ) / δ) :=
    ⟨Nat.floor (copyCoeff * L ^ 2 * (paperLog (n : ℝ)) ^ 4 * paperLog ((n : ℝ) / δ)),
     fun τ₀ => Nat.le_floor (hCop_bd τ₀),
     Nat.floor_le (by have := paperLog_pos (n : ℝ); have := paperLog_pos ((n : ℝ) / δ); positivity)⟩
  have hN_X7 : (N_max : ℝ) ≤ 48 * copyCoeff * X ^ 7 := by
    have hL2 : L ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hL_pos.le hL_le_X 2
    have hpln4 : (paperLog (n : ℝ)) ^ 4 ≤ (2 * X) ^ 4 := pow_le_pow_left₀ (paperLog_pos _).le hpln_le_2X 4
    have hprod := mul_le_mul (mul_le_mul hL2 hpln4 (pow_nonneg (paperLog_pos _).le 4) (sq_nonneg X))
      hplnd_le_3X (paperLog_pos _).le (by positivity)
    have hm := mul_le_mul_of_nonneg_left hprod hCN_pos.le
    linarith only [hN_le_real, hm,
      show copyCoeff * L ^ 2 * (paperLog (n : ℝ)) ^ 4 * paperLog ((n : ℝ) / δ) =
        copyCoeff * (L ^ 2 * (paperLog (n : ℝ)) ^ 4 * paperLog ((n : ℝ) / δ)) by ring,
      show copyCoeff * (X ^ 2 * (2 * X) ^ 4 * (3 * X)) = 48 * copyCoeff * X ^ 7 by ring]
  obtain ⟨pBits, pDyad, hpDyad_is, htv_slack, hpBits_le⟩ :=
    dyadic_slack_and_bits (revShiftJointDist cP hlam_pos) hδ0 hδ1 hCN_pos hX_ge1 hTH_le_X hpld_le_X hN_X7

  obtain ⟨best, post, hspec, hpost, hbest⟩ := post_exists eWords H.lambdaH J hallMem hne
  let D := Fintype.card (Bool × Fin (Fintype.card H.ι))
  let prep := sramWorstBitOps (row3Draw D pBits) + sramWorstBitOps (dispatch n D)
  let f := fun raw => (signedExcGradOfWords (isOcc := isOcc) (wordReal eWords H.lambdaH raw), best raw)
  refine ⟨allWords, M, eWords, B_r, Pone, cP, PP, hlam_pos, pBits, pDyad, N_max, post, fee, best,
    hM1, hM_le, fun hn => d4_index hn eWords hallMem, hallMem, fun i => ⟨liftedMajoranaLocalCircuitDesc_length n _,
      zeroBlock_evalLocalCircuit_liftedMajorana n _⟩, hlam_eq, by simpa using hH_eq,
    fun bl => ⟨revShiftFlagWord_pureClifford cP PP bl, revShiftFlagWord_length_le cP PP bl,
      revShiftFlagWord_realizes_iso cP PP bl⟩, hpBits_le, row3Draw_realizes pDyad pBits hpDyad_is,
    ⟨(dispatch_cost n D).1, dispatch_spec _ (fun j => revShiftFlagWord_length_le cP PP _)⟩,
    htv_slack, hN_cap, hRun, heq, hsteps, median_grid k Pone _, ?_, hspec, hB_bd, ?_, ?_⟩
  · intro σ
    have h := hsucc σ
    simp_rw [hlifted_eq] at h
    exact h
  · intro t
    obtain ⟨u, hcop, hpk, hor, hwk⟩ := costedPullbackProtocol_counters pDyad
      (revShiftFlagIso cP PP) (revShiftFlagIso_isometry cP PP) f (8*n+5) prep post P_r t
    rw [hcop, hpk, hor, hwk, Polynomial.eval_add, hwork]
    refine ⟨horacle u, hCop_bd u, ?_, ?_⟩
    · rw [hmin] at hAux_raw
      exact space_le hM1 hL_pos rfl hX_ge1 hn_le_X hL_le_X hM_X4
        (by linarith only [hplM, hpln_le_2X]) (by exact_mod_cast hPeak_raw u) hData_raw hAux_raw
    · refine add_le_add ?_ (generationBudget_le hM1 hδ2_pos hδ2_le1 hL hL_le_X hn_le_X hM_X4
        (δ := δ) (by linarith only [hplMd, hplnd_le_3X]) hfee)
      have hA := (hWork_raw u).trans (retained_work fsk hL hL_le_X hn_le_X hM1 hM_X4
        (δ := δ) (by linarith only [hplMd, hplnd_le_3X]))
      have hD : (D : ℝ) ≤ 2 * X := by
        simp [D, Fintype.card_prod]
        linarith
      have hd := add_le_add (draw_charge hCN_pos hX_ge1 hn_le_X hD hpBits_le)
        (dispatch_poly hX_ge1 hn_le_X hD)
      rw [add_assoc, ← Nat.cast_add] at hd
      have hcc : (CostedBatchProtocol.transcriptCopies u : ℝ) ≤ 48 * copyCoeff * X ^ 7 := by
        apply le_trans _ hN_X7
        exact_mod_cast hN_cap u
      have hB := mul_le_mul hcc hd (by positivity) (by positivity)
      have hC : (Fintype.card (ExcitationCandidate n isOcc) : ℝ) ≤ 16 * X ^ 4 := by
        have h0 : (Fintype.card (ExcitationCandidate n isOcc) : ℝ) ≤ (2 * (n : ℝ)) ^ 4 := by
          have h := card_candidates (by omega : 1 ≤ n) (Finset.univ : Finset (ExcitationCandidate n isOcc))
          rw [Finset.card_univ] at h
          exact_mod_cast h
        calc
          _ ≤ _ := h0
          _ ≤ (2 * X) ^ 4 := by gcongr
          _ = _ := by ring
      have hj : (J : ℝ) ≤ 25 * X := (levels_le hL).trans (by gcongr)
      have hpost' := ((Nat.cast_le (α := ℝ)).mpr hpost).trans (post_cost hX_ge1 hC hj)
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_add]
      exact add_le_add (add_le_add hA hB) hpost'
  · intro ρ
    have hf : ∀ σ : MState (QubitVec (n+1)),
        probEvent (P_r.transcriptLaw (AdaptiveBatchProtocol.iidSupply σ))
          (fun t => ∃ i : Fin M, η < |P_r.transcriptOut t i - σ.exp_val (liftedObs i)|) ≤ δ/2 := by
      intro σ
      have hh := hsucc σ
      have hh' := probEvent_compl (P_r.transcriptLaw (AdaptiveBatchProtocol.iidSupply σ))
        (fun t => ∀ i, |P_r.transcriptOut t i - σ.exp_val (liftedObs i)| ≤ η)
      simp only [not_forall, not_le] at hh'
      rw [hh']
      linarith only [hh]
    exact accuracy_core (prepG := 8*n+5) (prepB := prep) (postB := post) best H hlam hε rfl
      cP PP hlam_eq hlam_pos hH_eq allWords eWords hallMem liftedObs hlifted_eq P_r hN_cap
      pDyad htv_slack hf ρ hbest



/-- Uniform conversion of a retained implementation, preserving its run certificate. -/
theorem all_sizes (fsk : FiniteSynthSpec)
    (R : (n : ℕ) → RunPredicate n) {A0 d0 : ℕ} (hR : ∀ n, 2 ≤ n → Interface n A0 d0 fsk (R n)) :
    ∃ work : Polynomial ℝ, ∀ {n : ℕ}, 2 ≤ n → ∀ {isOcc : Fin n → Bool},
      (Finset.univ : Finset (ExcitationCandidate n isOcc)).Nonempty →
      ∀ H : FermionicObjective n, 0 < H.lambdaH → ∀ {ε δ : ℝ},
        0 < ε → 1 ≤ H.lambdaH / ε → 0 < δ → δ < 1 →
        Result (R n) work isOcc H ε δ := by
  obtain ⟨work, hw⟩ := budget_polynomial fsk copyCoeff
  refine ⟨work + generationBudget A0 d0, ?_⟩
  intro n hn isOcc hne H hlam ε δ hε hL hd hd'
  exact compose hn hne H hlam hε hL hd hd' fsk (R n) (hR n hn) work hw


/-- Convenient projection retaining the same transcript for costs and both accuracy events. -/
theorem Result.protocol {n : ℕ} {R : RunPredicate n} {work : Polynomial ℝ}
    {isOcc : Fin n → Bool} {H : FermionicObjective n} {ε δ : ℝ}
    (h : Result R work isOcc H ε δ) :
    let L := H.lambdaH / ε
    let X : ℝ := (n : ℝ) + (Fintype.card H.ι : ℝ) + L + paperLog (1 / δ)
    ∃ (B : ℕ) (A : CostedBatchProtocol (QubitVec n)
        ((ExcitationCandidate n isOcc → ℝ) × ExcitationCandidate n isOcc) B),
    (B : ℝ) ≤ batchCoeff * L ^ 2 * paperLog n ^ 4 ∧
    (∀ t : A.Transcript, A.transcriptOracleCalls t = 0 ∧
      (A.transcriptCopies t : ℝ) ≤ copyCoeff * L ^ 2 * paperLog n ^ 4 * paperLog ((n : ℝ)/δ) ∧
      (A.transcriptPeakQubits t : ℝ) ≤ spaceCoeff * X ^ 7 ∧
      (A.transcriptWork t : ℝ) ≤ work.eval X) ∧
    ∀ ρ : MState (QubitVec n),
      1 - δ ≤ probEvent (A.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun t =>
        (∀ a, |(A.transcriptOut t).1 a - a.grad H ρ| ≤ ε / 2) ∧
        (∀ a : ExcitationCandidate n isOcc,
          |a.grad H ρ| ≤ |((A.transcriptOut t).2).grad H ρ| + ε)) := by
  intro L X
  obtain ⟨words, M, e, B, Pone, c, P, _, p, q, _, post, fee, best,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hb, ht, hs⟩ := h
  let k := structuralAmpIndex M (δ/2)
  let J := peelingLevels (min (1 / (4 * L)) (1/2))
  let rawP := costedMedianAmp k Pone (structuralMedianCost M J k)
  let f := fun raw => (signedExcGradOfWords (isOcc := isOcc) (wordReal e H.lambdaH raw), best raw)
  let prep := sramWorstBitOps (row3Draw (Fintype.card (Bool × Fin (Fintype.card H.ι))) p) + sramWorstBitOps (dispatch n (Fintype.card (Bool × Fin (Fintype.card H.ι))))
  exact ⟨B, costedPullbackProtocol q (revShiftFlagIso c P) (revShiftFlagIso_isometry c P)
      f (8*n+5) prep post rawP, hb, fun t => ⟨(ht t).1, (ht t).2.1, (ht t).2.2.1,
        (le_add_of_nonneg_right (by positivity)).trans (ht t).2.2.2⟩, hs⟩

end RetainedRow
end WUP.FermionicPool
