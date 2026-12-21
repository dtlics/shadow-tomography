import WUP.GeneralTomography.CompiledSpaceCore
import WUP.Foundations.RAMBitModel

noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations WUP.WeakMeasurement

theorem bits_of_counts {α : Type} [Fintype α] [DecidableEq α]
    (p : ProbDistribution α) (b : ℕ)
    (h : ∀ a, ∃ n : ℤ, (p a : ℝ) * 2 ^ b = n) :
    ∃ f : BitWord b → α, probMap f (ramUnifBitWordDist b) = p := by
  have hc : ∀ a, ∃ n : ℕ, (p a : ℝ) * 2 ^ b = n := by
    intro a
    obtain ⟨n, hn⟩ := h a
    have hp : (0 : ℝ) ≤ n := by rw [← hn]; exact mul_nonneg (prob_nonneg p a) (by positivity)
    refine ⟨n.toNat, hn.trans ?_⟩
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by exact_mod_cast hp)]
  choose c hc using hc
  have hs : ∑ a, c a = 2 ^ b := by
    have hs' : ∑ a, (c a : ℝ) = 2 ^ b := by
      simp_rw [← hc]
      rw [← Finset.sum_mul, p.normalized, one_mul]
    exact_mod_cast hs'
  let e : BitWord b ≃ Σ a, Fin (c a) := Fintype.equivOfCardEq (by
    simp [BitWord, Fintype.card_sigma, hs])
  refine ⟨fun x => (e x).1, ?_⟩
  ext a
  rw [probMap_apply, Finset.sum_filter]
  change (∑ x, if (e x).1 = a then (1 : ℝ) / 2 ^ b else 0) = _
  rw [Equiv.sum_comp e (fun y => if y.1 = a then (1 : ℝ) / 2 ^ b else 0), Fintype.sum_sigma]
  simp [← hc, nsmul_eq_mul]

theorem unifHashDist_bits {M k L : ℕ} (hk : 1 ≤ k) (hpow : k = 2 ^ Nat.clog 2 k) :
    ∃ f : BitWord (L*M*(Nat.clog 2 k + 3)) → (Fin L → (Fin M → Fin (4 * k)) × QubitVec M),
      probMap f (ramUnifBitWordDist _) = unifHashDist M k L hk := by
  apply bits_of_counts
  intro a
  refine ⟨1, ?_⟩
  change (∏ _t : Fin L, ((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹) * _ = _
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_inv, ← mul_pow, ← inv_pow, ← pow_mul,
    show L*M*(Nat.clog 2 k + 3) = (Nat.clog 2 k + 3)*(M*L) by ring, pow_mul (2 : ℝ) (Nat.clog 2 k + 3),
    pow_add, show (2 : ℝ) ^ Nat.clog 2 k = k by exact_mod_cast hpow.symm,
    show (k : ℝ) * 2 ^ 3 = 4 * k * 2 by ring, Int.cast_one]
  have : (0 : ℝ) < k := by exact_mod_cast hk
  rw [inv_pow]
  apply inv_mul_cancel₀; positivity

lemma roundCount {m : ℕ} (q : ProbDistribution (Fin m)) (p : ℕ) (x : Fin m) :
    ∃ n : ℤ, (roundCumProbDist q p x : ℝ) * 2 ^ p = n := by

  have h : ∀ i, ∃ n : ℤ, roundCumProbTable q p i * 2 ^ p = n := by
    intro i
    unfold roundCumProbTable
    split
    · exact ⟨2 ^ p, by simp⟩
    · exact ⟨⌊cumProb q i * (2 : ℝ)^p⌋, div_mul_cancel₀ _ (by positivity)⟩
  obtain ⟨u, hu⟩ := h x.succ
  obtain ⟨v, hv⟩ := h x.castSucc
  refine ⟨u - v, ?_⟩
  change (roundCumProbTable q p x.succ - roundCumProbTable q p x.castSucc) * _ = _
  rw [sub_mul, hu, hv, Int.cast_sub]

theorem roundExtraCoinDist_bits (M k L p : ℕ)
    (b : Fin L → Fin M → Fin (4 * k)) (o : Fin L → QubitVec (4 * k)) :
    ∃ f : BitWord (L*M*p) → (Fin L → QubitVec M),
      probMap f (ramUnifBitWordDist _) = roundExtraCoinDist M k L p b o := by
  apply bits_of_counts
  intro x
  choose c hc using fun (t : Fin L) (i : Fin M) =>
    roundCount (extraCoinDist1 k (b t i) (oddCountersOfOutcome k (o t))) p (x t i)
  refine ⟨∏ t, ∏ i, c t i, ?_⟩
  unfold roundExtraCoinDist
  simp_rw [probProdPi_apply, roundExtraCoinDist1, Int.cast_prod, ← hc, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  rw [show L*M*p = p*M*L by ring]

end WUP.GeneralTomography



