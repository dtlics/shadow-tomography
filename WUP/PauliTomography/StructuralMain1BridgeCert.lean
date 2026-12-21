import WUP.PauliTomography.StructuralMain1TransitionCert
import WUP.PauliTomography.StructuralMain1BridgeInduction

namespace WUP.PauliTomography
open WUP.Foundations WUP.WeakMeasurement WUP.InfoGain WUP.FeedbackInfo WUP.GeneralTomography

lemma detRetryTreeSubProto_cert (synth : UniformFiniteSynth1) {n m₀ : ℕ}
    (P_pos : Fin m₀ → PauliString n) (R aExp : ℕ) (hR : 2 ≤ R)
    (ha_le : (2 : ℝ) ^ (-(aExp : ℤ)) ≤ 1 / 8)
    (hm₀ : 1 ≤ m₀) (k : ℕ) (hk : 1 ≤ k) (p_pos_rat : Fin m₀ → RatPair)
    (hp_pos : ∀ i : Fin m₀, 0 < (p_pos_rat i).toReal)
    (R_trot p_sk p_bits : ℕ) (hR_trot : 1 ≤ R_trot) (hp_sk : 1 ≤ p_sk)
    {m_max L_max : ℕ} {t_min α_step : ℝ} (ht_min_pos : 0 < t_min)
    (hm₀_le : m₀ ≤ m_max)
    (ht_min_le : t_min ≤ pauliStartStrength ((2 ^ R) ^ 2) m₀ ((2 : ℝ) ^ (-(aExp : ℤ))))
    (hL_max : pauliSlotCount m₀ k (pauliC1 * (2 : ℝ) ^ (-(aExp : ℤ))) ≤ L_max)
    (hD2 : (64 * (m_max : ℝ) * (pauliS ((2 : ℝ) ^ (-(aExp : ℤ))) : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ)) ^ 2 /
        (2 * (R_trot : ℝ)) ≤ α_step / 2)
    (hsyn : (R_trot : ℝ) * ((2 * m_max : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_sk : ℝ)) ≤ α_step / 2)
    (r idx : ℕ) (isFinal : Bool) (E_end G_in : ℕ) (dst : DetRetryTreeState n m₀)
    (hG_in : dst.groups.length ≤ G_in)
    (hmG : ∀ g : Fin dst.groups.length, (dst.groups.get g).1 ≤ m_max)
    (hL_g : ∀ g : Fin dst.groups.length, (dst.groups.get g).2.L ≤ L_max)
    (hnMix_g : ∀ g : Fin dst.groups.length, (dst.groups.get g).2.nMix ≤ pauliS ((2 : ℝ) ^ (-(aExp : ℤ))))
    (hD_g : ∀ (g : Fin dst.groups.length) (j : Fin (dst.groups.get g).2.nMix),
      (∑ i : Fin (dst.groups.get g).1, |((dst.groups.get g).2.fieldCoeffsRat j i).toReal|) +
        |(pauliTwoLamRat (dst.groups.get g).2.uExp (dst.groups.get g).2.slotExp).toReal| * ((dst.groups.get g).1 : ℝ) / 2 ≤
      64 * (m_max : ℝ) * (pauliS ((2 : ℝ) ^ (-(aExp : ℤ))) : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ))
    (hd0_g : ∀ i ∈ dst.active, |(p_pos_rat i).toReal / (dst.zPrevRat i).toReal| ≤ 2)
    (hk2n : 4*k ≤ n) (hkpow : k = 2 ^ Nat.clog 2 k)
    {eMax : ℕ} (htMax : pauliStartStrengthExp ((2 ^ R) ^ 2) m₀ aExp ≤ eMax) :
    let a : ℝ := (2 : ℝ) ^ (-(aExp : ℤ))
    let ν := 2 ^ R
    let _D_max : ℝ := 64 * (m_max : ℝ) * (pauliS a : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ)
    let cap := detRetrySubCap a ν r G_in isFinal E_end
    let prot := detRetryTreeSubProto synth P_pos R aExp hm₀ k hk p_pos_rat R_trot p_sk p_bits r idx isFinal E_end dst
    ResetTreeCert prot cap (cap * detGUnit synth n m_max L_max R_trot p_sk) (2*n)
      (cap * detDUnit n m_max L_max p_bits eMax) := by
  refine detRetryTreeSubProto_cert_of_step synth P_pos R aExp hR ha_le hm₀ k hk p_pos_rat
    hp_pos R_trot p_sk p_bits hR_trot hp_sk ht_min_pos hm₀_le ht_min_le hL_max hD2 hsyn
    r idx isFinal E_end G_in dst hG_in hmG hL_g hnMix_g hD_g hd0_g hk2n hkpow htMax
    (detGUnit synth n m_max L_max R_trot p_sk) (detDUnit n m_max L_max p_bits eMax) ?_ ?_
  · intro m G hG uExp E dbun p z hm hmG hL_bun hL_u hnMix ht_bun ht_u hd0 hD hkn hkp ht hu
    exact detOneTransitionProto_cert synth hG aExp uExp E ha_le dbun p z R_trot p_sk p_bits
      hR_trot hp_sk ht_min_pos hm hmG hL_bun hL_u hnMix ht_bun ht_u hd0 hD hD2 hsyn hkn hkp ht hu
  · intro m C hm hL hkn hkp
    exact detReadoutProto_cert_mono synth C R_trot p_sk p_bits hR_trot hp_sk hm hL hkn hkp

end WUP.PauliTomography
