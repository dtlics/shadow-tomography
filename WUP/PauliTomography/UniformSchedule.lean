import WUP.PauliTomography.UniformScheduleArithmetic
import WUP.PauliTomography.StructuralMain1PolyDefs

/-! Exact public schedule for the deterministic Pauli run. Only natural numbers
occur in the selector. The multiplicative batch constant is a fixed parameter. -/
namespace WUP.PauliTomography.Schedule
open WUP.InfoGain WUP.Foundations WUP.FeedbackInfo WUP.WeakMeasurement
set_option maxHeartbeats 1200000

lemma strength_eq {m : ℕ} (hm : 1 ≤ m) (h a : ℕ) :
    pauliStartStrength ((2^h)^2) m ((2:ℝ)^(-(a:ℤ))) =
      (2:ℝ)^(-((strength m h a):ℤ)) := pauliStartStrength_eq_pow_neg_exp hm

lemma slot_eq {m k : ℕ} (hk : 1 ≤ k) (a : ℕ) :
    pauliSlotCount m k (pauliC1 * (2:ℝ)^(-(a:ℤ))) = 4^slotExp m k a ∧
    Real.sqrt (pauliSlotCount m k (pauliC1 * (2:ℝ)^(-(a:ℤ))) : ℝ) =
      ((2^slotExp m k a : ℕ) : ℝ) := by
  have h : pauliC1 * (2:ℝ)^(-(a:ℤ)) = (2:ℝ)^(-((16+a:ℕ):ℤ)) := by
    rw [Nat.cast_add, neg_add, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
    congr 1
    unfold pauliC1
    norm_num
  rw [h]
  exact ⟨pauliSlotCount_eq_pow_four_exp hk, pauliSlotCount_sqrt_exact hk⟩

lemma weight_eq (m s l t : ℕ) :
    64 * (m : ℝ) * s * ((2^l : ℕ) : ℝ) / ((2:ℝ)^(-(t:ℤ))) + 2*m =
      (simWeight m s l t : ℝ) := by
  rw [_root_.zpow_neg, zpow_natCast, div_eq_mul_inv, inv_inv]
  unfold simWeight
  push_cast
  rfl

lemma invStep_eq (C L J : ℕ) :
    ((2:ℝ)^(-(8*(J:ℤ))) / (2*(C:ℝ)*L))⁻¹ = (inverseStep C L J : ℝ) := by
  rw [inv_div, div_eq_mul_inv, _root_.zpow_neg, inv_inv,
    show 8*(J:ℤ) = ((8*J:ℕ):ℤ) by push_cast; rfl, zpow_natCast]
  unfold inverseStep
  push_cast
  rfl

lemma trotter_eq (D : ℕ) {α : ℝ} {A : ℕ} (h : α⁻¹ = (A : ℝ)) :
    max 1 (Nat.ceil ((D:ℝ)^2 / α)) = trotter D A := by
  rw [div_eq_mul_inv, h]
  unfold trotter
  congr 1
  exact_mod_cast Nat.ceil_natCast (D^2*A)

lemma synthBits_eq (R m : ℕ) {α : ℝ} {A : ℕ} (h : α⁻¹ = (A : ℝ)) :
    max 1 (Nat.ceil (Real.logb 2 (2*(R:ℝ)*((2*m:ℕ):ℝ)/α))) = synthBits R m A := by
  rw [div_eq_mul_inv, h]
  unfold synthBits
  rw [← ceil_logb]
  push_cast
  rfl

lemma coinBits_eq (C s D L m J : ℕ) :
    max 1 (Nat.ceil (Real.logb 2 (2*(C:ℝ)*((s:ℝ)+D+2*(L:ℝ)*m+1)*(2:ℝ)^(8*J)))) =
      coinBits C s D L m J := by
  unfold coinBits
  rw [← ceil_logb]
  push_cast
  rfl

lemma exp_eq (t : ℕ) :
    Nat.ceil (Real.logb 2 (1/((2:ℝ)^(-(t:ℤ))))) = t := by
  rw [one_div, _root_.zpow_neg, inv_inv, zpow_natCast, Real.logb_pow,
    Real.logb_self_eq_one one_lt_two, mul_one, Nat.ceil_natCast]

lemma small_eq (M a : ℕ) :
    (M:ℝ) ≤ ((2:ℝ)^(-(a:ℤ)))⁻¹ ^ 2 ↔ M ≤ (2^a)^2 := by
  rw [_root_.zpow_neg, inv_inv, zpow_natCast]
  exact_mod_cast Iff.rfl


/-- The batch rule is isolated so that the only universal constant needed in
the selector is an integer multiplier independent of all public inputs. -/
def IntegerBatch (Λ : ℕ) : Prop :=
  ∀ a : ℕ, pauliB ((2:ℝ)^(-(a:ℤ))) = batch Λ a

lemma bins_pos (n : ℕ) : 1 ≤ bins n := Nat.one_le_pow _ _ (by decide)

theorem schedule_exact (p : Public) (hM : 2 ≤ p.M)
    (prm : PairNoCapParams p.M p.d ((2:ℝ)^(-(p.εExp:ℤ)))) (hb : IntegerBatch p.Λ) :
    let m_max := 2 * p.M
    let t_min := pauliStartStrength ((2 ^ prm.hExp) ^ 2) m_max prm.a
    let L_max := pauliSlotCount m_max p.k (pauliC1 * prm.a)
    let T := 16 * prm.J / prm.ν
    let C_loop : ℕ := max 1 (T * (11 * pauliN prm.a * (2 ^ prm.hExp) ^ 3))
    let s_a := pauliS prm.a
    let D_max : ℝ := 64 * (m_max : ℝ) * (s_a : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ)
    let α_step : ℝ := (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / (2 * (C_loop : ℝ) * (L_max : ℝ))
    let R_trot := max 1 (Nat.ceil (D_max ^ 2 / α_step))
    let p_sk := max 1 (Nat.ceil (Real.logb 2 (2 * (R_trot : ℝ) * ((2 * m_max : ℕ) : ℝ) / α_step)))
    let eMax := Nat.ceil (Real.logb 2 (1 / t_min))
    let K_dir := max 1 (Nat.ceil (40 * (prm.J : ℝ) / prm.a ^ 2))
    let B_coin : ℝ := (s_a : ℝ) + D_max + 2 * (L_max : ℝ) * (m_max : ℝ)
    let p_bits : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J))))
    let V_J := pauliV prm.a prm.J
    let cap := T * (11 * pauliN prm.a * (2 ^ prm.hExp) ^ 3)
    (R_trot, p_sk, eMax, K_dir, p_bits, V_J, cap) =
      (p.R, p.sk, p.t, direct p.a p.J, p.bits, shots p.a p.J, p.cap) := by
  have ha : prm.a = (2:ℝ)^(-(p.a:ℤ)) := by rw [prm.ha_eq, ← aExp_eq prm]; rfl
  have hj : prm.J = p.J := by rw [prm.hJ_eq, ← jExp_eq prm]; rfl
  have hh : prm.hExp = p.h := (hExp_eq prm).symm
  have hn : prm.ν = 2^p.h := by rw [prm.hν_eq, hh]
  have ht := strength_eq (m := p.m) (by unfold Public.m; omega) p.h p.a
  have hl := slot_eq (m := p.m) (bins_pos p.n) p.a
  have hN : pauliN prm.a = p.s * batch p.Λ p.a := by
    unfold pauliN
    rw [ha, hb, steps_eq]
    rfl
  have hd : 64 * (p.m : ℝ) * (pauliS prm.a : ℝ) *
      Real.sqrt (pauliSlotCount p.m p.k (pauliC1 * prm.a) : ℝ) /
      pauliStartStrength ((2^prm.hExp)^2) p.m prm.a + 2*(p.m:ℝ) = (p.D : ℝ) := by
    rw [ha, hh, steps_eq, ht]
    unfold Public.k
    rw [hl.2]
    exact weight_eq _ _ _ _
  have hL : pauliSlotCount p.m p.k (pauliC1 * prm.a) = p.L := by rw [ha]; exact hl.1
  have hcap : (16 * prm.J / prm.ν) * (11 * pauliN prm.a * (2^prm.hExp)^3) = p.cap := by
    rw [hj, hn, hN, hh]
    rfl
  have htm : pauliStartStrength ((2^prm.hExp)^2) p.m prm.a = (2:ℝ)^(-(p.t:ℤ)) := by
    rw [ha, hh]; exact ht
  dsimp only
  rw [show 2 * p.M = p.m from rfl, hd, hL, htm, hcap, hj, ha, steps_eq, exp_eq,
    direct_eq, shots_eq, trotter_eq _ (invStep_eq _ _ _), synthBits_eq _ _ (invStep_eq _ _ _),
    coinBits_eq]
  rfl

end WUP.PauliTomography.Schedule


namespace WUP.PauliTomography.Schedule
theorem integerBatch : IntegerBatch (Nat.ceil pauliLambda) := by
  intro a
  unfold pauliB batch
  rw [steps_eq]

end WUP.PauliTomography.Schedule



namespace WUP.PauliTomography.Schedule

lemma repeats_eq (p : Public) {ε : ℝ} (prm : PairNoCapParams p.M p.d ε) :
    p.repeats = 2 * (((1 + Nat.ceil (Real.logb 2 (1 / ((2:ℝ)^(-(p.δExp:ℤ)))))) /
      prm.J) / 2 + 1) + 1 := by
  rw [exp_eq, prm.hJ_eq, ← jExp_eq prm]
  rfl

lemma dyadic_le_half {e : ℕ} (h : 1 ≤ e) : (2:ℝ)^(-(e:ℤ)) ≤ 1 / 2 := by
  calc
    _ ≤ (2:ℝ)^(- (1:ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    _ = _ := by norm_num

lemma canonical (p : Public) (h : 1 ≤ p.εExp)
    (prm : PairNoCapParams p.M p.d (min ((2:ℝ)^(-(p.εExp:ℤ))) (1/2))) :
    p.a = prm.aExp ∧ p.h = prm.hExp ∧ p.J = prm.J ∧ 2^p.h = prm.ν ∧
    ((p.M:ℝ) ≤ prm.a⁻¹ ^ 2 ↔ p.M ≤ (2^p.a)^2) := by
  have ha : p.a = prm.aExp := by
    have H : ∀ {ε : ℝ}, ε = (2:ℝ)^(-(p.εExp:ℤ)) → ∀ q : PairNoCapParams p.M p.d ε,
        p.a = q.aExp := by
      intro ε he q
      subst ε
      exact aExp_eq q
    exact H (min_eq_left (dyadic_le_half h)) prm
  refine ⟨ha, hExp_eq prm, ?_, ?_, ?_⟩
  · rw [prm.hJ_eq, ← jExp_eq prm]; rfl
  · rw [prm.hν_eq, ← hExp_eq prm]; rfl
  · rw [prm.ha_eq, ← ha]; exact small_eq _ _

end WUP.PauliTomography.Schedule
