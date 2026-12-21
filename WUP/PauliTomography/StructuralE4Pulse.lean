import WUP.PauliTomography.StructuralMain1Bridge

/-! Deterministic empirical-square training, verification and replay for Proposition E.4. -/
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

namespace WUP.PauliTomography

open BigOperators Matrix MeasureTheory Set WUP.Foundations WUP.InfoGain WUP.WeakMeasurement
  WUP.FeedbackInfo WUP.GeneralTomography
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator
/-- One envelope for two-copy training, one-copy verification, and truncated
    replay. The last two share the same bound after removal of the scalar shift. -/
noncomputable def pairPulseD (a : ℝ) (m_max : ℕ) (t_min u_max : ℝ) : ℝ :=
  let cMax : ℝ := 4 * (pauliS a : ℝ) / t_min
  let D_tr : ℝ := (m_max : ℝ) * (4 * u_max ^ 2 + 16 * u_max ^ 2 * cMax ^ 2 +
    16 * u_max ^ 2 * cMax + u_max / 2)
  let D_v : ℝ := pairVerifFieldBound a m_max t_min u_max + u_max * (m_max : ℝ) / 2
  max D_tr D_v

noncomputable def wVIdealDist (r : ℕ) (hr : 2 ≤ r) : ProbDistribution (Fin (256 * r)) :=
    let s := 256 * r
    have hs_eq : rotStep r 1 = s := rotStep_one_eq r
    let hpi2 := piWeight_nonneg_and_sum (r := r) (g := 2) (γ := 1) (by omega) hr zero_lt_one le_rfl
    let wV : ProbDistribution (Fin s) :=
      ProbDistribution.mk'
        (fun j : Fin s =>
          rotp r 2 1 ⟨rotStep r 1 + j.val + 1, by have := j.isLt; omega⟩ ⟨2, by omega⟩ /
          rotP r 2 1 ⟨2 * rotStep r 1, Nat.lt_succ_self _⟩ ⟨2, by omega⟩)
        (fun j => hpi2.2.1 ⟨rotStep r 1 + j.val, by have := j.isLt; omega⟩)
        (by
          have hsum := hpi2.2.2
          have hzero : ∀ j' : Fin (2 * rotStep r 1), j'.val < rotStep r 1 →
              rotp r 2 1 j'.succ ⟨2, by omega⟩ / rotP r 2 1 ⟨2 * rotStep r 1, Nat.lt_succ_self _⟩ ⟨2, by omega⟩ = 0 := fun j' hj' => by
            have h0 := (rotp_prefix_one_two r 1 ⟨j'.val + 1, by omega⟩).2
            change rotp r 2 1 ⟨j'.val + 1, by omega⟩ ⟨2, by omega⟩ / _ = 0
            rw [h0, zero_div]
          refine Eq.trans ?_ hsum
          have hsplit : ∑ j' : Fin (2 * rotStep r 1),
                rotp r 2 1 j'.succ ⟨2, by omega⟩ / rotP r 2 1 ⟨2 * rotStep r 1, Nat.lt_succ_self _⟩ ⟨2, by omega⟩ =
              (∑ j' ∈ Finset.univ.filter (fun j' : Fin (2 * rotStep r 1) => j'.val < rotStep r 1), _) +
              (∑ j' ∈ Finset.univ.filter (fun j' : Fin (2 * rotStep r 1) => ¬ j'.val < rotStep r 1), _) :=
            (Finset.sum_filter_add_sum_filter_not _ _ _).symm
          rw [hsplit, Finset.sum_eq_zero (fun j' hj' => hzero j' (Finset.mem_filter.mp hj').2), zero_add]
          refine Finset.sum_bij (fun j _ => (⟨rotStep r 1 + j.val, by have := j.isLt; omega⟩ : Fin (2 * rotStep r 1)))
            (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
            (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
            (fun j' hj' => ⟨⟨j'.val - rotStep r 1, by have := (Finset.mem_filter.mp hj').2; omega⟩, Finset.mem_univ _,
              Fin.ext (by have := (Finset.mem_filter.mp hj').2; dsimp; omega)⟩)
            (fun j _ => rfl))
  wV

noncomputable def detWVDist (r : ℕ) (hr : 2 ≤ r) (p_bits : ℕ) : ProbDistribution (Fin (256 * r)) :=
  roundCumProbDist (wVIdealDist r hr) p_bits

lemma detWVDist_eq_ramSample (r : ℕ) (hr : 2 ≤ r) (p_bits : ℕ) :
    probMap (fun u : BitWord p_bits =>
        (ramSampleCDF_RAM (256 * r) p_bits (by omega)
          (cumTableNatToWords (wVCumTableNat r hr p_bits) p_bits) u).val)
      (ramUnifBitWordDist p_bits) =
    detWVDist r hr p_bits :=
  ramSampleCDF_RAM_ratCumTable_eq_roundCumProbDist (by omega) (wVIdealDist r hr)
    (wVCumRat r hr) p_bits (wVCumRat_spec hr).1 (wVCumRat_spec hr).2

structure DetPairTrainCircuit (n m : ℕ) where
  P_pos : Fin m → PauliString n
  uExp : ℕ
  rRot : ℕ
  hrRot : 1 ≤ rRot
  cHat : Fin (256 * rRot) → Fin m → RatPair

namespace DetPairTrainCircuit

noncomputable def u {n m : ℕ} (C : DetPairTrainCircuit n m) := (2 : ℝ) ^ (-(C.uExp : ℤ))
lemma hu_pos {n m : ℕ} (C : DetPairTrainCircuit n m) : 0 < C.u := by unfold u; positivity


abbrev L_mix {n m : ℕ} (C : DetPairTrainCircuit n m) := 256 * C.rRot
lemma hL_pos {n m : ℕ} (C : DetPairTrainCircuit n m) : 0 < C.L_mix := by
  unfold L_mix
  have := C.hrRot
  omega
noncomputable def idealWeights {n m : ℕ} (C : DetPairTrainCircuit n m) := wPiIdealDist C.rRot C.hrRot
noncomputable def detWeights {n m : ℕ} (C : DetPairTrainCircuit n m) := detWPiDist C.rRot C.hrRot
lemma detWeights_tv_le {n m : ℕ} (C : DetPairTrainCircuit n m) (p : ℕ) :
    tvDist (C.detWeights p) C.idealWeights ≤ (C.L_mix : ℝ) * (2 : ℝ) ^ (-(p : ℝ)) :=
  detWPiDist_tv_le C.rRot C.hrRot p

noncomputable def toIdeal {n m : ℕ} (C : DetPairTrainCircuit n m) : PairTrainCircuit n m where
  P_pos := C.P_pos
  u := C.u
  hu_pos := C.hu_pos
  L_mix := C.L_mix
  weights := C.idealWeights
  fields := fun l => pairLossField C.P_pos C.u (fun i => (C.cHat l i).toReal)

end DetPairTrainCircuit

structure DetPairVerifCircuit (n m : ℕ) where
  P_pos : Fin m → PauliString n
  uExp : ℕ
  isCold : Bool
  rRot : ℕ
  hrRot : 2 ≤ rRot
  c0 : Fin (if isCold then 1 else 256 * rRot) → RatPair
  cF : Fin (if isCold then 1 else 256 * rRot) → Fin m → RatPair

namespace DetPairVerifCircuit

noncomputable def u {n m : ℕ} (C : DetPairVerifCircuit n m) := (2 : ℝ) ^ (-(C.uExp : ℤ))
lemma hu_pos {n m : ℕ} (C : DetPairVerifCircuit n m) : 0 < C.u := by unfold u; positivity

def L_mix {n m : ℕ} (C : DetPairVerifCircuit n m) : ℕ :=
  if C.isCold then 1 else 256 * C.rRot

lemma hL_pos {n m : ℕ} (C : DetPairVerifCircuit n m) : 0 < C.L_mix := by
  unfold L_mix; split_ifs
  · exact Nat.zero_lt_one
  · have := C.hrRot; omega
noncomputable def idealWeights {n m : ℕ} (C : DetPairVerifCircuit n m) :
    ProbDistribution (Fin C.L_mix) :=
  if h : C.isCold then
    have h1 : C.L_mix = 1 := by simp [L_mix, h]
    probMap (Fin.cast h1.symm) (ProbDistribution.constant (0 : Fin 1))
  else
    have h2 : C.L_mix = 256 * C.rRot := by simp [L_mix, h]
    probMap (Fin.cast h2.symm) (wVIdealDist C.rRot C.hrRot)

/-- Rounded `D6` weights distribution derived from `wVCumTableNat` (`constant` if cold-start). -/
noncomputable def detWeights {n m : ℕ} (C : DetPairVerifCircuit n m) (p_bits : ℕ) :
    ProbDistribution (Fin C.L_mix) :=
  if h : C.isCold then
    have h1 : C.L_mix = 1 := by simp [L_mix, h]
    probMap (Fin.cast h1.symm) (ProbDistribution.constant (0 : Fin 1))
  else
    have h2 : C.L_mix = 256 * C.rRot := by simp [L_mix, h]
    probMap (Fin.cast h2.symm) (detWVDist C.rRot C.hrRot p_bits)

lemma detWeights_tv_le {n m : ℕ} (C : DetPairVerifCircuit n m) (p_bits : ℕ) :
    tvDist (C.detWeights p_bits) C.idealWeights ≤ (C.L_mix : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)) := by
  unfold detWeights idealWeights
  split_ifs with h
  · simp only [tvDist, sub_self, abs_zero, Finset.sum_const_zero, mul_zero]; positivity
  · have h2 : C.L_mix = 256 * C.rRot := by simp [L_mix, h]
    refine (tvDist_probMap_le (Fin.cast h2.symm) _ _).trans ?_
    rw [h2]; exact roundCumProbDist_tvDist_le (wVIdealDist C.rRot C.hrRot) p_bits

noncomputable def toIdeal {n m : ℕ} (C : DetPairVerifCircuit n m) : PairVerifCircuit n m where
  P_pos := C.P_pos
  u := C.u
  hu_pos := C.hu_pos
  L_mix := C.L_mix
  weights := C.idealWeights
  fields := fun l =>
    (C.c0 l).toReal • (1 : HermitianMat (QubitVec n) ℂ) +
      ∑ i : Fin m, (C.cF l i).toReal • pauliHerm (C.P_pos i)

end DetPairVerifCircuit


def detPairColdStartCircuit {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n)
    (H aExp : ℕ) : DetPairVerifCircuit n m₀ where
  P_pos := P_pos
  uExp := pauliStartStrengthExp H m₀ aExp
  isCold := true
  rRot := 2
  hrRot := le_rfl
  c0 := fun _ => RatPair.ofNat 0
  cF := fun _ _ => RatPair.ofNat 0

/-- Six terms per position, including the nonconstant part of the empirical square. -/
def detPairTrainCoeff {m : ℕ} (uExp : ℕ) (cHat : Fin m → RatPair) : Fin (6 * m) → RatPair := fun idx =>
  let p := finProdFinEquiv.symm idx
  let u := RatPair.ofPow2Neg uExp
  match p.1 with
  | ⟨0, _⟩ => (((RatPair.ofNat 2).mul u.sq).add ((RatPair.ofNat 16).mul (u.sq.mul (cHat p.2).sq))).neg
  | ⟨1, _⟩ => ((RatPair.ofNat 2).mul u.sq).neg
  | ⟨2, _⟩ => (RatPair.ofNat 8).mul (u.sq.mul (cHat p.2))
  | ⟨3, _⟩ => (RatPair.ofNat 8).mul (u.sq.mul (cHat p.2))
  | ⟨4, _⟩ => u.divSafe (RatPair.ofNat 4)
  | ⟨5, _⟩ => u.divSafe (RatPair.ofNat 4)

def detPairVerifCoeff {m : ℕ} (uExp : ℕ) (cF : Fin m → RatPair) : Fin (2 * m) → RatPair := fun idx =>
  let p := finProdFinEquiv.symm idx
  match p.1 with
  | ⟨0, _⟩ => cF p.2
  | ⟨1, _⟩ => (RatPair.ofPow2Neg uExp).divSafe (RatPair.ofNat 2)

noncomputable def detPairTrainPOVM (synth : UniformFiniteSynth1) {n m : ℕ}
    (P_pos : Fin m → PauliString n) (uExp : ℕ) (cHat : Fin m → RatPair) (R_trot p_sk : ℕ) :
    POVM (QubitVec m) (QubitVec n × QubitVec n) :=
  compiledWeakMeasPOVM (pairTrainRegEquiv n m)
    (detPauliPulseWord synth (pairTrainPulsePauli P_pos) (detPairTrainCoeff uExp cHat) R_trot p_sk)

noncomputable def detPairVerifPOVM (synth : UniformFiniteSynth1) {n m : ℕ}
    (P_pos : Fin m → PauliString n) (uExp : ℕ) (cF : Fin m → RatPair) (R_trot p_sk : ℕ) :
    POVM (QubitVec m) (QubitVec n) :=
  compiledWeakMeasPOVM (singleVerifRegEquiv n m)
    (detPauliPulseWord synth (singleVerifPulsePauli P_pos) (detPairVerifCoeff uExp cF) R_trot p_sk)

namespace DetPairTrainCircuit

noncomputable def detPairTrainReadoutProto (synth : UniformFiniteSynth1) {n m : ℕ}
    (C : DetPairTrainCircuit n m) (R_trot p_sk p_bits : ℕ) :
    AdaptiveBatchProtocol (QubitVec n) (QubitVec m) 2 :=
  protoBind (protoConstRand C.hL_pos (C.detWeights p_bits)) fun l =>
    twoCopyStep (detPairTrainPOVM synth C.P_pos C.uExp (C.cHat l) R_trot p_sk)

end DetPairTrainCircuit

namespace DetPairVerifCircuit

noncomputable def detPairVerifReadoutProto (synth : UniformFiniteSynth1) {n m : ℕ}
    (C : DetPairVerifCircuit n m) (R_trot p_sk p_bits : ℕ) :
    AdaptiveBatchProtocol (QubitVec n) (QubitVec m) 2 :=
  protoBind (protoConstRand C.hL_pos (C.detWeights p_bits)) fun l =>
    singleCopyStep (detPairVerifPOVM synth C.P_pos C.uExp (C.cF l) R_trot p_sk)

end DetPairVerifCircuit

namespace DetPairVerifCircuit

/-- Draw a verification field, then replay it on the left copy before the Bell readout. -/
noncomputable def detPairBellCompareProto (synth : UniformFiniteSynth1) {n m : ℕ}
    (C : DetPairVerifCircuit n m) (R_trot p_sk p_bits : ℕ) :
    AdaptiveBatchProtocol (QubitVec n) (Fin n → Qubit × Qubit) 2 :=
  protoBind (protoConstRand C.hL_pos (C.detWeights p_bits)) fun l =>
    detLeftSlotReplayProto synth C.P_pos (C.cF l) (RatPair.ofPow2Neg C.uExp) R_trot p_sk p_bits 0 []

end DetPairVerifCircuit

lemma detPairColdStartCircuit_toIdeal {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n)
    (H aExp : ℕ) (hH : 1 ≤ H) (hm₀ : 1 ≤ m₀) :
    (detPairColdStartCircuit P_pos H aExp).toIdeal =
      pairColdStartCircuit P_pos H ((2 : ℝ) ^ (-(aExp : ℤ))) hH hm₀ (by positivity) := by
  have haux : ∀ (u₁ u₂ : ℝ) (hu₁ : 0 < u₁) (hu₂ : 0 < u₂)
      (w₁ w₂ : ProbDistribution (Fin 1)) (f₁ f₂ : Fin 1 → HermitianMat (QubitVec n) ℂ),
      u₁ = u₂ → w₁ = w₂ → f₁ = f₂ →
      (⟨P_pos,u₁,hu₁,1,w₁,f₁⟩ : PairVerifCircuit n m₀) = ⟨P_pos,u₂,hu₂,1,w₂,f₂⟩ := by
    rintro u₁ _ hu₁ _ w₁ _ f₁ _ rfl rfl rfl; rfl
  refine haux _ _ _ _ _ _ _ _ (pauliStartStrength_eq_pow_neg_exp hm₀).symm ?_ ?_
  · ext j; fin_cases j
    change ((probMap (Fin.cast rfl) (ProbDistribution.constant (0 : Fin 1))) 0 : ℝ) =
      (ProbDistribution.constant (0 : Fin 1) 0 : ℝ)
    rw [probMap_apply]
    refine Finset.sum_eq_single (0 : Fin 1)
      (fun b _ hb => absurd (Subsingleton.elim b 0) hb)
      (fun h0 => False.elim (h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ (0 : Fin 1), rfl⟩)))
  · funext j; simp [detPairColdStartCircuit, RatPair.toReal_ofNat]

private lemma detPair_syn {R p K M : ℕ} {α : ℝ} (h : K ≤ 6 * M)
    (hsyn : (R : ℝ) * ((6 * M : ℕ) : ℝ) * (2 : ℝ) ^ (-(p : ℝ)) ≤ α / 2) :
    (R : ℝ) * (K : ℝ) * (2 : ℝ) ^ (-(p : ℝ)) ≤ α / 2 :=
  le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr h) (Nat.cast_nonneg R)) (by positivity)) hsyn

private lemma detPair_sq {R : ℕ} {x D α : ℝ} (hx : 0 ≤ x) (h : x ≤ D)
    (hD2 : D ^ 2 / (2 * (R : ℝ)) ≤ α / 2) :
    x ^ 2 / (2 * (R : ℝ)) ≤ α / 2 :=
  le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ hx h 2) (by positivity)) hD2

private lemma detPairVerif_l1 {m m_max : ℕ} {u a t_min u_max : ℝ} (hu0 : 0 ≤ u)
    (hm : m ≤ m_max) (hu : u ≤ u_max) {x : ℝ} (hc : x ≤ pairVerifFieldBound a m_max t_min u_max) :
    x + |u| * (m : ℝ) / 2 ≤ pairPulseD a m_max t_min u_max := by
  rw [abs_of_nonneg hu0]
  exact le_trans (add_le_add hc (div_le_div_of_nonneg_right
    (mul_le_mul hu (Nat.cast_le.mpr hm) (by positivity) (hu0.trans hu)) (by norm_num))) (le_max_right _ _)

lemma detPairTrainCoeff_toReal {m : ℕ} (uExp : ℕ) (cHat : Fin m → RatPair) (j : Fin (6 * m)) :
    (detPairTrainCoeff uExp cHat j).toReal = pairTrainPulseCoeff ((2 : ℝ) ^ (-(uExp : ℤ))) (fun i => (cHat i).toReal) j := by
  obtain ⟨⟨a,i⟩, rfl⟩ := (finProdFinEquiv : Fin 6 × Fin m ≃ Fin (6 * m)).surjective j
  fin_cases a <;>
    norm_num [detPairTrainCoeff, pairTrainPulseCoeff, RatPair.toReal_mul, RatPair.toReal_neg,
      RatPair.toReal_ofNat, RatPair.toReal_add, RatPair.toReal_ofPow2Neg, RatPair.toReal_sq,
      RatPair.toReal_divSafe_all] <;> ring

theorem detPairTrainPOVM_tv (synth : UniformFiniteSynth1) {n m : ℕ}
    (P_pos : Fin m → PauliString n) (uExp : ℕ) (cHat : Fin m → RatPair) (R_trot p_sk : ℕ)
    (hR : 1 ≤ R_trot) (hp : 1 ≤ p_sk)
    {a t_min u_max α_pulse : ℝ} {m_max : ℕ} (ht : 0 < t_min) (hm : m ≤ m_max) (hu : ((2 : ℝ) ^ (-(uExp : ℤ))) ≤ u_max)
    (hc : ∀ i, |(cHat i).toReal| ≤ 4 * (pauliS a : ℝ) / t_min)
    (hD2 : (pairPulseD a m_max t_min u_max) ^ 2 / (2 * (R_trot : ℝ)) ≤ α_pulse / 2)
    (hsyn : (R_trot : ℝ) * ((6 * m_max : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_sk : ℝ)) ≤ α_pulse / 2)
    (ω : MState (QubitVec n × QubitVec n)) :
    tvDist ((detPairTrainPOVM synth P_pos uExp cHat R_trot p_sk).measure ω)
      ((pairWeakMeasPOVM (pairLossField P_pos ((2 : ℝ) ^ (-(uExp : ℤ))) (fun i => (cHat i).toReal))
        (fun i => pairTestOp (P_pos i)) ((2 : ℝ) ^ (-(uExp : ℤ)))).measure ω) ≤ α_pulse := by
  let u := ((2 : ℝ) ^ (-(uExp : ℤ)))
  have hu0 : 0 ≤ u := by unfold u; positivity
  change u ≤ u_max at hu
  have hD : ∑ j : Fin (6 * m), |(detPairTrainCoeff uExp cHat j).toReal| ≤ pairPulseD a m_max t_min u_max := by
    simp_rw [detPairTrainCoeff_toReal]
    let c_max := 4 * (pauliS a : ℝ) / t_min
    let x := fun i => (cHat i).toReal
    have hu' := hu0.trans hu
    have hc' : 0 ≤ c_max := by unfold c_max; positivity
    refine le_trans ?_ (le_max_left _ _)
    calc ∑ j : Fin (6 * m), |pairTrainPulseCoeff u x j|
        ≤ ∑ i : Fin m, (4 * u ^ 2 + 16 * u ^ 2 * (x i) ^ 2 +
            16 * u ^ 2 * |x i| + |u| / 2) := pairTrainPulse_l1_le u x
      _ ≤ ∑ _i : Fin m, (4 * u_max ^ 2 + 16 * u_max ^ 2 * c_max ^ 2 +
            16 * u_max ^ 2 * c_max + u_max / 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hci := hc i
          have hci0 : 0 ≤ |x i| := abs_nonneg _
          have hcsq : (x i) ^ 2 ≤ c_max ^ 2 := by rw [← sq_abs]; nlinarith
          have husq : u ^ 2 ≤ u_max ^ 2 := by nlinarith
          have hc0 : 0 ≤ c_max := le_trans hci0 hci
          have habsu : |u| = u := abs_of_nonneg hu0
          rw [habsu]
          have h1 : u ^ 2 * (x i) ^ 2 ≤ u_max ^ 2 * c_max ^ 2 :=
            mul_le_mul husq hcsq (sq_nonneg _) (sq_nonneg _)
          have h2 : u ^ 2 * |x i| ≤ u_max ^ 2 * c_max :=
            mul_le_mul husq hci hci0 (sq_nonneg _)
          linarith
      _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (by positivity)
  refine compiledWeakMeasPOVM_tvDist_le (pairTrainRegEquiv n m) _ _ _ _ _
    (pairTrainingPulse_eq_pauliSum P_pos u (fun i => (cHat i).toReal)) ?_ ω
  intro Y hY M σ
  have htv := @detPauliPulseWord_tvDist synth _ _ (pairTrainPulsePauli P_pos)
    (detPairTrainCoeff uExp cHat) R_trot p_sk hR hp _
    (detPair_sq (by positivity) hD hD2) (detPair_syn (by omega) hsyn) Y hY M σ
  simp_rw [detPairTrainCoeff_toReal] at htv
  exact htv

lemma detPairVerifCoeff_toReal {m : ℕ} (uExp : ℕ) (cF : Fin m → RatPair) (j : Fin (2 * m)) :
    (detPairVerifCoeff uExp cF j).toReal = singleVerifPulseCoeff ((2 : ℝ) ^ (-(uExp : ℤ))) (fun i => (cF i).toReal) j := by
  obtain ⟨⟨a,i⟩, rfl⟩ := (finProdFinEquiv : Fin 2 × Fin m ≃ Fin (2 * m)).surjective j
  fin_cases a <;>
    norm_num [detPairVerifCoeff, singleVerifPulseCoeff, RatPair.toReal_mul, RatPair.toReal_neg,
      RatPair.toReal_ofNat, RatPair.toReal_add, RatPair.toReal_ofPow2Neg, RatPair.toReal_sq,
      RatPair.toReal_divSafe_all]

theorem detPairVerifPOVM_tv (synth : UniformFiniteSynth1) {n m : ℕ}
    (P_pos : Fin m → PauliString n) (uExp : ℕ) (cF : Fin m → RatPair) (R_trot p_sk : ℕ)
    (hR : 1 ≤ R_trot) (hp : 1 ≤ p_sk)
    {a t_min u_max α_pulse : ℝ} {m_max : ℕ} (_ht : 0 < t_min) (hm : m ≤ m_max) (hu : ((2 : ℝ) ^ (-(uExp : ℤ))) ≤ u_max)
    (hc : ∑ i : Fin m, |(cF i).toReal| ≤ pairVerifFieldBound a m_max t_min u_max)
    (hD2 : (pairPulseD a m_max t_min u_max) ^ 2 / (2 * (R_trot : ℝ)) ≤ α_pulse / 2)
    (hsyn : (R_trot : ℝ) * ((6 * m_max : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_sk : ℝ)) ≤ α_pulse / 2)
    (c₀ : ℝ) (ω : MState (QubitVec n)) :
    tvDist ((detPairVerifPOVM synth P_pos uExp cF R_trot p_sk).measure ω)
      ((pairWeakMeasPOVM (c₀ • (1 : HermitianMat (QubitVec n) ℂ) + ∑ i : Fin m, (cF i).toReal • pauliHerm (P_pos i))
        (fun i => singleTestOp (P_pos i)) ((2 : ℝ) ^ (-(uExp : ℤ)))).measure ω) ≤ α_pulse := by
  let u := ((2 : ℝ) ^ (-(uExp : ℤ)))
  have hu0 : 0 ≤ u := by unfold u; positivity
  change u ≤ u_max at hu
  have hD : ∑ j : Fin (2 * m), |(detPairVerifCoeff uExp cF j).toReal| ≤ pairPulseD a m_max t_min u_max := by
    simp_rw [detPairVerifCoeff_toReal]
    rw [singleVerifPulse_l1_le, mul_comm (m : ℝ)]
    exact detPairVerif_l1 hu0 hm hu hc
  rw [pairWeakMeasPOVM_add_const_id_measure]
  refine compiledWeakMeasPOVM_tvDist_le (singleVerifRegEquiv n m) _ _ _ _ _
    (singleVerifPulse_eq_pauliSum P_pos u (fun i => (cF i).toReal)) ?_ ω
  intro Y hY M σ
  have htv := @detPauliPulseWord_tvDist synth _ _ (singleVerifPulsePauli P_pos)
    (detPairVerifCoeff uExp cF) R_trot p_sk hR hp _
    (detPair_sq (by positivity) hD hD2) (detPair_syn (by omega) hsyn) Y hY M σ
  simp_rw [detPairVerifCoeff_toReal] at htv
  exact htv

private lemma protoBind_constRand_singleCopyStep_outputLaw {d Out : Type} [Fintype d] [DecidableEq d]
    [Fintype Out] [DecidableEq Out] [Nonempty Out] {L : ℕ} (hL : 0 < L)
    (w : ProbDistribution (Fin L)) (M : Fin L → POVM Out d) (ρ : MState d) :
    AdaptiveBatchProtocol.outputLaw
        (protoBind (protoConstRand hL w) fun l => singleCopyStep (M l))
        (AdaptiveBatchProtocol.iidSupply ρ) =
      AdaptiveBatchProtocol.outputLaw
        (singleCopyStep (convexMixPOVM w M))
        (AdaptiveBatchProtocol.iidSupply ρ) := by
  classical
  ext y
  rw [singleCopyStep_outputLaw, convexMixPOVM_measure]
  rw [AdaptiveBatchProtocol.outputLaw, probMap_apply]
  change probEvent (AdaptiveBatchProtocol.transcriptLaw
      (protoBind (protoConstRand hL w) fun l => singleCopyStep (M l))
      (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ => AdaptiveBatchProtocol.transcriptOut τ = y) = _
  rw [protoBind_probEvent_out (E := (· = y))]
  have h1 : ∀ l : Fin L,
      probEvent (AdaptiveBatchProtocol.transcriptLaw (singleCopyStep (M l))
          (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => AdaptiveBatchProtocol.transcriptOut τ = y) =
      ((M l).measure ρ y : ℝ) := fun l => by
    have h2 := congrArg (fun p => (p y : ℝ)) (singleCopyStep_outputLaw (M l) ρ)
    simpa [AdaptiveBatchProtocol.outputLaw, probMap_apply, probEvent] using h2
  simp_rw [h1]
  rw [WUP.PauliTomography.probExpect_transcript_eq_output (f := fun l : Fin L => ((M l).measure ρ y : ℝ)),
    protoConstRand_outputLaw]
  rfl

private lemma protoBind_constRand_twoCopyStep_outputLaw {d Out : Type} [Fintype d] [DecidableEq d]
    [Fintype Out] [DecidableEq Out] [Nonempty Out] {L : ℕ} (hL : 0 < L)
    (w : ProbDistribution (Fin L)) (M : Fin L → POVM Out (d × d)) (ρ : MState d) :
    AdaptiveBatchProtocol.outputLaw
        (protoBind (protoConstRand hL w) fun l => twoCopyStep (M l))
        (AdaptiveBatchProtocol.iidSupply ρ) =
      AdaptiveBatchProtocol.outputLaw
        (twoCopyStep (convexMixPOVM w M))
        (AdaptiveBatchProtocol.iidSupply ρ) := by
  classical
  ext y
  rw [twoCopyStep_outputLaw, convexMixPOVM_measure]
  rw [AdaptiveBatchProtocol.outputLaw, probMap_apply]
  change probEvent (AdaptiveBatchProtocol.transcriptLaw
      (protoBind (protoConstRand hL w) fun l => twoCopyStep (M l))
      (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ => AdaptiveBatchProtocol.transcriptOut τ = y) = _
  rw [protoBind_probEvent_out (E := (· = y))]
  have h1 : ∀ l : Fin L,
      probEvent (AdaptiveBatchProtocol.transcriptLaw (twoCopyStep (M l))
          (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => AdaptiveBatchProtocol.transcriptOut τ = y) =
      ((M l).measure (ρ ⊗ᴹ ρ) y : ℝ) := fun l => by
    have h2 := congrArg (fun p => (p y : ℝ)) (twoCopyStep_outputLaw (M l) ρ)
    simpa [AdaptiveBatchProtocol.outputLaw, probMap_apply, probEvent] using h2
  simp_rw [h1]
  rw [WUP.PauliTomography.probExpect_transcript_eq_output (f := fun l : Fin L => ((M l).measure (ρ ⊗ᴹ ρ) y : ℝ)),
    protoConstRand_outputLaw]
  rfl

namespace DetPairTrainCircuit

lemma detPairTrainReadoutProto_copies (synth : UniformFiniteSynth1) {n m : ℕ}
    (C : DetPairTrainCircuit n m) (R_trot p_sk p_bits : ℕ)
    (τ : AdaptiveBatchProtocol.Transcript (C.detPairTrainReadoutProto synth R_trot p_sk p_bits)) :
    AdaptiveBatchProtocol.transcriptCopies τ ≤ 2 := by
  dsimp only [detPairTrainReadoutProto] at τ
  exact (protoBind_transcriptCopies_le (C₁ := 0) (C₂ := 2) _ _
    (fun τ₁ => (protoConstRand_copies _ _ τ₁).le)
    (fun _ τ₂ => (twoCopyStep_copies _ τ₂).le) τ).trans_eq (Nat.zero_add 2)

theorem detPairTrainReadoutProto_tv (synth : UniformFiniteSynth1) {n m : ℕ}
    (C : DetPairTrainCircuit n m) (R_trot p_sk p_bits : ℕ) (hR : 1 ≤ R_trot) (hp : 1 ≤ p_sk)
    {a t_min u_max α_pulse : ℝ} {m_max : ℕ} (ht : 0 < t_min) (hm : m ≤ m_max) (hu : C.u ≤ u_max)
    (hc : ∀ l i, |(C.cHat l i).toReal| ≤ 4 * (pauliS a : ℝ) / t_min)
    (hD2 : (pairPulseD a m_max t_min u_max) ^ 2 / (2 * (R_trot : ℝ)) ≤ α_pulse / 2)
    (hsyn : (R_trot : ℝ) * ((6 * m_max : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_sk : ℝ)) ≤ α_pulse / 2)
    (ρ : MState (QubitVec n)) :
    ProtoOutTVLe id (C.detPairTrainReadoutProto synth R_trot p_sk p_bits) C.toIdeal.readoutProto
      (AdaptiveBatchProtocol.iidSupply ρ)
      ((C.L_mix : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)) + α_pulse) := by
  let P_mid := protoBind (protoConstRand (d := QubitVec n) (B := 2) C.hL_pos C.idealWeights)
    (fun l => twoCopyStep (pairWeakMeasPOVM (C.toIdeal.fields l) (fun i => pairTestOp (C.P_pos i)) C.u))
  have hmid : ProtoOutTVLe id (C.detPairTrainReadoutProto synth R_trot p_sk p_bits) P_mid
      (AdaptiveBatchProtocol.iidSupply ρ) ((C.L_mix : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)) + α_pulse) := by
    unfold detPairTrainReadoutProto
    refine ProtoOutTVLe.protoBindVal (πα := id) (πβ := id) ?_ (fun l => ?_)
    · refine ProtoOutTVLe.of_tvDist ?_
      rw [protoConstRand_outputLaw, protoConstRand_outputLaw]
      exact C.detWeights_tv_le p_bits
    · refine ProtoOutTVLe.of_tvDist ?_
      rw [twoCopyStep_outputLaw, twoCopyStep_outputLaw]
      exact detPairTrainPOVM_tv synth C.P_pos C.uExp (C.cHat l) R_trot p_sk hR hp ht hm hu (hc l) hD2 hsyn (ρ ⊗ᴹ ρ)
  have hlaw : AdaptiveBatchProtocol.outputLaw P_mid (AdaptiveBatchProtocol.iidSupply ρ) =
      AdaptiveBatchProtocol.outputLaw C.toIdeal.readoutProto (AdaptiveBatchProtocol.iidSupply ρ) :=
    protoBind_constRand_twoCopyStep_outputLaw C.hL_pos C.idealWeights
      (fun l => pairWeakMeasPOVM (C.toIdeal.fields l) (fun i => pairTestOp (C.P_pos i)) C.u) ρ
  intro f hf0 hf1
  have hpeq : probExpect (AdaptiveBatchProtocol.transcriptLaw P_mid (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ)) =
      probExpect (AdaptiveBatchProtocol.transcriptLaw C.toIdeal.readoutProto (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ)) := by
    rw [WUP.PauliTomography.probExpect_transcript_eq_output,
      WUP.PauliTomography.probExpect_transcript_eq_output, hlaw]
  rw [← hpeq]
  exact hmid f hf0 hf1

end DetPairTrainCircuit

namespace DetPairVerifCircuit

lemma detPairVerifReadoutProto_copies (synth : UniformFiniteSynth1) {n m : ℕ}
    (C : DetPairVerifCircuit n m) (R_trot p_sk p_bits : ℕ)
    (τ : AdaptiveBatchProtocol.Transcript (C.detPairVerifReadoutProto synth R_trot p_sk p_bits)) :
    AdaptiveBatchProtocol.transcriptCopies τ ≤ 1 := by
  dsimp only [detPairVerifReadoutProto] at τ
  exact (protoBind_transcriptCopies_le (C₁ := 0) (C₂ := 1) _ _
    (fun τ₁ => (protoConstRand_copies _ _ τ₁).le)
    (fun _ τ₂ => (singleCopyStep_copies _ τ₂).le) τ).trans_eq (Nat.zero_add 1)

theorem detPairVerifReadoutProto_tv (synth : UniformFiniteSynth1) {n m : ℕ}
    (C : DetPairVerifCircuit n m) (R_trot p_sk p_bits : ℕ) (hR : 1 ≤ R_trot) (hp : 1 ≤ p_sk)
    {a t_min u_max α_pulse : ℝ} {m_max : ℕ} (ht : 0 < t_min) (hm : m ≤ m_max) (hu : C.u ≤ u_max)
    (hc : ∀ l, ∑ i : Fin m, |(C.cF l i).toReal| ≤ pairVerifFieldBound a m_max t_min u_max)
    (hD2 : (pairPulseD a m_max t_min u_max) ^ 2 / (2 * (R_trot : ℝ)) ≤ α_pulse / 2)
    (hsyn : (R_trot : ℝ) * ((6 * m_max : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_sk : ℝ)) ≤ α_pulse / 2)
    (ρ : MState (QubitVec n)) :
    ProtoOutTVLe id (C.detPairVerifReadoutProto synth R_trot p_sk p_bits) C.toIdeal.readoutProto
      (AdaptiveBatchProtocol.iidSupply ρ)
      ((C.L_mix : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)) + α_pulse) := by
  let P_mid := protoBind (protoConstRand (d := QubitVec n) (B := 2) C.hL_pos C.idealWeights)
    (fun l => singleCopyStep (pairWeakMeasPOVM (C.toIdeal.fields l) (fun i => singleTestOp (C.P_pos i)) C.u))
  have hmid : ProtoOutTVLe id (C.detPairVerifReadoutProto synth R_trot p_sk p_bits) P_mid
      (AdaptiveBatchProtocol.iidSupply ρ) ((C.L_mix : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)) + α_pulse) := by
    unfold detPairVerifReadoutProto
    refine ProtoOutTVLe.protoBindVal (πα := id) (πβ := id) ?_ (fun l => ?_)
    · refine ProtoOutTVLe.of_tvDist ?_
      rw [protoConstRand_outputLaw, protoConstRand_outputLaw]
      exact C.detWeights_tv_le p_bits
    · refine ProtoOutTVLe.of_tvDist ?_
      rw [singleCopyStep_outputLaw, singleCopyStep_outputLaw]
      exact detPairVerifPOVM_tv synth C.P_pos C.uExp (C.cF l) R_trot p_sk hR hp ht hm hu (hc l) hD2 hsyn (C.c0 l).toReal ρ
  have hlaw : AdaptiveBatchProtocol.outputLaw P_mid (AdaptiveBatchProtocol.iidSupply ρ) =
      AdaptiveBatchProtocol.outputLaw C.toIdeal.readoutProto (AdaptiveBatchProtocol.iidSupply ρ) :=
    protoBind_constRand_singleCopyStep_outputLaw C.hL_pos C.idealWeights
      (fun l => pairWeakMeasPOVM (C.toIdeal.fields l) (fun i => singleTestOp (C.P_pos i)) C.u) ρ
  intro f hf0 hf1
  have hpeq : probExpect (AdaptiveBatchProtocol.transcriptLaw P_mid (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ)) =
      probExpect (AdaptiveBatchProtocol.transcriptLaw C.toIdeal.readoutProto (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ)) := by
    rw [WUP.PauliTomography.probExpect_transcript_eq_output,
      WUP.PauliTomography.probExpect_transcript_eq_output, hlaw]
  rw [← hpeq]
  exact hmid f hf0 hf1

end DetPairVerifCircuit

namespace DetPairVerifCircuit

lemma detPairBellCompareProto_copies (synth : UniformFiniteSynth1) {n m : ℕ}
    (C : DetPairVerifCircuit n m) (R_trot p_sk p_bits : ℕ)
    (τ : AdaptiveBatchProtocol.Transcript (C.detPairBellCompareProto synth R_trot p_sk p_bits)) :
    AdaptiveBatchProtocol.transcriptCopies τ ≤ 2 := by
  dsimp only [detPairBellCompareProto] at τ
  exact (protoBind_transcriptCopies_le (C₁ := 0) (C₂ := 2) _ _
    (fun τ₁ => (protoConstRand_copies _ _ τ₁).le)
    (fun _ τ₂ => detLeftSlotReplayProto_copies synth _ _ _ _ _ _ 0 [] τ₂) τ).trans_eq (Nat.zero_add 2)

theorem detPairBellCompareProto_tv (synth : UniformFiniteSynth1) {n m : ℕ}
    (C : DetPairVerifCircuit n m) (R_trot p_sk p_bits : ℕ) (hR : 1 ≤ R_trot) (hp : 1 ≤ p_sk)
    {a t_min u_max α_pulse : ℝ} {m_max : ℕ} (_ht : 0 < t_min) (hm : m ≤ m_max) (hu : C.u ≤ u_max)
    (hc : ∀ l, ∑ i : Fin m, |(C.cF l i).toReal| ≤ pairVerifFieldBound a m_max t_min u_max)
    (hD2 : (pairPulseD a m_max t_min u_max) ^ 2 / (2 * (R_trot : ℝ)) ≤ α_pulse / 2)
    (hsyn : (R_trot : ℝ) * ((6 * m_max : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_sk : ℝ)) ≤ α_pulse / 2)
    (ρ : MState (QubitVec n)) :
    ProtoOutTVLe id (C.detPairBellCompareProto synth R_trot p_sk p_bits) C.toIdeal.bellCompareProto
      (AdaptiveBatchProtocol.iidSupply ρ)
      (((C.L_mix : ℝ) + pairVerifFieldBound a m_max t_min u_max + |C.u| * (m : ℝ) / 2) * (2 : ℝ) ^ (-(p_bits : ℝ)) + α_pulse) := by
  let P_mid := protoBind (protoConstRand (d := QubitVec n) (B := 2) C.hL_pos C.idealWeights)
    (fun l => twoCopyStep (leftReplayPOVM (C.toIdeal.fields l) (fun i => singleTestOp (C.P_pos i)) C.u (bellPOVM n)))
  have hmid : ProtoOutTVLe id (C.detPairBellCompareProto synth R_trot p_sk p_bits) P_mid
      (AdaptiveBatchProtocol.iidSupply ρ)
      (((C.L_mix : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ))) +
        ((pairVerifFieldBound a m_max t_min u_max + |C.u| * (m : ℝ) / 2) * (2 : ℝ) ^ (-(p_bits : ℝ)) + α_pulse)) := by
    unfold detPairBellCompareProto
    refine ProtoOutTVLe.protoBindVal (πα := id) (πβ := id) ?_ (fun l => ?_)
    · refine ProtoOutTVLe.of_tvDist ?_
      rw [protoConstRand_outputLaw, protoConstRand_outputLaw]
      exact C.detWeights_tv_le p_bits
    · have hL := detPairVerif_l1 C.hu_pos.le hm hu (hc l)
      have h0 := detLeftSlotReplayProto_tv synth C.P_pos (C.cF l) (RatPair.ofPow2Neg C.uExp)
        R_trot p_sk p_bits hR hp
        (by rw [RatPair.toReal_ofPow2Neg]; exact detPair_sq (by positivity) hL hD2)
        (detPair_syn (by omega) hsyn) 0
        [] (1 : Matrix (QubitVec n) (QubitVec n) ℂ) (Submonoid.one_mem _) 0 0
        (by simp [evalCliffordTWord]) ρ
      have hp_eq : unitaryPullbackPOVM
            ((1 : Matrix (QubitVec n) (QubitVec n) ℂ) ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))
            (kronecker_mem_unitary (Submonoid.one_mem _) (Submonoid.one_mem _))
            (leftSlotReplayPOVM (∑ i : Fin m, (C.cF l i).toReal • pauliHerm (C.P_pos i))
              (fun i => singleTestOp (C.P_pos i)) C.u (bellPOVM n) 0) =
          leftReplayPOVM (∑ i : Fin m, (C.cF l i).toReal • pauliHerm (C.P_pos i))
            (fun i => singleTestOp (C.P_pos i)) C.u (bellPOVM n) := by
        have hPOVM : ∀ {α d : Type} [Fintype α] [Fintype d] [DecidableEq d] {P Q : POVM α d},
            (∀ y, P.mats y = Q.mats y) → P = Q := by
          intro α d _ _ _ P Q h; cases P; cases Q; congr 1; funext y; exact h y
        refine hPOVM fun y => Subtype.ext ?_
        change (((1 : Matrix (QubitVec n) (QubitVec n) ℂ) ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))ᴴ * _ *
          ((1 : Matrix (QubitVec n) (QubitVec n) ℂ) ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))) = _
        simp [leftSlotReplayPOVM]
      have hu_eq : (RatPair.ofPow2Neg C.uExp).toReal = C.u := RatPair.toReal_ofPow2Neg _
      rw [hu_eq, hp_eq] at h0
      have hphase_law : AdaptiveBatchProtocol.outputLaw
            (twoCopyStep (leftReplayPOVM (∑ i : Fin m, (C.cF l i).toReal • pauliHerm (C.P_pos i))
              (fun i => singleTestOp (C.P_pos i)) C.u (bellPOVM n)))
            (AdaptiveBatchProtocol.iidSupply ρ) =
          AdaptiveBatchProtocol.outputLaw
            (twoCopyStep (leftReplayPOVM (C.toIdeal.fields l)
              (fun i => singleTestOp (C.P_pos i)) C.u (bellPOVM n)))
            (AdaptiveBatchProtocol.iidSupply ρ) := by
        rw [twoCopyStep_outputLaw, twoCopyStep_outputLaw]
        exact (leftReplayPOVM_add_const_id_measure (C.c0 l).toReal
          (∑ i : Fin m, (C.cF l i).toReal • pauliHerm (C.P_pos i))
          (fun i => singleTestOp (C.P_pos i)) C.u (bellPOVM n) ρ ρ).symm
      intro f hf0 hf1
      have hpeq : probExpect (AdaptiveBatchProtocol.transcriptLaw
            (twoCopyStep (leftReplayPOVM (∑ i : Fin m, (C.cF l i).toReal • pauliHerm (C.P_pos i))
              (fun i => singleTestOp (C.P_pos i)) C.u (bellPOVM n)))
            (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ)) =
          probExpect (AdaptiveBatchProtocol.transcriptLaw
            (twoCopyStep (leftReplayPOVM (C.toIdeal.fields l)
              (fun i => singleTestOp (C.P_pos i)) C.u (bellPOVM n)))
            (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ)) := by
        rw [WUP.PauliTomography.probExpect_transcript_eq_output,
          WUP.PauliTomography.probExpect_transcript_eq_output, hphase_law]
      dsimp only [id]
      rw [← hpeq]
      refine (h0 f hf0 hf1).trans ?_
      have hDF_l := hc l
      have h2p : (0 : ℝ) ≤ (2 : ℝ) ^ (-(p_bits : ℝ)) := by positivity
      simp only [zero_add, Nat.cast_one, one_mul, add_zero]
      nlinarith
  have hlaw : AdaptiveBatchProtocol.outputLaw P_mid (AdaptiveBatchProtocol.iidSupply ρ) =
      AdaptiveBatchProtocol.outputLaw C.toIdeal.bellCompareProto (AdaptiveBatchProtocol.iidSupply ρ) :=
    protoBind_constRand_twoCopyStep_outputLaw C.hL_pos C.idealWeights
      (fun l => leftReplayPOVM (C.toIdeal.fields l) (fun i => singleTestOp (C.P_pos i)) C.u (bellPOVM n)) ρ
  intro f hf0 hf1
  have hpeq : probExpect (AdaptiveBatchProtocol.transcriptLaw P_mid (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ)) =
      probExpect (AdaptiveBatchProtocol.transcriptLaw C.toIdeal.bellCompareProto (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ)) := by
    rw [WUP.PauliTomography.probExpect_transcript_eq_output,
      WUP.PauliTomography.probExpect_transcript_eq_output, hlaw]
  rw [← hpeq]
  exact (hmid f hf0 hf1).trans (by ring_nf; exact le_rfl)


end DetPairVerifCircuit

/-- The very words used by the two deterministic measurement protocols have one
    probe per position. Each bound counts the gates of the pulse itself. -/
theorem detPairPulse_lengths (synth : UniformFiniteSynth1) {n m : ℕ}
    (P_pos : Fin m → PauliString n) (uExp : ℕ) (cHat cF : Fin m → RatPair)
    (R p : ℕ) (hR : 1 ≤ R) (hp : 1 ≤ p) :
    (detPauliPulseWord synth (pairTrainPulsePauli P_pos) (detPairTrainCoeff uExp cHat) R p).length ≤
      R * (6 * m) * (8 * (2 * n + m) + synth.gateCount p) ∧
    (detPauliPulseWord synth (singleVerifPulsePauli P_pos) (detPairVerifCoeff uExp cF) R p).length ≤
      R * (2 * m) * (8 * (n + m) + synth.gateCount p) :=
  ⟨detPauliPulseWord_length_le synth _ _ _ _ hR hp,
   detPauliPulseWord_length_le synth _ _ _ _ hR hp⟩

end WUP.PauliTomography
