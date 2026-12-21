import WUP.Paper.F1

/-! # Proposition F.1 (Reading with shared probes)

The slot count is chosen before the input state or the field. The estimates
therefore apply at every fixed past, including a field chosen from that past.
We allow any positive real ζ meeting the bound, in particular any dyadic one.
-/

noncomputable section

namespace WUP.WeakMeasurement

open BigOperators Matrix MeasureTheory WUP.Foundations
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator

variable {M k L : ℕ} {d : Type} [Fintype d] [DecidableEq d]

/-- The switch in (readout-switch) has a least power-of-four solution. -/
theorem shared_probe_schedule (W u : ℝ) {ζ : ℝ} (hζ : 0 < ζ) (hk : 1 ≤ k) :
    ∃ L : ℕ, 1 ≤ L ∧ IsLeastPowFourSlotCount W u ζ k L := by
  classical
  have hden : 0 < 32 * ζ * (k : ℝ) := by
    have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    positivity
  have hex : ∃ e : ℕ, W * u ^ 2 / ((4 ^ e : ℕ) : ℝ) ≤ 32 * ζ * (k : ℝ) := by
    obtain ⟨e, he⟩ := exists_nat_gt (W * u ^ 2 / (32 * ζ * (k : ℝ)))
    have h4 : (e : ℝ) ≤ ((4 ^ e : ℕ) : ℝ) := by
      exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 4)).le
    refine ⟨e, (div_le_iff₀ (by positivity : (0 : ℝ) < ((4 ^ e : ℕ) : ℝ))).mpr ?_⟩
    rw [mul_comm (32 * ζ * (k : ℝ))]
    exact (div_le_iff₀ hden).mp (he.le.trans h4)
  refine ⟨4 ^ Nat.find hex, show 0 < (4 : ℕ) ^ Nat.find hex by positivity, Nat.find hex, rfl, Nat.find_spec hex, ?_⟩
  exact fun _ he => lt_of_not_ge (Nat.find_min hex he)

/-- F.1, unread evolution at every prefix, (two-circuits), (slot-prediction)
and the centered moment generating function with variance proxy four. -/
def SharedProbeEstimates (T : Fin M → QuantumTest d) (W u : ℝ)
    (hk : 1 ≤ k) (hL : 1 ≤ L) (F : HermitianMat d ℂ) (ω : MState d) : Prop :=
  let R := fun i => (T i).R
  let lam := 2 * u / Real.sqrt (L : ℝ)
  let P := multiSlotLaw F R lam hk L ω
  let σ := multiSlotReplay F R lam L hL ω
  (∀ t : ℕ, ∑ h : Fin t → SlotOutcome M k,
    (trajWeight h : ℂ) • (trajKraus F R lam t h * ω.m * (trajKraus F R lam t h)ᴴ) =
      (slotInputState F R lam ω t).m) ∧
  (∀ i, |probExpect P (fun traj => hashedYOut L traj i) / (2 * u) - σ.exp_val (R i)| ≤
    2 * u ^ 2 * Real.sqrt (σ.exp_val (R i ^ 2))) ∧
  |σ.exp_val F - ω.exp_val F| ≤ u ^ 2 * W ∧
  (∀ (t : Fin L) (i : Fin M),
    condExpectSq P (fun traj => slotSignOut (traj t) i) (otherSlotSigns t i) ≤
      4 * lam ^ 2 * (slotReplayState F R lam ω t.val).exp_val (R i ^ 2)) ∧
  (∀ i, condExpectSq P (fun traj => hashedYOut L traj i) (otherYOut i) ≤
    16 * u ^ 2 * σ.exp_val (R i ^ 2)) ∧
  (∑ t : Fin L, ∑ i : Fin M,
    condExpectSq P (fun traj => slotSignOut (traj t) i) (otherSlotSigns t i) ≤
      4 * u ^ 2 * W) ∧
  (∀ i, ∑ t : Fin L, condExpectSq P (fun traj => slotSignOut (traj t) i)
    (otherSlotSigns t i) ≤ 4 * u ^ 2) ∧
  (∀ (i : Fin M) (s : ℝ),
    probExpect P (fun traj => Real.exp (s * (hashedYOut L traj i -
      probExpect P (fun traj' => hashedYOut L traj' i)))) ≤ Real.exp (4 * s ^ 2 / 2))

/-- Proposition F.1, shared readout with γ = 1 (prop:compressed-readout). -/
theorem reading_with_shared_probes (T : Fin M → QuantumTest d)
    {W u ζ A : ℝ} (hk : 1 ≤ k) (hW : 0 ≤ W)
    (hR : ∀ i, ‖(T i).R.mat‖ ≤ 1 / 2)
    (hD : ∑ i, (T i).D ≤ (W / 4) • (1 : HermitianMat d ℂ))
    (hu : 0 < u) (hu' : u ≤ 1 / 2) (hA : 1 ≤ A)
    (hlog : Real.logb 2 (1 / u) ≤ A * (k : ℝ)) (hζ : 0 < ζ)
    (hζ' : (192 * Real.exp 1 * ζ) ^ ((1 : ℝ) / 12) ≤ (2 : ℝ) ^ (-2 * A - 2)) :
    ∃ (L : ℕ) (hL : 1 ≤ L), IsLeastPowFourSlotCount W u ζ k L ∧
      ∀ F ω, SharedProbeEstimates T W u hk hL F ω := by
  obtain ⟨L, hL, hs⟩ := shared_probe_schedule W u hζ hk
  refine ⟨L, hL, hs, ?_⟩
  obtain ⟨_, _, hswitch, _⟩ := hs
  intro F ω
  let R := fun i => (T i).R
  have hsum : ∑ i, R i ^ 2 ≤ (W / 4) • (1 : HermitianMat d ℂ) :=
    (Finset.sum_le_sum fun i _ => (T i).test_D_ge_R_sq).trans hD
  obtain ⟨hr, hf⟩ := hashed_readout_and_field F R hk hL hA hu hlog hζ hζ'
    hW hswitch rfl hR hsum ω
  exact ⟨sum_trajKraus_state F R _ hk ω, hr, hf,
    hashed_slot_prediction_and_subgaussian F R hk hL hu hu' rfl hR hsum ω⟩


/-- F.1 at doublings, the two replay alternatives of Lemma D.1 for ξ = u.
The first retains the logical probes. The second applies to every ensemble
on the data, including the replay ensemble at fixed public data. -/
theorem shared_probe_feedback_alternatives [Nonempty d]
    (T : Fin M → QuantumTest d) {W u ζ : ℝ} (hζ : 0 < ζ)
    (hD : ∑ i, (T i).D ≤ (W / 4) • (1 : HermitianMat d ℂ))
    (hdim : Fintype.card d ≤ 2 ^ (8 * k))
    (hs : IsLeastPowFourSlotCount W u ζ k L)
    (F₀ : HermitianMat d ℂ) (ω : MState d) :
    let R := fun i => (T i).R
    let B := fun i => R i - (T i).testMean ω • (1 : HermitianMat d ℂ)
    (∀ σ : MState d, ∑ i, σ.exp_val (B i ^ 2) ≤ W) ∧
    ((L = 1 ∧ ∀ (c : Fin M → ℝ) (a : ℝ),
      let F := F₀ + (∑ i, (32 * u ^ 2 * c i) • R i) + a • (1 : HermitianMat d ℂ)
      (∃ s : ℝ, weakMeasH F R (2 * u) = weakMeasH F₀ R (2 * u) +
        (∑ i, (32 * u ^ 2 * c i) • ((1 : HermitianMat (QubitVec M) ℂ) ⊗ₖ B i)) +
        s • (1 : HermitianMat (QubitVec M × d) ℂ)) ∧
      ∀ A : HermitianMat d ℂ,
        (∫ t in (0 : ℝ)..1, (weakMeasState F R (2 * u) ω t).exp_val
          ((1 : HermitianMat (QubitVec M) ℂ) ⊗ₖ A)) =
        (multiSlotReplay F R (2 * u) 1 le_rfl ω).exp_val A) ∨
    (1 < L ∧ ∀ (X : Type) [Fintype X] [DecidableEq X]
      (p : ProbDistribution X) (ρ : X → MState d),
      qMutualInfo (cqState p ρ) < (Real.log 2 / (4 * ζ)) * W * u ^ 2)) := by
  intro R B
  refine ⟨fun σ => shared_probe_drift_moment T ω σ hD, ?_⟩
  by_cases h : 1 < L
  · right
    refine ⟨h, ?_⟩
    intro X _ _ p ρ
    obtain ⟨he, hb, hc⟩ := hashed_dimension_holevo_bound hζ hs h hdim p ρ
    rw [he]
    exact hb.trans_lt hc
  · left
    obtain ⟨m, hm, _⟩ := hs
    have hp : 0 < L := hm.symm ▸ (by positivity : 0 < (4 : ℕ) ^ m)
    refine ⟨by omega, ?_⟩
    intro c a F
    exact ⟨⟨_, shared_probe_feedback_field F₀ R (fun i => (T i).testMean ω) c u a⟩,
      shared_probe_one_slot_replay F R u ω⟩

end WUP.WeakMeasurement
