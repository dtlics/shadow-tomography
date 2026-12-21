import WUP.GeneralTomography.CompiledEffectsPeeling

noncomputable section
namespace WUP.ADAPTGradients
open Matrix WUP.Foundations WUP.GeneralTomography WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {N : ℕ}

/-- The phase is shared by the entire layer and cancels on the reverse pass. -/
theorem sweepLayerSynthesis (L : List (LocalGate N)) (p : ℕ) (hp : 1 ≤ p) :
    ∃ w : List (CliffordTGate N),
      w.length ≤ L.length * (finiteGateCount 1 p + finiteGateCount 2 p) ∧
      ∃ φ : ℝ, ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w -
        (L.map evalLocalGate).prod‖ ≤ (L.length : ℝ) * (2:ℝ)^(-(p:ℝ)) := by
  induction L with
  | nil => exact ⟨[], by simp, 0, by simp [evalCliffordTWord]⟩
  | cons g L ih =>
    obtain ⟨w,hw,ψ,hψ⟩ := ih
    have hg : ∃ v : List (CliffordTGate N),
        v.length ≤ finiteGateCount 1 p + finiteGateCount 2 p ∧
        ∃ φ : ℝ, ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord v -
          evalLocalGate g‖ ≤ (2:ℝ)^(-(p:ℝ)) := by
      cases g with
      | one i U hU a ha =>
        obtain ⟨hv,he⟩ := embed_finiteSynth_spec unconditionalFiniteSynthSpec
          (singleEmb i) p hp (a _) hU (ha _)
        exact ⟨_, hv.trans (Nat.le_add_right _ _), he⟩
      | two i j hij U hU a ha =>
        obtain ⟨hv,he⟩ := embed_finiteSynth_spec unconditionalFiniteSynthSpec
          (pairEmb i j hij) p hp (a _) hU (ha _)
        exact ⟨_, hv.trans (Nat.le_add_left _ _), he⟩
    obtain ⟨v,hv,φ,hφ⟩ := hg
    have hu : (L.map evalLocalGate).prod ∈ Matrix.unitaryGroup (QubitVec N) ℂ := by
      clear hw hψ
      induction L with
      | nil => exact one_mem _
      | cons x xs ih => exact mul_mem (evalLocalGate_mem_unitary x) ih
    refine ⟨v ++ w, ?_, φ + ψ, ?_⟩
    · rw [List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm v.length]
      exact Nat.add_le_add hw hv
    · rw [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
          add_mul, one_mul, add_comm (_ * _)]
      exact (phase_word_mul_sub_le v w φ ψ hu).trans (add_le_add hφ hψ)

/-- Rounding the per-gate tolerance down to cover both passes only changes
the universal constant when the precision already covers the circuit size. -/
theorem sweepLayerRate : ∃ C d : ℕ, ∀ p size : ℕ, 1 ≤ p → size ≤ 2^p →
    finiteGateCount 1 (p + Nat.clog 2 (2 * size)) +
    finiteGateCount 2 (p + Nat.clog 2 (2 * size)) ≤ C * (p+1)^d := by
  let K (q : ℕ) := ⌈finiteConstC * ((2 ^ q : ℝ) ^ finitePolyDeg)⌉₊
  refine ⟨(K 1 + K 2) * 2^finitePolyDeg, finitePolyDeg, ?_⟩
  intro p size hp hs
  have hc : Nat.clog 2 (2 * size) ≤ p+1 :=
    (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr (by
      rw [pow_succ, Nat.mul_comm (2^p) 2] <;> exact Nat.mul_le_mul_left 2 hs)
  let t := p + Nat.clog 2 (2 * size)
  have h (q : ℕ) : finiteGateCount q t ≤ K q * (2 * (p+1))^finitePolyDeg := by
    have ht : t ≤ 2 * (p+1) := by unfold t; omega
    refine le_trans (b := K q * t^finitePolyDeg) ?_
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _))
    have hr := (finiteGateCount_poly q t (by unfold t; omega)).trans
      (mul_le_mul_of_nonneg_right (show finiteConstC * ((2 ^ q : ℝ) ^ finitePolyDeg)
        ≤ (K q : ℝ) from Nat.le_ceil _) (pow_nonneg (Nat.cast_nonneg t) finitePolyDeg))
    exact_mod_cast hr
  rw [mul_assoc, ← mul_pow, add_mul]
  exact Nat.add_le_add (h 1) (h 2)

end WUP.ADAPTGradients
end