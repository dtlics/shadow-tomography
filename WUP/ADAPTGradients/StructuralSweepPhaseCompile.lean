import WUP.ADAPTGradients.StructuralSweepLayer
import WUP.ADAPTGradients.StructuralSweepPrecision
import WUP.ADAPTGradients.GradientsAndPaths

noncomputable section
namespace WUP.ADAPTGradients
open Matrix WUP.Foundations WUP.GeneralTomography WUP.BlockEncoding WUP.FermionicPool
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1600000

def phaseSweepSize {R m n a : ℕ} (L : Fin R → List (LocalGate (n+a)))
    (Q : Fin m → PauliString n) : ℕ :=
  11 + 2 * (∑ r, (L r).length) + a + m +
    ∑ l, (5 * pauliWeight (Q l) + 108 * Nat.clog 2 m + 12)

private lemma sweepTotalError {R : ℕ} (s : Fin R → ℕ) (p : ℕ) :
    2 * ∑ r, (s r : ℝ) * (2:ℝ)^(-((p + Nat.clog 2 (2 * ∑ r, s r) : ℕ) : ℝ)) ≤
      (2:ℝ)^(-(p:ℝ)) := by
  let k := Nat.clog 2 (2 * ∑ r, s r)
  have h : 2 * ∑ r, (s r : ℝ) ≤ (2:ℝ)^(k:ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast (show 2 * ∑ r, s r ≤ 2^k from Nat.le_pow_clog (by norm_num) _)
  rw [← Finset.sum_mul, ← mul_assoc]
  apply (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (2:ℝ)^(-((p+k : ℕ):ℝ)))).trans
  rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2), Nat.cast_add]
  exact le_of_eq (congrArg (fun t : ℝ => (2:ℝ)^t) (by ring))

/-- Choose the common precision before compiling the sweep. Its error allowance
is uniform across all peeling levels and includes both visits to every layer. -/
theorem phaseSweepCompile :
    ∃ (C : ℝ) (d : ℕ), 1 ≤ C ∧ ∀ {R m n a : ℕ} (L : Fin R → List (LocalGate (n+a)))
      (gap : Fin m → Fin R) (Q : Fin m → PauliString n) (η : ℝ),
      1 ≤ m → 0 < η → η ≤ 1 →
      let Ξ := phaseSweepSize L Q
      ∃ (w : Fin R → List (CliffordTGate (n+a))) (φ e : Fin R → ℝ) (p : ℕ),
        let S := (singleSweepFlagCircuitWord w gap Q).length + 1 + a + m
        (∀ r, ‖Complex.exp (Complex.I * (φ r:ℂ)) • evalCliffordTWord (w r) -
            ((L r).map evalLocalGate).prod‖ ≤ e r) ∧
        2 * ∑ r, e r ≤ (2:ℝ)^(-(p:ℝ)) ∧
        380 * paperLog (max 2 ((m:ℝ) * ((n+2:ℕ):ℝ) * S / η)) ≤ (p:ℝ) ∧
        (S:ℝ) ≤ Ξ*C*(paperLog (max 2 ((m:ℝ) * (n+2) * Ξ / η)))^d := by
  obtain ⟨A,d,hA⟩ := sweepLayerRate
  obtain ⟨C,hC,hP⟩ := structuralSweepPrecision ((A+1:ℕ):ℝ) d
  refine ⟨C,d,hC,?_⟩
  intro R m n a L gap Q η hm he he1 Ξ
  let s := ∑ r, (L r).length
  let q := fun p : ℕ => max 1 p + Nat.clog 2 (2*s)
  choose w hw hφ using fun (p : ℕ) (r : Fin R) =>
    sweepLayerSynthesis (L r) (q p) (by unfold q; omega)
  let S := fun p => (singleSweepFlagCircuitWord (w p) gap Q).length + 1 + a + m
  have hp1 : ∀ p : ℕ, 1520 * paperLog (max 2 ((m:ℝ)*(n+2)*Ξ/η)) ≤ p → 1 ≤ p := by
    intro p h
    exact_mod_cast (show (1:ℝ) ≤ p by linarith [paperLog_ge_one (max 2 ((m:ℝ)*(n+2)*Ξ/η))])
  have hs : s ≤ Ξ := by unfold Ξ phaseSweepSize s; omega
  have hbound : ∀ p : ℕ, 1520 * paperLog (max 2 ((m:ℝ)*(n+2)*Ξ/η)) ≤ p →
      (Ξ:ℝ) ≤ (2:ℝ)^p → (S p:ℝ) ≤ Ξ*((A+1:ℕ):ℝ)*(p+1:ℝ)^d := by
    intro p hp hpow
    have h1 := hp1 p hp
    have hg : finiteGateCount 1 (q p) + finiteGateCount 2 (q p) ≤ A * (p+1)^d := by
      unfold q
      rw [max_eq_right h1]
      exact hA p s h1 (hs.trans (by exact_mod_cast hpow))
    let B := (A+1)*(p+1)^d
    have hb : 1 ≤ B := by change 0 < B; unfold B; positivity
    have hw' : (∑ r, (w p r).length) ≤ s * B := by
      unfold s
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun r _ => (hw p r).trans (Nat.mul_le_mul_left _
        (hg.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))))
    have hlen := (singleSweepFlagCircuitWord_length_bounds (w p) gap Q).2
    have hn : S p ≤ Ξ * B := by
      let K := ∑ l, (5 * pauliWeight (Q l) + 108 * Nat.clog 2 m + 12)
      have hK : 11 + a + m + K ≤ (11 + a + m + K)*B := Nat.le_mul_of_pos_right _ hb
      have hΞ : Ξ*B = 2*(s*B) + (11+a+m+K)*B := by unfold Ξ phaseSweepSize s K; ring
      unfold S
      rw [hΞ]
      unfold K at *
      omega
    unfold B at hn
    rw [← mul_assoc] at hn
    exact_mod_cast hn
  obtain ⟨p,hp,_,hl,hr⟩ := hP m n Ξ η S hm (by positivity) he he1 hbound
  choose φ hφ' using hφ p
  refine ⟨w p, φ, _, p, hφ', ?_, ?_, hr⟩
  · unfold q
    rw [max_eq_right (hp1 p hp)]
    exact sweepTotalError (fun r => (L r).length) p
  · rw [Nat.cast_add (R := ℝ) n 2, Nat.cast_ofNat]
    linarith [paperLog_ge_one (max 2 ((m:ℝ)*(n+2)*S p/η))]
end WUP.ADAPTGradients
end
