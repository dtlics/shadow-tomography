import WUP.GeneralTomography.StructuralSpacePrecisionRun

noncomputable section
namespace WUP.GeneralTomography.PublicSchedule
open WUP.Foundations PrecCalc
set_option maxRecDepth 4096
set_option maxHeartbeats 6500000

private lemma fourth_fit {R : ℝ} {i : ℕ} {x : PrecCalc} (hr : 1024 ≤ R)
    (h : Fits R x i) : Fits R (fourth x) (3*(max (3*(max i 0+1)+1) 0+1)+1) := by
  have hx := Fits.twicePow hr (Fits.twicePow hr h)
  refine ⟨?_, hx.2⟩
  change ((x.val^4:ℕ):ℝ) ≤ _
  rw [show 4 = 2 * 2 by decide, pow_mul]
  exact hx.1

private lemma cost_sum {R : ℝ} {i j d : ℕ} {x y : PrecCalc} (hr : 1024 ≤ R)
    (hx : Fits R x i) (hy : Fits R y j) (hi : i ≤ d) (hj : j ≤ d) :
    ((x.work + y.work : ℕ):ℝ) ≤ R^(d+1) := by
  have h : 1 ≤ R := by linarith
  rw [Nat.cast_add, pow_succ]
  exact (add_le_add (hx.2.trans (pow_le_pow_right₀ h hi)) (hy.2.trans (pow_le_pow_right₀ h hj))).trans
    ((mul_two _).symm.le.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))

private lemma base_le : (fpSU2BaseConst:ℝ) ≤ unconditionalFiniteSynthSpec.constC := by
  change _ ≤ finiteConstC
  unfold finiteConstC
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (by norm_num))
  exact_mod_cast (show fpSU2BaseConst ≤ fpSU2StepConst + fpSU2BaseConst + fpSU2NetBits + 1 by omega).trans
    (Nat.le_self_pow (by decide : 3 ≠ 0) _)

theorem precisionWork_le : ∃ D : ℕ, ∀ {M q X den q_M a_C j_t G_C G_E : ℕ} {R : ℝ},
    1024 ≤ R → unconditionalFiniteSynthSpec.constC ≤ R →
    (M:ℝ) ≤ R → (q:ℝ) ≤ R → (X:ℝ) ≤ R → (den:ℝ) ≤ R → (2:ℝ)^q_M ≤ R →
    (a_C:ℝ) ≤ R → (j_t:ℝ) ≤ R → (G_C:ℝ) ≤ R → (G_E:ℝ) ≤ R →
    (precisionWork M q X den q_M a_C j_t G_C G_E:ℝ) ≤ R^D := by
  refine ⟨10^32 + 1, ?_⟩
  intro M q X den q_M a_C j_t G_C G_E R hr hf hM hq hX hd hm ha hj hc he
  have b {n : ℕ} (h : (n:ℝ) ≤ R) : Fits R (lit n) 2 :=
    Fits.literal (i:=1) hr (by simpa using h)
  have c (n : ℕ) (h : n ≤ 2^100) : Fits R (lit n) 101 := by
    apply Fits.literal (i:=100) hr
    exact le_trans (by exact_mod_cast h : (n:ℝ) ≤ (2:ℝ)^100)
      (pow_le_pow_left₀ (by norm_num) (by linarith) _)
  have hqm : (q_M:ℝ) ≤ R := le_trans (by exact_mod_cast (Nat.lt_two_pow_self (n:=q_M)).le) hm
  have g := Fits.log hr (Fits.twicePow hr (b hX))
  have s := Fits.times hr (c 512 (by decide)) (Fits.times hr
    (Fits.times hr (c (18*2^20) (by decide)) (b hq)) g)
  have T := Fits.times hr (Fits.times hr (Fits.plus hr g (c 1 (by decide))) s)
    (Fits.times hr (c (2^100) (by decide)) s)
  have r := Fits.positive hr (Fits.times hr (c 2 (by decide)) (Fits.times hr
    (Fits.times hr (Fits.times hr (c (2^87) (by decide)) (Fits.twicePow hr (b hM)))
      (Fits.twicePow hr (b hq))) (fourth_fit hr (b hX))))
  have inv := Fits.times hr (Fits.times hr (c 16 (by decide)) (b hd))
    (Fits.times hr (Fits.times hr (c 3 (by decide)) T) (Fits.times hr (c (2^56) (by decide)) (b hM)))
  have m := Fits.log hr (Fits.twicePow hr (Fits.times hr (Fits.times hr (c 4 (by decide)) r) inv))
  have w := Fits.widthPow hr hm
  have t := Fits.times hr (c 3 (by decide)) r
  have p := Fits.plus hr (Fits.times hr (Fits.times hr t
    (Fits.plus hr (Fits.times hr m (Fits.times hr (c 2 (by decide)) w))
      (Fits.times hr (c 2 (by decide)) (Fits.round hr (Fits.plus hr m (c 2 (by decide))))))) inv)
    (c 1 (by decide))
  have gate := Fits.times hr (c 1800 (by decide)) (Fits.plus hr
    (Fits.times hr (b (base_le.trans hf))
      (fourth_fit hr (Fits.plus hr (Fits.plus hr p (c 12 (by decide))) (c 16 (by decide)))))
    (c 6 (by decide)))
  have j := Fits.times hr (c 2 (by decide)) (b hj)
  have a := Fits.plus hr (b hqm) (c 1 (by decide))
  have j1 := Fits.plus hr j (c 1 (by decide))
  have A := Fits.plus hr (Fits.times hr j (b hc)) (b he)
  have B := Fits.times hr j1 (Fits.plus hr (Fits.plus hr (Fits.times hr (c 108 (by decide)) (b ha))
    (Fits.times hr (c 31 (by decide)) (Fits.log hr (Fits.plus hr j1 (c 1 (by decide))))))
    (c 24 (by decide)))
  have C := Fits.times hr (b hM) (Fits.plus hr (Fits.times hr (c 324 (by decide)) a) (c 47 (by decide)))
  have D := Fits.times hr (c 2 (by decide)) (Fits.times hr w
    (Fits.plus hr (Fits.plus hr gate (Fits.times hr (c 108 (by decide)) a)) (c 12 (by decide))))
  have H := Fits.plus hr (Fits.plus hr (Fits.plus hr A B) C) D
  have u := Fits.plus hr (Fits.times hr (Fits.times hr (Fits.times hr t m) H) inv) (c 1 (by decide))
  exact cost_sum (d:=10^32) hr p u (by decide) (by decide)

end WUP.GeneralTomography.PublicSchedule
