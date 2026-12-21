import WUP.Foundations.FiniteSolovayKitaevCore

/-!
# Finite-Precision `SU(2)` Dawson–Nielsen, Algebraic `U(2)` Square Root & Barenco 4.3 (`WUP.Foundations.FiniteSolovayKitaevSU2`)

Builds directly on `WUP.Foundations.FiniteSolovayKitaevCore` to provide:
1. **Section 1 — Computable Fixed-Point Dawson–Nielsen Recursion (`fpSynthSU2C`, `fpSynthU2C`):**
   - `skExpBound`, `fpSkDepth` (100% computable depth without `Nat.find`),
   - `fpBaseNetLookupC` and parametric `fpSynthSU2C net k B q_hat` (100% computable),
   - Universal fixed constant `1/512`-net `skBaseNet` extracted once from `sk_su2_synth_mat`
     at `p₀ = 19` (independent of `q, p, U_hat`),
   - Uniform fixed-point `U(2)` synthesis `fpSynthU2C` with `O(p^4)` gates and `O(p^6)` steps.
2. **Section 2 — Fixed-Point Algebraic `U(2)` Square Root (`fpU2SqrtC`) & Barenco 4.3 (`fpBarenco43C`):**
   - Zero-trig `fpU2SqrtC` (`W * W = V`, Lipschitz constant `≤ 2^{18}`),
   - Zero-trig `fpBarenco43C` (`A B C = I`, `A X B X C = V₀` up to `4 · 2^{-B_cut}`, error `≤ 2^{22} · 2^{B_cut} · (δ + 2^{-B})`).
-/

namespace WUP.Foundations

open BigOperators Matrix
open scoped Matrix.Norms.L2Operator

/-! ## Section 1: Computable Fixed-Point Dawson–Nielsen Recursion -/

section FixedPointSU2Synth

/-- Exact commutator perturbation bound on `FQuat`:
    if `fqDist V 1, fqDist W 1 ≤ √ε` and `fqDist V' V, fqDist W' W ≤ ε` with `0 ≤ ε ≤ 1/64`,
    then `fqDist (fqComm V' W') (fqComm V W) ≤ 5 * ε * √ε`. -/
lemma fqComm_perturb_le {V W V' W' : FQuat} {ε : ℝ}
    (hV : fqNormSq V = 1) (hW : fqNormSq W = 1) (hV' : fqNormSq V' = 1) (hW' : fqNormSq W' = 1)
    (hε0 : 0 ≤ ε) (hε_le : ε ≤ 1 / 64)
    (hV1 : fqDist V fqOne ≤ Real.sqrt ε) (hW1 : fqDist W fqOne ≤ Real.sqrt ε)
    (hdV : fqDist V' V ≤ ε) (hdW : fqDist W' W ≤ ε) :
    fqDist (fqComm V' W') (fqComm V W) ≤ 5 * ε * Real.sqrt ε := by
  have hsq_le : Real.sqrt ε ≤ 1 / 8 := by
    calc Real.sqrt ε ≤ Real.sqrt (1 / 64) := Real.sqrt_le_sqrt hε_le
      _ = 1 / 8 := by rw [show (1 / 64 : ℝ) = (1 / 8) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq0 : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε
  have hV'1 : fqDist V' fqOne ≤ Real.sqrt ε + ε := by linarith only [fqDist_triangle V' V fqOne, hdV, hV1]
  have hW'1 : fqDist W' fqOne ≤ Real.sqrt ε + ε := by linarith only [fqDist_triangle W' W fqOne, hdW, hW1]
  let brack : FQuat → FQuat → FQuat := fun A B => fqSub (fqMul A B) (fqMul B A)
  have hcomm_brack : ∀ A B : FQuat, fqNormSq A = 1 → fqNormSq B = 1 →
      fqSub (fqComm A B) fqOne = fqMul (brack A B) (fqMul (fqConj A) (fqConj B)) := fun A B hA hB => by
    dsimp only [fqComm, brack]
    rw [fqSub_mul]; congr 1
    rw [fqMul_assoc, ← fqMul_assoc A (fqConj A), fqMul_conj hA, fqOne_mul, fqMul_conj hB]
  have hdiff_eq : fqSub (fqComm V' W') (fqComm V W) =
      fqAdd (fqMul (fqSub (brack V' W') (brack V W)) (fqMul (fqConj V) (fqConj W)))
            (fqMul (brack V' W') (fqSub (fqMul (fqConj V') (fqConj W')) (fqMul (fqConj V) (fqConj W)))) := by
    have h1 : fqSub (fqComm V' W') (fqComm V W) =
        fqSub (fqSub (fqComm V' W') fqOne) (fqSub (fqComm V W) fqOne) := by
      ext <;> dsimp only [fqSub, fqOne] <;> ring
    rw [h1, hcomm_brack V' W' hV' hW', hcomm_brack V W hV hW]
    ext <;> dsimp only [fqAdd, fqSub, fqMul] <;> ring
  have hbrack_diff : fqSub (brack V' W') (brack V W) =
      fqSub (fqAdd (fqMul (fqSub V' V) (fqSub W fqOne)) (fqMul (fqSub V' fqOne) (fqSub W' W)))
            (fqAdd (fqMul (fqSub W' W) (fqSub V fqOne)) (fqMul (fqSub W' fqOne) (fqSub V' V))) := by
    ext <;> dsimp only [brack, fqSub, fqAdd, fqMul, fqOne] <;> ring
  have hterm1_norm : fqNorm (fqSub (brack V' W') (brack V W)) ≤ 4 * ε * Real.sqrt ε + 2 * ε ^ 2 := by
    rw [hbrack_diff]
    calc fqNorm _ ≤ fqNorm (fqAdd (fqMul (fqSub V' V) (fqSub W fqOne)) (fqMul (fqSub V' fqOne) (fqSub W' W))) +
          fqNorm (fqAdd (fqMul (fqSub W' W) (fqSub V fqOne)) (fqMul (fqSub W' fqOne) (fqSub V' V))) := fqNorm_sub_le _ _
      _ ≤ (fqNorm (fqMul (fqSub V' V) (fqSub W fqOne)) + fqNorm (fqMul (fqSub V' fqOne) (fqSub W' W))) +
          (fqNorm (fqMul (fqSub W' W) (fqSub V fqOne)) + fqNorm (fqMul (fqSub W' fqOne) (fqSub V' V))) :=
            add_le_add (fqNorm_add_le _ _) (fqNorm_add_le _ _)
      _ = (fqDist V' V * fqDist W fqOne + fqDist V' fqOne * fqDist W' W) +
          (fqDist W' W * fqDist V fqOne + fqDist W' fqOne * fqDist V' V) := by
            simp only [fqNorm_mul]; rfl
      _ ≤ (ε * Real.sqrt ε + (Real.sqrt ε + ε) * ε) + (ε * Real.sqrt ε + (Real.sqrt ε + ε) * ε) := by
            have h1 := mul_le_mul hdV hW1 (fqDist_nonneg _ _) hε0
            have h2 := mul_le_mul hV'1 hdW (fqDist_nonneg _ _) (by linarith only [hsq0, hε0])
            have h3 := mul_le_mul hdW hV1 (fqDist_nonneg _ _) hε0
            have h4 := mul_le_mul hW'1 hdV (fqDist_nonneg _ _) (by linarith only [hsq0, hε0])
            linarith only [h1, h2, h3, h4]
      _ = 4 * ε * Real.sqrt ε + 2 * ε ^ 2 := by ring
  have hbrack'_eq : brack V' W' =
      fqSub (fqMul (fqSub V' fqOne) (fqSub W' fqOne)) (fqMul (fqSub W' fqOne) (fqSub V' fqOne)) := by
    ext <;> dsimp only [brack, fqSub, fqMul, fqOne] <;> ring
  have hbrack'_norm : fqNorm (brack V' W') ≤ 2 * (Real.sqrt ε + ε) ^ 2 := by
    rw [hbrack'_eq]
    calc fqNorm _ ≤ fqNorm (fqMul (fqSub V' fqOne) (fqSub W' fqOne)) + fqNorm (fqMul (fqSub W' fqOne) (fqSub V' fqOne)) :=
            fqNorm_sub_le _ _
      _ = fqDist V' fqOne * fqDist W' fqOne + fqDist W' fqOne * fqDist V' fqOne := by
            simp only [fqNorm_mul]; rfl
      _ ≤ (Real.sqrt ε + ε) * (Real.sqrt ε + ε) + (Real.sqrt ε + ε) * (Real.sqrt ε + ε) := by
            have h1 := mul_le_mul hV'1 hW'1 (fqDist_nonneg _ _) (by linarith only [hsq0, hε0])
            have h2 := mul_le_mul hW'1 hV'1 (fqDist_nonneg _ _) (by linarith only [hsq0, hε0])
            linarith only [h1, h2]
      _ = 2 * (Real.sqrt ε + ε) ^ 2 := by ring
  have hconj_diff : fqDist (fqMul (fqConj V') (fqConj W')) (fqMul (fqConj V) (fqConj W)) ≤ 2 * ε := by
    have h1 := fqDist_mul_le_general (fqConj V) (fqConj V') (fqConj W) (fqConj W')
    rw [fqNorm_of_sq_one (by rw [fqNormSq_conj]; exact hV'),
        fqNorm_of_sq_one (by rw [fqNormSq_conj]; exact hW), one_mul, one_mul,
        fqDist_conj, fqDist_conj] at h1
    linarith only [h1, hdV, hdW]
  have hVW_norm : fqNorm (fqMul (fqConj V) (fqConj W)) = 1 :=
    fqNorm_of_sq_one (by rw [fqNormSq_mul, fqNormSq_conj, fqNormSq_conj, hV, hW, mul_one])
  calc fqDist (fqComm V' W') (fqComm V W)
      = fqNorm (fqSub (fqComm V' W') (fqComm V W)) := rfl
    _ ≤ fqNorm (fqMul (fqSub (brack V' W') (brack V W)) (fqMul (fqConj V) (fqConj W))) +
        fqNorm (fqMul (brack V' W') (fqSub (fqMul (fqConj V') (fqConj W')) (fqMul (fqConj V) (fqConj W)))) := by
          rw [hdiff_eq]; exact fqNorm_add_le _ _
    _ = fqNorm (fqSub (brack V' W') (brack V W)) * 1 +
        fqNorm (brack V' W') * fqDist (fqMul (fqConj V') (fqConj W')) (fqMul (fqConj V) (fqConj W)) := by
          rw [fqNorm_mul, hVW_norm, fqNorm_mul]; rfl
    _ ≤ (4 * ε * Real.sqrt ε + 2 * ε ^ 2) + 2 * (Real.sqrt ε + ε) ^ 2 * (2 * ε) := by
          have h2 := mul_le_mul hbrack'_norm hconj_diff (fqDist_nonneg _ _) (by positivity)
          linarith only [hterm1_norm, h2]
    _ ≤ 5 * ε * Real.sqrt ε := by
          have hsq2 : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε0
          nlinarith only [hsq_le, hsq0, hε0, hε_le, hsq2]

/-- Computable integer upper bound on `(3 / 2) ^ k`: satisfies `(3/2)^k ≤ skExpBound k ≤ 2 * (3/2)^k - 1`. -/
def skExpBound : ℕ → ℕ
  | 0 => 1
  | k + 1 => (3 * skExpBound k + 1) / 2

lemma skExpBound_ge (k : ℕ) : (3 / 2 : ℝ) ^ k ≤ (skExpBound k : ℝ) := by
  induction k with
  | zero => simp [skExpBound]
  | succ k ih =>
    dsimp only [skExpBound]
    have hnat : 3 * skExpBound k ≤ 2 * ((3 * skExpBound k + 1) / 2) := by omega
    have hr : (3 : ℝ) * (skExpBound k : ℝ) ≤ 2 * (((3 * skExpBound k + 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [pow_succ]; linarith only [ih, hr]

lemma skExpBound_le (k : ℕ) : (skExpBound k : ℝ) + 1 ≤ 2 * (3 / 2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num [skExpBound]
  | succ k ih =>
    dsimp only [skExpBound]
    have hnat : 2 * ((3 * skExpBound k + 1) / 2) ≤ 3 * skExpBound k + 1 := by omega
    have hr : 2 * (((3 * skExpBound k + 1) / 2 : ℕ) : ℝ) ≤ 3 * (skExpBound k : ℝ) + 1 := by
      exact_mod_cast hnat
    rw [pow_succ]; linarith only [ih, hr]

lemma skExpBound_pos (k : ℕ) : 1 ≤ skExpBound k := by
  induction k with
  | zero => simp [skExpBound]
  | succ k ih => dsimp only [skExpBound]; omega

/-- Computable Solovay–Kitaev recursion depth `k ≤ 2 * p` with `2 * p ≤ skExpBound k`. -/
def fpSkDepthAux (target : ℕ) : ℕ → ℕ → ℕ
  | 0, k => k
  | fuel + 1, k => if target ≤ skExpBound k then k else fpSkDepthAux target fuel (k + 1)

def fpSkDepth (p : ℕ) : ℕ := fpSkDepthAux (2 * p) (2 * p + 2) 0

private lemma fpSkDepthAux_spec (target : ℕ) :
    ∀ (fuel k : ℕ), target ≤ skExpBound (k + fuel) →
      target ≤ skExpBound (fpSkDepthAux target fuel k) ∧
      fpSkDepthAux target fuel k ≤ k + fuel ∧
      (∀ m, k ≤ m → m < fpSkDepthAux target fuel k → skExpBound m < target) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k h
    simp only [fpSkDepthAux, add_zero] at h ⊢
    exact ⟨h, le_rfl, fun m h1 h2 => by omega⟩
  | succ fuel ih =>
    intro k h
    dsimp only [fpSkDepthAux]
    split_ifs with hle
    · exact ⟨hle, by omega, fun m h1 h2 => by omega⟩
    · have h' : target ≤ skExpBound ((k + 1) + fuel) := by
        rwa [show k + 1 + fuel = k + (fuel + 1) by omega]
      obtain ⟨h1, h2, h3⟩ := ih (k + 1) h'
      refine ⟨h1, by omega, fun m hm1 hm2 => ?_⟩
      by_cases hmk : m = k
      · subst hmk; omega
      · exact h3 m (by omega) hm2

lemma fpSkDepth_ge (p : ℕ) : (p : ℝ) ≤ (3 / 2 : ℝ) ^ (fpSkDepth p) := by
  have h2p : 2 * p ≤ skExpBound (0 + (2 * p + 2)) := by
    have hpow : (2 * p : ℝ) ≤ (3 / 2 : ℝ) ^ (2 * p + 2) := by
      have h1 : (p : ℝ) ≤ (2 : ℝ) ^ p := by exact_mod_cast (Nat.lt_two_pow_self (n := p)).le
      have h2 : (2 : ℝ) ^ p ≤ ((3 / 2 : ℝ) ^ 2) ^ p := pow_le_pow_left₀ (by norm_num) (by norm_num) p
      rw [← pow_mul] at h2
      have h3 : (3 / 2 : ℝ) ^ (2 * p + 2) = (9 / 4 : ℝ) * (3 / 2 : ℝ) ^ (2 * p) := by
        rw [pow_add]; norm_num; ring
      have hnn : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ (2 * p) := by positivity
      linarith only [h1, h2, h3, hnn]
    have hle := hpow.trans (skExpBound_ge (2 * p + 2))
    have : ((2 * p : ℕ) : ℝ) ≤ (skExpBound (2 * p + 2) : ℝ) := by push_cast; exact hle
    rw [zero_add]; exact_mod_cast this
  have hspec := (fpSkDepthAux_spec (2 * p) (2 * p + 2) 0 h2p).1
  have hr : (2 * p : ℝ) ≤ (skExpBound (fpSkDepth p) : ℝ) := by exact_mod_cast hspec
  have hub := skExpBound_le (fpSkDepth p)
  linarith only [hr, hub]

lemma fpSkDepth_le_two_p (p : ℕ) : fpSkDepth p ≤ 2 * p + 2 := by
  have h2p : 2 * p ≤ skExpBound (0 + (2 * p + 2)) := by
    have hpow : (2 * p : ℝ) ≤ (3 / 2 : ℝ) ^ (2 * p + 2) := by
      have h1 : (p : ℝ) ≤ (2 : ℝ) ^ p := by exact_mod_cast (Nat.lt_two_pow_self (n := p)).le
      have h2 : (2 : ℝ) ^ p ≤ ((3 / 2 : ℝ) ^ 2) ^ p := pow_le_pow_left₀ (by norm_num) (by norm_num) p
      rw [← pow_mul] at h2
      have h3 : (3 / 2 : ℝ) ^ (2 * p + 2) = (9 / 4 : ℝ) * (3 / 2 : ℝ) ^ (2 * p) := by
        rw [pow_add]; norm_num; ring
      have hnn : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ (2 * p) := by positivity
      linarith only [h1, h2, h3, hnn]
    have hle := hpow.trans (skExpBound_ge (2 * p + 2))
    have : ((2 * p : ℕ) : ℝ) ≤ (skExpBound (2 * p + 2) : ℝ) := by push_cast; exact hle
    rw [zero_add]; exact_mod_cast this
  have hspec := (fpSkDepthAux_spec (2 * p) (2 * p + 2) 0 h2p).2.1
  dsimp only [fpSkDepth]; omega

lemma three_halves_pow_fpSkDepth_le {p : ℕ} (hp : 1 ≤ p) :
    (3 / 2 : ℝ) ^ (fpSkDepth p) ≤ 3 * (p : ℝ) := by
  have h2p : 2 * p ≤ skExpBound (0 + (2 * p + 2)) := by
    have hpow : (2 * p : ℝ) ≤ (3 / 2 : ℝ) ^ (2 * p + 2) := by
      have h1 : (p : ℝ) ≤ (2 : ℝ) ^ p := by exact_mod_cast (Nat.lt_two_pow_self (n := p)).le
      have h2 : (2 : ℝ) ^ p ≤ ((3 / 2 : ℝ) ^ 2) ^ p := pow_le_pow_left₀ (by norm_num) (by norm_num) p
      rw [← pow_mul] at h2
      have h3 : (3 / 2 : ℝ) ^ (2 * p + 2) = (9 / 4 : ℝ) * (3 / 2 : ℝ) ^ (2 * p) := by
        rw [pow_add]; norm_num; ring
      have hnn : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ (2 * p) := by positivity
      linarith only [h1, h2, h3, hnn]
    have hle := hpow.trans (skExpBound_ge (2 * p + 2))
    have : ((2 * p : ℕ) : ℝ) ≤ (skExpBound (2 * p + 2) : ℝ) := by push_cast; exact hle
    rw [zero_add]; exact_mod_cast this
  have hmin := (fpSkDepthAux_spec (2 * p) (2 * p + 2) 0 h2p).2.2
  cases hk : fpSkDepth p with
  | zero =>
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    simp only [pow_zero]; linarith only [hp1]
  | succ m =>
    have hlt_n : skExpBound m < 2 * p := hmin m (Nat.zero_le m) (by dsimp only [fpSkDepth] at hk; omega)
    have hlt_r : (skExpBound m : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast hlt_n.le
    have hge := skExpBound_ge m
    rw [pow_succ]; linarith only [hge, hlt_r]

lemma five_pow_fpSkDepth_le {p : ℕ} (hp : 1 ≤ p) :
    5 ^ fpSkDepth p ≤ 81 * p ^ 4 := by
  have h5_le : ∀ m : ℕ, (5 : ℝ) ^ m ≤ ((3 / 2 : ℝ) ^ m) ^ 4 := fun m => by
    rw [← pow_mul, mul_comm m 4, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) m
  have h3 := three_halves_pow_fpSkDepth_le hp
  have hreal : ((5 ^ fpSkDepth p : ℕ) : ℝ) ≤ ((81 * p ^ 4 : ℕ) : ℝ) := by
    push_cast
    calc (5 : ℝ) ^ fpSkDepth p ≤ ((3 / 2 : ℝ) ^ fpSkDepth p) ^ 4 := h5_le _
      _ ≤ (3 * (p : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) h3 4
      _ = 81 * (p : ℝ) ^ 4 := by ring
  exact_mod_cast hreal

/-- Fixed-point early-exit squared-distance threshold `2^{-(4 * skExpBound (k + 1) + 16)}` at scale `2^B`. -/
def fpEarlyExitThr (k B : ℕ) : ℤ :=
  let shift := 4 * skExpBound (k + 1) + 16
  if shift ≤ B then (2 : ℤ) ^ (B - shift) else 0

lemma dyadic_fpEarlyExitThr {k B : ℕ} (hB : 4 * skExpBound (k + 1) + 16 ≤ B) :
    dyadic B (fpEarlyExitThr k B) = (2 : ℝ) ^ (-((4 * skExpBound (k + 1) + 16 : ℕ) : ℝ)) := by
  simp only [fpEarlyExitThr, hB, ↓reduceIte, dyadic]
  push_cast
  rw [← Real.rpow_natCast (2 : ℝ) (B - (4 * skExpBound (k + 1) + 16)),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  have hsub : ((B - (4 * skExpBound (k + 1) + 16) : ℕ) : ℝ) =
      (B : ℝ) - ((4 * skExpBound (k + 1) + 16 : ℕ) : ℝ) := Nat.cast_sub hB
  push_cast at hsub
  linarith only [hsub]

/-- Max word length in a finite net `net : List (List (CliffordTGate 1))`. -/
def netMaxLen : List (List (CliffordTGate 1)) → ℕ
  | [] => 1
  | w :: ws => max w.length (netMaxLen ws)

lemma netMaxLen_pos (net : List (List (CliffordTGate 1))) : 1 ≤ netMaxLen net := by
  induction net with
  | nil => simp [netMaxLen]
  | cons w ws ih => simp only [netMaxLen]; omega

lemma length_le_netMaxLen {net : List (List (CliffordTGate 1))} {w : List (CliffordTGate 1)}
    (hw : w ∈ net) : w.length ≤ netMaxLen net := by
  induction net with
  | nil => simp at hw
  | cons u us ih =>
    simp only [netMaxLen]
    rcases List.mem_cons.mp hw with rfl | hmem
    · exact le_max_left _ _
    · exact (ih hmem).trans (le_max_right _ _)

/-- Step-counted linear scan over a finite base net, testing both `+q_w` and `-q_w`
    and returning the minimum-distance word and its fixed-point quaternion. -/
def fpBaseNetLookupAuxC (B : ℕ) (q_hat : FPQ) :
    List (CliffordTGate 1) → FPQ → ℤ → List (List (CliffordTGate 1)) →
    SynthComp (List (CliffordTGate 1) × FPQ)
  | bestW, bestQ, _, [] => SynthComp.pure (bestW, bestQ)
  | bestW, bestQ, bestD, w :: rest =>
      (fpEval1QWordC B w).bind fun qw =>
      (fpqNegC B qw).bind fun qwn =>
      (fpqDistSqC B q_hat qw).bind fun dp =>
      (fpqDistSqC B q_hat qwn).bind fun dn =>
      (fpCmpLeC B dp dn).bind fun hpos =>
      let candQ := if hpos then qw else qwn
      let candD := if hpos then dp else dn
      (fpCmpLeC B candD bestD).bind fun hbetter =>
      if hbetter then
        fpBaseNetLookupAuxC B q_hat w candQ candD rest
      else
        fpBaseNetLookupAuxC B q_hat bestW bestQ bestD rest

/-- Step-counted base-net lookup returning `(w, q_w_hat)` nearest to `q_hat`. -/
def fpBaseNetLookupC (net : List (List (CliffordTGate 1))) (B : ℕ) (q_hat : FPQ) :
    SynthComp (List (CliffordTGate 1) × FPQ) :=
  (fpqDistSqC B q_hat (fpQOne B)).bind fun d0 =>
  fpBaseNetLookupAuxC B q_hat [] (fpQOne B) d0 net

/-- **100% Computable Step-Counted Fixed-Point Dawson–Nielsen `SU(2)` Recursion**
    (parametric in any finite net `net`). Takes ONLY `(net, k, B, q_hat)` — NEVER `U`! -/
def fpSynthSU2C (net : List (List (CliffordTGate 1))) :
    ℕ → ℕ → FPQ → SynthComp (List (CliffordTGate 1) × FPQ)
  | 0, B, q_hat => fpBaseNetLookupC net B q_hat
  | k + 1, B, q_hat =>
      (fpSynthSU2C net k B q_hat).bind fun res0 =>
      let w0 := res0.1
      let q0_hat := res0.2
      (fpqConjC B q0_hat).bind fun q0c =>
      (fpqMulC B q_hat q0c).bind fun delta_hat =>
      (fpqDistSqC B delta_hat (fpQOne B)).bind fun dSq =>
      (fpCmpLeC B dSq (fpEarlyExitThr k B)).bind fun hexit =>
      if hexit then
        SynthComp.pure (w0, q0_hat)
      else
        (fpGroupCommutatorC B delta_hat).bind fun vw =>
        (fpSynthSU2C net k B vw.1).bind fun resV =>
        (fpSynthSU2C net k B vw.2).bind fun resW =>
        (fpWordInv1QC resV.1).bind fun wVi =>
        (fpWordInv1QC resW.1).bind fun wWi =>
        (fpAppendC resV.1 resW.1).bind fun w1 =>
        (fpAppendC w1 wVi).bind fun w2 =>
        (fpAppendC w2 wWi).bind fun w3 =>
        (fpAppendC w3 w0).bind fun wAll =>
        (fpqCommC B resV.2 resW.2).bind fun qC =>
        (fpqMulC B qC q0_hat).bind fun qNew =>
        SynthComp.pure (wAll, qNew)

/-! ### Length & Step-Count Bounds for `fpBaseNetLookupC` and `fpSynthSU2C` -/

private lemma fpBaseNetLookupAuxC_len_steps (B : ℕ) (q_hat : FPQ) (Lmax : ℕ)
    (bestW : List (CliffordTGate 1)) (bestQ : FPQ) (bestD : ℤ)
    (hbest : bestW.length ≤ Lmax) :
    ∀ (rest : List (List (CliffordTGate 1))),
      (∀ w ∈ rest, w.length ≤ Lmax) →
      (fpBaseNetLookupAuxC B q_hat bestW bestQ bestD rest).val.1.length ≤ Lmax ∧
      (fpBaseNetLookupAuxC B q_hat bestW bestQ bestD rest).steps ≤
        rest.length * (900 * Lmax + 400) * (B + 16) ^ 2 := by
  intro rest
  induction rest generalizing bestW bestQ bestD with
  | nil => intro _; simp [fpBaseNetLookupAuxC, hbest]
  | cons w ws ih =>
    intro hmem
    have hw : w.length ≤ Lmax := hmem w (List.mem_cons_self ..)
    have hws : ∀ u ∈ ws, u.length ≤ Lmax := fun u hu => hmem u (List.mem_cons_of_mem w hu)
    unfold fpBaseNetLookupAuxC
    simp only [SynthComp.bind_val, SynthComp.bind_steps, List.length_cons]
    have heval := fpEval1QWordC_steps B w
    have hstep_w : (fpEval1QWordC B w).steps ≤ 900 * Lmax * (B + 16) ^ 2 := by
      have : 900 * w.length ≤ 900 * Lmax := Nat.mul_le_mul_left 900 hw
      exact heval.trans (Nat.mul_le_mul_right _ this)
    have h_cmp : ∀ a b : ℤ, (fpCmpLeC B a b).steps = 8 * (B + 16) := fun _ _ => rfl
    have h_other : (fpqNegC B (fpEval1QWordC B w).val).steps +
        (fpqDistSqC B q_hat (fpEval1QWordC B w).val).steps +
        (fpqDistSqC B q_hat (fpqNegC B (fpEval1QWordC B w).val).val).steps ≤ 350 * (B + 16) ^ 2 := by
      simp only [fpqNegC, fpqDistSqC, fpqSubC, fpqNormSqC, fpNegC, fpSubC, fpMulC, fpAddC,
        SynthComp.bind_steps, SynthComp.pure_steps]
      nlinarith only
    have hB16 : 1 ≤ B + 16 := by omega
    split_ifs
    · obtain ⟨hlen, hst⟩ := ih w _ _ hw hws
      refine ⟨hlen, ?_⟩; simp only [h_cmp]; nlinarith only [hstep_w, h_other, hst, hB16]
    · obtain ⟨hlen, hst⟩ := ih bestW bestQ bestD hbest hws
      refine ⟨hlen, ?_⟩; simp only [h_cmp]; nlinarith only [hstep_w, h_other, hst, hB16]
    · obtain ⟨hlen, hst⟩ := ih w _ _ hw hws
      refine ⟨hlen, ?_⟩; simp only [h_cmp]; nlinarith only [hstep_w, h_other, hst, hB16]
    · obtain ⟨hlen, hst⟩ := ih bestW bestQ bestD hbest hws
      refine ⟨hlen, ?_⟩; simp only [h_cmp]; nlinarith only [hstep_w, h_other, hst, hB16]

lemma fpBaseNetLookupC_len_steps (net : List (List (CliffordTGate 1))) (B : ℕ) (q_hat : FPQ) :
    (fpBaseNetLookupC net B q_hat).val.1.length ≤ netMaxLen net ∧
    (fpBaseNetLookupC net B q_hat).steps ≤
      (net.length + 1) * (900 * netMaxLen net + 400) * (B + 16) ^ 2 ∧
    1 ≤ (fpBaseNetLookupC net B q_hat).steps := by
  have h0 := fpBaseNetLookupAuxC_len_steps B q_hat (netMaxLen net) [] (fpQOne B)
    (fpqDistSqC B q_hat (fpQOne B)).val (Nat.zero_le _) net (fun w hw => length_le_netMaxLen hw)
  have hd0_steps : (fpqDistSqC B q_hat (fpQOne B)).steps ≤ 400 * (B + 16) ^ 2 := by
    simp only [fpqDistSqC, fpqSubC, fpqNormSqC, fpSubC, fpMulC, fpAddC, SynthComp.bind_steps,
      SynthComp.pure_steps]; nlinarith only
  have hd0_pos : 1 ≤ (fpqDistSqC B q_hat (fpQOne B)).steps := by
    simp only [fpqDistSqC, fpqSubC, fpqNormSqC, fpSubC, fpMulC, fpAddC, SynthComp.bind_steps,
      SynthComp.pure_steps]; nlinarith only
  refine ⟨h0.1, ?_, ?_⟩
  · simp only [fpBaseNetLookupC, SynthComp.bind_steps]
    nlinarith only [h0.2, hd0_steps]
  · simp only [fpBaseNetLookupC, SynthComp.bind_steps]; omega

lemma fpSynthSU2C_len_steps (net : List (List (CliffordTGate 1))) (k B : ℕ) (q_hat : FPQ) :
    (fpSynthSU2C net k B q_hat).val.1.length ≤ 5 ^ k * netMaxLen net ∧
    (fpSynthSU2C net k B q_hat).steps ≤
      5 ^ k * (((net.length + 1) * (900 * netMaxLen net + 400) + 12000) * (B + 16) ^ 2 +
        20 * (netMaxLen net + 1)) ∧
    1 ≤ (fpSynthSU2C net k B q_hat).steps := by
  induction k generalizing q_hat with
  | zero =>
    obtain ⟨hl, hs, hp⟩ := fpBaseNetLookupC_len_steps net B q_hat
    simp only [fpSynthSU2C, pow_zero, one_mul]
    refine ⟨hl, ?_, hp⟩
    nlinarith only [hs]
  | succ k ih =>
    unfold fpSynthSU2C
    simp only [SynthComp.bind_val, SynthComp.bind_steps]
    obtain ⟨hl0, hs0, hp0⟩ := ih q_hat
    split_ifs with hexit
    · refine ⟨hl0.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))), ?_, ?_⟩
      · have hB16 : 1 ≤ B + 16 := by omega
        have hpre : (fpqConjC B (fpSynthSU2C net k B q_hat).val.2).steps +
            (fpqMulC B q_hat (fpqConjC B (fpSynthSU2C net k B q_hat).val.2).val).steps +
            (fpqDistSqC B (fpqMulC B q_hat (fpqConjC B (fpSynthSU2C net k B q_hat).val.2).val).val (fpQOne B)).steps +
            (fpCmpLeC B (fpqDistSqC B (fpqMulC B q_hat (fpqConjC B (fpSynthSU2C net k B q_hat).val.2).val).val (fpQOne B)).val
              (fpEarlyExitThr k B)).steps ≤ 1200 * (B + 16) ^ 2 := by
          have hm := fpqMulC_steps B q_hat (fpqConjC B (fpSynthSU2C net k B q_hat).val.2).val
          have hc : (fpqConjC B (fpSynthSU2C net k B q_hat).val.2).steps = 12 * (B + 16) := by
            simp only [fpqConjC, fpNegC, SynthComp.bind_steps, SynthComp.pure_steps]; ring
          have hd : (fpqDistSqC B (fpqMulC B q_hat (fpqConjC B (fpSynthSU2C net k B q_hat).val.2).val).val (fpQOne B)).steps ≤
              200 * (B + 16) ^ 2 := by
            simp only [fpqDistSqC, fpqSubC, fpqNormSqC, fpSubC, fpMulC, fpAddC, SynthComp.bind_steps,
              SynthComp.pure_steps]; nlinarith only
          have hcmp : (fpCmpLeC B (fpqDistSqC B (fpqMulC B q_hat (fpqConjC B (fpSynthSU2C net k B q_hat).val.2).val).val (fpQOne B)).val
              (fpEarlyExitThr k B)).steps = 8 * (B + 16) := rfl
          nlinarith only [hm, hc, hd, hcmp, hB16]
        have hpow : 5 ^ (k + 1) = 5 * 5 ^ k := pow_succ' 5 k
        have h5k : 1 ≤ 5 ^ k := Nat.one_le_pow k 5 (by norm_num)
        simp only [SynthComp.pure_steps, add_zero]
        set C := ((net.length + 1) * (900 * netMaxLen net + 400) + 12000) * (B + 16) ^ 2 +
          20 * (netMaxLen net + 1)
        have hpre_le : 1200 * (B + 16) ^ 2 ≤ 5 ^ k * C := by
          have h1 : 1200 * (B + 16) ^ 2 ≤ C := by
            dsimp only [C]
            refine Nat.le_trans ?_ (Nat.le_add_right _ _)
            exact Nat.mul_le_mul_right _ (by omega)
          exact h1.trans (Nat.le_mul_of_pos_left C (by omega))
        rw [hpow]
        have htot : (fpSynthSU2C net k B q_hat).steps +
            ((fpqConjC B (fpSynthSU2C net k B q_hat).val.2).steps +
              ((fpqMulC B q_hat (fpqConjC B (fpSynthSU2C net k B q_hat).val.2).val).steps +
                ((fpqDistSqC B (fpqMulC B q_hat (fpqConjC B (fpSynthSU2C net k B q_hat).val.2).val).val (fpQOne B)).steps +
                  (fpCmpLeC B (fpqDistSqC B (fpqMulC B q_hat (fpqConjC B (fpSynthSU2C net k B q_hat).val.2).val).val (fpQOne B)).val
                    (fpEarlyExitThr k B)).steps))) ≤ 5 ^ k * C + 5 ^ k * C := by
          omega
        nlinarith only [htot]
      · omega
    · set res0 := (fpSynthSU2C net k B q_hat).val
      set vw := (fpGroupCommutatorC B (fpqMulC B q_hat (fpqConjC B res0.2).val).val).val
      obtain ⟨hlV, hsV, _⟩ := ih vw.1
      obtain ⟨hlW, hsW, _⟩ := ih vw.2
      have hpow : 5 ^ (k + 1) = 5 * 5 ^ k := pow_succ' 5 k
      have h5k : 1 ≤ 5 ^ k := Nat.one_le_pow k 5 (by norm_num)
      have hB16 : 1 ≤ B + 16 := by omega
      refine ⟨?_, ?_, by omega⟩
      · simp only [fpAppendC, fpWordInv1QC, SynthComp.bind_val, SynthComp.pure_val,
          List.length_append, fpWordInv1Q_length]
        change (fpSynthSU2C net k B vw.1).val.1.length + (fpSynthSU2C net k B vw.2).val.1.length +
          (fpSynthSU2C net k B vw.1).val.1.length + (fpSynthSU2C net k B vw.2).val.1.length +
          res0.1.length ≤ 5 ^ (k + 1) * netMaxLen net
        rw [hpow]; nlinarith only [hl0, hlV, hlW]
      · have hgc := fpGroupCommutatorC_steps B (fpqMulC B q_hat (fpqConjC B res0.2).val).val
        have hm1 := fpqMulC_steps B q_hat (fpqConjC B res0.2).val
        have hc2 := fpqCommC_steps B (fpSynthSU2C net k B vw.1).val.2 (fpSynthSU2C net k B vw.2).val.2
        have hm3 := fpqMulC_steps B (fpqCommC B (fpSynthSU2C net k B vw.1).val.2 (fpSynthSU2C net k B vw.2).val.2).val res0.2
        have hcj : (fpqConjC B res0.2).steps = 12 * (B + 16) := by
          simp only [fpqConjC, fpNegC, SynthComp.bind_steps, SynthComp.pure_steps]; ring
        have hdsq : (fpqDistSqC B (fpqMulC B q_hat (fpqConjC B res0.2).val).val (fpQOne B)).steps ≤
            200 * (B + 16) ^ 2 := by
          simp only [fpqDistSqC, fpqSubC, fpqNormSqC, fpSubC, fpMulC, fpAddC, SynthComp.bind_steps,
            SynthComp.pure_steps]; nlinarith only
        have hcmp : (fpCmpLeC B (fpqDistSqC B (fpqMulC B q_hat (fpqConjC B res0.2).val).val (fpQOne B)).val
            (fpEarlyExitThr k B)).steps = 8 * (B + 16) := rfl
        have hpre : (fpqConjC B res0.2).steps + (fpqMulC B q_hat (fpqConjC B res0.2).val).steps +
            (fpqDistSqC B (fpqMulC B q_hat (fpqConjC B res0.2).val).val (fpQOne B)).steps +
            (fpCmpLeC B (fpqDistSqC B (fpqMulC B q_hat (fpqConjC B res0.2).val).val (fpQOne B)).val (fpEarlyExitThr k B)).steps +
            (fpGroupCommutatorC B (fpqMulC B q_hat (fpqConjC B res0.2).val).val).steps +
            (fpqCommC B (fpSynthSU2C net k B vw.1).val.2 (fpSynthSU2C net k B vw.2).val.2).steps +
            (fpqMulC B (fpqCommC B (fpSynthSU2C net k B vw.1).val.2 (fpSynthSU2C net k B vw.2).val.2).val res0.2).steps ≤
            12000 * (B + 16) ^ 2 := by
          nlinarith only [hgc, hm1, hc2, hm3, hcj, hdsq, hcmp, hB16]
        set wV := (fpSynthSU2C net k B vw.1).val.1
        set wW := (fpSynthSU2C net k B vw.2).val.1
        set wVi := (fpWordInv1QC wV).val
        set wWi := (fpWordInv1QC wW).val
        set w1 := (fpAppendC wV wW).val
        set w2 := (fpAppendC w1 wVi).val
        set w3 := (fpAppendC w2 wWi).val
        have hw_steps : (fpWordInv1QC wV).steps +
            (fpWordInv1QC wW).steps +
            (fpAppendC wV wW).steps +
            (fpAppendC w1 wVi).steps +
            (fpAppendC w2 wWi).steps +
            (fpAppendC w3 res0.1).steps ≤
            5 ^ k * (20 * (netMaxLen net + 1)) := by
          simp only [w1, w2, w3, wVi, wWi, fpWordInv1QC, fpAppendC, List.length_append, fpWordInv1Q_length]
          nlinarith only [hl0, hlV, hlW, h5k]
        rw [hpow, mul_assoc]
        simp only [SynthComp.bind_steps, SynthComp.pure_steps, add_zero]
        set C := ((net.length + 1) * (900 * netMaxLen net + 400) + 12000) * (B + 16) ^ 2 +
          20 * (netMaxLen net + 1)
        have hpre5 : 12000 * (B + 16) ^ 2 ≤ 5 ^ k * (12000 * (B + 16) ^ 2) :=
          Nat.le_mul_of_pos_left _ h5k
        have hrem : 5 ^ k * (12000 * (B + 16) ^ 2) + 5 ^ k * (20 * (netMaxLen net + 1)) ≤
            5 ^ k * C := by
          rw [← Nat.mul_add]
          exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_add_left 12000 _)) _)
        change (fpSynthSU2C net k B q_hat).steps +
          ((fpqConjC B res0.2).steps +
          ((fpqMulC B q_hat (fpqConjC B res0.2).val).steps +
          ((fpqDistSqC B (fpqMulC B q_hat (fpqConjC B res0.2).val).val (fpQOne B)).steps +
          ((fpCmpLeC B (fpqDistSqC B (fpqMulC B q_hat (fpqConjC B res0.2).val).val (fpQOne B)).val (fpEarlyExitThr k B)).steps +
          ((fpGroupCommutatorC B (fpqMulC B q_hat (fpqConjC B res0.2).val).val).steps +
          ((fpSynthSU2C net k B vw.1).steps +
          ((fpSynthSU2C net k B vw.2).steps +
          ((fpWordInv1QC wV).steps +
          ((fpWordInv1QC wW).steps +
          ((fpAppendC wV wW).steps +
          ((fpAppendC w1 wVi).steps +
          ((fpAppendC w2 wWi).steps +
          ((fpAppendC w3 res0.1).steps +
          ((fpqCommC B (fpSynthSU2C net k B vw.1).val.2 (fpSynthSU2C net k B vw.2).val.2).steps +
           (fpqMulC B (fpqCommC B (fpSynthSU2C net k B vw.1).val.2 (fpSynthSU2C net k B vw.2).val.2).val res0.2).steps)))))))))))))) ≤
          5 * (5 ^ k * C)
        linarith only [hs0, hsV, hsW, hpre, hw_steps, hpre5, hrem]

/-! ### Correctness of `fpBaseNetLookupC` and `fpSynthSU2C` -/

/-- Super-exponential error schedule with `(1/6)` rounding headroom: `skEps' k = (1/36)·2^{-2·(3/2)^k}`. -/
noncomputable def fpSkEps (k : ℕ) : ℝ :=
  (1 / 36 : ℝ) * (2 : ℝ) ^ (-2 * (3 / 2 : ℝ) ^ k)

/-- Geometric-series input-accuracy schedule: `fpSkInTol k = 2^{-200·(3/2)^k}`. -/
noncomputable def fpSkInTol (k : ℕ) : ℝ :=
  (2 : ℝ) ^ (-200 * (3 / 2 : ℝ) ^ k)

lemma fpSkEps_pos (k : ℕ) : 0 < fpSkEps k := by dsimp only [fpSkEps]; positivity
lemma fpSkInTol_pos (k : ℕ) : 0 < fpSkInTol k := by dsimp only [fpSkInTol]; positivity

lemma fpSkEps_zero : fpSkEps 0 = 1 / 144 := by
  dsimp only [fpSkEps]
  rw [pow_zero, mul_one, show (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 by norm_num]; norm_num

lemma fpSkEps_le_64 (k : ℕ) : fpSkEps k ≤ 1 / 64 := by
  dsimp only [fpSkEps]
  have h1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hpow : (2 : ℝ) ^ (-2 * (3 / 2 : ℝ) ^ k) ≤ (2 : ℝ) ^ (-(2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [h1])
  rw [show (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 by norm_num] at hpow
  linarith only [hpow]

lemma fpSkEps_step (k : ℕ) : 5 * fpSkEps k * Real.sqrt (fpSkEps k) = (5 / 6 : ℝ) * fpSkEps (k + 1) := by
  have hsqrt : Real.sqrt (fpSkEps k) = (1 / 6 : ℝ) * (2 : ℝ) ^ (-((3 / 2 : ℝ) ^ k)) := by
    dsimp only [fpSkEps]
    rw [Real.sqrt_mul (by norm_num),
      show (1 / 36 : ℝ) = (1 / 6) ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
    congr 2; ring
  rw [hsqrt]
  dsimp only [fpSkEps]
  have hmul : (2 : ℝ) ^ (-2 * (3 / 2 : ℝ) ^ k) * (2 : ℝ) ^ (-((3 / 2 : ℝ) ^ k)) =
      (2 : ℝ) ^ (-2 * (3 / 2 : ℝ) ^ (k + 1)) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; rw [pow_succ]; ring
  calc 5 * ((1 / 36 : ℝ) * (2 : ℝ) ^ (-2 * (3 / 2 : ℝ) ^ k)) *
        ((1 / 6 : ℝ) * (2 : ℝ) ^ (-((3 / 2 : ℝ) ^ k)))
      = (5 / 6 : ℝ) * ((1 / 36 : ℝ) * ((2 : ℝ) ^ (-2 * (3 / 2 : ℝ) ^ k) * (2 : ℝ) ^ (-((3 / 2 : ℝ) ^ k)))) := by ring
    _ = (5 / 6 : ℝ) * ((1 / 36 : ℝ) * (2 : ℝ) ^ (-2 * (3 / 2 : ℝ) ^ (k + 1))) := by rw [hmul]

lemma fpSkInTol_antitone (k : ℕ) : fpSkInTol (k + 1) ≤ fpSkInTol k := by
  dsimp only [fpSkInTol]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hnn : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ k := by positivity
  rw [pow_succ]; linarith only [hnn]

/-- A finite list `net` is an `S³` `1/512`-net if every unit quaternion is within `1/512`
    of some `w ∈ net` (via `FQRep`). -/
def IsBaseNet512 (net : List (List (CliffordTGate 1))) : Prop :=
  ∀ q : FQuat, fqNormSq q = 1 →
    ∃ w ∈ net, ∃ q_w : FQuat, FQRep w q_w ∧ fqDist q_w q ≤ 1 / 512

private lemma fpBaseNetLookupAuxC_spec {B : ℕ} (hB : (2 : ℝ) ^ (-(B : ℝ)) ≤ 1 / 64)
    {Lmax : ℕ} (hsmall : 64 * (Lmax : ℝ) * (2 : ℝ) ^ (-(B : ℝ)) ≤ 1 / 2048)
    (q_hat : FPQ) (bestW : List (CliffordTGate 1)) (bestQ : FPQ) (bestD : ℤ)
    (hbest_d : bestD = (fpqDistSqC B q_hat bestQ).val)
    (hbest_rep : ∃ qb : FQuat, FQRep bestW qb ∧
      fqDist (decodeFPQ B bestQ) qb ≤ 64 * (Lmax : ℝ) * (2 : ℝ) ^ (-(B : ℝ)))
    (rest : List (List (CliffordTGate 1))) (hrest_len : ∀ w ∈ rest, w.length ≤ Lmax) :
    let res := (fpBaseNetLookupAuxC B q_hat bestW bestQ bestD rest).val
    (∃ qr : FQuat, FQRep res.1 qr ∧
      fqDist (decodeFPQ B res.2) qr ≤ 64 * (Lmax : ℝ) * (2 : ℝ) ^ (-(B : ℝ))) ∧
    (fpqDistSqC B q_hat res.2).val ≤ bestD ∧
    (∀ w ∈ rest,
      (fpqDistSqC B q_hat res.2).val ≤ (fpqDistSqC B q_hat (fpEval1QWordC B w).val).val ∧
      (fpqDistSqC B q_hat res.2).val ≤ (fpqDistSqC B q_hat (fpqNegC B (fpEval1QWordC B w).val).val).val) := by
  induction rest generalizing bestW bestQ bestD with
  | nil =>
    exact ⟨hbest_rep, le_of_eq hbest_d.symm, fun w hw => by simp at hw⟩
  | cons w ws ih =>
    have hw_len : w.length ≤ Lmax := hrest_len w (List.mem_cons_self ..)
    have hws_len : ∀ u ∈ ws, u.length ≤ Lmax := fun u hu => hrest_len u (List.mem_cons_of_mem w hu)
    have hw_small : 64 * (w.length : ℝ) * (2 : ℝ) ^ (-(B : ℝ)) ≤ 1 / 2 := by
      have hwl : (w.length : ℝ) ≤ (Lmax : ℝ) := by exact_mod_cast hw_len
      have hpos := two_rpow_neg_pos B
      nlinarith only [hsmall, hwl, hpos]
    obtain ⟨qw_ex, hqw_rep, hqw_err⟩ := fpEval1QWordC_spec hB w hw_small
    have hqw_errL : fqDist (decodeFPQ B (fpEval1QWordC B w).val) qw_ex ≤
        64 * (Lmax : ℝ) * (2 : ℝ) ^ (-(B : ℝ)) := by
      have hwl : (w.length : ℝ) ≤ (Lmax : ℝ) := by exact_mod_cast hw_len
      have hpos := two_rpow_neg_pos B
      exact hqw_err.trans (by nlinarith only [hwl, hpos])
    set qw := (fpEval1QWordC B w).val
    set qwn := (fpqNegC B qw).val
    set dp := (fpqDistSqC B q_hat qw).val
    set dn := (fpqDistSqC B q_hat qwn).val
    set candQ := if decide (dp ≤ dn) then qw else qwn
    set candD := if decide (dp ≤ dn) then dp else dn
    have hcand_d : candD = (fpqDistSqC B q_hat candQ).val := by
      dsimp only [candQ, candD]; split_ifs <;> rfl
    have hcand_le_p : candD ≤ dp := by
      dsimp only [candD]; split_ifs with h
      · exact le_rfl
      · simp only [decide_eq_true_eq] at h; omega
    have hcand_le_n : candD ≤ dn := by
      dsimp only [candD]; split_ifs with h
      · simp only [decide_eq_true_eq] at h; exact h
      · exact le_rfl
    have hcand_rep : ∃ qc : FQuat, FQRep w qc ∧
        fqDist (decodeFPQ B candQ) qc ≤ 64 * (Lmax : ℝ) * (2 : ℝ) ^ (-(B : ℝ)) := by
      dsimp only [candQ]; split_ifs
      · exact ⟨qw_ex, hqw_rep, hqw_errL⟩
      · refine ⟨fqNeg qw_ex, FQRep_neg hqw_rep, ?_⟩
        dsimp only [qwn]; rw [decodeFPQ_neg]
        have hneg_dist : fqDist (fqNeg (decodeFPQ B qw)) (fqNeg qw_ex) = fqDist (decodeFPQ B qw) qw_ex := by
          dsimp only [fqDist, fqNorm, fqNormSq, fqSub, fqNeg]; congr 1; ring
        rw [hneg_dist]; exact hqw_errL
    have hunfold : (fpBaseNetLookupAuxC B q_hat bestW bestQ bestD (w :: ws)).val =
        if decide (candD ≤ bestD) then (fpBaseNetLookupAuxC B q_hat w candQ candD ws).val
        else (fpBaseNetLookupAuxC B q_hat bestW bestQ bestD ws).val := by
      simp only [fpBaseNetLookupAuxC, fpCmpLeC, SynthComp.bind_val, candQ, candD, dp, dn, qw, qwn]
      split_ifs <;> rfl
    dsimp only
    rw [hunfold]
    split_ifs with hbet
    · simp only [decide_eq_true_eq] at hbet
      obtain ⟨h1, h2, h3⟩ := ih w candQ candD hcand_d hcand_rep hws_len
      refine ⟨h1, h2.trans hbet, fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hus
      · exact ⟨h2.trans hcand_le_p, h2.trans hcand_le_n⟩
      · exact h3 u hus
    · simp only [decide_eq_true_eq] at hbet
      obtain ⟨h1, h2, h3⟩ := ih bestW bestQ bestD hbest_d hbest_rep hws_len
      refine ⟨h1, h2, fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hus
      · exact ⟨h2.trans (le_trans (by omega) hcand_le_p), h2.trans (le_trans (by omega) hcand_le_n)⟩
      · exact h3 u hus

lemma fpBaseNetLookupC_spec {net : List (List (CliffordTGate 1))} (hnet : IsBaseNet512 net)
    {B : ℕ} (hB : (2 : ℝ) ^ (-(B : ℝ)) ≤ 1 / 64)
    (hsmall : 64 * (netMaxLen net : ℝ) * (2 : ℝ) ^ (-(B : ℝ)) ≤ 1 / 32768)
    {q_hat : FPQ} {q : FQuat} (hq : fqNormSq q = 1)
    (hq_err : fqDist (decodeFPQ B q_hat) q ≤ 1 / 2048) :
    let res := (fpBaseNetLookupC net B q_hat).val
    ∃ q_w : FQuat,
      FQRep res.1 q_w ∧
      fqDist q_w q ≤ fpSkEps 0 ∧
      fqDist (decodeFPQ B res.2) q_w ≤ 64 * (netMaxLen net : ℝ) * (2 : ℝ) ^ (-(B : ℝ)) := by
  have hbase_rep : ∃ qb : FQuat, FQRep ([] : List (CliffordTGate 1)) qb ∧
      fqDist (decodeFPQ B (fpQOne B)) qb ≤ 64 * (netMaxLen net : ℝ) * (2 : ℝ) ^ (-(B : ℝ)) := by
    refine ⟨fqOne, FQRep_one, ?_⟩
    rw [decodeFPQ_one]; simp only [fqDist, fqSub, fqNorm, fqNormSq, sub_self, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_zero]
    positivity
  have hres_eq : (fpBaseNetLookupC net B q_hat).val =
      (fpBaseNetLookupAuxC B q_hat [] (fpQOne B) (fpqDistSqC B q_hat (fpQOne B)).val net).val := by
    unfold fpBaseNetLookupC; simp only [SynthComp.bind_val]
  have haux := fpBaseNetLookupAuxC_spec hB (hsmall.trans (by norm_num)) q_hat [] (fpQOne B)
    (fpqDistSqC B q_hat (fpQOne B)).val rfl hbase_rep net (fun w hw => length_le_netMaxLen hw)
  rw [← hres_eq] at haux
  obtain ⟨⟨q_res, hrep_res, herr_res⟩, _, hmin⟩ := haux
  refine ⟨q_res, hrep_res, ?_, herr_res⟩
  obtain ⟨w_star, hw_mem, q_star, hrep_star, hdist_star⟩ := hnet q hq
  -- Note `fpEval1QWordC B w_star` evaluates to some `q_eval` with `FQRep w_star q_eval`!
  -- Wait: `eval1QWord w_star` determines `fqMat q_eval` up to phase, and BOTH `q_star` and `q_eval`
  -- have `FQRep w_star _`, so `q_eval = q_star` OR `q_eval = fqNeg q_star`!
  have hw_len : w_star.length ≤ netMaxLen net := length_le_netMaxLen hw_mem
  have hw_small : 64 * (w_star.length : ℝ) * (2 : ℝ) ^ (-(B : ℝ)) ≤ 1 / 2 := by
    have hwl : (w_star.length : ℝ) ≤ (netMaxLen net : ℝ) := by exact_mod_cast hw_len
    have hpos := two_rpow_neg_pos B
    nlinarith only [hsmall, hwl, hpos]
  obtain ⟨q_eval, hrep_eval, herr_eval⟩ := fpEval1QWordC_spec hB w_star hw_small
  have herr_evalL : fqDist (decodeFPQ B (fpEval1QWordC B w_star).val) q_eval ≤ 1 / 2048 := by
    have hwl : (w_star.length : ℝ) ≤ (netMaxLen net : ℝ) := by exact_mod_cast hw_len
    have hpos := two_rpow_neg_pos B
    exact herr_eval.trans (by nlinarith only [hsmall, hwl, hpos])
  -- Prove `q_eval = q_star ∨ q_eval = fqNeg q_star` from `FQRep w_star q_eval` and `FQRep w_star q_star`!
  have hpm : q_eval = q_star ∨ fqNeg q_eval = q_star := by
    obtain ⟨φ₁, hφ₁⟩ := hrep_eval.2
    obtain ⟨φ₂, hφ₂⟩ := hrep_star.2
    have hrel : fqMat q_star = Complex.exp (Complex.I * ((φ₂ - φ₁ : ℝ) : ℂ)) • fqMat q_eval := by
      rw [← hφ₂, ← hφ₁, smul_smul, ← Complex.exp_add]
      congr 2; push_cast; ring
    have hdet1 : (fqMat q_star).det = 1 := by
      have hsq := hrep_star.1; dsimp only [fqNormSq] at hsq
      simp only [Matrix.det_fin_two, fqMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
      have hsqC : (q_star.w : ℂ) ^ 2 + (q_star.x : ℂ) ^ 2 + (q_star.y : ℂ) ^ 2 + (q_star.z : ℂ) ^ 2 = 1 := by
        exact_mod_cast hsq
      linear_combination hsqC - ((q_star.x : ℂ) ^ 2 + (q_star.z : ℂ) ^ 2) * Complex.I_sq
    have hdet2 : (fqMat q_eval).det = 1 := by
      have hsq := hrep_eval.1; dsimp only [fqNormSq] at hsq
      simp only [Matrix.det_fin_two, fqMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
      have hsqC : (q_eval.w : ℂ) ^ 2 + (q_eval.x : ℂ) ^ 2 + (q_eval.y : ℂ) ^ 2 + (q_eval.z : ℂ) ^ 2 = 1 := by
        exact_mod_cast hsq
      linear_combination hsqC - ((q_eval.x : ℂ) ^ 2 + (q_eval.z : ℂ) ^ 2) * Complex.I_sq
    have hζ2 : Complex.exp (Complex.I * ((φ₂ - φ₁ : ℝ) : ℂ)) ^ 2 = 1 := by
      have hd := congrArg Matrix.det hrel
      rw [hdet1, Matrix.det_smul, Fintype.card_fin, hdet2, mul_one] at hd
      exact hd.symm
    rcases sq_eq_one_iff.mp hζ2 with h1 | hm1
    · left
      rw [h1, one_smul] at hrel
      have h00 := congrFun (congrFun hrel 0) 0
      have h01 := congrFun (congrFun hrel 0) 1
      simp only [fqMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.isValue] at h00 h01
      ext
      · have := congrArg Complex.re h00; simpa using this.symm
      · have := congrArg Complex.im h01; simpa using this.symm
      · have := congrArg Complex.re h01; simpa using this.symm
      · have := congrArg Complex.im h00; simpa using this.symm
    · right
      rw [hm1, neg_one_smul, ← fqMat_neg] at hrel
      have h00 := congrFun (congrFun hrel 0) 0
      have h01 := congrFun (congrFun hrel 0) 1
      simp only [fqMat, fqNeg, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.isValue] at h00 h01
      ext
      · have := congrArg Complex.re h00; simp [fqNeg] at this ⊢; linarith
      · have := congrArg Complex.im h01; simp [fqNeg] at this ⊢; linarith
      · have := congrArg Complex.re h01; simp [fqNeg] at this ⊢; linarith
      · have := congrArg Complex.im h00; simp [fqNeg] at this ⊢; linarith
  -- Pick whichever sign (`qw` or `qwn`) approximates `q_star`
  set res := (fpBaseNetLookupC net B q_hat).val
  have hcand_exists : ∃ qCand : FPQ,
      (fpqDistSqC B q_hat res.2).val ≤ (fpqDistSqC B q_hat qCand).val ∧
      fqDist (decodeFPQ B qCand) q_star ≤ 1 / 2048 := by
    rcases hpm with hEq | hNeg
    · exact ⟨(fpEval1QWordC B w_star).val, (hmin w_star hw_mem).1, hEq ▸ herr_evalL⟩
    · refine ⟨(fpqNegC B (fpEval1QWordC B w_star).val).val, (hmin w_star hw_mem).2, ?_⟩
      rw [decodeFPQ_neg, ← hNeg]
      have hnd : fqDist (fqNeg (decodeFPQ B (fpEval1QWordC B w_star).val)) (fqNeg q_eval) =
          fqDist (decodeFPQ B (fpEval1QWordC B w_star).val) q_eval := by
        dsimp only [fqDist, fqNorm, fqNormSq, fqSub, fqNeg]; congr 1; ring
      rw [hnd]; exact herr_evalL
  obtain ⟨qCand, hd_le, hcand_err⟩ := hcand_exists
  have hcand_qhat : fqDist (decodeFPQ B q_hat) (decodeFPQ B qCand) ≤ 1 / 512 + 1 / 1024 := by
    have h1 := fqDist_triangle (decodeFPQ B q_hat) q (decodeFPQ B qCand)
    have h2 := fqDist_triangle q q_star (decodeFPQ B qCand)
    rw [fqDist_comm q q_star, fqDist_comm q_star (decodeFPQ B qCand)] at h2
    linarith only [h1, h2, hq_err, hdist_star, hcand_err]
  have hεB_le : (2 : ℝ) ^ (-(B : ℝ)) ≤ 1 / (64 * 32768) := by
    have hL1 : (1 : ℝ) ≤ (netMaxLen net : ℝ) := by exact_mod_cast netMaxLen_pos net
    have hpos := two_rpow_neg_pos B
    nlinarith only [hsmall, hL1, hpos]
  have hd_le_r : dyadic B (fpqDistSqC B q_hat res.2).val ≤ dyadic B (fpqDistSqC B q_hat qCand).val :=
    (dyadic_le_iff B _ _).mpr hd_le
  have he1 := decodeFPQ_distSq_err B q_hat res.2
  have he2 := decodeFPQ_distSq_err B q_hat qCand
  have hres_sq : fqDist (decodeFPQ B q_hat) (decodeFPQ B res.2) ^ 2 ≤ (1 / 256 : ℝ) ^ 2 := by
    have hsq1 : fqDist (decodeFPQ B q_hat) (decodeFPQ B qCand) ^ 2 ≤ (1 / 512 + 1 / 1024) ^ 2 :=
      pow_le_pow_left₀ (fqDist_nonneg _ _) hcand_qhat 2
    linarith only [hd_le_r, (abs_le.mp he1).1, (abs_le.mp he2).2, hsq1, hεB_le]
  have hres_qhat : fqDist (decodeFPQ B q_hat) (decodeFPQ B res.2) ≤ 1 / 256 := by
    nlinarith only [hres_sq, fqDist_nonneg (decodeFPQ B q_hat) (decodeFPQ B res.2)]
  have htri1 := fqDist_triangle q_res (decodeFPQ B res.2) q
  have htri2 := fqDist_triangle (decodeFPQ B res.2) (decodeFPQ B q_hat) q
  rw [fqDist_comm q_res (decodeFPQ B res.2)] at htri1
  rw [fqDist_comm (decodeFPQ B res.2) (decodeFPQ B q_hat)] at htri2
  rw [fpSkEps_zero]
  linarith only [htri1, htri2, herr_res, hsmall, hres_qhat, hq_err]

/-- **Main Fixed-Point Dawson–Nielsen Induction Theorem (`fpSynthSU2C_spec`):**
    for any `1/512`-net `net`, depth `k`, and working precision `B` satisfying the linear
    threshold `(6^k * (64 * netMaxLen net + 512)) * 2^{-B} ≤ fpSkInTol k` and
    `4 * skExpBound k + 16 ≤ B`, for EVERY unit quaternion `q ∈ S³` within `fpSkInTol k`
    of `decodeFPQ B q_hat`, `fpSynthSU2C net k B q_hat` returns `(w, q_w_hat)` implementing
    some `q_w ∈ S³` with `fqDist q_w q ≤ fpSkEps k` and tracking error `≤ 6^k * (64 L₀ + 512) * 2^{-B}`. -/
lemma fpSynthSU2C_spec {net : List (List (CliffordTGate 1))} (hnet : IsBaseNet512 net) :
    ∀ (k B : ℕ) (q_hat : FPQ) (q : FQuat),
      fqNormSq q = 1 →
      fqDist (decodeFPQ B q_hat) q ≤ fpSkInTol k →
      4 * skExpBound k + 16 ≤ B →
      ((6 : ℝ) ^ k * (64 * (netMaxLen net : ℝ) + 512)) * (2 : ℝ) ^ (-(B : ℝ)) ≤ fpSkInTol k →
      let res := (fpSynthSU2C net k B q_hat).val
      ∃ q_w : FQuat,
        FQRep res.1 q_w ∧
        fqDist q_w q ≤ fpSkEps k ∧
        fqDist (decodeFPQ B res.2) q_w ≤
          ((6 : ℝ) ^ k * (64 * (netMaxLen net : ℝ) + 512)) * (2 : ℝ) ^ (-(B : ℝ)) := by
  intro k
  induction k with
  | zero =>
    intro B q_hat q hq hq_err _ hB_tol
    have htol0 : fpSkInTol 0 ≤ 1 / 32768 := by
      dsimp only [fpSkInTol]; rw [pow_zero, mul_one]
      have : (2 : ℝ) ^ (-(200 : ℝ)) ≤ (2 : ℝ) ^ (-(15 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      rw [show (2 : ℝ) ^ (-(15 : ℝ)) = 1 / 32768 by rw [Real.rpow_neg (by norm_num)]; norm_num] at this
      exact this
    have hεB_le : (2 : ℝ) ^ (-(B : ℝ)) ≤ 1 / 64 := by
      have h512 : (512 : ℝ) ≤ (6 : ℝ) ^ 0 * (64 * (netMaxLen net : ℝ) + 512) := by
        simp only [pow_zero, one_mul]
        have : (0 : ℝ) ≤ (netMaxLen net : ℝ) := Nat.cast_nonneg _
        linarith only [this]
      have hpos := two_rpow_neg_pos B
      nlinarith only [hB_tol, htol0, h512, hpos]
    have hsmall : 64 * (netMaxLen net : ℝ) * (2 : ℝ) ^ (-(B : ℝ)) ≤ 1 / 32768 := by
      have hpos := two_rpow_neg_pos B
      simp only [pow_zero, one_mul] at hB_tol
      nlinarith only [hB_tol, htol0, hpos]
    obtain ⟨q_w, hrep, hdist, herr⟩ := fpBaseNetLookupC_spec hnet hεB_le hsmall hq
      (hq_err.trans (htol0.trans (by norm_num)))
    refine ⟨q_w, hrep, hdist, herr.trans ?_⟩
    simp only [pow_zero, one_mul]
    have hpos := two_rpow_neg_pos B
    nlinarith only [hpos]
  | succ k ih =>
    intro B q_hat q hq hq_err hB_shift hB_tol
    set εB : ℝ := (2 : ℝ) ^ (-(B : ℝ))
    have hεB0 : 0 < εB := two_rpow_neg_pos B
    set ε_out_k : ℝ := (6 : ℝ) ^ k * (64 * (netMaxLen net : ℝ) + 512) * εB
    set ε_out_k1 : ℝ := (6 : ℝ) ^ (k + 1) * (64 * (netMaxLen net : ℝ) + 512) * εB
    have hB_tol' : ε_out_k1 ≤ fpSkInTol (k + 1) := hB_tol
    have hε_out_rel : ε_out_k1 = 6 * ε_out_k := by
      dsimp only [ε_out_k, ε_out_k1]; rw [pow_succ']; ring
    have hε_out_k_le : ε_out_k ≤ fpSkInTol (k + 1) := by
      have hnn : 0 ≤ ε_out_k := by positivity
      linarith only [hB_tol', hε_out_rel, hnn]
    have hεB_le_tol : 512 * εB ≤ fpSkInTol (k + 1) := by
      have h1 : (512 : ℝ) ≤ (6 : ℝ) ^ k * (64 * (netMaxLen net : ℝ) + 512) := by
        have h6 : (1 : ℝ) ≤ (6 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        nlinarith only [h6, Nat.cast_nonneg (α := ℝ) (netMaxLen net)]
      nlinarith only [hε_out_k_le, h1, hεB0]
    have hB_shift_k : 4 * skExpBound k + 16 ≤ B := by
      have : skExpBound k ≤ skExpBound (k + 1) := by dsimp only [skExpBound]; omega
      omega
    have htol_k : fpSkInTol (k + 1) ≤ fpSkInTol k := fpSkInTol_antitone k
    have htol_small : fpSkInTol (k + 1) ≤ (2 : ℝ) ^ (-(200 : ℝ)) := by
      dsimp only [fpSkInTol]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have h1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
      linarith only [h1]
    have htol_tiny : fpSkInTol (k + 1) ≤ 1 / 2 ^ 64 := by
      refine htol_small.trans ?_
      rw [show (1 / 2 ^ 64 : ℝ) = (2 : ℝ) ^ (-(64 : ℝ)) by norm_num]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    -- Step 1: Recursive call `res0` at depth `k`
    set res0 := (fpSynthSU2C net k B q_hat).val with hres0_def
    obtain ⟨q0, hrep0, hdist0, herr0⟩ := ih B q_hat q hq (hq_err.trans htol_k) hB_shift_k
      (hε_out_k_le.trans htol_k)
    -- Step 2: `Δ = q * q0⁻¹` and `Δ_hat = fpqMul q_hat (fpqConj q0_hat)`
    let Δ : FQuat := fqMul q (fqConj q0)
    have hΔ_norm : fqNormSq Δ = 1 := by
      dsimp only [Δ]; rw [fqNormSq_mul, fqNormSq_conj, hq, hrep0.1, mul_one]
    have hΔ_dist : fqDist Δ fqOne = fqDist q0 q := by
      have h1 : fqOne = fqMul q0 (fqConj q0) := (fqMul_conj hrep0.1).symm
      dsimp only [Δ]; conv_lhs => rw [h1]
      rw [fqDist_mul_right (by rw [fqNormSq_conj]; exact hrep0.1), fqDist_comm]
    have hΔ_le64 : fqDist Δ fqOne ≤ fpSkEps k := hΔ_dist.le.trans hdist0
    set delta_hat := (fpqMulC B q_hat (fpqConjC B res0.2).val).val with hdelta_def
    have hΔ_err : fqDist (decodeFPQ B delta_hat) Δ ≤ 5 * fpSkInTol (k + 1) := by
      have hm1 : fqDist (decodeFPQ B delta_hat)
          (fqMul (decodeFPQ B q_hat) (decodeFPQ B (fpqConjC B res0.2).val)) ≤ 16 * εB :=
        decodeFPQ_mul_err B q_hat (fpqConjC B res0.2).val
      have hm2 := fqDist_mul_le_general q (decodeFPQ B q_hat) (fqConj q0) (decodeFPQ B (fpqConjC B res0.2).val)
      rw [fqNorm_of_sq_one (a := fqConj q0) (by rw [fqNormSq_conj]; exact hrep0.1), one_mul, decodeFPQ_conj, fqDist_conj] at hm2
      have hqh_norm : fqNorm (decodeFPQ B q_hat) ≤ 2 := by
        have h1 := fqNorm_sub_abs_le (decodeFPQ B q_hat) q
        rw [fqNorm_of_sq_one hq] at h1
        linarith only [(abs_le.mp h1).2, hq_err, htol_tiny]
      have htri := fqDist_triangle (decodeFPQ B delta_hat)
        (fqMul (decodeFPQ B q_hat) (decodeFPQ B (fpqConjC B res0.2).val)) Δ
      rw [decodeFPQ_conj] at hm1 htri
      have hp := mul_le_mul hqh_norm (herr0.trans hε_out_k_le) (fqDist_nonneg _ _) (by norm_num)
      linarith only [htri, hm1, hm2, hp, hq_err, hεB_le_tol, hεB0]
    set dSq := (fpqDistSqC B delta_hat (fpQOne B)).val with hdSq_def
    set thr := fpEarlyExitThr k B with hthr_def
    have hthr_val : dyadic B thr = (2 : ℝ) ^ (-((4 * skExpBound (k + 1) + 16 : ℕ) : ℝ)) :=
      dyadic_fpEarlyExitThr hB_shift
    have hdSq_err : |dyadic B dSq - fqDist Δ fqOne ^ 2| ≤ 25 * fpSkInTol (k + 1) := by
      have hfp : |dyadic B dSq - fqDist (decodeFPQ B delta_hat) (decodeFPQ B (fpQOne B)) ^ 2| ≤ 4 * εB :=
        decodeFPQ_distSq_err B delta_hat (fpQOne B)
      rw [decodeFPQ_one] at hfp
      set dH := fqDist (decodeFPQ B delta_hat) fqOne
      have hdH_diff : |dH - fqDist Δ fqOne| ≤ 5 * fpSkInTol (k + 1) := by
        have h1 : dH ≤ fqDist Δ fqOne + 5 * fpSkInTol (k + 1) :=
          (fqDist_triangle (decodeFPQ B delta_hat) Δ fqOne).trans (by linarith only [hΔ_err])
        have h2 : fqDist Δ fqOne ≤ dH + 5 * fpSkInTol (k + 1) := by
          have := fqDist_triangle Δ (decodeFPQ B delta_hat) fqOne
          rw [fqDist_comm Δ (decodeFPQ B delta_hat)] at this; linarith only [this, hΔ_err]
        rw [abs_le]; constructor <;> linarith only [h1, h2]
      have hsum_le : |dH + fqDist Δ fqOne| ≤ 4 := by
        have hΔ1 : fqDist Δ fqOne ≤ 1 / 64 := hΔ_le64.trans (fpSkEps_le_64 k)
        have hnn : 0 ≤ dH + fqDist Δ fqOne := add_nonneg (fqDist_nonneg _ _) (fqDist_nonneg _ _)
        rw [abs_of_nonneg hnn]
        linarith only [(abs_le.mp hdH_diff).2, hΔ1, htol_tiny]
      have hsq_diff : |dH ^ 2 - fqDist Δ fqOne ^ 2| ≤ 20 * fpSkInTol (k + 1) := by
        have hfac : dH ^ 2 - fqDist Δ fqOne ^ 2 = (dH - fqDist Δ fqOne) * (dH + fqDist Δ fqOne) := by ring
        rw [hfac, abs_mul]
        have htol_nn : 0 ≤ 5 * fpSkInTol (k + 1) := by dsimp only [fpSkInTol]; positivity
        have := mul_le_mul hdH_diff hsum_le (abs_nonneg _) htol_nn
        linarith only [this]
      have htri : dyadic B dSq - fqDist Δ fqOne ^ 2 =
          (dyadic B dSq - dH ^ 2) + (dH ^ 2 - fqDist Δ fqOne ^ 2) := by ring
      rw [htri]; exact (abs_add_le _ _).trans (by linarith only [hfp, hsq_diff, hεB_le_tol, hεB0])
    -- Compare `fpSkInTol (k+1)` against `dyadic B thr`
    have hthr_ge : (2 : ℝ) ^ (-8 * (3 / 2 : ℝ) ^ (k + 1) - 16) ≤ dyadic B thr := by
      rw [hthr_val]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hle := skExpBound_le (k + 1)
      push_cast; linarith only [hle]
    have htol_vs_thr : 25 * fpSkInTol (k + 1) ≤ dyadic B thr / 2 := by
      have hpow : (2 : ℝ) ^ (-200 * (3 / 2 : ℝ) ^ (k + 1)) ≤
          (2 : ℝ) ^ (-8 * (3 / 2 : ℝ) ^ (k + 1) - 16) * (2 : ℝ) ^ (-(176 : ℝ)) := by
        rw [← Real.rpow_add (by norm_num)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have h1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
        linarith only [h1]
      have h2_176 : (2 : ℝ) ^ (-(176 : ℝ)) ≤ 1 / 64 := by
        rw [show (1 / 64 : ℝ) = (2 : ℝ) ^ (-(6 : ℝ)) by norm_num]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have hthr_nn : 0 ≤ (2 : ℝ) ^ (-8 * (3 / 2 : ℝ) ^ (k + 1) - 16) := by positivity
      dsimp only [fpSkInTol]
      nlinarith only [hpow, h2_176, hthr_ge, hthr_nn]
    have hunfold : (fpSynthSU2C net (k + 1) B q_hat).val =
        if decide (dSq ≤ thr) then (res0.1, res0.2)
        else
          let vw := (fpGroupCommutatorC B delta_hat).val
          let resV := (fpSynthSU2C net k B vw.1).val
          let resW := (fpSynthSU2C net k B vw.2).val
          (resV.1 ++ resW.1 ++ fpWordInv1Q resV.1 ++ fpWordInv1Q resW.1 ++ res0.1,
           (fpqMulC B (fpqCommC B resV.2 resW.2).val res0.2).val) := by
      rw [fpSynthSU2C]
      simp only [SynthComp.bind_val]
      rw [← hres0_def, ← hdelta_def, ← hdSq_def, ← hthr_def, fpCmpLeC_val]
      split_ifs
      · rfl
      · simp only [fpWordInv1QC, fpAppendC, SynthComp.bind_val, SynthComp.pure_val]
    dsimp only
    rw [hunfold]
    by_cases hexit : dSq ≤ thr
    · -- Early exit: `q0` is ALREADY within `fpSkEps (k + 1)` of `q`!
      simp only [hexit, decide_true, ↓reduceIte]
      refine ⟨q0, hrep0, ?_, herr0.trans (by linarith only [hε_out_rel, show 0 ≤ ε_out_k by positivity])⟩
      have hd_le_d : dyadic B dSq ≤ dyadic B thr := (dyadic_le_iff B dSq thr).mpr hexit
      have hthr_le_eps : dyadic B thr ≤ (fpSkEps (k + 1)) ^ 2 / 2 := by
        rw [hthr_val]; dsimp only [fpSkEps]
        rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (-2 * (3 / 2 : ℝ) ^ (k + 1))) 2,
          ← Real.rpow_mul (by norm_num)]
        have hge := skExpBound_ge (k + 1)
        have hpow : (2 : ℝ) ^ (-((4 * skExpBound (k + 1) + 16 : ℕ) : ℝ)) ≤
            (2 : ℝ) ^ (-(16 : ℝ)) * (2 : ℝ) ^ (-2 * (3 / 2 : ℝ) ^ (k + 1) * (2 : ℕ)) := by
          rw [← Real.rpow_add (by norm_num)]
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          push_cast; linarith only [hge]
        have h16 : (2 : ℝ) ^ (-(16 : ℝ)) ≤ (1 / 36 : ℝ) ^ 2 / 2 := by
          rw [Real.rpow_neg (by norm_num)]; norm_num
        have hnn : 0 ≤ (2 : ℝ) ^ (-2 * (3 / 2 : ℝ) ^ (k + 1) * (2 : ℕ)) := by positivity
        nlinarith only [hpow, h16, hnn]
      have hsq_le : fqDist Δ fqOne ^ 2 ≤ fpSkEps (k + 1) ^ 2 := by
        linarith only [hd_le_d, (abs_le.mp hdSq_err).1, htol_vs_thr, hthr_le_eps, sq_nonneg (fpSkEps (k + 1))]
      rw [← hΔ_dist]
      nlinarith only [hsq_le, fqDist_nonneg Δ fqOne, fpSkEps_pos (k + 1)]
    · -- Main recursion step: `d₀ := (2 : ℝ) ^ (-4 * (3 / 2 : ℝ) ^ (k + 1) - 9) ≤ fqDist Δ fqOne`
      simp only [hexit, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hgt_d : dyadic B thr < dyadic B dSq := by
        have : ¬(dyadic B dSq ≤ dyadic B thr) := fun h => hexit ((dyadic_le_iff B dSq thr).mp h)
        linarith
      set d₀ : ℝ := (2 : ℝ) ^ (-4 * (3 / 2 : ℝ) ^ (k + 1) - 9)
      have hd₀_pos : 0 < d₀ := by dsimp only [d₀]; positivity
      have hd₀_le : d₀ ≤ fqDist Δ fqOne := by
        have hsq : d₀ ^ 2 ≤ fqDist Δ fqOne ^ 2 := by
          have hd0_sq : d₀ ^ 2 = (2 : ℝ) ^ (-8 * (3 / 2 : ℝ) ^ (k + 1) - 18) := by
            dsimp only [d₀]
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
          have h4 : (2 : ℝ) ^ (-8 * (3 / 2 : ℝ) ^ (k + 1) - 18) =
              (2 : ℝ) ^ (-8 * (3 / 2 : ℝ) ^ (k + 1) - 16) / 4 := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_sub (by norm_num)]
            congr 1; ring
          rw [hd0_sq, h4]
          have hnn_thr : 0 ≤ (2 : ℝ) ^ (-8 * (3 / 2 : ℝ) ^ (k + 1) - 16) := by positivity
          linarith only [hgt_d, (abs_le.mp hdSq_err).2, htol_vs_thr, hthr_ge, hnn_thr]
        nlinarith only [hsq, hd₀_pos, fqDist_nonneg Δ fqOne]
      have hd0_4 : d₀ ^ 4 = (2 : ℝ) ^ (-16 * (3 / 2 : ℝ) ^ (k + 1) - 36) := by
        dsimp only [d₀]
        rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
      have hgc_small : 5 * fpSkInTol (k + 1) + εB ≤ d₀ ^ 4 / 2 ^ 32 := by
        rw [hd0_4, show (2 : ℝ) ^ (32 : ℕ) = (2 : ℝ) ^ (32 : ℝ) by norm_num,
          ← Real.rpow_sub (by norm_num)]
        have h6 : 5 * fpSkInTol (k + 1) + εB ≤ 6 * fpSkInTol (k + 1) := by linarith only [hεB_le_tol, hεB0]
        refine h6.trans ?_
        dsimp only [fpSkInTol]
        have h8 : (6 : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ) := by norm_num
        have hpow : (2 : ℝ) ^ (3 : ℝ) * (2 : ℝ) ^ (-200 * (3 / 2 : ℝ) ^ (k + 1)) ≤
            (2 : ℝ) ^ (-16 * (3 / 2 : ℝ) ^ (k + 1) - 36 - 32) := by
          rw [← Real.rpow_add (by norm_num)]
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have h1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
          linarith only [h1]
        have hpow_pos : 0 < (2 : ℝ) ^ (-200 * (3 / 2 : ℝ) ^ (k + 1)) := by positivity
        nlinarith only [h8, hpow, hpow_pos]
      obtain ⟨V, W, hV_norm, hW_norm, hcomm, hV1, hW1, hVH_err, hWH_err⟩ :=
        fpGroupCommutatorC_spec hΔ_norm hd₀_pos hd₀_le
          (hΔ_le64.trans ((fpSkEps_le_64 k).trans (by norm_num)))
          (by dsimp only [fpSkInTol]; positivity) hΔ_err hgc_small
      have hVW_inTol : (2 : ℝ) ^ (30 : ℕ) * (5 * fpSkInTol (k + 1) + εB) / d₀ ^ 4 ≤ fpSkInTol k := by
        rw [hd0_4, div_le_iff₀ (by positivity)]
        have h6 : 5 * fpSkInTol (k + 1) + εB ≤ (2 : ℝ) ^ (3 : ℝ) * (2 : ℝ) ^ (-200 * (3 / 2 : ℝ) ^ (k + 1)) := by
          have h68 : (6 : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ) := by norm_num
          have hpos := fpSkInTol_pos (k + 1)
          have h56 : 5 * fpSkInTol (k + 1) + εB ≤ (2 : ℝ) ^ (3 : ℝ) * fpSkInTol (k + 1) := by
            linarith only [hεB_le_tol, hεB0, h68, hpos]
          simpa only [fpSkInTol] using h56
        calc (2 : ℝ) ^ (30 : ℕ) * (5 * fpSkInTol (k + 1) + εB)
            ≤ (2 : ℝ) ^ (30 : ℝ) * ((2 : ℝ) ^ (3 : ℝ) * (2 : ℝ) ^ (-200 * (3 / 2 : ℝ) ^ (k + 1))) := by
              rw [show (2 : ℝ) ^ (30 : ℕ) = (2 : ℝ) ^ (30 : ℝ) by norm_cast]
              exact mul_le_mul_of_nonneg_left h6 (by positivity)
          _ = (2 : ℝ) ^ (33 - 200 * (3 / 2 : ℝ) ^ (k + 1)) := by
              rw [← mul_assoc, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; congr 1; ring
          _ ≤ (2 : ℝ) ^ (-200 * (3 / 2 : ℝ) ^ k + (-16 * (3 / 2 : ℝ) ^ (k + 1) - 36)) := by
              apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
              have h1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
              rw [pow_succ]; linarith only [h1]
          _ = fpSkInTol k * (2 : ℝ) ^ (-16 * (3 / 2 : ℝ) ^ (k + 1) - 36) := by
              dsimp only [fpSkInTol]; rw [← Real.rpow_add (by norm_num)]
      set vw := (fpGroupCommutatorC B delta_hat).val
      set resV := (fpSynthSU2C net k B vw.1).val
      set resW := (fpSynthSU2C net k B vw.2).val
      obtain ⟨qV, hrepV, hdistV, herrV⟩ := ih B vw.1 V hV_norm (hVH_err.trans hVW_inTol)
        hB_shift_k (hε_out_k_le.trans htol_k)
      obtain ⟨qW, hrepW, hdistW, herrW⟩ := ih B vw.2 W hW_norm (hWH_err.trans hVW_inTol)
        hB_shift_k (hε_out_k_le.trans htol_k)
      let qNew := fqMul (fqComm qV qW) q0
      refine ⟨qNew, ?_, ?_, ?_⟩
      · have hcomm_rep : FQRep (resV.1 ++ resW.1 ++ fpWordInv1Q resV.1 ++ fpWordInv1Q resW.1)
            (fqComm qV qW) := by
          have h1 := FQRep_append (FQRep_append hrepV hrepW)
            (FQRep_append (FQRep_inv hrepV) (FQRep_inv hrepW))
          dsimp only [fqComm]
          simpa only [List.append_assoc] using h1
        exact FQRep_append hcomm_rep hrep0
      · have hq_eq : q = fqMul Δ q0 := by dsimp only [Δ]; rw [fqMul_assoc, fqConj_mul hrep0.1, fqMul_one]
        calc fqDist qNew q = fqDist (fqMul (fqComm qV qW) q0) (fqMul Δ q0) := by rw [hq_eq]
          _ = fqDist (fqComm qV qW) Δ := fqDist_mul_right hrep0.1 _ _
          _ = fqDist (fqComm qV qW) (fqComm V W) := by rw [hcomm]
          _ ≤ 5 * fpSkEps k * Real.sqrt (fpSkEps k) :=
                fqComm_perturb_le hV_norm hW_norm hrepV.1 hrepW.1 (fpSkEps_pos k).le (fpSkEps_le_64 k)
                  (hV1.trans (Real.sqrt_le_sqrt hΔ_le64)) (hW1.trans (Real.sqrt_le_sqrt hΔ_le64))
                  hdistV hdistW
          _ = (5 / 6 : ℝ) * fpSkEps (k + 1) := fpSkEps_step k
          _ ≤ fpSkEps (k + 1) := by linarith only [fpSkEps_pos (k + 1)]
      · -- Tracking error `ε_out(k+1) = 6 * ε_out(k)`
        -- Tight `qComm * q0` error ≤ `6 * ε_out_k` using `fqNorm (decode x) ≤ 1 + 1/16`!
        have hmul_tight : ∀ (xH yH : FPQ) (x y : FQuat) (ex ey : ℝ),
            fqNormSq x = 1 → fqNormSq y = 1 → 0 ≤ ex → 0 ≤ ey → ex ≤ 1 / 16 → ey ≤ 1 / 16 →
            fqDist (decodeFPQ B xH) x ≤ ex → fqDist (decodeFPQ B yH) y ≤ ey →
            fqDist (decodeFPQ B (fpqMulC B xH yH).val) (fqMul x y) ≤
              (17 / 16 : ℝ) * ey + ex + 16 * εB := by
          intro xH yH x y ex ey hx hy hex0 hey0 hex16 _ hxH hyH
          have hm1 := decodeFPQ_mul_err B xH yH
          have hm2 := fqDist_mul_le_general x (decodeFPQ B xH) y (decodeFPQ B yH)
          rw [fqNorm_of_sq_one hy, one_mul] at hm2
          have hxn : fqNorm (decodeFPQ B xH) ≤ 17 / 16 := by
            have h1 := fqNorm_sub_abs_le (decodeFPQ B xH) x
            rw [fqNorm_of_sq_one hx] at h1; linarith only [(abs_le.mp h1).2, hxH, hex16]
          have htri := fqDist_triangle (decodeFPQ B (fpqMulC B xH yH).val)
            (fqMul (decodeFPQ B xH) (decodeFPQ B yH)) (fqMul x y)
          have hp := mul_le_mul hxn hyH (fqDist_nonneg _ _) (by norm_num)
          linarith only [htri, hm1, hm2, hp, hxH]
        have hek16 : ε_out_k ≤ 1 / 64 := hε_out_k_le.trans (htol_tiny.trans (by norm_num))
        have hab_t := hmul_tight resV.2 resW.2 qV qW ε_out_k ε_out_k hrepV.1 hrepW.1
          (by positivity) (by positivity) (by linarith only [hek16]) (by linarith only [hek16]) herrV herrW
        have hinv_t := hmul_tight (fpqConjC B resV.2).val (fpqConjC B resW.2).val (fqConj qV) (fqConj qW)
          ε_out_k ε_out_k (by rw [fqNormSq_conj]; exact hrepV.1) (by rw [fqNormSq_conj]; exact hrepW.1)
          (by positivity) (by positivity) (by linarith only [hek16]) (by linarith only [hek16])
          (by rw [decodeFPQ_conj, fqDist_conj]; exact herrV)
          (by rw [decodeFPQ_conj, fqDist_conj]; exact herrW)
        have hcomm_t := hmul_tight (fpqMulC B resV.2 resW.2).val
          (fpqMulC B (fpqConjC B resV.2).val (fpqConjC B resW.2).val).val
          (fqMul qV qW) (fqMul (fqConj qV) (fqConj qW))
          ((17 / 16 : ℝ) * ε_out_k + ε_out_k + 16 * εB) ((17 / 16 : ℝ) * ε_out_k + ε_out_k + 16 * εB)
          (by rw [fqNormSq_mul, hrepV.1, hrepW.1, mul_one])
          (by rw [fqNormSq_mul, fqNormSq_conj, fqNormSq_conj, hrepV.1, hrepW.1, mul_one])
          (by positivity) (by positivity)
          (by linarith only [hek16, hεB_le_tol, htol_tiny])
          (by linarith only [hek16, hεB_le_tol, htol_tiny])
          hab_t hinv_t
        have hfinal_t := hmul_tight (fpqCommC B resV.2 resW.2).val res0.2 (fqComm qV qW) q0
          ((17 / 16 : ℝ) * ((17 / 16 : ℝ) * ε_out_k + ε_out_k + 16 * εB) +
            ((17 / 16 : ℝ) * ε_out_k + ε_out_k + 16 * εB) + 16 * εB)
          ε_out_k
          (by dsimp only [fqComm]; rw [fqNormSq_mul, fqNormSq_mul, fqNormSq_mul, fqNormSq_conj, fqNormSq_conj, hrepV.1, hrepW.1]; norm_num)
          hrep0.1 (by positivity) (by positivity)
          (by linarith only [hε_out_k_le, hεB_le_tol, htol_tiny]) (by linarith only [hek16])
          hcomm_t herr0
        have h128_le : 128 * εB ≤ (1 / 4 : ℝ) * ε_out_k := by
          have h1 : (512 : ℝ) ≤ (6 : ℝ) ^ k * (64 * (netMaxLen net : ℝ) + 512) := by
            have h6 : (1 : ℝ) ≤ (6 : ℝ) ^ k := one_le_pow₀ (by norm_num)
            nlinarith only [h6, Nat.cast_nonneg (α := ℝ) (netMaxLen net)]
          dsimp only [ε_out_k]; nlinarith only [h1, hεB0]
        rw [hε_out_rel]
        have hnn : 0 ≤ ε_out_k := by positivity
        exact hfinal_t.trans (by linarith only [h128_le, hnn, hεB0])

/-! ### Universal Fixed `1/512`-Net `skBaseNet` & Uniform `U(2)` Synthesis `fpSynthU2C` -/

/-- Enumerate ALL `CliffordTGate 1` words of length `≤ L` (purely computable). -/
def all1QWordsUpTo : ℕ → List (List (CliffordTGate 1))
  | 0 => [[]]
  | n + 1 =>
      let prev := all1QWordsUpTo n
      ([] : List (CliffordTGate 1)) ::
        ((prev.map (fun w => .H 0 :: w)) ++ (prev.map (fun w => .T 0 :: w)) ++ (prev.map (fun w => .Tdag 0 :: w)))

private lemma mem_all1QWordsUpTo : ∀ (L : ℕ) (w : List (CliffordTGate 1)),
    w.length ≤ L → w ∈ all1QWordsUpTo L := by
  intro L
  induction L with
  | zero =>
    intro w hw
    cases w with
    | nil => simp [all1QWordsUpTo]
    | cons _ _ => simp at hw
  | succ n ih =>
    intro w hw
    cases w with
    | nil => simp [all1QWordsUpTo]
    | cons g gs =>
      have hgs : gs ∈ all1QWordsUpTo n := ih gs (by simp at hw; omega)
      simp only [all1QWordsUpTo, List.mem_cons, List.mem_append, List.mem_map]
      cases g with
      | H i =>
        have hi : i = 0 := Subsingleton.elim i 0; subst hi
        right; left; left; exact ⟨gs, hgs, rfl⟩
      | T i =>
        have hi : i = 0 := Subsingleton.elim i 0; subst hi
        right; left; right; exact ⟨gs, hgs, rfl⟩
      | Tdag i =>
        have hi : i = 0 := Subsingleton.elim i 0; subst hi
        right; right; exact ⟨gs, hgs, rfl⟩
      | CNOT ctrl tgt hne => exact False.elim (hne (Subsingleton.elim ctrl tgt))

/-- Every `w : List (CliffordTGate 1)` has an exact `FQRep w q_w`. -/
private lemma exists_FQRep_word (w : List (CliffordTGate 1)) : ∃ q_w : FQuat, FQRep w q_w := by
  let B := w.length + 16
  have hB : (2 : ℝ) ^ (-(B : ℝ)) ≤ 1 / 64 := by
    rw [show (1 / 64 : ℝ) = (2 : ℝ) ^ (-(6 : ℝ)) by norm_num]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp only [B]; push_cast; linarith)
  have hsmall : 64 * (w.length : ℝ) * (2 : ℝ) ^ (-(B : ℝ)) ≤ 1 / 2 := by
    have hpow : (w.length : ℝ) ≤ (2 : ℝ) ^ w.length := by
      exact_mod_cast (Nat.lt_two_pow_self (n := w.length)).le
    have h2B : (2 : ℝ) ^ (-(B : ℝ)) = ((2 : ℝ) ^ w.length)⁻¹ * (2 : ℝ) ^ (-(16 : ℝ)) := by
      dsimp only [B]
      rw [← Real.rpow_natCast (2 : ℝ) w.length, ← Real.rpow_neg (by norm_num),
        ← Real.rpow_add (by norm_num)]
      congr 1; push_cast; ring
    rw [h2B]
    have hinv : (w.length : ℝ) * ((2 : ℝ) ^ w.length)⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ (by positivity)]; simpa using hpow
    have h64 : (64 : ℝ) * (2 : ℝ) ^ (-(16 : ℝ)) ≤ 1 / 2 := by norm_num
    calc 64 * (w.length : ℝ) * (((2 : ℝ) ^ w.length)⁻¹ * (2 : ℝ) ^ (-(16 : ℝ)))
        = (64 * (2 : ℝ) ^ (-(16 : ℝ))) * ((w.length : ℝ) * ((2 : ℝ) ^ w.length)⁻¹) := by ring
      _ ≤ (1 / 2) * 1 := mul_le_mul h64 hinv (by positivity) (by norm_num)
      _ = 1 / 2 := mul_one _
  obtain ⟨q_w, hrep, _⟩ := fpEval1QWordC_spec hB w hsmall
  exact ⟨q_w, hrep⟩

/-- Existence of a universal fixed `1/512`-net of `S³` (completely independent of `q`, `p`, and `U_hat`!). -/
private lemma skBaseNet_exists : ∃ net : List (List (CliffordTGate 1)), IsBaseNet512 net := by
  refine ⟨all1QWordsUpTo (skSU2Const * 19 ^ 4), ?_⟩
  intro q hq
  obtain ⟨w, φ, hlen, herr⟩ := sk_su2_synth_mat (fqMat q) (fqMat_mem_unitary hq) 19 (by norm_num)
  have hw_mem : w ∈ all1QWordsUpTo (skSU2Const * 19 ^ 4) := mem_all1QWordsUpTo _ w hlen
  obtain ⟨q_w, hrep_w⟩ := exists_FQRep_word w
  obtain ⟨φ_w, hφ_w⟩ := hrep_w.2
  -- Show `fqDist q_w q ≤ 1/512 ∨ fqDist (fqNeg q_w) q ≤ 1/512`
  let ζ : ℂ := Complex.exp (Complex.I * ((φ - φ_w : ℝ) : ℂ))
  have hζ_norm : ‖ζ‖ = 1 := by dsimp only [ζ]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  have hdiff_eq : Complex.exp (Complex.I * (φ : ℂ)) • eval1QWord w - fqMat q =
      ζ • fqMat q_w - fqMat q := by
    have h1 : Complex.exp (Complex.I * (φ : ℂ)) • eval1QWord w = ζ • fqMat q_w := by
      dsimp only [ζ]
      rw [← hφ_w, smul_smul, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [h1]
  rw [hdiff_eq] at herr
  let r : FQuat := fqMul q (fqConj q_w)
  have hr_norm : fqNormSq r = 1 := by
    dsimp only [r]; rw [fqNormSq_mul, fqNormSq_conj, hq, hrep_w.1, mul_one]
  have hM_norm : ‖ζ • (1 : Matrix Qubit Qubit ℂ) - fqMat r‖ ≤ (2 : ℝ) ^ (-(19 : ℝ)) := by
    have hfac : ζ • (1 : Matrix Qubit Qubit ℂ) - fqMat r = (ζ • fqMat q_w - fqMat q) * fqMat (fqConj q_w) := by
      dsimp only [r]
      rw [Matrix.sub_mul, Matrix.smul_mul, ← fqMat_mul, fqMul_conj hrep_w.1, fqMat_one, ← fqMat_mul]
    rw [hfac]
    calc ‖(ζ • fqMat q_w - fqMat q) * fqMat (fqConj q_w)‖
        ≤ ‖ζ • fqMat q_w - fqMat q‖ * ‖fqMat (fqConj q_w)‖ := Matrix.l2_opNorm_mul _ _
      _ = ‖ζ • fqMat q_w - fqMat q‖ := by
          rw [l2_opNorm_fqMat, fqNorm_of_sq_one (by rw [fqNormSq_conj]; exact hrep_w.1), mul_one]
      _ ≤ (2 : ℝ) ^ (-(19 : ℝ)) := herr
  have hentry_le : ∀ i j : Qubit, ‖(ζ • (1 : Matrix Qubit Qubit ℂ) - fqMat r) i j‖ ≤ (2 : ℝ) ^ (-(19 : ℝ)) := by
    intro i j
    set M := ζ • (1 : Matrix Qubit Qubit ℂ) - fqMat r
    let ej : EuclideanSpace ℂ Qubit := WithLp.toLp 2 (fun k => if k = j then (1 : ℂ) else 0)
    have hej_norm : ‖ej‖ = 1 := by
      have hsq : ‖ej‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        rw [Finset.sum_eq_single j]
        · simp [ej]
        · intro k _ hk; simp [ej, hk]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      nlinarith only [hsq, norm_nonneg ej]
    have hrow : ‖M i j‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M ej‖ := by
      have hsq : ‖M i j‖ ^ 2 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M ej‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine le_trans ?_ (Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ i))
        simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, ej]
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk; simp [hk]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      nlinarith only [hsq, norm_nonneg (M i j), norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) M ej)]
    calc ‖M i j‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M ej‖ := hrow
      _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖ * ‖ej‖ := ContinuousLinearMap.le_opNorm _ ej
      _ = ‖M‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM, hej_norm, mul_one]
      _ ≤ (2 : ℝ) ^ (-(19 : ℝ)) := hM_norm
  have h00 : ‖ζ - ((r.w : ℂ) - Complex.I * (r.z : ℂ))‖ ≤ (2 : ℝ) ^ (-(19 : ℝ)) := by
    simpa [fqMat] using hentry_le 0 0
  have h11 : ‖ζ - ((r.w : ℂ) + Complex.I * (r.z : ℂ))‖ ≤ (2 : ℝ) ^ (-(19 : ℝ)) := by
    simpa [fqMat] using hentry_le 1 1
  have hζ_rw : ‖ζ - (r.w : ℂ)‖ ≤ (2 : ℝ) ^ (-(19 : ℝ)) := by
    have h2 : (2 : ℂ) * (ζ - (r.w : ℂ)) =
        (ζ - ((r.w : ℂ) - Complex.I * (r.z : ℂ))) + (ζ - ((r.w : ℂ) + Complex.I * (r.z : ℂ))) := by ring
    have hnorm2 : 2 * ‖ζ - (r.w : ℂ)‖ ≤ 2 * (2 : ℝ) ^ (-(19 : ℝ)) := by
      calc 2 * ‖ζ - (r.w : ℂ)‖ = ‖(2 : ℂ) * (ζ - (r.w : ℂ))‖ := by rw [norm_mul]; norm_num
        _ ≤ _ + _ := by rw [h2]; exact norm_add_le _ _
        _ ≤ 2 * (2 : ℝ) ^ (-(19 : ℝ)) := by linarith only [h00, h11]
    linarith only [hnorm2]
  have hrw_abs : 1 - (2 : ℝ) ^ (-(19 : ℝ)) ≤ |r.w| := by
    have h1 := norm_sub_norm_le ζ (r.w : ℂ)
    rw [hζ_norm, Complex.norm_real, Real.norm_eq_abs] at h1
    linarith only [h1, hζ_rw]
  by_cases hrw0 : 0 ≤ r.w
  · rw [abs_of_nonneg hrw0] at hrw_abs
    refine ⟨w, hw_mem, q_w, hrep_w, ?_⟩
    have hsq : fqDist q_w q ^ 2 ≤ (1 / 512 : ℝ) ^ 2 := by
      have hd : fqDist q_w q = fqDist r fqOne := by
        rw [fqDist_comm]
        have h1 : fqOne = fqMul q_w (fqConj q_w) := (fqMul_conj hrep_w.1).symm
        dsimp only [r]; conv_rhs => rw [h1]
        rw [fqDist_mul_right (by rw [fqNormSq_conj]; exact hrep_w.1)]
      rw [hd, fqDist_one_sq hr_norm]
      have h19 : 2 * (2 : ℝ) ^ (-(19 : ℝ)) = (1 / 512 : ℝ) ^ 2 := by
        rw [Real.rpow_neg (by norm_num)]; norm_num
      rw [← h19]; linarith only [hrw_abs]
    nlinarith only [hsq, fqDist_nonneg q_w q]
  · have hrw_neg : r.w < 0 := lt_of_not_ge hrw0
    rw [abs_of_neg hrw_neg] at hrw_abs
    refine ⟨w, hw_mem, fqNeg q_w, FQRep_neg hrep_w, ?_⟩
    have hsq : fqDist (fqNeg q_w) q ^ 2 ≤ (1 / 512 : ℝ) ^ 2 := by
      have hd : fqDist (fqNeg q_w) q = fqDist (fqNeg r) fqOne := by
        rw [fqDist_comm]
        have h1 : fqOne = fqMul (fqNeg q_w) (fqConj (fqNeg q_w)) :=
          (fqMul_conj (by rw [fqNormSq_neg]; exact hrep_w.1)).symm
        have hrn : fqNeg r = fqMul q (fqConj (fqNeg q_w)) := by
          ext <;> dsimp only [r, fqNeg, fqMul, fqConj] <;> ring
        rw [hrn]; conv_rhs => rw [h1]
        rw [fqDist_mul_right (by rw [fqNormSq_conj, fqNormSq_neg]; exact hrep_w.1)]
      rw [hd, fqDist_one_sq (by rw [fqNormSq_neg]; exact hr_norm)]
      dsimp only [fqNeg]
      have h19 : 2 * (2 : ℝ) ^ (-(19 : ℝ)) = (1 / 512 : ℝ) ^ 2 := by
        rw [Real.rpow_neg (by norm_num)]; norm_num
      rw [← h19]; linarith only [hrw_abs]
    nlinarith only [hsq, fqDist_nonneg (fqNeg q_w) q]

/-- Fixed universal constant `1/512`-net of `S³` (completely independent of `q`, `p`, and `U_hat`!). -/
noncomputable def skBaseNet : List (List (CliffordTGate 1)) :=
  Classical.choose skBaseNet_exists

lemma skBaseNet_is_net : IsBaseNet512 skBaseNet :=
  Classical.choose_spec skBaseNet_exists

/-- Step-counted single-qubit `U(2)` fixed-point synthesis parametric in a base net `net`. -/
def fpSynthU2OfNetC (net : List (List (CliffordTGate 1))) (p B : ℕ)
    (V_hat : Matrix Qubit Qubit FPC) : SynthComp (List (CliffordTGate 1)) :=
  (fpU2FactorC B V_hat).bind fun resF =>
  (fpSynthSU2C net (fpSkDepth p) B resF.2).bind fun resS =>
  SynthComp.pure resS.1

/-- Universal fixed-net constant `fpSU2BaseConst := 81 * netMaxLen skBaseNet ≥ 1`. -/
noncomputable def fpSU2BaseConst : ℕ := 81 * netMaxLen skBaseNet

/-- Universal fixed-net bit-overhead constant `fpSU2NetBits := Nat.clog 2 (64 * netMaxLen skBaseNet + 512) + 8`. -/
noncomputable def fpSU2NetBits : ℕ := Nat.clog 2 (64 * netMaxLen skBaseNet + 512) + 8

/-- Universal fixed-net step-count prefactor. -/
noncomputable def fpSU2StepConst : ℕ :=
  81 * ((skBaseNet.length + 1) * (900 * netMaxLen skBaseNet + 400) + 12000 +
    20 * (netMaxLen skBaseNet + 1)) + 1200

/-- Deterministic single-qubit `U(2)` fixed-point synthesis using the universal fixed `skBaseNet`. -/
noncomputable def fpSynthU2C (p B : ℕ) (V_hat : Matrix Qubit Qubit FPC) :
    SynthComp (List (CliffordTGate 1)) :=
  fpSynthU2OfNetC skBaseNet p B V_hat

lemma fpSynthU2C_len_steps {p : ℕ} (hp : 1 ≤ p) (B : ℕ) (V_hat : Matrix Qubit Qubit FPC) :
    (fpSynthU2C p B V_hat).val.length ≤ fpSU2BaseConst * p ^ 4 ∧
    (fpSynthU2C p B V_hat).steps ≤ fpSU2StepConst * p ^ 4 * (B + 16) ^ 2 ∧
    1 ≤ (fpSynthU2C p B V_hat).steps := by
  unfold fpSynthU2C fpSynthU2OfNetC
  simp only [SynthComp.bind_val, SynthComp.bind_steps, SynthComp.pure_val, SynthComp.pure_steps]
  have hf := fpU2FactorC_steps B V_hat
  obtain ⟨hl, hs, hpos⟩ := fpSynthSU2C_len_steps skBaseNet (fpSkDepth p) B (fpU2FactorC B V_hat).val.2
  have h5 := five_pow_fpSkDepth_le hp
  have hp4 : 1 ≤ p ^ 4 := Nat.one_le_pow 4 p hp
  have hB2 : 1 ≤ (B + 16) ^ 2 := by
    have h : 1 ≤ B + 16 := Nat.le_trans (by norm_num : 1 ≤ 16) (Nat.le_add_left 16 B)
    nlinarith only [h]
  refine ⟨?_, ?_, by omega⟩
  · dsimp only [fpSU2BaseConst]
    calc _ ≤ 5 ^ fpSkDepth p * netMaxLen skBaseNet := hl
      _ ≤ (81 * p ^ 4) * netMaxLen skBaseNet := Nat.mul_le_mul_right _ h5
      _ = 81 * netMaxLen skBaseNet * p ^ 4 := by ring
  · dsimp only [fpSU2StepConst]
    have hstep1 : (fpSynthSU2C skBaseNet (fpSkDepth p) B (fpU2FactorC B V_hat).val.2).steps ≤
        (81 * p ^ 4) * (((skBaseNet.length + 1) * (900 * netMaxLen skBaseNet + 400) + 12000) *
          (B + 16) ^ 2 + 20 * (netMaxLen skBaseNet + 1)) :=
      hs.trans (Nat.mul_le_mul_right _ h5)
    have h20 : 20 * (netMaxLen skBaseNet + 1) ≤ 20 * (netMaxLen skBaseNet + 1) * (B + 16) ^ 2 :=
      Nat.le_mul_of_pos_right _ (by omega)
    have hstep2 : (fpSynthSU2C skBaseNet (fpSkDepth p) B (fpU2FactorC B V_hat).val.2).steps ≤
        81 * ((skBaseNet.length + 1) * (900 * netMaxLen skBaseNet + 400) + 12000 +
          20 * (netMaxLen skBaseNet + 1)) * p ^ 4 * (B + 16) ^ 2 := by
      refine hstep1.trans ?_
      have hadd := Nat.add_le_add_left h20
        (((skBaseNet.length + 1) * (900 * netMaxLen skBaseNet + 400) + 12000) * (B + 16) ^ 2)
      have hmul := Nat.mul_le_mul_left (81 * p ^ 4) hadd
      calc _ ≤ (81 * p ^ 4) *
            (((skBaseNet.length + 1) * (900 * netMaxLen skBaseNet + 400) + 12000) * (B + 16) ^ 2 +
              20 * (netMaxLen skBaseNet + 1) * (B + 16) ^ 2) := hmul
        _ = _ := by ring
    have hf' : (fpU2FactorC B V_hat).steps ≤ 1200 * p ^ 4 * (B + 16) ^ 2 := by
      calc (fpU2FactorC B V_hat).steps ≤ 1200 * (B + 16) ^ 2 := hf
        _ = 1200 * 1 * (B + 16) ^ 2 := by ring
        _ ≤ 1200 * p ^ 4 * (B + 16) ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1200 hp4)
    calc (fpU2FactorC B V_hat).steps + (fpSynthSU2C skBaseNet (fpSkDepth p) B (fpU2FactorC B V_hat).val.2).steps
        ≤ 1200 * p ^ 4 * (B + 16) ^ 2 +
          81 * ((skBaseNet.length + 1) * (900 * netMaxLen skBaseNet + 400) + 12000 +
            20 * (netMaxLen skBaseNet + 1)) * p ^ 4 * (B + 16) ^ 2 := Nat.add_le_add hf' hstep2
      _ = _ := by ring

/-- **Uniform Fixed-Point Single-Qubit `U(2)` Synthesis Theorem (`fpSynthU2C_spec`):**
    given working precision `B ≥ 620 * p + fpSU2NetBits + 64`, for ANY exact `V ∈ U(2)`
    with entrywise error `≤ 2 ^ (-(600 * p + 32))` from `V_hat`, the SAME word
    `w := (fpSynthU2C p B V_hat).val` approximates `V` up to global phase to L2 operator norm
    `≤ 2^(-p)`. -/
lemma fpSynthU2C_spec {p B : ℕ} (hp : 1 ≤ p)
    (hB : 620 * p + fpSU2NetBits + 64 ≤ B)
    {V_hat : Matrix Qubit Qubit FPC} {V : Matrix Qubit Qubit ℂ}
    (hV : V ∈ Matrix.unitaryGroup Qubit ℂ)
    (happrox : ∀ a b : Qubit, ‖decodeFiniteEntry B (V_hat a b) - V a b‖ ≤
      (2 : ℝ) ^ (-((600 * p + 32 : ℕ) : ℝ))) :
    ∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) • eval1QWord (fpSynthU2C p B V_hat).val - V‖ ≤
        (2 : ℝ) ^ (-(p : ℝ)) := by
  have hδ_le : (2 : ℝ) ^ (-((600 * p + 32 : ℕ) : ℝ)) ≤ 1 / 256 := by
    rw [show (1 / 256 : ℝ) = (2 : ℝ) ^ (-(8 : ℝ)) by norm_num]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num); push_cast; linarith
  have hB_le : (2 : ℝ) ^ (-(B : ℝ)) ≤ 1 / 1024 := by
    rw [show (1 / 1024 : ℝ) = (2 : ℝ) ^ (-(10 : ℝ)) by norm_num]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : (10 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (by omega : 10 ≤ B)
    linarith only [this]
  obtain ⟨ζ, φV, q, _, _, hq_norm, hV_eq, _, hq_err⟩ :=
    fpU2FactorC_spec hV (by positivity) hδ_le hB_le happrox
  set k := fpSkDepth p
  have h32k : (3 / 2 : ℝ) ^ k ≤ 3 * (p : ℝ) := three_halves_pow_fpSkDepth_le hp
  have hB_in : 4096 * ((2 : ℝ) ^ (-((600 * p + 32 : ℕ) : ℝ)) + (2 : ℝ) ^ (-(B : ℝ))) ≤ fpSkInTol k := by
    have hleB : (2 : ℝ) ^ (-(B : ℝ)) ≤ (2 : ℝ) ^ (-((600 * p + 32 : ℕ) : ℝ)) :=
      two_rpow_neg_antitone (by omega)
    dsimp only [fpSkInTol]
    calc 4096 * ((2 : ℝ) ^ (-((600 * p + 32 : ℕ) : ℝ)) + (2 : ℝ) ^ (-(B : ℝ)))
        ≤ (2 : ℝ) ^ (13 : ℝ) * (2 : ℝ) ^ (-((600 * p + 32 : ℕ) : ℝ)) := by
          have : (2 : ℝ) ^ (13 : ℝ) = 8192 := by norm_num
          linarith only [hleB, this]
      _ = (2 : ℝ) ^ (13 - ((600 * p + 32 : ℕ) : ℝ)) := by
          rw [← Real.rpow_add (by norm_num), sub_eq_add_neg]
      _ ≤ (2 : ℝ) ^ (-200 * (3 / 2 : ℝ) ^ k) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          push_cast; linarith only [h32k]
  have hB_shift : 4 * skExpBound k + 16 ≤ B := by
    have hle := skExpBound_le k
    have hr : (4 * skExpBound k + 16 : ℝ) ≤ (B : ℝ) := by
      have hBr : (620 * p + 64 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (by omega : 620 * p + 64 ≤ B)
      linarith only [hle, h32k, hBr]
    exact_mod_cast hr
  have hB_tol : ((6 : ℝ) ^ k * (64 * (netMaxLen skBaseNet : ℝ) + 512)) * (2 : ℝ) ^ (-(B : ℝ)) ≤
      fpSkInTol k := by
    have h6_le : (6 : ℝ) ^ k ≤ (2 : ℝ) ^ (3 * (k : ℝ)) := by
      have h8 : (2 : ℝ) ^ (3 * (k : ℝ)) = (8 : ℝ) ^ k := by
        rw [show (3 * (k : ℝ)) = ((3 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, pow_mul]
        norm_num
      rw [h8]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have hk_le : (k : ℝ) ≤ 2 * (p : ℝ) + 2 := by exact_mod_cast fpSkDepth_le_two_p p
    have hnet_le : (64 * (netMaxLen skBaseNet : ℝ) + 512) ≤ (2 : ℝ) ^ (fpSU2NetBits : ℝ) := by
      have hclog : 64 * netMaxLen skBaseNet + 512 ≤ 2 ^ Nat.clog 2 (64 * netMaxLen skBaseNet + 512) :=
        Nat.le_pow_clog (by norm_num) _
      have hpow : 2 ^ Nat.clog 2 (64 * netMaxLen skBaseNet + 512) ≤ 2 ^ fpSU2NetBits :=
        Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ 8)
      have hnat : ((64 * netMaxLen skBaseNet + 512 : ℕ) : ℝ) ≤ ((2 ^ fpSU2NetBits : ℕ) : ℝ) := by
        exact_mod_cast hclog.trans hpow
      push_cast at hnat; rwa [Real.rpow_natCast]
    dsimp only [fpSkInTol]
    calc ((6 : ℝ) ^ k * (64 * (netMaxLen skBaseNet : ℝ) + 512)) * (2 : ℝ) ^ (-(B : ℝ))
        ≤ ((2 : ℝ) ^ (3 * (k : ℝ)) * (2 : ℝ) ^ (fpSU2NetBits : ℝ)) * (2 : ℝ) ^ (-(B : ℝ)) := by
          gcongr
      _ = (2 : ℝ) ^ (3 * (k : ℝ) + (fpSU2NetBits : ℝ) - (B : ℝ)) := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num), sub_eq_add_neg]
      _ ≤ (2 : ℝ) ^ (-200 * (3 / 2 : ℝ) ^ k) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have hBr : (620 * p + fpSU2NetBits + 64 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
          linarith only [h32k, hk_le, hBr]
  obtain ⟨q_w, hrep_w, hdist_w, _⟩ := fpSynthSU2C_spec skBaseNet_is_net k B
    (fpU2FactorC B V_hat).val.2 q hq_norm (hq_err.trans hB_in) hB_shift hB_tol
  obtain ⟨φw, hφw⟩ := hrep_w.2
  refine ⟨φV + φw, ?_⟩
  have hphase : Complex.exp (Complex.I * ((φV + φw : ℝ) : ℂ)) • eval1QWord (fpSynthU2C p B V_hat).val - V =
      Complex.exp (Complex.I * (φV : ℂ)) • (fqMat q_w - fqMat q) := by
    have hw_eq : (fpSynthU2C p B V_hat).val = (fpSynthSU2C skBaseNet k B (fpU2FactorC B V_hat).val.2).val.1 := by
      unfold fpSynthU2C fpSynthU2OfNetC
      simp only [SynthComp.bind_val, SynthComp.pure_val]
      rfl
    rw [hw_eq, hV_eq, ← hφw, smul_sub, smul_smul, ← Complex.exp_add]
    congr 3; push_cast; ring
  have hexp_norm : ‖Complex.exp (Complex.I * (φV : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I φV
  rw [hphase, norm_smul, hexp_norm, one_mul, l2_opNorm_fqMat_sub]
  refine hdist_w.trans ?_
  dsimp only [fpSkEps]
  have hpow : (2 : ℝ) ^ (-2 * (3 / 2 : ℝ) ^ k) ≤ (2 : ℝ) ^ (-(p : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [fpSkDepth_ge p])
  have hpos : 0 < (2 : ℝ) ^ (-2 * (3 / 2 : ℝ) ^ k) := by positivity
  linarith only [hpow, hpos]

end FixedPointSU2Synth

/-! ## Section 2: Fixed-Point Algebraic `U(2)` Square Root & Barenco 4.3 -/

section FixedPointBarenco43

/-- Convert fixed-point `(ξ, q)` to the `2 × 2` fixed-point matrix `ξ • fqMat q`. -/
def fpSmulQuatMatC (B : ℕ) (xi : FPC) (q : FPQ) : SynthComp (Matrix Qubit Qubit FPC) :=
  (fpNegC B q.z).bind fun nz =>
  (fpNegC B q.y).bind fun ny =>
  (fpNegC B q.x).bind fun nx =>
  (fpcMulC B xi (q.w, nz)).bind fun m00 =>
  (fpcMulC B xi (ny, nx)).bind fun m01 =>
  (fpcMulC B xi (q.y, nx)).bind fun m10 =>
  (fpcMulC B xi (q.w, q.z)).bind fun m11 =>
  SynthComp.pure !![m00, m01; m10, m11]

lemma fpSmulQuatMatC_steps (B : ℕ) (xi : FPC) (q : FPQ) :
    (fpSmulQuatMatC B xi q).steps ≤ 700 * (B + 16) ^ 2 := by
  unfold fpSmulQuatMatC
  simp only [SynthComp.bind_steps, SynthComp.pure_steps, fpcMulC, fpMulC, fpAddC, fpSubC, fpNegC]
  nlinarith only

private lemma fpSmulQuatMatC_err {B : ℕ} {xiH : FPC} {qH : FPQ} {xi : ℂ} {q : FQuat} {ex eq : ℝ}
    (hxi : ‖xi‖ = 1) (hq : fqNormSq q = 1) (_hex0 : 0 ≤ ex) (heq0 : 0 ≤ eq) (hex1 : ex ≤ 1)
    (hxi_err : ‖decodeFiniteEntry B xiH - xi‖ ≤ ex)
    (hq_err : fqDist (decodeFPQ B qH) q ≤ eq) :
    ∀ a b : Qubit,
      ‖decodeFiniteEntry B ((fpSmulQuatMatC B xiH qH).val a b) - (xi • fqMat q) a b‖ ≤
        ex + 4 * eq + 4 * (2 : ℝ) ^ (-(B : ℝ)) := by
  have hxiH_le2 : ‖decodeFiniteEntry B xiH‖ ≤ 2 := by
    have := norm_sub_norm_le (decodeFiniteEntry B xiH) xi
    linarith only [this, hxi_err, hxi, hex1]
  have hq_comp : |dyadic B qH.w - q.w| ≤ eq ∧ |dyadic B qH.x - q.x| ≤ eq ∧
      |dyadic B qH.y - q.y| ≤ eq ∧ |dyadic B qH.z - q.z| ≤ eq := by
    have hsq := pow_le_pow_left₀ (fqDist_nonneg _ _) hq_err 2
    rw [fqDist, fqNorm_sq] at hsq; dsimp only [fqNormSq, fqSub, decodeFPQ] at hsq
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← Real.sqrt_sq_eq_abs]
      exact (Real.sqrt_le_sqrt (by nlinarith only [hsq, sq_nonneg (dyadic B qH.x - q.x), sq_nonneg (dyadic B qH.y - q.y), sq_nonneg (dyadic B qH.z - q.z)])).trans_eq (Real.sqrt_sq heq0)
    · rw [← Real.sqrt_sq_eq_abs]
      exact (Real.sqrt_le_sqrt (by nlinarith only [hsq, sq_nonneg (dyadic B qH.w - q.w), sq_nonneg (dyadic B qH.y - q.y), sq_nonneg (dyadic B qH.z - q.z)])).trans_eq (Real.sqrt_sq heq0)
    · rw [← Real.sqrt_sq_eq_abs]
      exact (Real.sqrt_le_sqrt (by nlinarith only [hsq, sq_nonneg (dyadic B qH.w - q.w), sq_nonneg (dyadic B qH.x - q.x), sq_nonneg (dyadic B qH.z - q.z)])).trans_eq (Real.sqrt_sq heq0)
    · rw [← Real.sqrt_sq_eq_abs]
      exact (Real.sqrt_le_sqrt (by nlinarith only [hsq, sq_nonneg (dyadic B qH.w - q.w), sq_nonneg (dyadic B qH.x - q.x), sq_nonneg (dyadic B qH.y - q.y)])).trans_eq (Real.sqrt_sq heq0)
  have hq_entry_le1 : ∀ a b : Qubit, ‖fqMat q a b‖ ≤ 1 := fun a b => by
    have hU : (fqMat q)ᴴ * fqMat q = 1 := Matrix.mem_unitaryGroup_iff'.mp (fqMat_mem_unitary hq)
    have hbb : ((fqMat q)ᴴ * fqMat q) b b = 1 := by rw [hU, Matrix.one_apply_eq]
    have hsum : ∑ c : Qubit, ‖fqMat q c b‖ ^ 2 = 1 := by
      have hre := congrArg Complex.re hbb
      rw [Matrix.mul_apply, Complex.re_sum, Complex.one_re] at hre
      rw [← hre]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Matrix.conjTranspose_apply, mul_comm, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hterm : ‖fqMat q a b‖ ^ 2 ≤ 1 := by
      rw [← hsum]; exact Finset.single_le_sum (fun c _ => sq_nonneg ‖fqMat q c b‖) (Finset.mem_univ a)
    nlinarith only [hterm, norm_nonneg (fqMat q a b)]
  have hstep : ∀ (zH : FPC) (z : ℂ), ‖decodeFiniteEntry B zH - z‖ ≤ 2 * eq → ‖z‖ ≤ 1 →
      ‖decodeFiniteEntry B (fpcMulC B xiH zH).val - xi * z‖ ≤
        ex + 4 * eq + 4 * (2 : ℝ) ^ (-(B : ℝ)) := fun zH z hz hz1 => by
    have hm1 := decodeFiniteEntry_mul_err B xiH zH
    have hm2 := complex_mul_sub_le (decodeFiniteEntry B xiH) xi (decodeFiniteEntry B zH) z
    have htri : decodeFiniteEntry B (fpcMulC B xiH zH).val - xi * z =
        (decodeFiniteEntry B (fpcMulC B xiH zH).val - decodeFiniteEntry B xiH * decodeFiniteEntry B zH) +
        (decodeFiniteEntry B xiH * decodeFiniteEntry B zH - xi * z) := by ring
    rw [htri]
    have hA := mul_le_mul hxiH_le2 hz (norm_nonneg _) (by norm_num)
    have hB' := mul_le_mul hz1 hxi_err (norm_nonneg _) (by norm_num)
    exact (norm_add_le _ _).trans (by linarith only [hm1, hm2, hA, hB'])
  intro a b
  fin_cases a <;> fin_cases b
  · refine hstep (qH.w, -qH.z) (fqMat q 0 0) ?_ (hq_entry_le1 0 0)
    refine (complex_norm_le_abs_add _).trans ?_
    simp [decodeFiniteEntry, fqMat, dyadic_neg]
    rw [show -dyadic B qH.z + q.z = -(dyadic B qH.z - q.z) by ring, abs_neg]
    linarith only [hq_comp.1, hq_comp.2.2.2]
  · refine hstep (-qH.y, -qH.x) (fqMat q 0 1) ?_ (hq_entry_le1 0 1)
    refine (complex_norm_le_abs_add _).trans ?_
    simp [decodeFiniteEntry, fqMat, dyadic_neg]
    have h1 : |-dyadic B qH.y + q.y| = |dyadic B qH.y - q.y| := by
      rw [show -dyadic B qH.y + q.y = -(dyadic B qH.y - q.y) by ring, abs_neg]
    have h2 : |-dyadic B qH.x + q.x| = |dyadic B qH.x - q.x| := by
      rw [show -dyadic B qH.x + q.x = -(dyadic B qH.x - q.x) by ring, abs_neg]
    linarith only [hq_comp.2.1, hq_comp.2.2.1, h1, h2]
  · refine hstep (qH.y, -qH.x) (fqMat q 1 0) ?_ (hq_entry_le1 1 0)
    refine (complex_norm_le_abs_add _).trans ?_
    simp [decodeFiniteEntry, fqMat, dyadic_neg]
    rw [show -dyadic B qH.x + q.x = -(dyadic B qH.x - q.x) by ring, abs_neg]
    linarith only [hq_comp.2.1, hq_comp.2.2.1]
  · refine hstep (qH.w, qH.z) (fqMat q 1 1) ?_ (hq_entry_le1 1 1)
    refine (complex_norm_le_abs_add _).trans ?_
    simp [decodeFiniteEntry, fqMat]
    linarith only [hq_comp.1, hq_comp.2.2.2]

/-- Step-counted algebraic fixed-point square root of a `2 × 2` approximate unitary `V_hat`.
    Uses ONLY `+, -, *, /, √` (zero trig!) with denominators guaranteed `≥ 1`. -/
def fpU2SqrtC (B : ℕ) (V_hat : Matrix Qubit Qubit FPC) :
    SynthComp (Matrix Qubit Qubit FPC) :=
  (fpU2FactorC B V_hat).bind fun res =>
  let zeta_hat := res.1
  let q_hat := res.2
  (fpcConjC B zeta_hat).bind fun zeta_conj =>
  (fpUnitSqrtC B zeta_conj).bind fun xi0 =>
  (fpCmpLeC B 0 q_hat.w).bind fun hge =>
  if hge then
    (fpAddC B (fpOne B) q_hat.w).bind fun opw =>
    (fpDoubleC B opw).bind fun r2 =>
    (fpSqrtC B r2).bind fun r =>
    (fpDivC B opw r).bind fun ww =>
    (fpDivC B q_hat.x r).bind fun wx =>
    (fpDivC B q_hat.y r).bind fun wy =>
    (fpDivC B q_hat.z r).bind fun wz =>
    fpSmulQuatMatC B xi0 ⟨ww, wx, wy, wz⟩
  else
    -- Negate `q_hat` so `-q_hat.w > 0`, take `√(-q_hat)`, and multiply phase `xi0` by `i`!
    (fpqNegC B q_hat).bind fun qn =>
    (fpAddC B (fpOne B) qn.w).bind fun opw =>
    (fpDoubleC B opw).bind fun r2 =>
    (fpSqrtC B r2).bind fun r =>
    (fpDivC B opw r).bind fun ww =>
    (fpDivC B qn.x r).bind fun wx =>
    (fpDivC B qn.y r).bind fun wy =>
    (fpDivC B qn.z r).bind fun wz =>
    (fpNegC B xi0.2).bind fun nxi_im =>
    fpSmulQuatMatC B (nxi_im, xi0.1) ⟨ww, wx, wy, wz⟩

lemma fpU2SqrtC_steps (B : ℕ) (V_hat : Matrix Qubit Qubit FPC) :
    (fpU2SqrtC B V_hat).steps ≤ 2500 * (B + 16) ^ 2 := by
  unfold fpU2SqrtC
  have h1 := fpU2FactorC_steps B V_hat
  have hqn : ∀ q : FPQ, (fpqNegC B q).steps = 16 * (B + 16) := fun _ => by
    simp only [fpqNegC, fpNegC, SynthComp.bind_steps, SynthComp.pure_steps]; ring
  have hcj : ∀ z : FPC, (fpcConjC B z).steps = 4 * (B + 16) := fun _ => by
    simp [fpcConjC, fpNegC]
  have h_ite : ∀ {α : Type} (c : Bool) (t e : SynthComp α),
      (if c = true then t else e).steps = if c = true then t.steps else e.steps :=
    fun c t e => by cases c <;> rfl
  have h_ite_le : ∀ (c : Bool) (a b N : ℕ), a ≤ N → b ≤ N →
      (if c = true then a else b) ≤ N :=
    fun c a b N ha hb => by cases c <;> simp [ha, hb]
  have hB16 : 16 ≤ B + 16 := by omega
  simp only [SynthComp.bind_steps, h_ite, hcj, hqn, fpCmpLeC, fpAddC, fpDoubleC, fpSqrtC, fpDivC, fpNegC]
  refine le_trans (Nat.add_le_add h1 (Nat.add_le_add le_rfl (Nat.add_le_add (fpUnitSqrtC_steps B _)
    (Nat.add_le_add le_rfl (h_ite_le _ _ _ (880 * (B + 16) ^ 2) ?_ ?_))))) (by nlinarith only [hB16])
  · refine le_trans (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl
      (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl
      (Nat.add_le_add le_rfl (fpSmulQuatMatC_steps B _ _)))))))) ?_
    nlinarith only [hB16]
  · refine le_trans (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl
      (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl
      (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (fpSmulQuatMatC_steps B _ _)))))))))) ?_
    nlinarith only [hB16]

private lemma quat_sqrt_half_err {B : ℕ} {qH : FPQ} {q : FQuat} {δ : ℝ}
    (hq : fqNormSq q = 1) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 8) (hB : (2 : ℝ) ^ (-(B : ℝ)) ≤ 1 / 64)
    (hge : 0 ≤ qH.w) (herr : fqDist (decodeFPQ B qH) q ≤ δ) :
    let r := Real.sqrt (2 * (1 + q.w))
    let w : FQuat := ⟨(1 + q.w) / r, q.x / r, q.y / r, q.z / r⟩
    fqNormSq w = 1 ∧ fqMul w w = q ∧
    fqDist (decodeFPQ B
      ⟨(fpDivC B (fpOne B + qH.w) (fpSqrtC B (2 * (fpOne B + qH.w))).val).val,
       (fpDivC B qH.x (fpSqrtC B (2 * (fpOne B + qH.w))).val).val,
       (fpDivC B qH.y (fpSqrtC B (2 * (fpOne B + qH.w))).val).val,
       (fpDivC B qH.z (fpSqrtC B (2 * (fpOne B + qH.w))).val).val⟩) w ≤
      64 * (δ + (2 : ℝ) ^ (-(B : ℝ))) := by
  set εB : ℝ := (2 : ℝ) ^ (-(B : ℝ))
  have hB' : εB ≤ 1 / 64 := hB
  have hεB0 : 0 < εB := two_rpow_neg_pos B
  have hq_comp : |dyadic B qH.w - q.w| ≤ δ ∧ |dyadic B qH.x - q.x| ≤ δ ∧
      |dyadic B qH.y - q.y| ≤ δ ∧ |dyadic B qH.z - q.z| ≤ δ := by
    have hsq := pow_le_pow_left₀ (fqDist_nonneg _ _) herr 2
    rw [fqDist, fqNorm_sq] at hsq; dsimp only [fqNormSq, fqSub, decodeFPQ] at hsq
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← Real.sqrt_sq_eq_abs]
      exact (Real.sqrt_le_sqrt (by nlinarith only [hsq, sq_nonneg (dyadic B qH.x - q.x), sq_nonneg (dyadic B qH.y - q.y), sq_nonneg (dyadic B qH.z - q.z)])).trans_eq (Real.sqrt_sq hδ0)
    · rw [← Real.sqrt_sq_eq_abs]
      exact (Real.sqrt_le_sqrt (by nlinarith only [hsq, sq_nonneg (dyadic B qH.w - q.w), sq_nonneg (dyadic B qH.y - q.y), sq_nonneg (dyadic B qH.z - q.z)])).trans_eq (Real.sqrt_sq hδ0)
    · rw [← Real.sqrt_sq_eq_abs]
      exact (Real.sqrt_le_sqrt (by nlinarith only [hsq, sq_nonneg (dyadic B qH.w - q.w), sq_nonneg (dyadic B qH.x - q.x), sq_nonneg (dyadic B qH.z - q.z)])).trans_eq (Real.sqrt_sq hδ0)
    · rw [← Real.sqrt_sq_eq_abs]
      exact (Real.sqrt_le_sqrt (by nlinarith only [hsq, sq_nonneg (dyadic B qH.w - q.w), sq_nonneg (dyadic B qH.x - q.x), sq_nonneg (dyadic B qH.y - q.y)])).trans_eq (Real.sqrt_sq hδ0)
  have hqw_lo : -(1 / 4 : ℝ) ≤ q.w := by
    have hw_nn : 0 ≤ dyadic B qH.w := (dyadic_nonneg_iff B qH.w).mpr hge
    linarith only [hw_nn, (abs_le.mp hq_comp.1).2, hδ]
  have h2opw_lo : (3 / 2 : ℝ) ≤ 2 * (1 + q.w) := by linarith only [hqw_lo]
  set r := Real.sqrt (2 * (1 + q.w))
  have hr_lo : (1 : ℝ) ≤ r := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith only [h2opw_lo])
  have hr_sq : r ^ 2 = 2 * (1 + q.w) := Real.sq_sqrt (by linarith only [h2opw_lo])
  have hr_pos : 0 < r := by linarith only [hr_lo]
  let w : FQuat := ⟨(1 + q.w) / r, q.x / r, q.y / r, q.z / r⟩
  have hw_norm : fqNormSq w = 1 := by
    dsimp only [fqNormSq, w]; dsimp only [fqNormSq] at hq
    field_simp [hr_pos.ne']
    linear_combination hq - hr_sq
  have hw_sq : fqMul w w = q := by
    dsimp only [fqNormSq] at hq
    ext <;> dsimp only [fqMul, w] <;> field_simp [hr_pos.ne']
    · linear_combination -hq - q.w * hr_sq
    · linear_combination -q.x * hr_sq
    · linear_combination -q.y * hr_sq
    · linear_combination -q.z * hr_sq
  refine ⟨hw_norm, hw_sq, ?_⟩
  set opwI := fpOne B + qH.w
  set r2I := 2 * opwI
  set rI := (fpSqrtC B r2I).val
  have hr2I_nn : 0 ≤ r2I := by
    dsimp only [r2I, opwI, fpOne]; positivity
  have hr2I_err : |dyadic B r2I - 2 * (1 + q.w)| ≤ 2 * δ := by
    have : dyadic B r2I - 2 * (1 + q.w) = 2 * (dyadic B qH.w - q.w) := by
      dsimp only [r2I, opwI]; rw [dyadic_double, dyadic_add, dyadic_one]; ring
    rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [hq_comp.1]
  have hrI_err : |dyadic B rI - r| ≤ 2 * δ + εB := by
    have hsq1 : |dyadic B rI - Real.sqrt (dyadic B r2I)| ≤ εB := dyadic_sqrt_err B r2I hr2I_nn
    have hlip := abs_sqrt_sub_le (a := 2 * (1 + q.w)) (b := dyadic B r2I) (by linarith only [h2opw_lo])
      ((dyadic_nonneg_iff B r2I).mpr hr2I_nn)
    rw [abs_sub_comm (2 * (1 + q.w))] at hlip
    have hdiv : |dyadic B r2I - 2 * (1 + q.w)| / r ≤ 2 * δ := by
      calc _ ≤ (2 * δ) / 1 := div_le_div₀ (by positivity) hr2I_err (by norm_num) hr_lo
        _ = 2 * δ := div_one _
    have htri : dyadic B rI - r = (dyadic B rI - Real.sqrt (dyadic B r2I)) +
        (Real.sqrt (dyadic B r2I) - r) := by ring
    rw [htri]; refine (abs_add_le _ _).trans ?_
    rw [abs_sub_comm (Real.sqrt (dyadic B r2I)) r]; linarith only [hsq1, hlip, hdiv]
  have hrI_lo : (1 / 2 : ℝ) ≤ dyadic B rI := by
    linarith only [hr_lo, (abs_le.mp hrI_err).1, hδ, hB']
  have hrI_ne : rI ≠ 0 := by intro h0; rw [h0, dyadic_zero] at hrI_lo; linarith
  have hcomp_div : ∀ (aI : ℤ) (a : ℝ), |dyadic B aI - a| ≤ δ → |a| ≤ 2 →
      |dyadic B (fpDivC B aI rI).val - a / r| ≤ 16 * (δ + εB) := fun aI a ha ha2 => by
    have hdiv0 : (fpDivC B aI rI).val = (aI * (2 : ℤ) ^ B) / rI := by simp [fpDivC, hrI_ne]
    rw [hdiv0]
    have hd1 : |dyadic B ((aI * (2 : ℤ) ^ B) / rI) - dyadic B aI / dyadic B rI| ≤ εB :=
      dyadic_div_err B aI rI hrI_ne
    have hd2 := abs_div_sub_div_le (x := dyadic B aI) (y := a) (r := dyadic B rI) (s := r)
      (by linarith only [hrI_lo]) hr_pos
    have ht1 : |dyadic B aI - a| / dyadic B rI ≤ 2 * δ := by
      calc _ ≤ δ / (1 / 2) := div_le_div₀ hδ0 ha (by norm_num) hrI_lo
        _ = 2 * δ := by ring
    have ht2 : |a| * |dyadic B rI - r| / (dyadic B rI * r) ≤ 4 * (2 * δ + εB) := by
      have hnum : |a| * |dyadic B rI - r| ≤ 2 * (2 * δ + εB) :=
        mul_le_mul ha2 hrI_err (abs_nonneg _) (by norm_num)
      have hden : (1 / 2 : ℝ) ≤ dyadic B rI * r := by nlinarith only [hrI_lo, hr_lo]
      calc _ ≤ (2 * (2 * δ + εB)) / (1 / 2) := div_le_div₀ (by positivity) hnum (by norm_num) hden
        _ = 4 * (2 * δ + εB) := by ring
    have htri : dyadic B ((aI * (2 : ℤ) ^ B) / rI) - a / r =
        (dyadic B ((aI * (2 : ℤ) ^ B) / rI) - dyadic B aI / dyadic B rI) +
        (dyadic B aI / dyadic B rI - a / r) := by ring
    rw [htri]; exact (abs_add_le _ _).trans (by linarith only [hd1, hd2, ht1, ht2, hδ0, hεB0])
  have hq_abs : |q.w| ≤ 1 ∧ |q.x| ≤ 1 ∧ |q.y| ≤ 1 ∧ |q.z| ≤ 1 := by
    dsimp only [fqNormSq] at hq
    refine ⟨?_, ?_, ?_, ?_⟩ <;> · rw [abs_le]; constructor <;>
      nlinarith only [hq, sq_nonneg q.w, sq_nonneg q.x, sq_nonneg q.y, sq_nonneg q.z]
  refine (fqNorm_le_sum_abs _).trans ?_
  have hw_e := hcomp_div opwI (1 + q.w)
    (by dsimp only [opwI]; rw [dyadic_add, dyadic_one]; simpa [add_sub_add_left_eq_sub] using hq_comp.1)
    (by exact (abs_add_le _ _).trans (by rw [abs_one]; linarith only [hq_abs.1]))
  have hx_e := hcomp_div qH.x q.x hq_comp.2.1 (by linarith only [hq_abs.2.1])
  have hy_e := hcomp_div qH.y q.y hq_comp.2.2.1 (by linarith only [hq_abs.2.2.1])
  have hz_e := hcomp_div qH.z q.z hq_comp.2.2.2 (by linarith only [hq_abs.2.2.2])
  simp only [fqSub, decodeFPQ]
  linarith only [hw_e, hx_e, hy_e, hz_e]

/-- Exact accuracy of `fpU2SqrtC`: for ANY exact `V ∈ U(2)` within entrywise `δ` of `V_hat`
    (`δ + 2^{-B} ≤ 2^{-18}`), there exists an exact `W ∈ U(2)` with `W * W = V` and
    `∀ a b, ‖decodeFiniteEntry B ((fpU2SqrtC B V_hat).val a b) - W a b‖ ≤ 2 ^ 19 * (δ + 2^{-B})`. -/
lemma fpU2SqrtC_spec {B : ℕ} {V_hat : Matrix Qubit Qubit FPC} {V : Matrix Qubit Qubit ℂ} {δ : ℝ}
    (hV : V ∈ Matrix.unitaryGroup Qubit ℂ) (hδ0 : 0 ≤ δ)
    (hsmall : δ + (2 : ℝ) ^ (-(B : ℝ)) ≤ 1 / 2 ^ 18)
    (happrox : ∀ a b : Qubit, ‖decodeFiniteEntry B (V_hat a b) - V a b‖ ≤ δ) :
    ∃ W : Matrix Qubit Qubit ℂ,
      W ∈ Matrix.unitaryGroup Qubit ℂ ∧
      W * W = V ∧
      ∀ a b : Qubit,
        ‖decodeFiniteEntry B ((fpU2SqrtC B V_hat).val a b) - W a b‖ ≤
          (2 : ℝ) ^ (21 : ℕ) * (δ + (2 : ℝ) ^ (-(B : ℝ))) := by
  set εB : ℝ := (2 : ℝ) ^ (-(B : ℝ))
  have hsmall' : δ + εB ≤ 1 / 2 ^ 18 := hsmall
  have hεB0 : 0 < εB := two_rpow_neg_pos B
  have hδ_le : δ ≤ 1 / 256 := by linarith only [hsmall', hεB0]
  have hB_le : εB ≤ 1 / 1024 := by linarith only [hsmall', hδ0]
  obtain ⟨ζ, φ, q, hζ_norm, hφ, hq_norm, hV_eq, hζ_err, hq_err⟩ :=
    fpU2FactorC_spec hV hδ0 hδ_le hB_le happrox
  set zeta_hat := (fpU2FactorC B V_hat).val.1
  set q_hat := (fpU2FactorC B V_hat).val.2
  have hconj_err : ‖decodeFiniteEntry B (fpcConjC B zeta_hat).val - star ζ‖ ≤ 1024 * (δ + εB) := by
    rw [decodeFiniteEntry_conj, ← star_sub, norm_star]; exact hζ_err
  obtain ⟨ξ0, hξ0_norm, hξ0_sq, hξ0_err⟩ := fpUnitSqrtC_spec (B := B)
    (z := (fpcConjC B zeta_hat).val) (u := star ζ) (δ := 1024 * (δ + εB))
    (by rw [norm_star]; exact hζ_norm) (by positivity)
    (by linarith only [hsmall']) (by linarith only [hB_le]) hconj_err
  change ‖decodeFiniteEntry B (fpUnitSqrtC B (fpcConjC B zeta_hat).val).val - ξ0‖ ≤
    32 * (1024 * (δ + εB) + εB) at hξ0_err
  have hξ0_e : ‖decodeFiniteEntry B (fpUnitSqrtC B (fpcConjC B zeta_hat).val).val - ξ0‖ ≤
      (2 : ℝ) ^ (16 : ℕ) * (δ + εB) := by
    refine hξ0_err.trans ?_; linarith only [hδ0, hεB0]
  have hq_le4 : 4096 * (δ + εB) ≤ 1 / 8 := by linarith only [hsmall']
  by_cases hge : 0 ≤ q_hat.w
  · obtain ⟨hw_norm, hw_sq, hw_err⟩ := quat_sqrt_half_err hq_norm (by positivity) hq_le4
      (by linarith only [hB_le]) hge hq_err
    set r := Real.sqrt (2 * (1 + q.w))
    let w : FQuat := ⟨(1 + q.w) / r, q.x / r, q.y / r, q.z / r⟩
    refine ⟨ξ0 • fqMat w, ?_, ?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (star ξ0), Complex.star_def,
        Complex.mul_conj, Complex.normSq_eq_norm_sq, hξ0_norm]
      have h1 : (((1 : ℝ) ^ 2 : ℝ) : ℂ) = 1 := by norm_num
      rw [h1, one_smul]
      exact Matrix.mem_unitaryGroup_iff'.mp (fqMat_mem_unitary hw_norm)
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, hξ0_sq, ← fqMat_mul, hw_sq, ← hφ, ← hV_eq]
    · intro a b
      have hunf : (fpU2SqrtC B V_hat).val =
          (fpSmulQuatMatC B (fpUnitSqrtC B (fpcConjC B zeta_hat).val).val
            ⟨(fpDivC B (fpOne B + q_hat.w) (fpSqrtC B (2 * (fpOne B + q_hat.w))).val).val,
             (fpDivC B q_hat.x (fpSqrtC B (2 * (fpOne B + q_hat.w))).val).val,
             (fpDivC B q_hat.y (fpSqrtC B (2 * (fpOne B + q_hat.w))).val).val,
             (fpDivC B q_hat.z (fpSqrtC B (2 * (fpOne B + q_hat.w))).val).val⟩).val := by
        simp only [fpU2SqrtC, fpCmpLeC_val, fpAddC_val, fpDoubleC_val, SynthComp.bind_val, hge, decide_true,
          ↓reduceIte, zeta_hat, q_hat]
      rw [hunf]
      have hsm := fpSmulQuatMatC_err hξ0_norm hw_norm (by positivity) (by positivity)
        (by linarith only [hsmall']) hξ0_e hw_err a b
      change ‖decodeFiniteEntry B _ - (ξ0 • fqMat w) a b‖ ≤
        (2 : ℝ) ^ (16 : ℕ) * (δ + εB) + 4 * (64 * (4096 * (δ + εB) + εB)) + 4 * εB at hsm
      exact hsm.trans (by linarith only [hδ0, hεB0])
  · set qn_hat := (fpqNegC B q_hat).val
    have hqn_ge : 0 ≤ qn_hat.w := by
      simp only [qn_hat, fpqNegC, fpNegC_val, SynthComp.bind_val, SynthComp.pure_val]; omega
    have hqn_err : fqDist (decodeFPQ B qn_hat) (fqNeg q) ≤ 4096 * (δ + εB) := by
      dsimp only [qn_hat]; rw [decodeFPQ_neg]
      have : fqDist (fqNeg (decodeFPQ B q_hat)) (fqNeg q) = fqDist (decodeFPQ B q_hat) q := by
        dsimp only [fqDist, fqNorm, fqNormSq, fqSub, fqNeg]; congr 1; ring
      rw [this]; exact hq_err
    obtain ⟨hw_norm, hw_sq, hw_err⟩ := quat_sqrt_half_err (by rw [fqNormSq_neg]; exact hq_norm)
      (by positivity) hq_le4 (by linarith only [hB_le]) hqn_ge hqn_err
    set r := Real.sqrt (2 * (1 + (fqNeg q).w))
    let w : FQuat := ⟨(1 + (fqNeg q).w) / r, (fqNeg q).x / r, (fqNeg q).y / r, (fqNeg q).z / r⟩
    let ξ1 : ℂ := Complex.I * ξ0
    have hξ1_norm : ‖ξ1‖ = 1 := by dsimp only [ξ1]; rw [norm_mul, Complex.norm_I, hξ0_norm, one_mul]
    refine ⟨ξ1 • fqMat w, ?_, ?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (star ξ1), Complex.star_def,
        Complex.mul_conj, Complex.normSq_eq_norm_sq, hξ1_norm]
      have h1 : (((1 : ℝ) ^ 2 : ℝ) : ℂ) = 1 := by norm_num
      rw [h1, one_smul]
      exact Matrix.mem_unitaryGroup_iff'.mp (fqMat_mem_unitary hw_norm)
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, show ξ1 ^ 2 = -star ζ by
        dsimp only [ξ1]; rw [mul_pow, Complex.I_sq, hξ0_sq]; ring,
        ← fqMat_mul, hw_sq, fqMat_neg, smul_neg, neg_smul, neg_neg, ← hφ, ← hV_eq]
    · intro a b
      set xi0H := (fpUnitSqrtC B (fpcConjC B zeta_hat).val).val
      have hξ1_err : ‖decodeFiniteEntry B (-xi0H.2, xi0H.1) - ξ1‖ ≤ (2 : ℝ) ^ (16 : ℕ) * (δ + εB) := by
        have heq : decodeFiniteEntry B (-xi0H.2, xi0H.1) = Complex.I * decodeFiniteEntry B xi0H := by
          apply Complex.ext <;> simp [decodeFiniteEntry, dyadic_neg]
        rw [heq]; dsimp only [ξ1]; rw [← mul_sub, norm_mul, Complex.norm_I, one_mul]; exact hξ0_e
      have hunf : (fpU2SqrtC B V_hat).val =
          (fpSmulQuatMatC B (-xi0H.2, xi0H.1)
            ⟨(fpDivC B (fpOne B + qn_hat.w) (fpSqrtC B (2 * (fpOne B + qn_hat.w))).val).val,
             (fpDivC B qn_hat.x (fpSqrtC B (2 * (fpOne B + qn_hat.w))).val).val,
             (fpDivC B qn_hat.y (fpSqrtC B (2 * (fpOne B + qn_hat.w))).val).val,
             (fpDivC B qn_hat.z (fpSqrtC B (2 * (fpOne B + qn_hat.w))).val).val⟩).val := by
        simp only [fpU2SqrtC, fpCmpLeC_val, fpAddC_val, fpDoubleC_val, fpNegC_val, SynthComp.bind_val,
          hge, decide_false, Bool.false_eq_true, ↓reduceIte, zeta_hat, q_hat, qn_hat, xi0H]
      rw [hunf]
      have hsm := fpSmulQuatMatC_err hξ1_norm hw_norm (by positivity) (by positivity)
        (by linarith only [hsmall']) hξ1_err hw_err a b
      change ‖decodeFiniteEntry B _ - (ξ1 • fqMat w) a b‖ ≤
        (2 : ℝ) ^ (16 : ℕ) * (δ + εB) + 4 * (64 * (4096 * (δ + εB) + εB)) + 4 * εB at hsm
      exact hsm.trans (by linarith only [hδ0, hεB0])

/-! ### Zero-Trig Fixed-Point Barenco Lemma 4.3 (`fpBarenco43C`) -/

/-- Exact diagonal `SU(2)` matrix `diag(star z, z)`. -/
def diagSU2 (z : ℂ) : Matrix Qubit Qubit ℂ :=
  !![star z, 0; 0, z]

/-- Exact real `R_y` matrix `!![c, -s; s, c]`. -/
def ryCS (c s : ℝ) : Matrix Qubit Qubit ℂ :=
  !![(c : ℂ), -(s : ℂ); (s : ℂ), (c : ℂ)]

/-- Algebraic Barenco 4.3 identity: for ANY unit complex `s_p, s_m` and real `c_q, s_q`
    with `c_q² + s_q² = 1`, setting `A = diagSU2(s_p * s_m) * ryCS c_q s_q`,
    `B = ryCS c_q (-s_q) * diagSU2(star s_p)`, `C = diagSU2(star s_m)` yields
    `A, B, C ∈ U(2)`, `A * B * C = 1`, and `A * X * B * X * C = !![a', -star b'; b', star a']`
    where `a' = (star s_p)² * (c_q² - s_q²)` and `b' = s_m² * (2 c_q s_q)`. -/
lemma barenco43_algebraic {s_p s_m : ℂ} {c_q s_q : ℝ}
    (hsp : ‖s_p‖ = 1) (hsm : ‖s_m‖ = 1) (hcs : c_q ^ 2 + s_q ^ 2 = 1) :
    let A := diagSU2 (s_p * s_m) * ryCS c_q s_q
    let B := ryCS c_q (-s_q) * diagSU2 (star s_p)
    let C := diagSU2 (star s_m)
    A ∈ Matrix.unitaryGroup Qubit ℂ ∧
    B ∈ Matrix.unitaryGroup Qubit ℂ ∧
    C ∈ Matrix.unitaryGroup Qubit ℂ ∧
    A * B * C = 1 ∧
    A * pauliX1Mat * B * pauliX1Mat * C =
      !![(star s_p) ^ 2 * ((c_q ^ 2 - s_q ^ 2 : ℝ) : ℂ),
         -star (s_m ^ 2 * ((2 * c_q * s_q : ℝ) : ℂ));
         s_m ^ 2 * ((2 * c_q * s_q : ℝ) : ℂ),
         star ((star s_p) ^ 2 * ((c_q ^ 2 - s_q ^ 2 : ℝ) : ℂ))] := by
  have hsp_m : star s_p * s_p = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hsp]; simp
  have hsm_m : star s_m * s_m = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hsm]; simp
  have hcsC : (c_q : ℂ) ^ 2 + (s_q : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  have hdiag_u : ∀ z : ℂ, star z * z = 1 → diagSU2 z ∈ Matrix.unitaryGroup Qubit ℂ := fun z hz => by
    simp only [Complex.star_def] at hz
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [diagSU2, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hz,
        mul_comm z ((starRingEnd ℂ) z)]
  have hry_u : ∀ (c s : ℝ), c ^ 2 + s ^ 2 = 1 → ryCS c s ∈ Matrix.unitaryGroup Qubit ℂ := fun c s h => by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    have hC : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast h
    ext i j; fin_cases i <;> fin_cases j <;> simp [ryCS, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hC
    · ring
    · ring
    · linear_combination hC
  have hA_u : diagSU2 (s_p * s_m) * ryCS c_q s_q ∈ Matrix.unitaryGroup Qubit ℂ :=
    Submonoid.mul_mem _ (hdiag_u _ (by rw [star_mul]; linear_combination (star s_m * s_m) * hsp_m + hsm_m))
      (hry_u c_q s_q hcs)
  have hB_u : ryCS c_q (-s_q) * diagSU2 (star s_p) ∈ Matrix.unitaryGroup Qubit ℂ :=
    Submonoid.mul_mem _ (hry_u c_q (-s_q) (by linarith only [hcs]))
      (hdiag_u _ (by rw [star_star, mul_comm]; exact hsp_m))
  have hC_u : diagSU2 (star s_m) ∈ Matrix.unitaryGroup Qubit ℂ :=
    hdiag_u _ (by rw [star_star, mul_comm]; exact hsm_m)
  refine ⟨hA_u, hB_u, hC_u, ?_, ?_⟩
  · simp only [Complex.star_def] at hsp_m hsm_m
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagSU2, ryCS, Matrix.mul_apply, Fin.sum_univ_two, star_mul]
    · linear_combination ((c_q : ℂ) ^ 2 + (s_q : ℂ) ^ 2) * ((starRingEnd ℂ) s_m * s_m * hsp_m + hsm_m) + hcsC
    · left; ring
    · left; ring
    · linear_combination ((c_q : ℂ) ^ 2 + (s_q : ℂ) ^ 2) * (s_m * (starRingEnd ℂ) s_m * hsp_m + hsm_m) + hcsC
  · simp only [Complex.star_def] at hsp_m hsm_m
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagSU2, ryCS, pauliX1Mat, Matrix.mul_apply, Fin.sum_univ_two, star_mul, sq]
    · linear_combination ((starRingEnd ℂ) s_p * (starRingEnd ℂ) s_p * ((c_q : ℂ) ^ 2 - (s_q : ℂ) ^ 2)) * hsm_m
    · linear_combination -((starRingEnd ℂ) s_m * (starRingEnd ℂ) s_m * (2 * (c_q : ℂ) * (s_q : ℂ))) * hsp_m
    · linear_combination (s_m * s_m * (2 * (c_q : ℂ) * (s_q : ℂ))) * hsp_m
    · linear_combination (s_p * s_p * ((c_q : ℂ) ^ 2 - (s_q : ℂ) ^ 2)) * hsm_m

/-- Step-counted fixed-point `2 × 2` matrix helpers for Barenco 4.3. -/
private def fpDiagSU2C (B : ℕ) (z : FPC) : SynthComp (Matrix Qubit Qubit FPC) :=
  (fpcConjC B z).bind fun zc =>
  SynthComp.pure !![zc, fpcZero; fpcZero, z]

private def fpDiagPhaseC (B : ℕ) (z : FPC) : SynthComp (Matrix Qubit Qubit FPC) :=
  SynthComp.pure !![fpcOne B, fpcZero; fpcZero, z]

private def fpRyCSC (B : ℕ) (c s : ℤ) : SynthComp (Matrix Qubit Qubit FPC) :=
  (fpNegC B s).bind fun ns =>
  SynthComp.pure !![(c, 0), (ns, 0); (s, 0), (c, 0)]

private def fpMat2MulC (B : ℕ) (M N : Matrix Qubit Qubit FPC) :
    SynthComp (Matrix Qubit Qubit FPC) :=
  (fpcMulC B (M 0 0) (N 0 0)).bind fun a1 =>
  (fpcMulC B (M 0 1) (N 1 0)).bind fun a2 =>
  (fpcAddC B a1 a2).bind fun c00 =>
  (fpcMulC B (M 0 0) (N 0 1)).bind fun b1 =>
  (fpcMulC B (M 0 1) (N 1 1)).bind fun b2 =>
  (fpcAddC B b1 b2).bind fun c01 =>
  (fpcMulC B (M 1 0) (N 0 0)).bind fun d1 =>
  (fpcMulC B (M 1 1) (N 1 0)).bind fun d2 =>
  (fpcAddC B d1 d2).bind fun c10 =>
  (fpcMulC B (M 1 0) (N 0 1)).bind fun e1 =>
  (fpcMulC B (M 1 1) (N 1 1)).bind fun e2 =>
  (fpcAddC B e1 e2).bind fun c11 =>
  SynthComp.pure !![c00, c01; c10, c11]

/-- Step-counted zero-trig fixed-point Barenco 4.3 decomposition of a `2 × 2` approximate unitary `V_hat`:
    returns `(A_hat, B_hat, C_hat, P_hat)` realizing `C^1(V)` via
    `ctrl_P · A · CNOT · B · CNOT · C`. -/
def fpBarenco43C (B B_cut : ℕ) (V_hat : Matrix Qubit Qubit FPC) :
    SynthComp (Matrix Qubit Qubit FPC × Matrix Qubit Qubit FPC ×
               Matrix Qubit Qubit FPC × Matrix Qubit Qubit FPC) :=
  (fpU2FactorC B V_hat).bind fun res =>
  let zeta_hat := res.1
  let q_hat := res.2
  (fpcConjC B zeta_hat).bind fun zeta_conj =>
  (fpDiagPhaseC B zeta_conj).bind fun P_hat =>
  -- `a = (q.w, -q.z)`, `b = (q.y, -q.x)`
  (fpNegC B q_hat.z).bind fun nz =>
  (fpNegC B q_hat.x).bind fun nx =>
  let a_hat : FPC := (q_hat.w, nz)
  let b_hat : FPC := (q_hat.y, nx)
  (fpcNormSqC B a_hat).bind fun aSq =>
  (fpcNormSqC B b_hat).bind fun bSq =>
  (fpSqrtC B aSq).bind fun aAbs =>
  (fpSqrtC B bSq).bind fun bAbs =>
  let cutI : ℤ := if B_cut ≤ B then (2 : ℤ) ^ (B - B_cut) else 0
  (fpCmpLeC B bAbs cutI).bind fun hb_small =>
  if hb_small then
    -- Near-diagonal branch: `b ≈ 0`, `s_m = 1`, `c_q = 1`, `s_q = 0`
    (fpcConjC B a_hat).bind fun ac =>
    (fpcDivRealC B ac aAbs).bind fun u_hat =>
    (fpUnitSqrtC B u_hat).bind fun sp =>
    (fpcConjC B sp).bind fun spc =>
    (fpDiagSU2C B sp).bind fun A_hat =>
    (fpDiagSU2C B spc).bind fun B_hat =>
    (fpDiagSU2C B (fpcOne B)).bind fun C_hat =>
    SynthComp.pure (A_hat, B_hat, C_hat, P_hat)
  else
    (fpCmpLeC B aAbs cutI).bind fun ha_small =>
    if ha_small then
      -- Near-anti-diagonal branch: `a ≈ 0`, `s_p = 1`, `c_q = s_q = 1/√2`
      (fpcDivRealC B b_hat bAbs).bind fun v_hat =>
      (fpUnitSqrtC B v_hat).bind fun sm =>
      (fpcConjC B sm).bind fun smc =>
      (fpDoubleC B (fpOne B)).bind fun two =>
      (fpSqrtC B two).bind fun s2 =>
      (fpDivC B (fpOne B) s2).bind fun inv_s2 =>
      (fpNegC B inv_s2).bind fun ninv_s2 =>
      (fpDiagSU2C B sm).bind fun Dsm =>
      (fpRyCSC B inv_s2 inv_s2).bind fun Rpos =>
      (fpRyCSC B inv_s2 ninv_s2).bind fun B_hat =>
      (fpMat2MulC B Dsm Rpos).bind fun A_hat =>
      (fpDiagSU2C B smc).bind fun C_hat =>
      SynthComp.pure (A_hat, B_hat, C_hat, P_hat)
    else
      -- General branch: both `aAbs, bAbs > 2^{-B_cut}`
      (fpcConjC B a_hat).bind fun ac =>
      (fpcDivRealC B ac aAbs).bind fun u_hat =>
      (fpcDivRealC B b_hat bAbs).bind fun v_hat =>
      (fpUnitSqrtC B u_hat).bind fun sp =>
      (fpUnitSqrtC B v_hat).bind fun sm =>
      (fpcMulC B sp sm).bind fun spsm =>
      (fpcConjC B sp).bind fun spc =>
      (fpcConjC B sm).bind fun smc =>
      (fpAddC B (fpOne B) aAbs).bind fun opa =>
      (fpHalfC B opa).bind fun hopa =>
      (fpSqrtC B hopa).bind fun cq =>
      (fpDoubleC B cq).bind fun cq2 =>
      (fpDivC B bAbs cq2).bind fun sq_v =>
      (fpNegC B sq_v).bind fun nsq_v =>
      (fpDiagSU2C B spsm).bind fun Dspsm =>
      (fpRyCSC B cq sq_v).bind fun Rpos =>
      (fpMat2MulC B Dspsm Rpos).bind fun A_hat =>
      (fpRyCSC B cq nsq_v).bind fun Rneg =>
      (fpDiagSU2C B spc).bind fun Dspc =>
      (fpMat2MulC B Rneg Dspc).bind fun B_hat =>
      (fpDiagSU2C B smc).bind fun C_hat =>
      SynthComp.pure (A_hat, B_hat, C_hat, P_hat)

private lemma fpDiagSU2C_steps (B : ℕ) (z : FPC) : (fpDiagSU2C B z).steps ≤ 16 * (B + 16) := by
  simp only [fpDiagSU2C, fpcConjC, fpNegC, SynthComp.bind_steps, SynthComp.pure_steps]; omega

private lemma fpDiagPhaseC_steps (B : ℕ) (z : FPC) : (fpDiagPhaseC B z).steps = 0 := rfl

private lemma fpRyCSC_steps (B : ℕ) (c s : ℤ) : (fpRyCSC B c s).steps ≤ 16 * (B + 16) := by
  simp only [fpRyCSC, fpNegC, SynthComp.bind_steps, SynthComp.pure_steps]; omega

private lemma fpMat2MulC_steps (B : ℕ) (M N : Matrix Qubit Qubit FPC) :
    (fpMat2MulC B M N).steps ≤ 1200 * (B + 16) ^ 2 := by
  unfold fpMat2MulC
  simp only [SynthComp.bind_steps, SynthComp.pure_steps, fpcMulC, fpcAddC, fpMulC, fpAddC, fpSubC]
  nlinarith only

private lemma fpcNormSqC_steps' (B : ℕ) (z : FPC) : (fpcNormSqC B z).steps ≤ 100 * (B + 16) ^ 2 := by
  simp only [fpcNormSqC, fpMulC, fpAddC, SynthComp.bind_steps]; nlinarith only

private lemma fpcDivRealC_steps' (B : ℕ) (z : FPC) (d : ℤ) :
    (fpcDivRealC B z d).steps ≤ 100 * (B + 16) ^ 2 := by
  simp only [fpcDivRealC, fpDivC, SynthComp.bind_steps, SynthComp.pure_steps]; nlinarith only

private lemma fpcMulC_steps' (B : ℕ) (a b : FPC) : (fpcMulC B a b).steps ≤ 200 * (B + 16) ^ 2 := by
  simp only [fpcMulC, fpMulC, fpAddC, fpSubC, SynthComp.bind_steps, SynthComp.pure_steps]; nlinarith only

lemma fpBarenco43C_steps (B B_cut : ℕ) (V_hat : Matrix Qubit Qubit FPC) :
    (fpBarenco43C B B_cut V_hat).steps ≤ 6000 * (B + 16) ^ 2 := by
  unfold fpBarenco43C
  have h1 := fpU2FactorC_steps B V_hat
  have h2 := fpUnitSqrtC_steps B
  have hns := fpcNormSqC_steps' B
  have hdv := fpcDivRealC_steps' B
  have hml := fpcMulC_steps' B
  have hdg := fpDiagSU2C_steps B
  have hry := fpRyCSC_steps B
  have hmm := fpMat2MulC_steps B
  have hcj : ∀ z : FPC, (fpcConjC B z).steps = 4 * (B + 16) := fun _ => by
    simp [fpcConjC, fpNegC]
  have hneg : ∀ x : ℤ, (fpNegC B x).steps = 4 * (B + 16) := fun _ => rfl
  have hcmp : ∀ x y : ℤ, (fpCmpLeC B x y).steps = 8 * (B + 16) := fun _ _ => rfl
  have hsq : ∀ x : ℤ, (fpSqrtC B x).steps = 32 * (B + 16) ^ 2 := fun _ => rfl
  have hadd : ∀ x y : ℤ, (fpAddC B x y).steps = 8 * (B + 16) := fun _ _ => rfl
  have hhlf : ∀ x : ℤ, (fpHalfC B x).steps = 4 * (B + 16) := fun _ => rfl
  have hdbl : ∀ x : ℤ, (fpDoubleC B x).steps = 4 * (B + 16) := fun _ => rfl
  have hdiv : ∀ x y : ℤ, (fpDivC B x y).steps = 32 * (B + 16) ^ 2 := fun _ _ => rfl
  have hph : ∀ z : FPC, (fpDiagPhaseC B z).steps = 0 := fun _ => rfl
  have h_ite : ∀ {α : Type} (c : Bool) (t e : SynthComp α),
      (if c = true then t else e).steps = if c = true then t.steps else e.steps :=
    fun c t e => by cases c <;> rfl
  have h_ite_le : ∀ (c : Bool) (a b N : ℕ), a ≤ N → b ≤ N →
      (if c = true then a else b) ≤ N :=
    fun c a b N ha hb => by cases c <;> simp [ha, hb]
  have hB16 : 1 ≤ B + 16 := by omega
  simp only [SynthComp.bind_steps, SynthComp.pure_steps, h_ite, hph, hcj, hneg, hcmp, hsq, hadd,
    hhlf, hdbl, hdiv, zero_add, add_zero]
  refine le_trans (Nat.add_le_add h1 (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl
    (Nat.add_le_add le_rfl (Nat.add_le_add (hns _) (Nat.add_le_add (hns _)
    (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl
    (h_ite_le _ _ _ (4500 * (B + 16) ^ 2) ?_ ?_)))))))))) (by nlinarith only [hB16])
  · refine le_trans (Nat.add_le_add le_rfl (Nat.add_le_add (hdv _ _) (Nat.add_le_add (h2 _)
      (Nat.add_le_add le_rfl (Nat.add_le_add (hdg _) (Nat.add_le_add (hdg _) (hdg _))))))) ?_
    nlinarith only [hB16]
  · refine le_trans (Nat.add_le_add le_rfl (h_ite_le _ _ _ (4400 * (B + 16) ^ 2) ?_ ?_)) ?_
    · refine le_trans (Nat.add_le_add (hdv _ _) (Nat.add_le_add (h2 _) (Nat.add_le_add le_rfl
        (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl
        (Nat.add_le_add le_rfl (Nat.add_le_add (hdg _) (Nat.add_le_add (hry _ _)
        (Nat.add_le_add (hry _ _) (Nat.add_le_add (hmm _ _) (hdg _)))))))))))) ?_
      nlinarith only [hB16]
    · refine le_trans (Nat.add_le_add le_rfl (Nat.add_le_add (hdv _ _) (Nat.add_le_add (hdv _ _)
        (Nat.add_le_add (h2 _) (Nat.add_le_add (h2 _) (Nat.add_le_add (hml _ _)
        (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl
        (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl
        (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (Nat.add_le_add (hdg _)
        (Nat.add_le_add (hry _ _) (Nat.add_le_add (hmm _ _) (Nat.add_le_add (hry _ _)
        (Nat.add_le_add (hdg _) (Nat.add_le_add (hmm _ _) (hdg _))))))))))))))))))))) ?_
      nlinarith only [hB16]
    · nlinarith only [hB16]

private lemma fpMat2MulC_err {B : ℕ} {MH NH : Matrix Qubit Qubit FPC}
    {M N : Matrix Qubit Qubit ℂ} {eM eN : ℝ}
    (_heM0 : 0 ≤ eM) (_heN0 : 0 ≤ eN) (heM1 : eM ≤ 1)
    (hM_u : M ∈ Matrix.unitaryGroup Qubit ℂ) (hN_u : N ∈ Matrix.unitaryGroup Qubit ℂ)
    (hM : ∀ a b, ‖decodeFiniteEntry B (MH a b) - M a b‖ ≤ eM)
    (hN : ∀ a b, ‖decodeFiniteEntry B (NH a b) - N a b‖ ≤ eN) :
    ∀ a b : Qubit, ‖decodeFiniteEntry B ((fpMat2MulC B MH NH).val a b) - (M * N) a b‖ ≤
      2 * eM + 4 * eN + 8 * (2 : ℝ) ^ (-(B : ℝ)) := by
  have hU_le1 : ∀ (U : Matrix Qubit Qubit ℂ), U ∈ Matrix.unitaryGroup Qubit ℂ →
      ∀ a b, ‖U a b‖ ≤ 1 := fun U hU a b => by
    have hUhU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
    have hbb : (Uᴴ * U) b b = 1 := by rw [hUhU, Matrix.one_apply_eq]
    have hsum : ∑ c : Qubit, ‖U c b‖ ^ 2 = 1 := by
      have hre := congrArg Complex.re hbb
      rw [Matrix.mul_apply, Complex.re_sum, Complex.one_re] at hre
      rw [← hre]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Matrix.conjTranspose_apply, mul_comm, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hterm : ‖U a b‖ ^ 2 ≤ 1 := by
      rw [← hsum]; exact Finset.single_le_sum (fun c _ => sq_nonneg ‖U c b‖) (Finset.mem_univ a)
    nlinarith only [hterm, norm_nonneg (U a b)]
  have hterm : ∀ i k j : Qubit,
      ‖decodeFiniteEntry B (fpcMulC B (MH i k) (NH k j)).val - M i k * N k j‖ ≤
        eM + 2 * eN + 4 * (2 : ℝ) ^ (-(B : ℝ)) := fun i k j => by
    have hm1 := decodeFiniteEntry_mul_err B (MH i k) (NH k j)
    have hm2 := complex_mul_sub_le (decodeFiniteEntry B (MH i k)) (M i k)
      (decodeFiniteEntry B (NH k j)) (N k j)
    have hMH2 : ‖decodeFiniteEntry B (MH i k)‖ ≤ 2 := by
      have := norm_sub_norm_le (decodeFiniteEntry B (MH i k)) (M i k)
      linarith only [this, hM i k, hU_le1 M hM_u i k, heM1]
    have hA := mul_le_mul hMH2 (hN k j) (norm_nonneg _) (by norm_num)
    have hB' := mul_le_mul (hU_le1 N hN_u k j) (hM i k) (norm_nonneg _) (by norm_num)
    have htri : decodeFiniteEntry B (fpcMulC B (MH i k) (NH k j)).val - M i k * N k j =
        (decodeFiniteEntry B (fpcMulC B (MH i k) (NH k j)).val -
          decodeFiniteEntry B (MH i k) * decodeFiniteEntry B (NH k j)) +
        (decodeFiniteEntry B (MH i k) * decodeFiniteEntry B (NH k j) - M i k * N k j) := by ring
    rw [htri]; exact (norm_add_le _ _).trans (by linarith only [hm1, hm2, hA, hB'])
  intro a b
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  have hsp : ∀ x1 x2 y1 y2 : ℂ, (x1 + x2) - (y1 + y2) = (x1 - y1) + (x2 - y2) := fun _ _ _ _ => by ring
  have hpow : ((2 : ℝ) ^ B)⁻¹ = (2 : ℝ) ^ (-(B : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
  fin_cases a <;> fin_cases b
  · simp [fpMat2MulC, decodeFiniteEntry_add]; rw [hsp]
    exact (norm_add_le _ _).trans (by linarith only [hterm 0 0 0, hterm 0 1 0, hpow])
  · simp [fpMat2MulC, decodeFiniteEntry_add]; rw [hsp]
    exact (norm_add_le _ _).trans (by linarith only [hterm 0 0 1, hterm 0 1 1, hpow])
  · simp [fpMat2MulC, decodeFiniteEntry_add]; rw [hsp]
    exact (norm_add_le _ _).trans (by linarith only [hterm 1 0 0, hterm 1 1 0, hpow])
  · simp [fpMat2MulC, decodeFiniteEntry_add]; rw [hsp]
    exact (norm_add_le _ _).trans (by linarith only [hterm 1 0 1, hterm 1 1 1, hpow])

private lemma fpDiagSU2C_err {B : ℕ} {zH : FPC} {z : ℂ} {e : ℝ} (he0 : 0 ≤ e)
    (hz : ‖decodeFiniteEntry B zH - z‖ ≤ e) :
    ∀ i j : Qubit, ‖decodeFiniteEntry B ((fpDiagSU2C B zH).val i j) - diagSU2 z i j‖ ≤ e := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [fpDiagSU2C, diagSU2, decodeFiniteEntry_conj, decodeFiniteEntry_zero, he0, hz]
  · rw [← map_sub, Complex.norm_conj]; exact hz

private lemma fpDiagPhaseC_err {B : ℕ} {zH : FPC} {φ : ℝ} {e : ℝ} (he0 : 0 ≤ e)
    (hz : ‖decodeFiniteEntry B zH - Complex.exp (Complex.I * (φ : ℂ))‖ ≤ e) :
    ∀ i j : Qubit, ‖decodeFiniteEntry B ((fpDiagPhaseC B zH).val i j) - phase1Mat φ i j‖ ≤ e := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [fpDiagPhaseC, phase1Mat, decodeFiniteEntry_one, decodeFiniteEntry_zero, he0, hz]

private lemma fpRyCSC_err {B : ℕ} {cI sI : ℤ} {c s e : ℝ}
    (hc : |dyadic B cI - c| ≤ e) (hs : |dyadic B sI - s| ≤ e) :
    ∀ i j : Qubit, ‖decodeFiniteEntry B ((fpRyCSC B cI sI).val i j) - ryCS c s i j‖ ≤ e := by
  have hreal : ∀ (xI : ℤ) (x : ℝ), ‖decodeFiniteEntry B (xI, 0) - (x : ℂ)‖ = |dyadic B xI - x| := by
    intro xI x
    have h1 : decodeFiniteEntry B (xI, 0) - (x : ℂ) = ((dyadic B xI - x : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [decodeFiniteEntry, dyadic_zero]
    rw [h1, Complex.norm_real, Real.norm_eq_abs]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [fpRyCSC, fpNegC_val, ryCS]
  · rw [hreal]; exact hc
  · rw [show decodeFiniteEntry B (-sI, 0) + (s : ℂ) = -(decodeFiniteEntry B (sI, 0) - (s : ℂ)) by
        apply Complex.ext
        · simp [decodeFiniteEntry, dyadic_neg, dyadic_zero]; ring
        · simp [decodeFiniteEntry, dyadic_neg, dyadic_zero],
      norm_neg, hreal]; exact hs
  · rw [hreal]; exact hs
  · rw [hreal]; exact hc

private lemma su2_mat_sub_opNorm_le (a' b' a b : ℂ) :
    ‖(!![a', -star b'; b', star a'] : Matrix Qubit Qubit ℂ) - !![a, -star b; b, star a]‖ ≤
      ‖a' - a‖ + ‖b' - b‖ := by
  let q' : FQuat := ⟨a'.re, -b'.im, b'.re, -a'.im⟩
  let q : FQuat := ⟨a.re, -b.im, b.re, -a.im⟩
  have h1 : (!![a', -star b'; b', star a'] : Matrix Qubit Qubit ℂ) = fqMat q' := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [fqMat, q']
  have h2 : (!![a, -star b; b, star a] : Matrix Qubit Qubit ℂ) = fqMat q := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [fqMat, q]
  rw [h1, h2, l2_opNorm_fqMat_sub]
  have hsq : fqDist q' q ^ 2 = ‖a' - a‖ ^ 2 + ‖b' - b‖ ^ 2 := by
    rw [fqDist, fqNorm_sq, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    dsimp only [fqNormSq, fqSub, q', q]
    simp only [Complex.sub_re, Complex.sub_im]
    ring
  have hle : fqDist q' q ^ 2 ≤ (‖a' - a‖ + ‖b' - b‖) ^ 2 := by
    nlinarith only [hsq, norm_nonneg (a' - a), norm_nonneg (b' - b)]
  nlinarith only [hle, fqDist_nonneg q' q, norm_nonneg (a' - a), norm_nonneg (b' - b)]

/-- Isolated general-branch algebraic & rounding bounds for `fpBarenco43C_spec` (keeps local context small). -/
private lemma fpBarenco43C_gen_bounds {B : ℕ} {aAbs bAbs : ℤ} {spH smH : FPC} {a b sp sm : ℂ} {E : ℝ}
    (hE0 : 0 < E) (hE_small : E ≤ 1 / 16777216) (hεB_le : (2 : ℝ) ^ (-(B : ℝ)) ≤ E)
    (hab_sq : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) (ha_pos : 0 < ‖a‖) (hb_pos : 0 < ‖b‖) (hb_le1 : ‖b‖ ≤ 1)
    (hsp_n : ‖sp‖ = 1) (hsp_sq : sp ^ 2 = star a / (‖a‖ : ℂ))
    (hsp_e : ‖decodeFiniteEntry B spH - sp‖ ≤ (2 : ℝ) ^ (18 : ℕ) * E)
    (hsm_n : ‖sm‖ = 1) (hsm_sq : sm ^ 2 = b / (‖b‖ : ℂ))
    (hsm_e : ‖decodeFiniteEntry B smH - sm‖ ≤ (2 : ℝ) ^ (18 : ℕ) * E)
    (haAbs_nn : 0 ≤ aAbs)
    (haAbs_E : |dyadic B aAbs - ‖a‖| ≤ 9000 * E)
    (hbAbs_E : |dyadic B bAbs - ‖b‖| ≤ 9000 * E) :
    let cqI : ℤ := (fpSqrtC B ((fpOne B + aAbs) / 2)).val
    let sqI : ℤ := (fpDivC B bAbs (2 * cqI)).val
    ∃ (A B' C : Matrix Qubit Qubit ℂ),
      A ∈ Matrix.unitaryGroup Qubit ℂ ∧
      B' ∈ Matrix.unitaryGroup Qubit ℂ ∧
      C ∈ Matrix.unitaryGroup Qubit ℂ ∧
      A * B' * C = 1 ∧
      A * pauliX1Mat * B' * pauliX1Mat * C = !![a, -star b; b, star a] ∧
      (∀ i j, ‖decodeFiniteEntry B ((fpMat2MulC B (fpDiagSU2C B (fpcMulC B spH smH).val).val
        (fpRyCSC B cqI sqI).val).val i j) - A i j‖ ≤ (2 : ℝ) ^ (24 : ℕ) * E) ∧
      (∀ i j, ‖decodeFiniteEntry B ((fpMat2MulC B (fpRyCSC B cqI (-sqI)).val
        (fpDiagSU2C B (fpcConjC B spH).val).val).val i j) - B' i j‖ ≤ (2 : ℝ) ^ (24 : ℕ) * E) ∧
      (∀ i j, ‖decodeFiniteEntry B ((fpDiagSU2C B (fpcConjC B smH).val).val i j) - C i j‖ ≤
        (2 : ℝ) ^ (24 : ℕ) * E) := by
  set εB : ℝ := (2 : ℝ) ^ (-(B : ℝ))
  have hεB_le' : εB ≤ E := hεB_le
  set c_q : ℝ := Real.sqrt ((1 + ‖a‖) / 2)
  have hcq_lo : (1 / 2 : ℝ) ≤ c_q := by
    have h1 : (1 / 2 : ℝ) ^ 2 ≤ (1 + ‖a‖) / 2 := by linarith only [norm_nonneg a]
    calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt ((1 + ‖a‖) / 2) := Real.sqrt_le_sqrt h1
  have hcq_sq : c_q ^ 2 = (1 + ‖a‖) / 2 := Real.sq_sqrt (by linarith only [norm_nonneg a])
  have hcq_pos : 0 < c_q := by linarith only [hcq_lo]
  set s_q : ℝ := ‖b‖ / (2 * c_q)
  have hsq_sq : s_q ^ 2 = (1 - ‖a‖) / 2 := by
    dsimp only [s_q]
    field_simp [hcq_pos.ne']
    have h2c : 2 * c_q ^ 2 = 1 + ‖a‖ := by linarith only [hcq_sq]
    have hb2 : ‖b‖ ^ 2 = 1 - ‖a‖ ^ 2 := by linarith only [hab_sq]
    nlinarith only [h2c, hb2]
  have hcs_sum : c_q ^ 2 + s_q ^ 2 = 1 := by linarith only [hcq_sq, hsq_sq]
  have hcs_diff : c_q ^ 2 - s_q ^ 2 = ‖a‖ := by linarith only [hcq_sq, hsq_sq]
  have h2cs : 2 * c_q * s_q = ‖b‖ := by dsimp only [s_q]; field_simp [hcq_pos.ne']
  obtain ⟨hA_u, hB_u, hC_u, hABC, hProd⟩ := barenco43_algebraic hsp_n hsm_n hcs_sum
  set hopaI : ℤ := (fpOne B + aAbs) / 2
  have hhopa_nn : 0 ≤ hopaI := Int.ediv_nonneg (by dsimp only [fpOne]; positivity) (by norm_num)
  have hhopa_err : |dyadic B hopaI - (1 + ‖a‖) / 2| ≤ 4501 * E := by
    have hh1 : |dyadic B ((fpOne B + aAbs) / 2) - dyadic B (fpOne B + aAbs) / 2| ≤ εB :=
      dyadic_half_err B (fpOne B + aAbs)
    have htri : dyadic B hopaI - (1 + ‖a‖) / 2 =
        (dyadic B ((fpOne B + aAbs) / 2) - dyadic B (fpOne B + aAbs) / 2) +
        (dyadic B aAbs - ‖a‖) / 2 := by
      dsimp only [hopaI]; rw [dyadic_add, dyadic_one]; ring
    rw [htri]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [hh1, haAbs_E, hεB_le', hE0]
  set cqI : ℤ := (fpSqrtC B hopaI).val
  have hcqI_err : |dyadic B cqI - c_q| ≤ 9003 * E := by
    have hsq1 : |dyadic B cqI - Real.sqrt (dyadic B hopaI)| ≤ εB := dyadic_sqrt_err B hopaI hhopa_nn
    have hlip := abs_sqrt_sub_le (a := (1 + ‖a‖) / 2) (b := dyadic B hopaI)
      (by linarith only [norm_nonneg a]) ((dyadic_nonneg_iff B hopaI).mpr hhopa_nn)
    rw [abs_sub_comm ((1 + ‖a‖) / 2)] at hlip
    have hdiv : |dyadic B hopaI - (1 + ‖a‖) / 2| / c_q ≤ 2 * (4501 * E) := by
      calc _ ≤ (4501 * E) / (1 / 2) := div_le_div₀ (by linarith only [hE0]) hhopa_err (by norm_num) hcq_lo
        _ = 2 * (4501 * E) := by ring
    have htri : dyadic B cqI - c_q = (dyadic B cqI - Real.sqrt (dyadic B hopaI)) +
        (Real.sqrt (dyadic B hopaI) - c_q) := by ring
    rw [htri]; refine (abs_add_le _ _).trans ?_
    rw [abs_sub_comm (Real.sqrt (dyadic B hopaI)) c_q]
    linarith only [hsq1, hlip, hdiv, hεB_le', hE0]
  have hcqI_lo : (1 / 4 : ℝ) ≤ dyadic B cqI := by
    linarith only [hcq_lo, (abs_le.mp hcqI_err).1, hE_small]
  have h2cqI_ne : (2 * cqI : ℤ) ≠ 0 := by
    intro h0; have h0d : dyadic B (2 * cqI) = 0 := by rw [h0, dyadic_zero]
    rw [dyadic_double] at h0d; linarith only [hcqI_lo, h0d]
  set sqI : ℤ := (fpDivC B bAbs (2 * cqI)).val
  have hsqI_err : |dyadic B sqI - s_q| ≤ (2 : ℝ) ^ (16 : ℕ) * E := by
    have hdiv0 : sqI = (bAbs * (2 : ℤ) ^ B) / (2 * cqI) := by
      dsimp only [sqI, fpDivC]
      simp [h2cqI_ne]
    rw [hdiv0]
    have hd1 : |dyadic B ((bAbs * (2 : ℤ) ^ B) / (2 * cqI)) - dyadic B bAbs / dyadic B (2 * cqI)| ≤ εB :=
      dyadic_div_err B bAbs (2 * cqI) h2cqI_ne
    rw [dyadic_double] at hd1
    have hd2 := abs_div_sub_div_le (x := dyadic B bAbs) (y := ‖b‖)
      (r := 2 * dyadic B cqI) (s := 2 * c_q) (by linarith only [hcqI_lo]) (by linarith only [hcq_lo])
    have ht1 : |dyadic B bAbs - ‖b‖| / (2 * dyadic B cqI) ≤ 2 * (9000 * E) := by
      calc _ ≤ (9000 * E) / (1 / 2) := div_le_div₀ (by linarith only [hE0]) hbAbs_E (by norm_num) (by linarith only [hcqI_lo])
        _ = 2 * (9000 * E) := by ring
    have ht2 : |‖b‖| * |2 * dyadic B cqI - 2 * c_q| / (2 * dyadic B cqI * (2 * c_q)) ≤ 4 * (9003 * E) := by
      rw [abs_of_nonneg (norm_nonneg b)]
      have hnum : ‖b‖ * |2 * dyadic B cqI - 2 * c_q| ≤ 2 * (9003 * E) := by
        have h2c : |2 * dyadic B cqI - 2 * c_q| = 2 * |dyadic B cqI - c_q| := by
          rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [h2c]
        have := mul_le_mul hb_le1 (by linarith only [hcqI_err] : 2 * |dyadic B cqI - c_q| ≤ 2 * (9003 * E))
          (by positivity) (by norm_num)
        linarith only [this]
      have hden : (1 / 2 : ℝ) ≤ 2 * dyadic B cqI * (2 * c_q) := by nlinarith only [hcqI_lo, hcq_lo]
      calc _ ≤ (2 * (9003 * E)) / (1 / 2) := div_le_div₀ (by linarith only [hE0]) hnum (by norm_num) hden
        _ = 4 * (9003 * E) := by ring
    have htri : dyadic B ((bAbs * (2 : ℤ) ^ B) / (2 * cqI)) - s_q =
        (dyadic B ((bAbs * (2 : ℤ) ^ B) / (2 * cqI)) - dyadic B bAbs / (2 * dyadic B cqI)) +
        (dyadic B bAbs / (2 * dyadic B cqI) - ‖b‖ / (2 * c_q)) := by dsimp only [s_q]; ring
    rw [htri]; exact (abs_add_le _ _).trans (by linarith only [hd1, hd2, ht1, ht2, hεB_le', hE0])
  have hspsm_e : ‖decodeFiniteEntry B (fpcMulC B spH smH).val - sp * sm‖ ≤ (2 : ℝ) ^ (20 : ℕ) * E := by
    have hm1 : ‖decodeFiniteEntry B (fpcMulC B spH smH).val -
        decodeFiniteEntry B spH * decodeFiniteEntry B smH‖ ≤ 4 * εB := decodeFiniteEntry_mul_err B spH smH
    have hm2 := complex_mul_sub_le (decodeFiniteEntry B spH) sp (decodeFiniteEntry B smH) sm
    have hspH2 : ‖decodeFiniteEntry B spH‖ ≤ 2 := by
      have := norm_sub_norm_le (decodeFiniteEntry B spH) sp
      linarith only [this, hsp_e, hsp_n, hE_small]
    have hA := mul_le_mul hspH2 hsm_e (norm_nonneg _) (by norm_num)
    have hB2 := mul_le_mul hsm_n.le hsp_e (norm_nonneg _) (by norm_num)
    have htri : decodeFiniteEntry B (fpcMulC B spH smH).val - sp * sm =
        (decodeFiniteEntry B (fpcMulC B spH smH).val - decodeFiniteEntry B spH * decodeFiniteEntry B smH) +
        (decodeFiniteEntry B spH * decodeFiniteEntry B smH - sp * sm) := by ring
    rw [htri]; exact (norm_add_le _ _).trans (by linarith only [hm1, hm2, hA, hB2, hεB_le', hE0])
  have hdiag_u : ∀ z : ℂ, ‖z‖ = 1 → diagSU2 z ∈ Matrix.unitaryGroup Qubit ℂ := fun z hz => by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    have hzm : (starRingEnd ℂ) z * z = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [diagSU2, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hzm,
        mul_comm z ((starRingEnd ℂ) z)]
  have hry_u : ∀ (c s : ℝ), c ^ 2 + s ^ 2 = 1 → ryCS c s ∈ Matrix.unitaryGroup Qubit ℂ := fun c s h => by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    have hC : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast h
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ryCS, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    · linear_combination hC
    · ring
    · ring
    · linear_combination hC
  refine ⟨diagSU2 (sp * sm) * ryCS c_q s_q, ryCS c_q (-s_q) * diagSU2 (star sp), diagSU2 (star sm),
    hA_u, hB_u, hC_u, hABC, ?_, ?_, ?_, ?_⟩
  · rw [hProd, hcs_diff, h2cs]
    have ha_exact : (star sp) ^ 2 * (‖a‖ : ℂ) = a := by
      rw [← star_pow, hsp_sq, star_div₀, star_star, Complex.star_def, Complex.conj_ofReal]
      exact div_mul_cancel₀ a (Complex.ofReal_ne_zero.mpr ha_pos.ne')
    have hb_exact : sm ^ 2 * (‖b‖ : ℂ) = b := by
      rw [hsm_sq]; exact div_mul_cancel₀ b (Complex.ofReal_ne_zero.mpr hb_pos.ne')
    rw [ha_exact, hb_exact]
  · intro i j
    have hm := fpMat2MulC_err (B := B) (eM := (2 : ℝ) ^ (20 : ℕ) * E) (eN := (2 : ℝ) ^ (16 : ℕ) * E)
      (by linarith only [hE0]) (by linarith only [hE0]) (by linarith only [hE_small])
      (hdiag_u (sp * sm) (by rw [norm_mul, hsp_n, hsm_n, mul_one])) (hry_u c_q s_q hcs_sum)
      (fpDiagSU2C_err (by linarith only [hE0]) hspsm_e)
      (fpRyCSC_err (hcqI_err.trans (by linarith only [hE0])) hsqI_err) i j
    change ‖decodeFiniteEntry B _ - _‖ ≤ 2 * ((2 : ℝ) ^ (20 : ℕ) * E) + 4 * ((2 : ℝ) ^ (16 : ℕ) * E) + 8 * εB at hm
    exact hm.trans (by linarith only [hεB_le', hE0])
  · intro i j
    have hnsq_e : |dyadic B (-sqI) - -s_q| ≤ (2 : ℝ) ^ (16 : ℕ) * E := by
      rw [dyadic_neg, show -dyadic B sqI - -s_q = -(dyadic B sqI - s_q) by ring, abs_neg]; exact hsqI_err
    have hspc_e : ‖decodeFiniteEntry B (fpcConjC B spH).val - star sp‖ ≤ (2 : ℝ) ^ (18 : ℕ) * E := by
      rw [decodeFiniteEntry_conj, ← star_sub, norm_star]; exact hsp_e
    have hm := fpMat2MulC_err (B := B) (eM := (2 : ℝ) ^ (16 : ℕ) * E) (eN := (2 : ℝ) ^ (18 : ℕ) * E)
      (by linarith only [hE0]) (by linarith only [hE0]) (by linarith only [hE_small])
      (hry_u c_q (-s_q) (by linarith only [hcs_sum])) (hdiag_u (star sp) (by rw [norm_star]; exact hsp_n))
      (fpRyCSC_err (hcqI_err.trans (by linarith only [hE0])) hnsq_e)
      (fpDiagSU2C_err (by linarith only [hE0]) hspc_e) i j
    change ‖decodeFiniteEntry B _ - _‖ ≤ 2 * ((2 : ℝ) ^ (16 : ℕ) * E) + 4 * ((2 : ℝ) ^ (18 : ℕ) * E) + 8 * εB at hm
    exact hm.trans (by linarith only [hεB_le', hE0])
  · refine fpDiagSU2C_err (by linarith only [hE0]) ?_
    rw [decodeFiniteEntry_conj, ← star_sub, norm_star]
    exact hsm_e.trans (by linarith only [hE0])

/-- Opaque-factor value unfolding of `fpBarenco43C`, preventing kernel `isDefEq` from ever unfolding `fpU2FactorC`. -/
private lemma fpBarenco43C_val_eq (B B_cut : ℕ) (V_hat : Matrix Qubit Qubit FPC)
    (zeta_hat : FPC) (q_hat : FPQ) (hf : (fpU2FactorC B V_hat).val = (zeta_hat, q_hat)) :
    let a_hat : FPC := (q_hat.w, -q_hat.z)
    let b_hat : FPC := (q_hat.y, -q_hat.x)
    let aAbs := (fpSqrtC B (fpcNormSqC B a_hat).val).val
    let bAbs := (fpSqrtC B (fpcNormSqC B b_hat).val).val
    let cutI : ℤ := if B_cut ≤ B then (2 : ℤ) ^ (B - B_cut) else 0
    (fpBarenco43C B B_cut V_hat).val =
      if bAbs ≤ cutI then
        let sp := (fpUnitSqrtC B (fpcDivRealC B (fpcConjC B a_hat).val aAbs).val).val
        ((fpDiagSU2C B sp).val, (fpDiagSU2C B (fpcConjC B sp).val).val,
         (fpDiagSU2C B (fpcOne B)).val, (fpDiagPhaseC B (fpcConjC B zeta_hat).val).val)
      else if aAbs ≤ cutI then
        let sm := (fpUnitSqrtC B (fpcDivRealC B b_hat bAbs).val).val
        let inv_s2 := (fpDivC B (fpOne B) (fpSqrtC B (2 * fpOne B)).val).val
        ((fpMat2MulC B (fpDiagSU2C B sm).val (fpRyCSC B inv_s2 inv_s2).val).val,
         (fpRyCSC B inv_s2 (-inv_s2)).val,
         (fpDiagSU2C B (fpcConjC B sm).val).val,
         (fpDiagPhaseC B (fpcConjC B zeta_hat).val).val)
      else
        let sp := (fpUnitSqrtC B (fpcDivRealC B (fpcConjC B a_hat).val aAbs).val).val
        let sm := (fpUnitSqrtC B (fpcDivRealC B b_hat bAbs).val).val
        let cq := (fpSqrtC B ((fpOne B + aAbs) / 2)).val
        let sq_v := (fpDivC B bAbs (2 * cq)).val
        ((fpMat2MulC B (fpDiagSU2C B (fpcMulC B sp sm).val).val (fpRyCSC B cq sq_v).val).val,
         (fpMat2MulC B (fpRyCSC B cq (-sq_v)).val (fpDiagSU2C B (fpcConjC B sp).val).val).val,
         (fpDiagSU2C B (fpcConjC B sm).val).val,
         (fpDiagPhaseC B (fpcConjC B zeta_hat).val).val) := by
  unfold fpBarenco43C
  simp only [SynthComp.bind_val, hf, fpNegC_val, fpCmpLeC_val]
  by_cases hb : (fpSqrtC B (fpcNormSqC B (q_hat.y, -q_hat.x)).val).val ≤
      (if B_cut ≤ B then (2 : ℤ) ^ (B - B_cut) else 0)
  · simp only [hb, decide_true, ↓reduceIte, SynthComp.bind_val, SynthComp.pure_val]
  · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte, SynthComp.bind_val, fpCmpLeC_val]
    by_cases ha : (fpSqrtC B (fpcNormSqC B (q_hat.w, -q_hat.z)).val).val ≤
        (if B_cut ≤ B then (2 : ℤ) ^ (B - B_cut) else 0)
    · simp only [ha, decide_true, ↓reduceIte, SynthComp.bind_val, SynthComp.pure_val, fpDoubleC_val, fpNegC_val]
    · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte, SynthComp.bind_val, SynthComp.pure_val,
        fpAddC_val, fpHalfC_val, fpDoubleC_val, fpNegC_val]

/-- Exact accuracy of `fpBarenco43C`: for ANY exact `V ∈ U(2)` within entrywise `δ` of `V_hat`,
    provided `4 ≤ B_cut ≤ B` and `δ + 2^{-B} ≤ 2^{-(2 * B_cut + 24)}`, there exist exact
    `A, B', C ∈ U(2)` and `φ : ℝ` with `A * B' * C = 1`,
    `‖e^{i φ} • (A * X * B' * X * C) - V‖ ≤ 16 * 2^{-B_cut}`, AND each of
    `A_hat, B_hat, C_hat, P_hat` approximates `A, B', C, phase1Mat φ` entrywise to
    `≤ 2 ^ 24 * 2 ^ (2 * B_cut) * (δ + 2^{-B})`! -/
lemma fpBarenco43C_spec {B B_cut : ℕ} {V_hat : Matrix Qubit Qubit FPC}
    {V : Matrix Qubit Qubit ℂ} {δ : ℝ}
    (hV : V ∈ Matrix.unitaryGroup Qubit ℂ) (hδ0 : 0 ≤ δ) (hBcut1 : 4 ≤ B_cut)
    (hcut_B : B_cut ≤ B)
    (hsmall : δ + (2 : ℝ) ^ (-(B : ℝ)) ≤ (2 : ℝ) ^ (-((2 * B_cut + 24 : ℕ) : ℝ)))
    (happrox : ∀ a b : Qubit, ‖decodeFiniteEntry B (V_hat a b) - V a b‖ ≤ δ) :
    let res := (fpBarenco43C B B_cut V_hat).val
    ∃ (A B' C : Matrix Qubit Qubit ℂ) (φ : ℝ),
      A ∈ Matrix.unitaryGroup Qubit ℂ ∧
      B' ∈ Matrix.unitaryGroup Qubit ℂ ∧
      C ∈ Matrix.unitaryGroup Qubit ℂ ∧
      A * B' * C = 1 ∧
      ‖Complex.exp (Complex.I * (φ : ℂ)) • (A * pauliX1Mat * B' * pauliX1Mat * C) - V‖ ≤
        16 * (2 : ℝ) ^ (-(B_cut : ℝ)) ∧
      (∀ i j, ‖decodeFiniteEntry B (res.1 i j) - A i j‖ ≤
        (2 : ℝ) ^ (24 : ℕ) * (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) * (δ + (2 : ℝ) ^ (-(B : ℝ)))) ∧
      (∀ i j, ‖decodeFiniteEntry B (res.2.1 i j) - B' i j‖ ≤
        (2 : ℝ) ^ (24 : ℕ) * (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) * (δ + (2 : ℝ) ^ (-(B : ℝ)))) ∧
      (∀ i j, ‖decodeFiniteEntry B (res.2.2.1 i j) - C i j‖ ≤
        (2 : ℝ) ^ (24 : ℕ) * (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) * (δ + (2 : ℝ) ^ (-(B : ℝ)))) ∧
      (∀ i j, ‖decodeFiniteEntry B (res.2.2.2 i j) - phase1Mat φ i j‖ ≤
        (2 : ℝ) ^ (24 : ℕ) * (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) * (δ + (2 : ℝ) ^ (-(B : ℝ)))) := by
  set εB : ℝ := (2 : ℝ) ^ (-(B : ℝ))
  have hεB0 : 0 < εB := two_rpow_neg_pos B
  set εCut : ℝ := (2 : ℝ) ^ (-(B_cut : ℝ))
  have hεCut0 : 0 < εCut := two_rpow_neg_pos B_cut
  have hεCut_le : εCut ≤ 1 / 16 := by
    dsimp only [εCut]; rw [show (1 / 16 : ℝ) = (2 : ℝ) ^ (-(4 : ℝ)) by norm_num]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast (by omega : -(B_cut : ℤ) ≤ -4))
  have hεCut_inv2 : (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) = 1 / εCut ^ 2 := by
    dsimp only [εCut]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num), one_div, ← Real.rpow_neg (by norm_num)]
    congr 1; push_cast; ring
  have hsmall_num : δ + εB ≤ εCut ^ 2 / 16777216 := by
    have h1 : (2 : ℝ) ^ (-((2 * B_cut + 24 : ℕ) : ℝ)) = εCut ^ 2 / 16777216 := by
      dsimp only [εCut]
      rw [show (16777216 : ℝ) = (2 : ℝ) ^ (24 : ℝ) by norm_num,
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_sub (by norm_num)]
      congr 1; push_cast; ring
    rwa [h1] at hsmall
  have hεCut_sq_le : εCut ^ 2 ≤ 1 / 256 := by nlinarith only [hεCut0, hεCut_le]
  have hδ_le : δ ≤ 1 / 256 := by linarith only [hsmall_num, hεCut_sq_le, hεB0]
  have hB_le : εB ≤ 1 / 1024 := by linarith only [hsmall_num, hεCut_sq_le, hδ0]
  set E : ℝ := (δ + εB) / εCut ^ 2
  have hE0 : 0 < E := div_pos (by linarith only [hδ0, hεB0]) (by positivity)
  have hE_small : E ≤ 1 / 16777216 := by
    dsimp only [E]; rw [div_le_iff₀ (by positivity)]; linarith only [hsmall_num]
  have hδE_le : δ + εB ≤ E := by
    dsimp only [E]; rw [le_div_iff₀ (by positivity)]; nlinarith only [hεCut_sq_le, hδ0, hεB0]
  have hE_target : (2 : ℝ) ^ (24 : ℕ) * (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) * (δ + εB) =
      (2 : ℝ) ^ (24 : ℕ) * E := by
    rw [hεCut_inv2]; dsimp only [E]; ring
  obtain ⟨ζ, φ, q, hζ_norm, hφ, hq_norm, hV_eq, hζ_err, hq_err⟩ :=
    fpU2FactorC_spec hV hδ0 hδ_le hB_le happrox
  generalize hfac : (fpU2FactorC B V_hat).val = fac at hζ_err hq_err
  rcases fac with ⟨zeta_hat, q_hat⟩
  have hval := fpBarenco43C_val_eq B B_cut V_hat zeta_hat q_hat hfac
  dsimp only at hval
  have hP_err : ∀ i j : Qubit,
      ‖decodeFiniteEntry B ((fpDiagPhaseC B (fpcConjC B zeta_hat).val).val i j) - phase1Mat φ i j‖ ≤
        (2 : ℝ) ^ (24 : ℕ) * (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) * (δ + εB) := by
    apply fpDiagPhaseC_err (by positivity)
    rw [decodeFiniteEntry_conj, hφ, ← star_sub, norm_star]
    refine hζ_err.trans ?_
    change 1024 * (δ + εB) ≤ (2 : ℝ) ^ (24 : ℕ) * (2 : ℝ) ^ ((2 * B_cut : ℕ) : ℝ) * (δ + εB)
    rw [hE_target]; linarith only [hδE_le, hE0]
  -- Exact entries `a, b` of `fqMat q`: `a = q.w - i q.z`, `b = q.y - i q.x`, `‖a‖² + ‖b‖² = 1`
  let a : ℂ := ⟨q.w, -q.z⟩
  let b : ℂ := ⟨q.y, -q.x⟩
  have hfqMat_ab : fqMat q = !![a, -star b; b, star a] := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [fqMat, a, b]
  have hab_sq : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
    have h1 := Complex.sq_norm a; have h2 := Complex.sq_norm b
    rw [Complex.normSq_apply] at h1 h2
    dsimp only [fqNormSq] at hq_norm; dsimp only [a, b] at h1 h2
    linarith only [h1, h2, hq_norm, sq q.w, sq q.x, sq q.y, sq q.z]
  have ha_le1 : ‖a‖ ≤ 1 := by nlinarith only [hab_sq, norm_nonneg a, sq_nonneg ‖b‖]
  have hb_le1 : ‖b‖ ≤ 1 := by nlinarith only [hab_sq, norm_nonneg b, sq_nonneg ‖a‖]
  set a_hat : FPC := (q_hat.w, -q_hat.z)
  set b_hat : FPC := (q_hat.y, -q_hat.x)
  have hq_comp : |dyadic B q_hat.w - q.w| ≤ 4096 * (δ + εB) ∧ |dyadic B q_hat.x - q.x| ≤ 4096 * (δ + εB) ∧
      |dyadic B q_hat.y - q.y| ≤ 4096 * (δ + εB) ∧ |dyadic B q_hat.z - q.z| ≤ 4096 * (δ + εB) := by
    have hsq := pow_le_pow_left₀ (fqDist_nonneg _ _) hq_err 2
    rw [fqDist, fqNorm_sq] at hsq; dsimp only [fqNormSq, fqSub, decodeFPQ] at hsq
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← Real.sqrt_sq_eq_abs]
      exact (Real.sqrt_le_sqrt (by nlinarith only [hsq, sq_nonneg (dyadic B q_hat.x - q.x), sq_nonneg (dyadic B q_hat.y - q.y), sq_nonneg (dyadic B q_hat.z - q.z)])).trans_eq (Real.sqrt_sq (by positivity))
    · rw [← Real.sqrt_sq_eq_abs]
      exact (Real.sqrt_le_sqrt (by nlinarith only [hsq, sq_nonneg (dyadic B q_hat.w - q.w), sq_nonneg (dyadic B q_hat.y - q.y), sq_nonneg (dyadic B q_hat.z - q.z)])).trans_eq (Real.sqrt_sq (by positivity))
    · rw [← Real.sqrt_sq_eq_abs]
      exact (Real.sqrt_le_sqrt (by nlinarith only [hsq, sq_nonneg (dyadic B q_hat.w - q.w), sq_nonneg (dyadic B q_hat.x - q.x), sq_nonneg (dyadic B q_hat.z - q.z)])).trans_eq (Real.sqrt_sq (by positivity))
    · rw [← Real.sqrt_sq_eq_abs]
      exact (Real.sqrt_le_sqrt (by nlinarith only [hsq, sq_nonneg (dyadic B q_hat.w - q.w), sq_nonneg (dyadic B q_hat.x - q.x), sq_nonneg (dyadic B q_hat.y - q.y)])).trans_eq (Real.sqrt_sq (by positivity))
  have ha_err : ‖decodeFiniteEntry B a_hat - a‖ ≤ 8192 * (δ + εB) := by
    refine (complex_norm_le_abs_add _).trans ?_
    simp only [decodeFiniteEntry, a_hat, a, Complex.sub_re, Complex.sub_im, dyadic_neg]
    rw [show -dyadic B q_hat.z - -q.z = -(dyadic B q_hat.z - q.z) by ring, abs_neg]
    linarith only [hq_comp.1, hq_comp.2.2.2]
  have hb_err : ‖decodeFiniteEntry B b_hat - b‖ ≤ 8192 * (δ + εB) := by
    refine (complex_norm_le_abs_add _).trans ?_
    simp only [decodeFiniteEntry, b_hat, b, Complex.sub_re, Complex.sub_im, dyadic_neg]
    rw [show -dyadic B q_hat.x - -q.x = -(dyadic B q_hat.x - q.x) by ring, abs_neg]
    linarith only [hq_comp.2.1, hq_comp.2.2.1]
  have hsqrt_εB : Real.sqrt εB ≤ εCut / 4096 := by
    have hsq : εB ≤ (εCut / 4096) ^ 2 := by
      have : (εCut / 4096) ^ 2 = εCut ^ 2 / 16777216 := by ring
      linarith only [hsmall_num, hδ0, this]
    calc Real.sqrt εB ≤ Real.sqrt ((εCut / 4096) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = εCut / 4096 := Real.sqrt_sq (by positivity)
  -- Helper 1: coarse `|aAbs - ‖z‖| ≤ εCut / 512` (valid even when `z = 0`)
  have habs_err_coarse : ∀ (zH : FPC) (z : ℂ), ‖decodeFiniteEntry B zH - z‖ ≤ 8192 * (δ + εB) →
      |dyadic B (fpSqrtC B (fpcNormSqC B zH).val).val - ‖z‖| ≤ εCut / 512 := by
    intro zH z hz
    set nsq := (fpcNormSqC B zH).val
    have hnsq_nn : 0 ≤ nsq := by
      simp only [nsq, fpcNormSqC, fpMulC_val, fpAddC_val, SynthComp.bind_val]
      have h1 : 0 ≤ (zH.1 * zH.1) / (2 : ℤ) ^ B := Int.ediv_nonneg (mul_self_nonneg _) (by positivity)
      have h2 : 0 ≤ (zH.2 * zH.2) / (2 : ℤ) ^ B := Int.ediv_nonneg (mul_self_nonneg _) (by positivity)
      omega
    have hns : |dyadic B nsq - ‖decodeFiniteEntry B zH‖ ^ 2| ≤ 2 * εB :=
      decodeFiniteEntry_normSq_err B zH
    have hsq1 : |dyadic B (fpSqrtC B nsq).val - Real.sqrt (dyadic B nsq)| ≤ εB :=
      dyadic_sqrt_err B nsq hnsq_nn
    have hsqrt_diff : |Real.sqrt (dyadic B nsq) - ‖decodeFiniteEntry B zH‖| ≤ 2 * Real.sqrt εB := by
      have hu0 : 0 ≤ dyadic B nsq := (dyadic_nonneg_iff B nsq).mpr hnsq_nn
      have h1 : (Real.sqrt (dyadic B nsq) - ‖decodeFiniteEntry B zH‖) ^ 2 ≤
          |dyadic B nsq - ‖decodeFiniteEntry B zH‖ ^ 2| := by
        have hsum_nn : 0 ≤ Real.sqrt (dyadic B nsq) + ‖decodeFiniteEntry B zH‖ := by positivity
        have hle_sum : |Real.sqrt (dyadic B nsq) - ‖decodeFiniteEntry B zH‖| ≤
            Real.sqrt (dyadic B nsq) + ‖decodeFiniteEntry B zH‖ := by
          rw [abs_le]; constructor <;> linarith only [Real.sqrt_nonneg (dyadic B nsq), norm_nonneg (decodeFiniteEntry B zH)]
        have hprod : (Real.sqrt (dyadic B nsq) - ‖decodeFiniteEntry B zH‖) *
            (Real.sqrt (dyadic B nsq) + ‖decodeFiniteEntry B zH‖) =
            dyadic B nsq - ‖decodeFiniteEntry B zH‖ ^ 2 := by
          have := Real.sq_sqrt hu0; linear_combination this
        rw [← sq_abs, sq]
        calc |Real.sqrt (dyadic B nsq) - ‖decodeFiniteEntry B zH‖| *
              |Real.sqrt (dyadic B nsq) - ‖decodeFiniteEntry B zH‖|
            ≤ |Real.sqrt (dyadic B nsq) - ‖decodeFiniteEntry B zH‖| *
              (Real.sqrt (dyadic B nsq) + ‖decodeFiniteEntry B zH‖) :=
                mul_le_mul_of_nonneg_left hle_sum (abs_nonneg _)
          _ = |dyadic B nsq - ‖decodeFiniteEntry B zH‖ ^ 2| := by
                rw [← abs_of_nonneg hsum_nn, ← abs_mul, hprod]
      have h2 : |Real.sqrt (dyadic B nsq) - ‖decodeFiniteEntry B zH‖| ≤ Real.sqrt (2 * εB) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (h1.trans hns)
      have h3 : Real.sqrt (2 * εB) ≤ 2 * Real.sqrt εB := by
        rw [Real.sqrt_mul (by norm_num)]
        have : Real.sqrt 2 ≤ 2 := by
          rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt (by norm_num)
        nlinarith only [this, Real.sqrt_nonneg εB]
      exact h2.trans h3
    have hnorm_d : |‖decodeFiniteEntry B zH‖ - ‖z‖| ≤ 8192 * (δ + εB) :=
      (abs_norm_sub_norm_le _ _).trans hz
    have hε_le_sq : εB ≤ Real.sqrt εB := by
      have h1 : εB ≤ 1 := by linarith only [hB_le]
      have hsq : εB ^ 2 ≤ εB := by nlinarith only [hεB0, h1]
      calc εB = Real.sqrt (εB ^ 2) := (Real.sqrt_sq hεB0.le).symm
        _ ≤ Real.sqrt εB := Real.sqrt_le_sqrt hsq
    have htri : dyadic B (fpSqrtC B nsq).val - ‖z‖ =
        (dyadic B (fpSqrtC B nsq).val - Real.sqrt (dyadic B nsq)) +
        (Real.sqrt (dyadic B nsq) - ‖decodeFiniteEntry B zH‖) +
        (‖decodeFiniteEntry B zH‖ - ‖z‖) := by ring
    rw [htri]
    have hab1 := abs_add_le
      ((dyadic B (fpSqrtC B nsq).val - Real.sqrt (dyadic B nsq)) + (Real.sqrt (dyadic B nsq) - ‖decodeFiniteEntry B zH‖))
      (‖decodeFiniteEntry B zH‖ - ‖z‖)
    have hab2 := abs_add_le
      (dyadic B (fpSqrtC B nsq).val - Real.sqrt (dyadic B nsq))
      (Real.sqrt (dyadic B nsq) - ‖decodeFiniteEntry B zH‖)
    have hεCut_sq : εCut ^ 2 ≤ εCut / 16 := by nlinarith only [hεCut0, hεCut_le]
    have hsq1' : |dyadic B (fpSqrtC B nsq).val - Real.sqrt (dyadic B nsq)| ≤ εB := hsq1
    linarith only [hab1, hab2, hsq1', hsqrt_diff, hnorm_d, hε_le_sq, hsqrt_εB, hsmall_num, hεCut_sq, hεCut0]
  -- Helper 2: tight `|rI - ‖z‖| ≤ 8192*(δ + εB) + 5*εB / r_lo` and normalized phase `zH / rI` error
  have habs_err_pos : ∀ (zH : FPC) (z : ℂ) (r_lo : ℝ), 0 < r_lo → r_lo ≤ 1 → r_lo ≤ ‖z‖ →
      8192 * (δ + εB) ≤ r_lo / 2 → ‖decodeFiniteEntry B zH - z‖ ≤ 8192 * (δ + εB) →
      |dyadic B (fpSqrtC B (fpcNormSqC B zH).val).val - ‖z‖| ≤ 8192 * (δ + εB) + 5 * εB / r_lo := by
    intro zH z r_lo hr_pos hr_le1 hr_le h8 hz
    set nsq := (fpcNormSqC B zH).val
    have hnsq_nn : 0 ≤ nsq := by
      simp only [nsq, fpcNormSqC, fpMulC_val, fpAddC_val, SynthComp.bind_val]
      have h1 : 0 ≤ (zH.1 * zH.1) / (2 : ℤ) ^ B := Int.ediv_nonneg (mul_self_nonneg _) (by positivity)
      have h2 : 0 ≤ (zH.2 * zH.2) / (2 : ℤ) ^ B := Int.ediv_nonneg (mul_self_nonneg _) (by positivity)
      omega
    have hnorm_d : |‖decodeFiniteEntry B zH‖ - ‖z‖| ≤ 8192 * (δ + εB) :=
      (abs_norm_sub_norm_le _ _).trans hz
    have hzH_lo : r_lo / 2 ≤ ‖decodeFiniteEntry B zH‖ := by
      linarith only [(abs_le.mp hnorm_d).1, hr_le, h8]
    have hlip := abs_sqrt_sub_le (a := ‖decodeFiniteEntry B zH‖ ^ 2) (b := dyadic B nsq)
      (by nlinarith only [hzH_lo, hr_pos]) ((dyadic_nonneg_iff B nsq).mpr hnsq_nn)
    rw [Real.sqrt_sq (norm_nonneg _), abs_sub_comm (‖decodeFiniteEntry B zH‖ ^ 2)] at hlip
    have hns : |dyadic B nsq - ‖decodeFiniteEntry B zH‖ ^ 2| ≤ 2 * εB :=
      decodeFiniteEntry_normSq_err B zH
    have hdiv : |dyadic B nsq - ‖decodeFiniteEntry B zH‖ ^ 2| / ‖decodeFiniteEntry B zH‖ ≤ 4 * εB / r_lo := by
      calc _ ≤ (2 * εB) / (r_lo / 2) := div_le_div₀ (by positivity) hns (by linarith only [hr_pos]) hzH_lo
        _ = 4 * εB / r_lo := by ring
    have hsq1 : |dyadic B (fpSqrtC B nsq).val - Real.sqrt (dyadic B nsq)| ≤ εB :=
      dyadic_sqrt_err B nsq hnsq_nn
    have hε_div : εB ≤ εB / r_lo := by
      rw [le_div_iff₀ hr_pos]; nlinarith only [hr_le1, hεB0]
    have htri : dyadic B (fpSqrtC B nsq).val - ‖z‖ =
        (dyadic B (fpSqrtC B nsq).val - Real.sqrt (dyadic B nsq)) +
        (Real.sqrt (dyadic B nsq) - ‖decodeFiniteEntry B zH‖) +
        (‖decodeFiniteEntry B zH‖ - ‖z‖) := by ring
    rw [htri]
    have hab1 := abs_add_le
      ((dyadic B (fpSqrtC B nsq).val - Real.sqrt (dyadic B nsq)) + (Real.sqrt (dyadic B nsq) - ‖decodeFiniteEntry B zH‖))
      (‖decodeFiniteEntry B zH‖ - ‖z‖)
    have hab2 := abs_add_le
      (dyadic B (fpSqrtC B nsq).val - Real.sqrt (dyadic B nsq))
      (Real.sqrt (dyadic B nsq) - ‖decodeFiniteEntry B zH‖)
    rw [abs_sub_comm (Real.sqrt (dyadic B nsq)) ‖decodeFiniteEntry B zH‖] at hab2
    have hsq1' : |dyadic B (fpSqrtC B nsq).val - Real.sqrt (dyadic B nsq)| ≤ εB := hsq1
    have h5 : εB / r_lo + 4 * εB / r_lo = 5 * εB / r_lo := by ring
    linarith only [hab1, hab2, hsq1', hlip, hdiv, hnorm_d, hε_div, h5]
  -- Helper 3: normalized phase `fpcDivRealC B wH rI` approximates `w / ‖w‖` to `≤ 4200 * E` when `‖w‖ ≥ εCut / 2`
  have hphase_div_err : ∀ (wH : FPC) (w : ℂ) (rI : ℤ),
      εCut / 2 ≤ ‖w‖ →
      ‖decodeFiniteEntry B wH - w‖ ≤ 8192 * (δ + εB) →
      |dyadic B rI - ‖w‖| ≤ 8192 * (δ + εB) + 10 * εB / εCut →
      ‖decodeFiniteEntry B (fpcDivRealC B wH rI).val - w / (‖w‖ : ℂ)‖ ≤ 4200 * E := by
    intro wH w rI hw_lo hw_err hrI_e
    have hrI_lo : εCut / 4 ≤ dyadic B rI := by
      have h1 : 8192 * (δ + εB) ≤ εCut / 8 := by
        have : εCut ^ 2 ≤ εCut / 16 := by nlinarith only [hεCut0, hεCut_le]
        linarith only [hsmall_num, this, hεCut0]
      have h2 : 10 * εB / εCut ≤ εCut / 8 := by
        rw [div_le_iff₀ hεCut0]
        have hsq : εCut / 8 * εCut = εCut ^ 2 / 8 := by ring
        linarith only [hsmall_num, hδ0, hsq, sq_nonneg εCut]
      linarith only [(abs_le.mp hrI_e).1, hw_lo, h1, h2]
    have hrI_pos : 0 < dyadic B rI := by linarith only [hrI_lo, hεCut0]
    have hrI_ne : rI ≠ 0 := by intro h0; rw [h0, dyadic_zero] at hrI_pos; linarith
    have hd1 : ‖decodeFiniteEntry B (fpcDivRealC B wH rI).val -
        decodeFiniteEntry B wH / (dyadic B rI : ℂ)‖ ≤ 2 * εB :=
      decodeFiniteEntry_divReal_err B wH rI hrI_ne
    have hd2 := complex_div_real_sub_le (z := decodeFiniteEntry B wH) (w := w)
      (r := dyadic B rI) (s := ‖w‖) hrI_pos (by linarith only [hw_lo, hεCut0])
    have hw_pos : 0 < ‖w‖ := by linarith only [hw_lo, hεCut0]
    have hcancel : ‖w‖ * |dyadic B rI - ‖w‖| / (dyadic B rI * ‖w‖) = |dyadic B rI - ‖w‖| / dyadic B rI := by
      field_simp [hw_pos.ne', hrI_pos.ne']
    rw [hcancel] at hd2
    have ht1 : ‖decodeFiniteEntry B wH - w‖ / dyadic B rI ≤ 32768 * (δ + εB) / εCut := by
      calc _ ≤ (8192 * (δ + εB)) / (εCut / 4) := div_le_div₀ (by positivity) hw_err (by positivity) hrI_lo
        _ = 32768 * (δ + εB) / εCut := by ring
    have ht2 : |dyadic B rI - ‖w‖| / dyadic B rI ≤ 32768 * (δ + εB) / εCut + 40 * εB / εCut ^ 2 := by
      calc _ ≤ (8192 * (δ + εB) + 10 * εB / εCut) / (εCut / 4) :=
            div_le_div₀ (by positivity) hrI_e (by positivity) hrI_lo
        _ = 32768 * (δ + εB) / εCut + 40 * εB / εCut ^ 2 := by field_simp [hεCut0.ne']; ring
    have hinv_cut : (δ + εB) / εCut ≤ E / 16 := by
      dsimp only [E]; rw [div_le_iff₀ hεCut0]
      have : (δ + εB) / εCut ^ 2 / 16 * εCut = (δ + εB) / (16 * εCut) := by field_simp [hεCut0.ne']
      rw [this, le_div_iff₀ (by positivity)]
      nlinarith only [hεCut_le, hδ0, hεB0]
    have hε_E : εB / εCut ^ 2 ≤ E := by
      dsimp only [E]; exact div_le_div_of_nonneg_right (by linarith only [hδ0]) (by positivity)
    have htri : decodeFiniteEntry B (fpcDivRealC B wH rI).val - w / (‖w‖ : ℂ) =
        (decodeFiniteEntry B (fpcDivRealC B wH rI).val - decodeFiniteEntry B wH / (dyadic B rI : ℂ)) +
        (decodeFiniteEntry B wH / (dyadic B rI : ℂ) - w / (‖w‖ : ℂ)) := by ring
    rw [htri]
    refine (norm_add_le _ _).trans ?_
    have hsp1 : 32768 * (δ + εB) / εCut = 32768 * ((δ + εB) / εCut) := by ring
    have hsp2 : 40 * εB / εCut ^ 2 = 40 * (εB / εCut ^ 2) := by ring
    rw [hsp1] at ht1 ht2; rw [hsp2] at ht2
    have h2e : 2 * εB ≤ 2 * E := by linarith only [hδE_le, hδ0]
    linarith only [hd1, hd2, ht1, ht2, hinv_cut, hε_E, h2e, hE0]
  -- Helper 4: unit square root from `hphase_div_err`
  have hunit_sqrt_E : ∀ (uH : FPC) (u : ℂ), ‖u‖ = 1 →
      ‖decodeFiniteEntry B uH - u‖ ≤ 4200 * E →
      ∃ s : ℂ, ‖s‖ = 1 ∧ s ^ 2 = u ∧
        ‖decodeFiniteEntry B (fpUnitSqrtC B uH).val - s‖ ≤ (2 : ℝ) ^ (18 : ℕ) * E := by
    intro uH u hu huH
    obtain ⟨s, hs_n, hs_sq, hs_e⟩ := fpUnitSqrtC_spec (B := B) (z := uH) (u := u) (δ := 4200 * E)
      hu (by positivity) (by linarith only [hE_small]) (by linarith only [hB_le]) huH
    refine ⟨s, hs_n, hs_sq, hs_e.trans ?_⟩
    change 32 * (4200 * E + εB) ≤ (2 : ℝ) ^ (18 : ℕ) * E
    linarith only [hδE_le, hδ0, hE0]
  set aAbs := (fpSqrtC B (fpcNormSqC B a_hat).val).val
  set bAbs := (fpSqrtC B (fpcNormSqC B b_hat).val).val
  set cutI : ℤ := if B_cut ≤ B then (2 : ℤ) ^ (B - B_cut) else 0
  have hcut_val : dyadic B cutI = εCut := by
    dsimp only [cutI, dyadic, εCut]
    simp only [hcut_B, ↓reduceIte]
    push_cast
    rw [← Real.rpow_natCast (2 : ℝ) (B - B_cut), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    have hcast : ((B - B_cut : ℕ) : ℝ) = (B : ℝ) - (B_cut : ℝ) := Nat.cast_sub hcut_B
    linarith
  have haAbs_c : |dyadic B aAbs - ‖a‖| ≤ εCut / 512 := habs_err_coarse a_hat a ha_err
  have hbAbs_c : |dyadic B bAbs - ‖b‖| ≤ εCut / 512 := habs_err_coarse b_hat b hb_err
  have hexp_norm : ‖Complex.exp (Complex.I * (φ : ℂ))‖ = 1 := by rw [hφ, norm_star, hζ_norm]
  by_cases hb_small : bAbs ≤ cutI
  · -- Branch 1: near-diagonal (`‖b‖ ≤ 2 εCut`, `‖a‖ ≥ 1/2`)
    have hb_le2 : ‖b‖ ≤ 2 * εCut := by
      have hle : dyadic B bAbs ≤ εCut := by rw [← hcut_val]; exact (dyadic_le_iff B bAbs cutI).mpr hb_small
      linarith only [hle, (abs_le.mp hbAbs_c).1, hεCut0]
    have ha_lo : (1 / 2 : ℝ) ≤ ‖a‖ := by
      have hsq : (1 / 2 : ℝ) ^ 2 ≤ ‖a‖ ^ 2 := by nlinarith only [hab_sq, hb_le2, hεCut_sq_le, norm_nonneg b]
      nlinarith only [hsq, norm_nonneg a]
    have ha_lo_cut : εCut / 2 ≤ ‖a‖ := by linarith only [ha_lo, hεCut_le]
    have haAbs_t : |dyadic B aAbs - ‖a‖| ≤ 8192 * (δ + εB) + 10 * εB / εCut := by
      have h1 := habs_err_pos a_hat a (εCut / 2) (by positivity) (by linarith only [hεCut_le]) ha_lo_cut
        (by have : εCut ^ 2 ≤ εCut / 16 := (by nlinarith only [hεCut0, hεCut_le]); linarith only [hsmall_num, this, hεCut0]) ha_err
      rwa [show 5 * εB / (εCut / 2) = 10 * εB / εCut by ring] at h1
    have hu_err : ‖decodeFiniteEntry B (fpcDivRealC B (fpcConjC B a_hat).val aAbs).val -
        star a / (‖a‖ : ℂ)‖ ≤ 4200 * E := by
      have hconj : ‖decodeFiniteEntry B (fpcConjC B a_hat).val - star a‖ ≤ 8192 * (δ + εB) := by
        rw [decodeFiniteEntry_conj, ← star_sub, norm_star]; exact ha_err
      have := hphase_div_err (fpcConjC B a_hat).val (star a) aAbs (by rwa [norm_star]) hconj (by rwa [norm_star])
      simpa only [norm_star] using this
    have hu_norm : ‖star a / (‖a‖ : ℂ)‖ = 1 := by
      rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg a)]
      exact div_self (by linarith only [ha_lo])
    obtain ⟨sp, hsp_n, hsp_sq, hsp_e⟩ := hunit_sqrt_E _ _ hu_norm hu_err
    obtain ⟨hA_u, hB_u, hC_u, hABC, hProd⟩ := barenco43_algebraic hsp_n norm_one (by norm_num : (1 : ℝ) ^ 2 + 0 ^ 2 = 1)
    set spH := (fpUnitSqrtC B (fpcDivRealC B (fpcConjC B a_hat).val aAbs).val).val
    have hval1 : (fpBarenco43C B B_cut V_hat).val =
        ((fpDiagSU2C B spH).val, (fpDiagSU2C B (fpcConjC B spH).val).val,
         (fpDiagSU2C B (fpcOne B)).val, (fpDiagPhaseC B (fpcConjC B zeta_hat).val).val) := by
      simpa only [hb_small, ↓reduceIte] using hval
    refine ⟨diagSU2 (sp * 1) * ryCS 1 0, ryCS 1 (-0) * diagSU2 (star sp), diagSU2 (star (1 : ℂ)), φ,
      hA_u, hB_u, hC_u, hABC, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hProd, hV_eq, hfqMat_ab, ← smul_sub, norm_smul, hexp_norm, one_mul]
      refine (su2_mat_sub_opNorm_le _ _ a b).trans ?_
      have hsp_conj_sq : (star sp) ^ 2 = a / (‖a‖ : ℂ) := by
        rw [← star_pow, hsp_sq, star_div₀, star_star, Complex.star_def, Complex.conj_ofReal]
      have ha_diff : ‖(star sp) ^ 2 * (((1 : ℝ) ^ 2 - 0 ^ 2 : ℝ) : ℂ) - a‖ ≤ 4 * εCut := by
        rw [hsp_conj_sq]; norm_num
        have hfac : a / (‖a‖ : ℂ) - a = (a / (‖a‖ : ℂ)) * ((1 - ‖a‖ : ℝ) : ℂ) := by
          have ha0 : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith only [ha_lo])
          push_cast; field_simp [ha0]
        rw [hfac, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg a),
          div_self (by linarith only [ha_lo]), one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by linarith only [ha_le1])]
        have : 1 - ‖a‖ ≤ ‖b‖ ^ 2 := by nlinarith only [hab_sq, ha_lo, ha_le1]
        nlinarith only [this, hb_le2, hεCut0, hεCut_le, norm_nonneg b]
      have hb_diff : ‖(1 : ℂ) ^ 2 * ((2 * 1 * 0 : ℝ) : ℂ) - b‖ ≤ 2 * εCut := by
        simpa [norm_neg] using hb_le2
      linarith only [ha_diff, hb_diff, hεCut0]
    · have hA_eq : diagSU2 (sp * 1) * ryCS 1 0 = diagSU2 sp := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [diagSU2, ryCS, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hval1, hA_eq, hE_target]
      exact fpDiagSU2C_err (by positivity) (hsp_e.trans (by linarith only [hE0]))
    · have hB_eq : ryCS 1 (-0) * diagSU2 (star sp) = diagSU2 (star sp) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [diagSU2, ryCS, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hval1, hB_eq, hE_target]
      refine fpDiagSU2C_err (by positivity) ?_
      rw [decodeFiniteEntry_conj, ← star_sub, norm_star]
      exact hsp_e.trans (by linarith only [hE0])
    · rw [hval1, star_one, hE_target]
      exact fpDiagSU2C_err (by positivity) (by rw [decodeFiniteEntry_one, sub_self, norm_zero]; positivity)
    · rw [hval1]
      exact hP_err
  · by_cases ha_small : aAbs ≤ cutI
    · -- Branch 2: near-anti-diagonal (`‖a‖ ≤ 2 εCut`, `‖b‖ ≥ 1/2`)
      have ha_le2 : ‖a‖ ≤ 2 * εCut := by
        have hle : dyadic B aAbs ≤ εCut := by rw [← hcut_val]; exact (dyadic_le_iff B aAbs cutI).mpr ha_small
        linarith only [hle, (abs_le.mp haAbs_c).1, hεCut0]
      have hb_lo : (1 / 2 : ℝ) ≤ ‖b‖ := by
        have hsq : (1 / 2 : ℝ) ^ 2 ≤ ‖b‖ ^ 2 := by nlinarith only [hab_sq, ha_le2, hεCut_sq_le, norm_nonneg a]
        nlinarith only [hsq, norm_nonneg b]
      have hb_lo_cut : εCut / 2 ≤ ‖b‖ := by linarith only [hb_lo, hεCut_le]
      have hbAbs_t : |dyadic B bAbs - ‖b‖| ≤ 8192 * (δ + εB) + 10 * εB / εCut := by
        have h1 := habs_err_pos b_hat b (εCut / 2) (by positivity) (by linarith only [hεCut_le]) hb_lo_cut
          (by have : εCut ^ 2 ≤ εCut / 16 := (by nlinarith only [hεCut0, hεCut_le]); linarith only [hsmall_num, this, hεCut0]) hb_err
        rwa [show 5 * εB / (εCut / 2) = 10 * εB / εCut by ring] at h1
      have hv_err : ‖decodeFiniteEntry B (fpcDivRealC B b_hat bAbs).val - b / (‖b‖ : ℂ)‖ ≤ 4200 * E :=
        hphase_div_err b_hat b bAbs hb_lo_cut hb_err hbAbs_t
      have hv_norm : ‖b / (‖b‖ : ℂ)‖ = 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg b)]
        exact div_self (by linarith only [hb_lo])
      obtain ⟨sm, hsm_n, hsm_sq, hsm_e⟩ := hunit_sqrt_E _ _ hv_norm hv_err
      set smH := (fpUnitSqrtC B (fpcDivRealC B b_hat bAbs).val).val
      have hinv2_sq : ((Real.sqrt 2)⁻¹) ^ 2 + ((Real.sqrt 2)⁻¹) ^ 2 = 1 := by
        rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
      obtain ⟨hA_u, hB_u, hC_u, hABC, hProd⟩ := barenco43_algebraic norm_one hsm_n hinv2_sq
      set inv_s2 := (fpDivC B (fpOne B) (fpSqrtC B (2 * fpOne B)).val).val
      have hinv_s2_err : |dyadic B inv_s2 - (Real.sqrt 2)⁻¹| ≤ 4 * εB := by
        have hsq2_lo : (1 : ℝ) < Real.sqrt 2 := by
          rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        have htwo_eq : dyadic B (2 * fpOne B) = 2 := by rw [dyadic_double, dyadic_one]; ring
        have htwo_nn : (0 : ℤ) ≤ 2 * fpOne B := by dsimp only [fpOne]; positivity
        set s2I : ℤ := (fpSqrtC B (2 * fpOne B)).val
        have hs2_err : |dyadic B s2I - Real.sqrt 2| ≤ εB := by
          have := dyadic_sqrt_err B (2 * fpOne B) htwo_nn; rwa [htwo_eq] at this
        have hs2_lo : (1 / 2 : ℝ) ≤ dyadic B s2I := by linarith only [hsq2_lo, (abs_le.mp hs2_err).1, hB_le]
        have hs2_ne : s2I ≠ 0 := by intro h0; rw [h0, dyadic_zero] at hs2_lo; linarith
        have hdiv0 : inv_s2 = (fpOne B * (2 : ℤ) ^ B) / s2I := by
          dsimp only [inv_s2, fpDivC]
          change (if s2I = 0 then 0 else (fpOne B * (2 : ℤ) ^ B) / s2I) = _
          simp [hs2_ne]
        rw [hdiv0]
        have hd1 : |dyadic B ((fpOne B * (2 : ℤ) ^ B) / s2I) - dyadic B (fpOne B) / dyadic B s2I| ≤ εB :=
          dyadic_div_err B (fpOne B) s2I hs2_ne
        rw [dyadic_one] at hd1
        have hd2 := abs_div_sub_div_le (x := 1) (y := 1) (r := dyadic B s2I) (s := Real.sqrt 2)
          (by linarith only [hs2_lo]) (by positivity)
        rw [sub_self, abs_zero, zero_div, zero_add, abs_one, one_mul, one_div (Real.sqrt 2)] at hd2
        have hden : (1 / 2 : ℝ) ≤ dyadic B s2I * Real.sqrt 2 := by nlinarith only [hs2_lo, hsq2_lo]
        have hfrac : |dyadic B s2I - Real.sqrt 2| / (dyadic B s2I * Real.sqrt 2) ≤ 2 * εB := by
          calc _ ≤ εB / (1 / 2) := div_le_div₀ hεB0.le hs2_err (by norm_num) hden
            _ = 2 * εB := by ring
        have htri : dyadic B ((fpOne B * (2 : ℤ) ^ B) / s2I) - (Real.sqrt 2)⁻¹ =
            (dyadic B ((fpOne B * (2 : ℤ) ^ B) / s2I) - 1 / dyadic B s2I) +
            (1 / dyadic B s2I - (Real.sqrt 2)⁻¹) := by ring
        rw [htri]; exact (abs_add_le _ _).trans (by linarith only [hd1, hd2, hfrac, hεB0])
      have hdiag_sm_u : diagSU2 sm ∈ Matrix.unitaryGroup Qubit ℂ := by
        rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
        have hsm_m : (starRingEnd ℂ) sm * sm = 1 := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hsm_n]; simp
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [diagSU2, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hsm_m,
            mul_comm sm ((starRingEnd ℂ) sm)]
      have hry_u : ryCS (Real.sqrt 2)⁻¹ (Real.sqrt 2)⁻¹ ∈ Matrix.unitaryGroup Qubit ℂ := by
        rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
        have hC : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 + (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1 := by exact_mod_cast hinv2_sq
        push_cast at hC
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [ryCS, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
        · linear_combination hC
        · linear_combination hC
      have hval2 : (fpBarenco43C B B_cut V_hat).val =
          ((fpMat2MulC B (fpDiagSU2C B smH).val (fpRyCSC B inv_s2 inv_s2).val).val,
           (fpRyCSC B inv_s2 (-inv_s2)).val,
           (fpDiagSU2C B (fpcConjC B smH).val).val,
           (fpDiagPhaseC B (fpcConjC B zeta_hat).val).val) := by
        simpa only [hb_small, ha_small, ↓reduceIte] using hval
      refine ⟨diagSU2 (1 * sm) * ryCS (Real.sqrt 2)⁻¹ (Real.sqrt 2)⁻¹,
        ryCS (Real.sqrt 2)⁻¹ (-(Real.sqrt 2)⁻¹) * diagSU2 (star (1 : ℂ)), diagSU2 (star sm), φ,
        hA_u, hB_u, hC_u, hABC, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hProd, hV_eq, hfqMat_ab, ← smul_sub, norm_smul, hexp_norm, one_mul]
        refine (su2_mat_sub_opNorm_le _ _ a b).trans ?_
        have ha_diff : ‖(star (1 : ℂ)) ^ 2 * ((((Real.sqrt 2)⁻¹) ^ 2 - ((Real.sqrt 2)⁻¹) ^ 2 : ℝ) : ℂ) - a‖ ≤ 2 * εCut := by
          simpa [norm_neg] using ha_le2
        have hb_diff : ‖sm ^ 2 * ((2 * (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ : ℝ) : ℂ) - b‖ ≤ 4 * εCut := by
          have h2 : 2 * (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 := by
            have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
            field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
            linarith
          rw [h2, Complex.ofReal_one, mul_one, hsm_sq]
          have hfac : b / (‖b‖ : ℂ) - b = (b / (‖b‖ : ℂ)) * ((1 - ‖b‖ : ℝ) : ℂ) := by
            have hb0 : (‖b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith only [hb_lo])
            push_cast; field_simp [hb0]
          rw [hfac, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg b),
            div_self (by linarith only [hb_lo]), one_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (by linarith only [hb_le1])]
          have : 1 - ‖b‖ ≤ ‖a‖ ^ 2 := by nlinarith only [hab_sq, hb_lo, hb_le1]
          nlinarith only [this, ha_le2, hεCut0, hεCut_le, norm_nonneg a]
        linarith only [ha_diff, hb_diff, hεCut0]
      · rw [hval2, one_mul, hE_target]
        intro i j
        have hm := fpMat2MulC_err (B := B) (eM := (2 : ℝ) ^ (18 : ℕ) * E) (eN := 4 * εB)
          (by positivity) (by positivity) (by linarith only [hE_small])
          hdiag_sm_u hry_u (fpDiagSU2C_err (by positivity) hsm_e)
          (fpRyCSC_err hinv_s2_err hinv_s2_err) i j
        change ‖decodeFiniteEntry B _ - _‖ ≤ 2 * ((2 : ℝ) ^ (18 : ℕ) * E) + 4 * (4 * εB) + 8 * εB at hm
        exact hm.trans (by linarith only [hδE_le, hδ0, hE0])
      · have hB_eq : ryCS (Real.sqrt 2)⁻¹ (-(Real.sqrt 2)⁻¹) * diagSU2 (star (1 : ℂ)) =
            ryCS (Real.sqrt 2)⁻¹ (-(Real.sqrt 2)⁻¹) := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [diagSU2, ryCS, Matrix.mul_apply, Fin.sum_univ_two]
        rw [hval2, hB_eq, hE_target]
        refine fpRyCSC_err (hinv_s2_err.trans (by linarith only [hδE_le, hδ0, hE0])) ?_
        rw [dyadic_neg, show -dyadic B inv_s2 - -(Real.sqrt 2)⁻¹ = -(dyadic B inv_s2 - (Real.sqrt 2)⁻¹) by ring, abs_neg]
        exact hinv_s2_err.trans (by linarith only [hδE_le, hδ0, hE0])
      · rw [hval2, hE_target]
        refine fpDiagSU2C_err (by positivity) ?_
        rw [decodeFiniteEntry_conj, ← star_sub, norm_star]
        exact hsm_e.trans (by linarith only [hE0])
      · rw [hval2]
        exact hP_err
    · -- Branch 3: general (`‖a‖ ≥ εCut / 2` and `‖b‖ ≥ εCut / 2`)
      have ha_lo : εCut / 2 ≤ ‖a‖ := by
        have hgt : εCut < dyadic B aAbs := by
          rw [← hcut_val]; have : ¬(dyadic B aAbs ≤ dyadic B cutI) := fun h => ha_small ((dyadic_le_iff B aAbs cutI).mp h); linarith
        linarith only [hgt, (abs_le.mp haAbs_c).2, hεCut0]
      have hb_lo : εCut / 2 ≤ ‖b‖ := by
        have hgt : εCut < dyadic B bAbs := by
          rw [← hcut_val]; have : ¬(dyadic B bAbs ≤ dyadic B cutI) := fun h => hb_small ((dyadic_le_iff B bAbs cutI).mp h); linarith
        linarith only [hgt, (abs_le.mp hbAbs_c).2, hεCut0]
      have h8_cut : 8192 * (δ + εB) ≤ (εCut / 2) / 2 := by
        have : εCut ^ 2 ≤ εCut / 16 := by nlinarith only [hεCut0, hεCut_le]
        linarith only [hsmall_num, this, hεCut0]
      have haAbs_t : |dyadic B aAbs - ‖a‖| ≤ 8192 * (δ + εB) + 10 * εB / εCut := by
        have h1 := habs_err_pos a_hat a (εCut / 2) (by positivity) (by linarith only [hεCut_le]) ha_lo h8_cut ha_err
        rwa [show 5 * εB / (εCut / 2) = 10 * εB / εCut by ring] at h1
      have hbAbs_t : |dyadic B bAbs - ‖b‖| ≤ 8192 * (δ + εB) + 10 * εB / εCut := by
        have h1 := habs_err_pos b_hat b (εCut / 2) (by positivity) (by linarith only [hεCut_le]) hb_lo h8_cut hb_err
        rwa [show 5 * εB / (εCut / 2) = 10 * εB / εCut by ring] at h1
      have hu_err : ‖decodeFiniteEntry B (fpcDivRealC B (fpcConjC B a_hat).val aAbs).val -
          star a / (‖a‖ : ℂ)‖ ≤ 4200 * E := by
        have hconj : ‖decodeFiniteEntry B (fpcConjC B a_hat).val - star a‖ ≤ 8192 * (δ + εB) := by
          rw [decodeFiniteEntry_conj, ← star_sub, norm_star]; exact ha_err
        have := hphase_div_err (fpcConjC B a_hat).val (star a) aAbs (by rwa [norm_star]) hconj (by rwa [norm_star])
        simpa only [norm_star] using this
      have hv_err : ‖decodeFiniteEntry B (fpcDivRealC B b_hat bAbs).val - b / (‖b‖ : ℂ)‖ ≤ 4200 * E :=
        hphase_div_err b_hat b bAbs hb_lo hb_err hbAbs_t
      have hu_norm : ‖star a / (‖a‖ : ℂ)‖ = 1 := by
        rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg a)]
        exact div_self (by linarith only [ha_lo, hεCut0])
      have hv_norm : ‖b / (‖b‖ : ℂ)‖ = 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg b)]
        exact div_self (by linarith only [hb_lo, hεCut0])
      obtain ⟨sp, hsp_n, hsp_sq, hsp_e⟩ := hunit_sqrt_E _ _ hu_norm hu_err
      obtain ⟨sm, hsm_n, hsm_sq, hsm_e⟩ := hunit_sqrt_E _ _ hv_norm hv_err
      have hε_cutE : εB / εCut ≤ E := by
        dsimp only [E]; rw [div_le_div_iff₀ hεCut0 (sq_pos_of_pos hεCut0)]
        have hsq_le : εCut ^ 2 ≤ εCut := by nlinarith only [hεCut0, hεCut_le]
        have h1 : εB * εCut ^ 2 ≤ εB * εCut := mul_le_mul_of_nonneg_left hsq_le hεB0.le
        have h2 : εB * εCut ≤ (δ + εB) * εCut := by nlinarith only [hδ0, hεCut0]
        linarith only [h1, h2]
      have h10_cut : 10 * εB / εCut = 10 * (εB / εCut) := by ring
      have haAbs_E : |dyadic B aAbs - ‖a‖| ≤ 9000 * E := by
        linarith only [haAbs_t, hδE_le, hε_cutE, h10_cut, hE0]
      have hbAbs_E : |dyadic B bAbs - ‖b‖| ≤ 9000 * E := by
        linarith only [hbAbs_t, hδE_le, hε_cutE, h10_cut, hE0]
      have haAbs_nn : 0 ≤ aAbs := by
        dsimp only [aAbs, fpSqrtC]; split_ifs
        · exact le_refl 0
        · exact Int.natCast_nonneg _
      set spH := (fpUnitSqrtC B (fpcDivRealC B (fpcConjC B a_hat).val aAbs).val).val
      set smH := (fpUnitSqrtC B (fpcDivRealC B b_hat bAbs).val).val
      obtain ⟨A, B', C, hA_u, hB_u, hC_u, hABC, hProd, hA_e, hB_e, hC_e⟩ :=
        fpBarenco43C_gen_bounds hE0 hE_small (by linarith only [hδE_le, hδ0]) hab_sq
          (by linarith only [ha_lo, hεCut0]) (by linarith only [hb_lo, hεCut0]) hb_le1
          hsp_n hsp_sq hsp_e hsm_n hsm_sq hsm_e haAbs_nn haAbs_E hbAbs_E
      have hval3 : (fpBarenco43C B B_cut V_hat).val =
          ((fpMat2MulC B (fpDiagSU2C B (fpcMulC B spH smH).val).val
            (fpRyCSC B (fpSqrtC B ((fpOne B + aAbs) / 2)).val
              (fpDivC B bAbs (2 * (fpSqrtC B ((fpOne B + aAbs) / 2)).val)).val).val).val,
           (fpMat2MulC B (fpRyCSC B (fpSqrtC B ((fpOne B + aAbs) / 2)).val
              (-(fpDivC B bAbs (2 * (fpSqrtC B ((fpOne B + aAbs) / 2)).val)).val)).val
            (fpDiagSU2C B (fpcConjC B spH).val).val).val,
           (fpDiagSU2C B (fpcConjC B smH).val).val,
           (fpDiagPhaseC B (fpcConjC B zeta_hat).val).val) := by
        simpa only [hb_small, ha_small, ↓reduceIte] using hval
      refine ⟨A, B', C, φ, hA_u, hB_u, hC_u, hABC, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hProd, hV_eq, hfqMat_ab, sub_self, norm_zero]; positivity
      · rw [hval3, hE_target]; exact hA_e
      · rw [hval3, hE_target]; exact hB_e
      · rw [hval3, hE_target]; exact hC_e
      · rw [hval3]; exact hP_err

end FixedPointBarenco43

end WUP.Foundations
