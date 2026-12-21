import WUP.ADAPTGradients.PaperClaimsClosure

/-! Bounded dyadic data for the finite path approximation and aggregate CDF costs.
The floors establish existence of finite inputs. Computing those floors from an
angle oracle and updating a Pauli word are separate tasks. -/
open BigOperators Matrix WUP.Foundations
namespace WUP.ADAPTGradients
noncomputable section

def pathDyadic (p : ℕ) (x : ℝ) : ℝ := (⌊(2:ℝ)^p*x⌋ : ℤ) / (2:ℝ)^p

lemma pathDyadic_err (p : ℕ) (x : ℝ) :
    |pathDyadic p x - x| ≤ 1 / (2:ℝ)^p := by
  have h : 0 < (2:ℝ)^p := by positivity
  rw [pathDyadic, abs_of_nonpos, neg_sub, sub_le_iff_le_add, ← add_div, le_div_iff₀ h]
  · linarith only [Int.lt_floor_add_one ((2:ℝ)^p*x)]
  · rw [sub_nonpos, div_le_iff₀ h]
    linarith only [Int.floor_le ((2:ℝ)^p*x)]

lemma pathDyadic_bounded (p : ℕ) {x : ℝ} (h : |x| ≤ 3) :
    ∃ z : ℤ, |z| ≤ 2^(p+2) ∧ pathDyadic p x = (z:ℝ)/(2:ℝ)^p := by
  refine ⟨⌊(2:ℝ)^p*x⌋,?_,rfl⟩
  have h1 : 1 ≤ (2:ℝ)^p := one_le_pow₀ (by norm_num)
  have h2 := mul_le_mul_of_nonneg_left (abs_le.mp h).1 (by positivity : 0 ≤ (2:ℝ)^p)
  have h3 := mul_le_mul_of_nonneg_left (abs_le.mp h).2 (by positivity : 0 ≤ (2:ℝ)^p)
  have h4 : |((⌊(2:ℝ)^p*x⌋ : ℤ) : ℝ)| ≤ (2:ℝ)^(p+2) := by
    rw [pow_add, abs_le]
    constructor <;> linarith [Int.floor_le ((2:ℝ)^p*x), Int.lt_floor_add_one ((2:ℝ)^p*x)]
  exact_mod_cast h4

def pathTablePrecision (M R : ℕ) (L : ℝ) : ℕ :=
  Nat.clog 2 (Nat.ceil (max (256 * ((max 1 M : ℕ):ℝ))
    (max ((1008 * (M:ℝ)+48)*L) (4*(R:ℝ)*L))))

theorem pathDyadicTables {M R n : ℕ} (Q : Fin M → PauliString n)
    (θ r : Fin M → ℝ) (hr_lo : ∀ i, 1 ≤ r i) (hr_hi : ∀ i, r i ≤ Real.exp 1)
    {T lam ε : ℝ} (hT : 0 < T) (hl : 0 < lam) (he : 0 < ε) :
    let p := pathTablePrecision M R (lam*T/ε)
    let δa := 1 / (2:ℝ)^p
    let finite := fun x : ℝ => ∃ z : ℤ, |z| ≤ 2^(p+2) ∧ x = (z:ℝ)/(2:ℝ)^p
    ∃ ap : FinitePathApprox Q θ (T / (R:ℝ)) r δa,
      (∀ i, finite (ap.c_hat i) ∧ finite (ap.s_hat i) ∧ finite (ap.r_hat i)) ∧
      (M : ℝ) * (6 * δa + 120 / ((2 ^ p : ℕ) : ℝ)) + 6 / ((2 ^ p : ℕ) : ℝ) ≤
        ε / (8 * (lam * T)) ∧
      ((R : ℝ) / ((2 ^ p : ℕ) : ℝ)) * (lam * T) ≤ ε / 4 := by
  intro p δa finite
  let L := lam*T/ε
  have hpow : 0 < (2:ℝ)^p := by positivity
  have hN : max (256 * ((max 1 M : ℕ):ℝ))
      (max ((1008 * (M:ℝ)+48)*L) (4*(R:ℝ)*L)) ≤ (2:ℝ)^p := by
    refine (Nat.le_ceil _).trans ?_
    unfold p pathTablePrecision
    exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) _
  obtain ⟨hsmall,hh⟩ := max_le_iff.mp hN
  obtain ⟨hM,hR⟩ := max_le_iff.mp hh
  have hsmall' : 256 * ((max 1 M : ℕ):ℝ) * δa ≤ 1 := by
    unfold δa
    rw [← mul_div_assoc, mul_one, div_le_iff₀ hpow, one_mul]
    exact hsmall
  refine ⟨⟨fun i => pathDyadic p (Real.cos (T/(R:ℝ)*θ i)),
    fun i => pathDyadic p (Real.sin (T/(R:ℝ)*θ i)), fun i => pathDyadic p (r i),
    by unfold δa; positivity, hsmall', fun _ => pathDyadic_err _ _, fun _ => pathDyadic_err _ _,
    fun _ => pathDyadic_err _ _⟩,?_,?_,?_⟩
  · intro i
    refine ⟨pathDyadic_bounded _ ((Real.abs_cos_le_one _).trans (by norm_num)),
      pathDyadic_bounded _ ((Real.abs_sin_le_one _).trans (by norm_num)), pathDyadic_bounded _ ?_⟩
    rw [abs_of_pos (zero_lt_one.trans_le (hr_lo i))]
    exact (hr_hi i).trans (by linarith [Real.exp_one_lt_d9])
  · push_cast
    unfold δa
    unfold L at hM
    rw [← mul_div_assoc, div_le_iff₀ he] at hM
    field_simp
    linarith only [hM]
  · push_cast
    unfold L at hR
    rw [← mul_div_assoc, div_le_iff₀ he] at hR
    field_simp
    linarith only [hR]

def pathRamCode (b : ℕ) : SRamProg 12 16 (b+5) :=
  sramFinitePathStep4Prog 0 4 b 0 1 2 3 4 5 6 7 8 9 10

/-- Sum over each candidate, each sampled path, all remaining steps (including
skipped ones as an upper bound), and one terminal sign draw. -/
def pathDrawCost (M K b : ℕ) : ℕ :=
  ∑ j : Fin M, K * ((M - 1 - j.val + 1) * sramWorstBitOps (pathRamCode b))

lemma pathDrawCost_bound (M K b : ℕ) :
    pathDrawCost M K b ≤ M*K*M *
      ((8*b+178) * sramWordWidth (b+5) + 11*sramMemOpCost 16 (b+5) + b) := by
  let C := (8*b+178) * sramWordWidth (b+5) + 11*sramMemOpCost 16 (b+5) + b
  have hc : sramWorstBitOps (pathRamCode b) ≤ C :=
    sramFinitePathStep4Prog_worstBitOps_le 0 4 b _ _ _ _ _ _ _ _ _ _ _
  calc
    _ ≤ ∑ _ : Fin M, K * (M*C) := by
      refine Finset.sum_le_sum fun j _ => ?_
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) hc)
    _ = _ := by simp [C]; ring

end
end WUP.ADAPTGradients
