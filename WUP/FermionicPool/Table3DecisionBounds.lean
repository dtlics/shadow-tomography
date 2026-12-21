import WUP.FermionicPool.Table3DecisionReadout

/-! # Clipped integer estimation for Table 3 elimination rounds -/
noncomputable section
namespace WUP.FermionicPool
open WUP.Foundations

variable {α : Type} [DecidableEq α] {W : ℕ}

def decisionScale (A : ℝ) (P : ℕ) : ℝ := A / (2 : ℝ)^P

def decisionRound (A : ℝ) (P : ℕ) (x : ℝ) : ℤ :=
  ⌊max (-A) (min A x) / decisionScale A P⌋

def decisionEstimate (A : ℝ) (P : ℕ) (x : ℝ) : ℝ :=
  decisionScale A P * (decisionRound A P x : ℝ)

theorem decisionRound_bound {A : ℝ} (ha : 0 < A) (P : ℕ) (x : ℝ) :
    (decisionRound A P x).natAbs ≤ 2^P := by
  have hs : 0 < decisionScale A P := by unfold decisionScale; positivity
  have he : (2 : ℝ)^P * decisionScale A P = A := by unfold decisionScale; field_simp
  have hu : max (-A) (min A x) / decisionScale A P ≤ (2 : ℝ)^P := by
    rw [div_le_iff₀ hs, he]
    exact max_le (by linarith) (min_le_left _ _)
  have hl : -((2 : ℝ)^P) ≤ max (-A) (min A x) / decisionScale A P := by
    rw [le_div_iff₀ hs, neg_mul, he]
    exact le_max_left _ _
  have hz : |(decisionRound A P x : ℝ)| ≤ (2 : ℝ)^P := by
    refine abs_le.mpr ⟨?_, (Int.floor_le _).trans hu⟩
    have h : -((2 : ℤ)^P) ≤ decisionRound A P x :=
      Int.le_floor.mpr (by push_cast; exact hl)
    exact_mod_cast h
  rw [← Int.cast_abs, Int.abs_eq_natAbs] at hz
  exact_mod_cast hz

theorem decisionEstimate_err {A v : ℝ} (ha : 0 < A) (hv : |v| ≤ A) (P : ℕ) (x : ℝ) :
    |decisionEstimate A P x - v| ≤ |x-v| + decisionScale A P := by
  have hs : 0 < decisionScale A P := by unfold decisionScale; positivity
  have hu := (le_div_iff₀ hs).mp (Int.floor_le (max (-A) (min A x) / decisionScale A P))
  have hl := (div_lt_iff₀ hs).mp (Int.lt_floor_add_one (max (-A) (min A x) / decisionScale A P))
  have h₁ : max (-A) (min A x) ≤ |x-v| + v :=
    max_le (by linarith [(abs_le.mp hv).1, abs_nonneg (x-v)])
      ((min_le_right _ _).trans (by linarith [le_abs_self (x-v)]))
  have h₂ : v - |x-v| ≤ max (-A) (min A x) :=
    le_max_of_le_right (le_min (by linarith [(abs_le.mp hv).2, abs_nonneg (x-v)])
      (by linarith [neg_le_abs (x-v)]))
  unfold decisionEstimate decisionRound
  rw [abs_le]
  constructor <;> linarith only [hs, hu, hl, h₁, h₂]

/-- The bad-set bound is on the original real estimates, before rounding.
One tick of extra error per compared candidate is sufficient, even for ties. -/
theorem DecisionOutputs.retains {S : Finset α} {A : ℝ} {P : ℕ}
    {t : SRamState 11 (3*S.toList.length) W} {est val : α → ℝ}
    (h : DecisionOutputs S (fun c => decisionRound A P (est c)) (decisionCut 0 (decisionScale A P)) t)
    (ha : 0 < A) (hv : ∀ c ∈ S, |val c| ≤ A) {k : ℕ} (hk : k ≤ S.card)
    {star : α} (hstar : star ∈ S) {τ : ℝ} (ht : 0 ≤ τ)
    (hok : |est star - val star| ≤ τ)
    (hbad : (S.filter (fun c => τ < |est c - val c|)).card < k) :
    ∃ c ∈ decisionTop S k t, |val star| ≤ |val c| + 2 * (τ + decisionScale A P) := by
  let q := fun c => decisionEstimate A P (est c)
  have hs : 0 < decisionScale A P := by unfold decisionScale; positivity
  have he (c : α) : |q c| = decisionScale A P * ((decisionRound A P (est c)).natAbs : ℝ) := by
    unfold q decisionEstimate
    rw [abs_mul, abs_of_pos hs, ← Int.cast_abs, Int.abs_eq_natAbs]
    simp
  have htop : decisionTop S k t = keepTopK S (fun a => |q a|) k := by
    exact (h.exact le_rfl hs q (fun c _ => he c)).2 k
  rw [htop]
  refine keepTopK_approx_max S q val hk hstar (add_nonneg ht hs.le)
    ((decisionEstimate_err ha (hv star hstar) P _).trans (add_le_add hok le_rfl)) ?_
  refine lt_of_le_of_lt (Finset.card_le_card ?_) hbad
  intro c hc
  obtain ⟨hc, hb⟩ := Finset.mem_filter.mp hc
  refine Finset.mem_filter.mpr ⟨hc, ?_⟩
  exact lt_of_add_lt_add_right (hb.trans_le (decisionEstimate_err ha (hv c hc) P _))

end WUP.FermionicPool
