import WUP.GeneralTomography.CliffordTGadgets

noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations

/-- The synthesis constant is fixed once for the gate library. All varying
arguments of the pilot budget are natural numbers. -/
def spacePilotRadius (fsk : FiniteSynthSpec) (M q X den n K a qM I : ℕ) : ℕ :=
  (max (2^200) (max (⌈fsk.constC⌉₊) (max (M) (max (q) (max (X) (max (den) (max (n) (max (K) (max (a) (max (2^qM) (I)))))))))))

lemma spacePilotRadius_bounds {fsk : FiniteSynthSpec} {M q X den n K a qM I : ℕ}
    {ξ R : ℝ} (hξ : 0 < ξ) (hden : ξ/2 = 1/(den:ℝ)) (hR : (2:ℝ)^200 ≤ R)
    (hf : fsk.constC ≤ R) (hM : (M:ℝ) ≤ R) (hq : (q:ℝ) ≤ R) (hX : (X:ℝ) ≤ R)
    (hi : 1/ξ ≤ R) (hn : (n:ℝ) ≤ R) (hK : (K:ℝ) ≤ R) (ha : (a:ℝ) ≤ R)
    (hm : (2:ℝ)^qM ≤ R) (hI : (I:ℝ) ≤ R) :
    let r : ℝ := spacePilotRadius fsk M q X den n K a qM I
    4096 ≤ r ∧ fsk.constC ≤ r ∧ (M:ℝ) ≤ r ∧ (q:ℝ) ≤ r ∧ (X:ℝ) ≤ r ∧
    1/(ξ/2) ≤ r ∧ (n:ℝ) ≤ r ∧ (K:ℝ) ≤ r ∧ (a:ℝ) ≤ r ∧ (2:ℝ)^qM ≤ r ∧
    (I:ℝ) ≤ r ∧ r ≤ R^2 := by
  intro r
  have h2 : 2 ≤ R := by linarith only [hR]
  have hr2 : R ≤ R^2 := by nlinarith only [h2]
  have hd : 1/(ξ/2) = (den:ℝ) := by rw [hden]; simp
  have hdR : (den:ℝ) ≤ R^2 := by
    rw [← hd, show 1/(ξ/2) = 2 * (1/ξ) by ring, sq]
    exact mul_le_mul h2 hi (by positivity) (by linarith only [h2])
  have hc : (⌈fsk.constC⌉₊:ℝ) ≤ R^2 := by
    have h := Nat.ceil_lt_add_one fsk.constC_pos.le
    nlinarith only [h,hf,h2]
  unfold r spacePilotRadius
  simp only [Nat.cast_max, Nat.cast_pow, Nat.cast_ofNat, hd]
  refine ⟨(show (4096:ℝ) ≤ 2^200 by norm_num).trans (le_max_left _ _),
    (Nat.le_ceil _).trans (le_trans (le_max_left _ _) (le_max_right _ _)), ?_⟩
  simp only [max_le_iff, le_max_iff]
  exact ⟨
    Or.inr (Or.inr (Or.inl le_rfl)),
    Or.inr (Or.inr (Or.inr (Or.inl le_rfl))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl le_rfl)))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl le_rfl))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl le_rfl)))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl le_rfl))))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl le_rfl)))))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl le_rfl))))))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (le_rfl)))))))))),
    hR.trans hr2,hc,hM.trans hr2,hq.trans hr2,hX.trans hr2,hdR,
    hn.trans hr2,hK.trans hr2,ha.trans hr2,hm.trans hr2,hI.trans hr2⟩

end WUP.GeneralTomography
