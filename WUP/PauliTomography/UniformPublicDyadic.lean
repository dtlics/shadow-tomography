import WUP.PauliTomography.UniformPublic

/-! Conversion from the real accuracy specification to dyadic input lengths. -/
namespace WUP.PauliTomography.UniformPublic
noncomputable section
def dy (e : ℕ) := (2:ℝ)^(-(e:ℤ))
def bitsFor (x : ℝ) := Nat.clog 2 (Nat.ceil (1/x))

lemma bitsFor_le_iff {x : ℝ} (hx : 0 < x) (k : ℕ) :
    bitsFor x ≤ k ↔ dy k ≤ x := by
  unfold bitsFor dy
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2), Nat.ceil_le, _root_.zpow_neg,
    zpow_natCast, ← one_div, div_le_iff₀ hx, div_le_iff₀ (by positivity)]
  push_cast
  rw [mul_comm]

lemma dyadic_bounds {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    1 ≤ bitsFor x ∧ x/2 < dy (bitsFor x) ∧ dy (bitsFor x) ≤ x := by
  have hu := (bitsFor_le_iff hx _).mp le_rfl
  have hpos : 1 ≤ bitsFor x := by
    by_contra! h
    rw [show bitsFor x = 0 by omega] at hu
    exact hx1.not_ge (by simpa [dy] using hu)
  have hlo := not_le.mp (mt (bitsFor_le_iff hx (bitsFor x-1)).mpr (by omega))
  have he : dy (bitsFor x) = dy (bitsFor x - 1) / 2 := by
    unfold dy
    rw [show -((bitsFor x:ℕ):ℤ) = -((bitsFor x-1:ℕ):ℤ) + (-1) by omega,
      zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_neg_one, div_eq_mul_inv]
  exact ⟨hpos, by rw [he]; linarith, hu⟩

theorem dyadic_selection {ε δ : ℝ} (he : 0 < ε) (he1 : ε < 1)
    (hd : 0 < δ) (hd1 : δ ≤ 1/3) :
    ∃ E F : ℕ, 1 ≤ E ∧ 2 ≤ F ∧ ε/2 < dy E ∧ dy E ≤ ε ∧ δ/2 < dy F ∧ dy F ≤ δ := by
  obtain ⟨ha,hb,hc⟩ := dyadic_bounds he he1
  obtain ⟨hf,hg,hh⟩ := dyadic_bounds hd (by linarith)
  refine ⟨bitsFor ε,bitsFor δ,ha,?_,hb,hc,hg,hh⟩
  by_contra! h
  rw [show bitsFor δ = 1 by omega] at hh
  norm_num [dy] at hh
  linarith

end
end WUP.PauliTomography.UniformPublic
