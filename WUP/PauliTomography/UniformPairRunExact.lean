import WUP.PauliTomography.UniformPairRun

/-! Exact transfer of the paired public run to the deterministic protocol. -/
noncomputable section
namespace WUP.PauliTomography.UniformPair
open WUP.Foundations WUP.InfoGain WUP.WeakMeasurement WUP.FeedbackInfo UniformPublic
set_option maxHeartbeats 3500000
variable {n M E F : ℕ} {P : Fin M → PauliString n} {m : ℕ → ℕ}

theorem runFromMemory_eq
    (synth : UniformFiniteSynth1) (hM : 2 ≤ M)
    (he : 1 ≤ E) (h0 : 0 < dy E) (h1 : dy E < 1)
    (hr : Ready P E F (Nat.ceil pairLambda) m) :
    runFromMemory synth n M m = detPairRunProto synth hM P (dy E) h0 h1 := by
  let p := UniformPair.ofInput P E F
  have hM' : 2 ≤ p.M := le_max_left 2 _
  let prm := Classical.choice (exists_pairNoCapParams hM' p.d
    (lt_min h0 (by norm_num : (0 : ℝ) < 1 / 2)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
  obtain ⟨ha,hh,hj,hν,hsmall⟩ := Schedule.canonical p he prm
  have hs := schedule_exact p hM' rfl he prm
  simp only [Prod.mk.injEq] at hs
  obtain ⟨hR,hsk,hb,hK,hV,_⟩ := hs
  rw [runFromMemory_rows synth hr]
  change runOnRows synth (labels P) (back P) p.a p.h (16*p.J/2^p.h) p.pairR p.pairSk
    p.pairBits (Schedule.direct p.a p.J) (Schedule.shots p.a p.J)
    (if p.M ≤ (2^p.a)^2 then 1 else 0) = _
  simp only [← hsmall]
  rw [← hK, ← hb, ← hV, ← hR, ← hsk, ha, hν, hh, hj]
  dsimp only [runOnRows,detPairRunProto,e4Run]
  by_cases h : (p.M : ℝ) ≤ prm.a⁻¹^2
  · erw [ite_eq_left h, ite_eq_left rfl, dite_eq_left h]; rfl
  · erw [ite_eq_right h, ite_eq_right (by decide : (0:ℕ) ≠ 1), dite_eq_right h]
    have hae : 3 ≤ prm.aExp := by rw [← ha]; change 3 ≤ E+2; omega
    erw [dite_eq_left (And.intro hae (show 0 < pauliV prm.a prm.J from le_max_left 1 _))]
    have hD : pairPulseD prm.a p.m (pauliStartStrength ((2^prm.hExp)^2) p.m prm.a) 1 =
        pairPulseD ((2:ℝ)^(-(prm.aExp:ℤ))) p.m
          (pauliStartStrength ((2^prm.hExp)^2) p.m ((2:ℝ)^(-(prm.aExp:ℤ)))) 1 := by
      rw [prm.ha_eq]
    rw [hD]
    rfl

/-- Execution from the packed list alone, simultaneously deriving the run and
median repetition count from the same SRAM output. -/
theorem compiled_run (synth : UniformFiniteSynth1) (hM : 2 ≤ M)
    (P : Fin M → PauliString n) (E F : ℕ) (he : 1 ≤ E)
    (h0 : 0 < dy E) (h1 : dy E < 1) (cs : ℕ → Bool) :
    let Λ := Nat.ceil pairLambda
    let st := final P E F Λ cs
    let prm := Classical.choice (exists_pairNoCapParams
      (show 2 ≤ max 2 (labelSet P).card from le_max_left _ _) ((pauliCommMatrix P).rank/2)
      (lt_min h0 (by norm_num : (0 : ℝ) < 1 / 2)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
    runFromMemory synth n M st =
      detPairRunProto synth hM P (dy E) h0 h1 ∧
    repeatFromMemory n M st =
      2 * (((1 + Nat.ceil (Real.logb 2 (1 / dy F))) / prm.J) / 2 + 1) + 1 ∧
    sramMaxCoins (compiled n M E F Λ) = 0 ∧
    NatExpr.syntaxNodes (compiled n M E F Λ) ≤ 7*work n M E F Λ + 1 ∧
    sramWorstBitOps (compiled n M E F Λ) ≤ work n M E F Λ *
      (40 * (sramAddrWidth (cells n M) + bits n M E F Λ + 1)^2) := by
  intro Λ st prm
  have h := compiled_spec P E F Λ cs
  exact ⟨runFromMemory_eq synth hM he h0 h1 h.1,repeatFromMemory_eq h.1 prm,h.2⟩

end WUP.PauliTomography.UniformPair
end

