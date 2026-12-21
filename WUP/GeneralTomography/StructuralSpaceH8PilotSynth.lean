import WUP.GeneralTomography.StructuralSpaceH8PilotBounds
import WUP.GeneralTomography.StructuralSpaceFinitePilot
import WUP.GeneralTomography.StructuralSpaceSlotCache

/-! The pilot reuses a single integer-mass preparation and controlled-gate table. -/
noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations WUP.BlockEncoding WUP.WeakMeasurement SynthesisWork
set_option maxRecDepth 6000
set_option maxHeartbeats 3000000

def finitePilotCacheWork (M q_M p c : ℕ) : ℕ :=
  prepWork p (finitePilotWeights M q_M) + pilotControlCacheWork c

theorem finitePilotCacheWork_le (A : ℕ) :
    ∃ D : ℕ, ∀ {M q_M p c : ℕ} (R : ℝ), 1024 ≤ R → 1 ≤ M → (2:ℝ)^q_M ≤ R →
      1 ≤ p → 1 ≤ c → (p:ℝ) ≤ R^A → (c:ℝ) ≤ R^A →
      (finitePilotCacheWork M q_M p c : ℝ) ≤ R^D := by
  obtain ⟨d,hprep⟩ := prepWork_le_R_pow (A+1)
  obtain ⟨e,hctrl⟩ := finiteCtrlWork_le A
  refine ⟨max d e + 1, ?_⟩
  intro M q_M p c R hR hM hq hp hc hpR hcR
  have h1 : 1 ≤ R := by linarith
  have ha : R ≤ R^(A+1) := le_self_pow₀ h1 (by omega)
  obtain ⟨_,_,_,hl⟩ := finitePilotWeights_spec (q:=q_M) hM
  have hl' : (Nat.log 2 (∑ x, finitePilotWeights M q_M x):ℝ) ≤ (2:ℝ)^q_M := by
    exact_mod_cast hl.trans (Nat.lt_two_pow_self (n:=q_M)).le
  have hpre := hprep (finitePilotWeights M q_M) R hR hp
    (hpR.trans (pow_le_pow_right₀ h1 (by omega))) (hq.trans ha) (hl'.trans (hq.trans ha))
  have hctl := Nat.cast_le (α:=ℝ) |>.mpr (slotControlCache_le hc (le_refl 4))
  rw [Nat.cast_mul,Nat.cast_ofNat] at hctl
  have hd := hpre.trans (pow_le_pow_right₀ h1 (le_max_left d e))
  have he := (hctrl R hR hc hcR).trans (pow_le_pow_right₀ h1 (le_max_right d e))
  rw [finitePilotCacheWork, Nat.cast_add, pow_succ]
  nlinarith only [hd, he, hctl, hR, show 0 ≤ R^max d e by positivity]

theorem pilotCost_synth_bounds (fsk : FiniteSynthSpec) :
    ∃ D : ℕ, ∀ {n K M k_q X a_C q_M q_D I r : ℕ} {W ξ R : ℝ},
    1 ≤ M → 1 ≤ k_q → 2 ^ 12 * M ^ 3 ≤ X → 0 < ξ →
    4096 ≤ R → fsk.constC ≤ R → (M : ℝ) ≤ R → ((2 ^ k_q : ℕ) : ℝ) ≤ R →
    (X : ℝ) ≤ R → 1 / ξ ≤ R → (n : ℝ) ≤ R → (K : ℝ) ≤ R → (a_C : ℝ) ≤ R →
    (2 : ℝ)^q_M ≤ R →
    ((2 * I + 2 * q_M + 2 ^ q_M * 2 ^ q_D * (108 * (q_M + q_D) + 96) : ℕ) : ℝ) ≤ R →
    R ≤ (r:ℝ) → (r:ℝ) ≤ R^2 →
    let p := pilotPrepPrec r
    let c := pilotCtrlPrec r fsk.polyDeg
    let H := 4096 * (1+k_q)
    let G_C := 2 * I + 2 * q_M + 2 * 0 +
      2 ^ q_M * 2 ^ q_D * (108 * (q_M + q_D) + 120 * 0 + 51) +
      2 * (2 ^ q_M * (fsk.gateCount 2 p + 108 * q_M + 12))
    let δ_C := 2 * ((2:ℝ)^q_M * (2:ℝ)^(-(p:ℝ)))
    1 ≤ p ∧ 1 ≤ c ∧ (p:ℝ) ≤ R^D ∧ (c:ℝ) ≤ R^D ∧
    (finitePilotCacheWork M q_M p c : ℝ) ≤ R^D ∧ δ_C ≤ slotCostDelta n K M (2^k_q) X W ((ξ / 2) / 2) ∧
    (G_C : ℝ) ≤ R^D ∧ ∀ L : ℕ, L ≤ G_C →
    let G := (X - 1) * (L * max 15 (ctrlLocalGateCount fsk c) + 108 * a_C +
      139 * counterBits (X - 1) + 36)
    let Q := K*n + pilotAncWidth X a_C
    ((H*G : ℕ) : ℝ) ≤ R^D ∧ ((H*Q : ℕ) : ℝ) ≤ R^D ∧
    (H:ℝ) * (((X - 1 : ℕ) : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(c : ℝ)) +
      (X : ℝ) * ((X - 1 : ℕ) : ℝ) * δ_C) ≤ ξ/2 := by
  obtain ⟨d,h⟩ := pilotCost_precision_bounds fsk
  obtain ⟨e,hwork⟩ := finitePilotCacheWork_le d
  refine ⟨max d e, ?_⟩
  intro n K M k_q X a_C q_M q_D I r W ξ R hM hkq hX hξ hR hf hMR hqR hXR hiR hnR hKR haR hMR2 hI hr hr' p c H G_C δ
  obtain ⟨hp,hc,hpR,hcR,hδ,hG,hL⟩ := h (r:=r) (W:=W) (I:=I) (q_D:=q_D)
    hM hkq hX hξ hR hf hMR hqR hXR hiR hnR hKR haR hMR2 hI hr hr'
  have h1 : 1 ≤ R := by linarith
  have hd := pow_le_pow_right₀ h1 (le_max_left d e)
  have he := pow_le_pow_right₀ h1 (le_max_right d e)
  refine ⟨hp,hc,hpR.trans hd,hcR.trans hd,
    (hwork R (by linarith) hM hMR2 hp hc hpR hcR).trans he,hδ,hG.trans hd,?_⟩
  intro L hl
  obtain ⟨hg,hq,ht⟩ := hL L hl
  exact ⟨hg.trans hd,hq.trans hd,ht⟩

end WUP.GeneralTomography

