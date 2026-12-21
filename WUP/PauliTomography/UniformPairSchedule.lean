import WUP.PauliTomography.UniformPublicRun
import WUP.PauliTomography.StructuralE4Run

import WUP.PauliTomography.UniformPairDefs

namespace WUP.PauliTomography
noncomputable section
namespace UniformPair
open Schedule UniformPublic WUP.Foundations WUP.InfoGain WUP.FeedbackInfo WUP.WeakMeasurement
set_option maxHeartbeats 2000000

def ofInput {n M : ℕ} (P : Fin M → PauliString n) (E F : ℕ) :=
  params P E F (Nat.ceil pairLambda)

private theorem pulse_eq (p : Public) :
    pairPulseD ((2:ℝ)^(-(p.a:ℤ))) p.m ((2:ℝ)^(-(p.t:ℤ))) 1 = (p.pairD:ℝ) := by
  unfold pairPulseD pairVerifFieldBound
  rw [steps_eq]
  unfold Public.pairD Public.pairVerif Public.pairMax Public.s Public.m
  rw [Nat.cast_max, _root_.zpow_neg (2:ℝ) (p.t:ℤ), zpow_natCast]
  push_cast
  congr 1 <;> simp only [div_eq_mul_inv, inv_inv] <;> ring

private theorem coin_eq (p : Public) :
    (p.s:ℝ) + (p.m:ℝ)*(max 1 (Nat.ceil (1 / ((2:ℝ)^(-(p.t:ℤ))))) : ℝ) +
      pairVerifFieldBound ((2:ℝ)^(-(p.a:ℤ))) p.m ((2:ℝ)^(-(p.t:ℤ))) 1 + (p.m:ℝ)/2 =
        (p.pairCoin:ℝ) := by
  have he : (2:ℝ)^(p.t) = ((2^p.t:ℕ):ℝ) := by push_cast; rfl
  unfold pairVerifFieldBound
  rw [steps_eq, _root_.zpow_neg (2:ℝ) (p.t:ℤ), zpow_natCast, one_div, inv_inv, he,
    Nat.ceil_natCast, max_eq_right (show (1:ℝ) ≤ ((2^p.t:ℕ):ℝ) by
      exact_mod_cast (Nat.one_le_pow p.t 2 (by decide)))]
  unfold Public.pairCoin Public.pairVerif Public.s Public.m
  push_cast
  simp only [div_eq_mul_inv, inv_inv]
  ring

theorem pairB_eq (a : ℕ) :
    pairB ((2:ℝ)^(-(a:ℤ))) = batch (Nat.ceil pairLambda) a := by
  unfold pairB batch
  rw [steps_eq]

theorem schedule_exact (p : Public) (hm : 2 ≤ p.M) (hp : p.Λ = Nat.ceil pairLambda)
    (he : 1 ≤ p.εExp)
    (prm : PairNoCapParams p.M p.d (min ((2:ℝ)^(-(p.εExp:ℤ))) (1/2))) :
    let T := 16 * prm.J / prm.ν
    let t := pauliStartStrength ((2 ^ prm.hExp) ^ 2) p.m prm.a
    let C : ℕ := max 1 (T * (18 * pairN prm.a * (2 ^ prm.hExp)^3))
    let B : ℝ := (pauliS prm.a : ℝ) + (p.m:ℝ) * (max 1 (Nat.ceil (1/t)) : ℝ) +
      pairVerifFieldBound prm.a p.m t 1 + (p.m:ℝ)/2
    let α := (2:ℝ)^(-(8*(prm.J:ℤ))) / (2*(C:ℝ))
    let D := pairPulseD prm.a p.m t 1
    let r := e4Trotter D α
    let sk := e4SynthBits r p.m α
    let b := max 1 (Nat.ceil (Real.logb 2 (2*(C:ℝ)*(B+1)*(2:ℝ)^(8*prm.J))))
    let K := max 1 (Nat.ceil (40*(prm.J:ℝ)/prm.a^2))
    (r,sk,b,K,pauliV prm.a prm.J,C) =
      (p.pairR,p.pairSk,p.pairBits,direct p.a p.J,shots p.a p.J,p.pairC) := by
  obtain ⟨ha,hh,hj,hn,_⟩ := canonical p he prm
  have h₁ : prm.a = (2:ℝ)^(-(p.a:ℤ)) := by rw [ha, prm.ha_eq]
  have h₂ : pairN prm.a = p.s * batch p.Λ p.a := by
    rw [pairN, h₁, pairB_eq, steps_eq, hp]; rfl
  have h₃ : max 1 (16*prm.J/prm.ν * (18*pairN prm.a * (2^prm.hExp)^3)) = p.pairC := by
    rw [h₂, ← hh, ← hj, ← hn]; rfl
  have h₄ : pauliStartStrength ((2^prm.hExp)^2) p.m prm.a = (2:ℝ)^(-(p.t:ℤ)) := by
    rw [h₁, ← hh]
    exact strength_eq (m:=p.m) (by unfold Public.m; omega) p.h p.a
  have hinv : ((2:ℝ)^(-(8*(p.J:ℤ))) / (2*(p.pairC:ℝ)))⁻¹ = (p.pairA:ℝ) := by
    simpa [inverseStep, Public.pairA] using invStep_eq p.pairC 1 p.J
  dsimp only
  rw [h₃, h₄, h₁, ← hj, steps_eq, pulse_eq, direct_eq, shots_eq]
  rw [show steps p.a = p.s from rfl, coin_eq]
  unfold e4Trotter
  rw [trotter_eq _ hinv]
  unfold e4SynthBits
  rw [div_eq_mul_inv, hinv]
  have hsk := ceil_logb (2*(p.pairR*(6*p.m))*p.pairA)
  have hb := ceil_logb (2*p.pairC*(p.pairCoin+1)*2^(8*p.J))
  push_cast at hsk hb ⊢
  rw [show trotter p.pairD p.pairA = p.pairR from rfl, hsk, hb]
  rfl

end UniformPair
end
end WUP.PauliTomography
