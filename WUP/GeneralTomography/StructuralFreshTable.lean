import WUP.GeneralTomography.StructuralFreshPacked
import WUP.GeneralTomography.StructuralFiniteAcceptance

/-! # Executing acceptance entries on the packed peeling histories -/
noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations WUP.PauliTomography WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator

def acceptanceInit {j M : ℕ} (hist : Fin j → PeelingSigns M) (σ : PeelingSigns M) (W : ℕ) :
    SRamState (64*(j+1)+1) ((j+1)*M+1) W :=
  let all : Fin (j+1) → PeelingSigns M := Fin.snoc hist σ
  let word := packSigns (le_refl ((j+1)*M)) all
  sramInitState _ _ _ fun k =>
    if h : k.val < (j+1)*M then sramWrap W (finWordToBitWord word ⟨k.val,h⟩).toNat
    else sramZero W

lemma acceptanceInit_input {j M W : ℕ} (hist : Fin j → PeelingSigns M) (σ : PeelingSigns M)
    (hw : 1 ≤ W) :
    AccRAM.input hist σ (fun t => ((acceptanceInit hist σ W).readMemNat t).val) := by
  let all : Fin (j+1) → PeelingSigns M := Fin.snoc hist σ
  have h : ∀ (t : Fin (j+1)) (i : Fin M),
      ((acceptanceInit hist σ W).readMemNat (t.val*M+i.val)).val = (all t i).toNat := by
    intro t i
    rw [← signPosition_val]
    have hl := (signPosition t i).isLt
    have ht := Nat.lt_succ_of_lt hl
    simp only [acceptanceInit,SRamState.readMemNat,Nat.succ_pos,↓reduceDIte,sramInitState,
      Nat.mod_eq_of_lt ht,hl,Fin.eta]
    change (sramWrap W (readSigns (le_refl ((j+1)*M))
      (packSigns (le_refl ((j+1)*M)) all) t i).toNat).val = _
    rw [readSigns_packSigns _ all, sramWrap_val_of_lt]
    have ht2 : 1 < 2^W := Nat.one_lt_pow (by omega) (by decide)
    cases all t i <;> simp; omega
  constructor
  · intro t i
    simpa only [all,Fin.snoc_castSucc,Fin.val_castSucc] using h t.castSucc i
  · intro i
    simpa only [all,Fin.snoc_last,Fin.val_last] using h (Fin.last j) i

def acceptanceRun {M j D : ℕ} (k_q l k W : ℕ) (hist : Fin j → PeelingSigns M)
    (σ : PeelingSigns M) (i : Fin M) (y : Fin D) : ℕ :=
  let prog := (finiteAccExpr M k_q j l k i y).store (64*(j+1)) ((j+1)*M+1) W ((j+1)*M)
  ((sramFinalState prog (fun _ => false) (acceptanceInit hist σ W)).readMemNat ((j+1)*M)).val

variable {n M a S k_q : ℕ} {ε : ℝ}
    {C : Fin M → LocalGateCircuitDesc a n S} {O : Fin M → HermitianMat (QubitVec n) ℂ}
    {j : Fin (peelingLevels ε)}
    {s : FreshLevelSampler (ε := ε) unconditionalFiniteSynthSpec C O k_q j.val (peelingLevels ε - 1 - j.val)}

theorem acceptanceRun_eq (hs : IsFiniteSamplerWithZ j s)
    (hM : 1 ≤ M) (hS : 1 ≤ S) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hMeps2 : 2 ≤ (M : ℝ) / ε) (hkq : 1 ≤ k_q) (hkq_le : 2^k_q ≤ max 2 M)
    (hist : Fin j.val → PeelingSigns M) (k : Fin (peelingStages M k_q (peelingLevels ε - 1 - j.val)))
    (σ : PeelingSigns M) :
    let W := finiteAccWidth M j.val ((finiteAccR M n S ε)^2)
    let l := peelingLevels ε - 1 - j.val
    acceptanceRun (D := 2^s.base.q_D) k_q l k.val W hist σ =
      stageAccTable s.base.z (peelingMidAt j.val hist) (peelingDelta M k_q j.val l) k.val σ := by
  intro W l
  funext i y
  have hw : 1 ≤ W := by unfold W finiteAccWidth; omega
  have ht := (hs.stageAccTable_run hM hS hε0 hε1 hMeps2 hkq hkq_le hist k σ i y).2.2
    (acceptanceInit hist σ W) (fun _ => false) (acceptanceInit_input hist σ hw)
    ((j.val+1)*M) (Nat.lt_succ_self _)
  rw [ite_eq_left rfl] at ht
  exact ht

end WUP.GeneralTomography

