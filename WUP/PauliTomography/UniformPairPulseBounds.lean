import WUP.PauliTomography.UniformPairPulse
import WUP.PauliTomography.UniformPulseWord
import WUP.PauliTomography.UniformPairPolyBase

/-! Work of one paired shot, including generation of the actual finite
    rotations, the cumulative draw and all Bell replay coins. -/
noncomputable section
namespace WUP.PauliTomography.UniformPair
open WUP.Foundations WUP.GeneralTomography WUP.WeakMeasurement
variable {n m U R p b : ℕ}

def trainMixWork (r b : ℕ) :=
  let code := UniformMixture.machine r b
  sramWorstBitOps code + (8+(256*r+1))*UniformMixture.width r b + NatExpr.syntaxNodes code

def verifMixWork (r b : ℕ) :=
  let code := UniformPairMixture.machine r b
  sramWorstBitOps code + (8+(256*r+1))*UniformPairMixture.width r b + NatExpr.syntaxNodes code

def drawWork (d : ℕ) :=
  let code := sramUnifDyadicDraw (R := 2) (M_mem := 0) (W := d) d 0 1
  sramWorstBitOps code + 2*sramWordWidth d + NatExpr.syntaxNodes code

lemma trainMixWork_le {r : ℕ} (hr : 1 ≤ r) (b : ℕ) :
    trainMixWork r b ≤ PairDraw.mixCost r b :=
  Nat.add_le_add (Nat.add_le_add (UniformMixture.polyCost_bound hr b)
    (Nat.mul_le_mul_left _ (UniformMixture.width_le _ _))) (PairDraw.mix_syntax r b)

lemma verifMixWork_le {r : ℕ} (hr : 2 ≤ r) (b : ℕ) :
    verifMixWork r b ≤ PairDraw.mixCost r b :=
  Nat.add_le_add (Nat.add_le_add (UniformPairMixture.polyCost_bound hr b)
    (Nat.mul_le_mul_left _ (UniformPairMixture.width_le _ _))) (UniformPairMixture.mix_syntax r b)

lemma drawWork_le (d : ℕ) : drawWork d ≤ PairDraw.tapeCost d :=
  Nat.add_le_add (Nat.add_le_add (PairDraw.draw_cert d).2.1
    (Nat.mul_le_mul_left 2 (by unfold sramWordWidth; omega))) (PairDraw.draw_cert d).2.2

/-- Scan the label array, saved fields and signed triples, then prepare the
    fixed dyadic scales. The last term covers the Bell transform and packing. -/
def scan (n m l w : ℕ) :=
  m*(2*n) + l*(m+1)*(3*w+3) + 64*(8*w+17)^2 + 32*(n+m+w+2)^2

def prep (U : ℕ) :=
  scan U U (256*U+1) U + PairDraw.mixCost U U +
    (PairDraw.tapeCost U + PairDraw.tapeCost U)

def wordBudget (U : ℕ) := pulseWordBudget (2*U+U) (6*U) U U (8*U+16)

def pulseBudget (U : ℕ) := prep U + wordBudget U

theorem wordBudget_poly : Poly wordBudget := by
  have h : Poly (fun t => pulseWordBudget t t t t t) := pulseWordBudget_poly
  have h' : Poly (fun u => 8*u+16) := by pair_poly
  apply (h.comp h').mono
  intro u
  unfold wordBudget
  exact pulseWordBudget_mono (by omega) (by omega) (by omega) (by omega) le_rfl

set_option maxHeartbeats 1500000 in
theorem pulseBudget_poly : Poly pulseBudget := by
  refine Poly.add (f := prep) ?_ wordBudget_poly
  unfold prep scan PairDraw.mixCost PairDraw.tapeCost PairDraw.drawCost
    UniformMixture.polyCost UniformMixture.widthBound
  dsimp only
  pair_poly

private theorem prep_le {l r x y : ℕ} (hn : n ≤ U) (hm : m ≤ U)
    (hl : l ≤ 256*U+1) (hr : r ≤ U) (hb : b ≤ U)
    (hx : x ≤ PairDraw.mixCost r b)
    (hy : y ≤ PairDraw.tapeCost m + PairDraw.tapeCost b) :
    scan n m l U + x + y ≤ prep U := by
  apply le_trans (Nat.add_le_add (Nat.add_le_add_left hx _) hy)
  unfold prep scan PairDraw.mixCost PairDraw.tapeCost PairDraw.drawCost
    UniformMixture.polyCost UniformMixture.widthBound
  dsimp only
  gcongr

private theorem scan_le (hn : n ≤ U) (hm : m ≤ U) : scan n m 1 U ≤ prep U := by
  simpa only [Nat.add_zero] using prep_le (l := 1) (r := 0) (b := 0) (x := 0) (y := 0)
    hn hm (by omega) (by omega) (by omega) (Nat.zero_le _) (Nat.zero_le _)

def trainPOVMWork (P : Fin m → PauliString n) (u : ℕ) (c : Fin m → RatPair)
    (R p w : ℕ) := scan n m 1 w + PulseTerm.pulseWork (trainTerms P u c) R p

theorem trainWordWork_le (P : Fin m → PauliString n) (u : ℕ) (c : Fin m → RatPair)
    (hn : n ≤ U) (hm : m ≤ U) (hu : u ≤ U) (hR : 1 ≤ R) (hRU : R ≤ U)
    (hp : 1 ≤ p) (hpU : p ≤ U) (hc : ∀ i, PulseFits U (c i)) :
    PulseTerm.pulseWork (trainTerms P u c) R p ≤ wordBudget U :=
  (PulseTerm.pulseWork_le (trainTerms P u c) R p hR hp (trainSmall hu hc)).trans
    (pulseWordBudget_mono (by omega) (by omega) hRU hpU le_rfl)

theorem trainPOVMWork_le (P : Fin m → PauliString n) (u : ℕ) (c : Fin m → RatPair)
    (hn : n ≤ U) (hm : m ≤ U) (hu : u ≤ U) (hR : 1 ≤ R) (hRU : R ≤ U)
    (hp : 1 ≤ p) (hpU : p ≤ U) (hc : ∀ i, PulseFits U (c i)) :
    trainPOVMWork P u c R p U ≤ pulseBudget U :=
  Nat.add_le_add (scan_le hn hm) (trainWordWork_le P u c hn hm hu hR hRU hp hpU hc)

def trainReadoutWork (C : DetPairTrainCircuit n m) (R p b w : ℕ) (j : Fin C.L_mix) :=
  scan n m C.L_mix w + trainMixWork C.rRot b +
    PulseTerm.pulseWork (trainTerms C.P_pos C.uExp (C.cHat j)) R p

theorem trainReadoutWork_le (C : DetPairTrainCircuit n m)
    (hn : n ≤ U) (hm : m ≤ U) (hu : C.uExp ≤ U) (hr : C.rRot ≤ U)
    (hR : 1 ≤ R) (hRU : R ≤ U) (hp : 1 ≤ p) (hpU : p ≤ U)
    (hb : b ≤ U) (hc : ∀ j i, PulseFits U (C.cHat j i)) (j : Fin C.L_mix) :
    trainReadoutWork C R p b U j ≤ pulseBudget U := by
  have hl : C.L_mix ≤ 256*U+1 := by unfold DetPairTrainCircuit.L_mix; omega
  refine Nat.add_le_add ?_ (trainWordWork_le _ _ _ hn hm hu hR hRU hp hpU (hc j))
  simpa only [Nat.add_zero] using prep_le (y := 0) hn hm hl hr hb
    (trainMixWork_le C.hrRot b) (Nat.zero_le _)

def verifPOVMWork (P : Fin m → PauliString n) (u : ℕ) (c : Fin m → RatPair)
    (R p w : ℕ) := scan n m 1 w + PulseTerm.pulseWork (verifTerms P u c) R p

theorem verifWordWork_le (P : Fin m → PauliString n) (u : ℕ) (c : Fin m → RatPair)
    (hn : n ≤ U) (hm : m ≤ U) (hu : u ≤ U) (hR : 1 ≤ R) (hRU : R ≤ U)
    (hp : 1 ≤ p) (hpU : p ≤ U) (hc : ∀ i, PulseFits U (c i)) :
    PulseTerm.pulseWork (verifTerms P u c) R p ≤ wordBudget U :=
  (PulseTerm.pulseWork_le (verifTerms P u c) R p hR hp (verifSmall hu hc)).trans
    (pulseWordBudget_mono (by omega) (by omega) hRU hpU le_rfl)

theorem verifPOVMWork_le (P : Fin m → PauliString n) (u : ℕ) (c : Fin m → RatPair)
    (hn : n ≤ U) (hm : m ≤ U) (hu : u ≤ U) (hR : 1 ≤ R) (hRU : R ≤ U)
    (hp : 1 ≤ p) (hpU : p ≤ U) (hc : ∀ i, PulseFits U (c i)) :
    verifPOVMWork P u c R p U ≤ pulseBudget U :=
  Nat.add_le_add (scan_le hn hm) (verifWordWork_le P u c hn hm hu hR hRU hp hpU hc)

def verifReadoutWork (C : DetPairVerifCircuit n m) (R p b w : ℕ) (j : Fin C.L_mix) :=
  scan n m C.L_mix w + verifMixWork C.rRot b +
    PulseTerm.pulseWork (verifTerms C.P_pos C.uExp (C.cF j)) R p

theorem verifReadoutWork_le (C : DetPairVerifCircuit n m)
    (hn : n ≤ U) (hm : m ≤ U) (hu : C.uExp ≤ U) (hr : C.rRot ≤ U)
    (hR : 1 ≤ R) (hRU : R ≤ U) (hp : 1 ≤ p) (hpU : p ≤ U)
    (hb : b ≤ U) (hc : ∀ j i, PulseFits U (C.cF j i)) (j : Fin C.L_mix) :
    verifReadoutWork C R p b U j ≤ pulseBudget U := by
  have hl : C.L_mix ≤ 256*U+1 := by unfold DetPairVerifCircuit.L_mix; split <;> omega
  refine Nat.add_le_add ?_ (verifWordWork_le _ _ _ hn hm hu hR hRU hp hpU (hc j))
  simpa only [Nat.add_zero] using prep_le (y := 0) hn hm hl hr hb
    (verifMixWork_le C.hrRot b) (Nat.zero_le _)


def bellCompareWork (C : DetPairVerifCircuit n m) (R p b w : ℕ) (j : Fin C.L_mix)
    (z : Fin (2^m)) (q : Fin (2^b)) :=
  scan n m C.L_mix w + verifMixWork C.rRot b + (drawWork m + drawWork b) +
    detBranchWordWork C.P_pos (C.cF j) (RatPair.ofPow2Neg C.uExp)
      ((PairDraw.qubitCode m).symm z) (midpointRat b q) R p

theorem bellCompareWork_le (C : DetPairVerifCircuit n m)
    (hn : n ≤ U) (hm : m ≤ U) (hu : C.uExp ≤ U) (hr : C.rRot ≤ U)
    (hR : 1 ≤ R) (hRU : R ≤ U) (hp : 1 ≤ p) (hpU : p ≤ U)
    (hb : b ≤ U) (hc : ∀ j i, PulseFits U (C.cF j i)) (j : Fin C.L_mix)
    (z : Fin (2^m)) (q : Fin (2^b)) : bellCompareWork C R p b U j z q ≤ pulseBudget U := by
  have hl : C.L_mix ≤ 256*U+1 := by unfold DetPairVerifCircuit.L_mix; split <;> omega
  refine Nat.add_le_add (prep_le hn hm hl hr hb (verifMixWork_le C.hrRot b)
    (Nat.add_le_add (drawWork_le m) (drawWork_le b))) ?_
  have h := detBranchWordWork_le C.P_pos (C.cF j) (RatPair.ofPow2Neg C.uExp)
    ((PairDraw.qubitCode m).symm z) (midpointRat b q) R p hR hp
    (w := 8*U+16) (fun i => (hc j i).mono (by omega)) ((scale_fits hu).mono (by omega))
    (PairDraw.midpoint_fits q (by omega))
  exact h.trans (pulseWordBudget_mono (by omega) (by omega) hRU hpU le_rfl)

end WUP.PauliTomography.UniformPair

