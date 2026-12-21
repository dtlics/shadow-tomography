import WUP.PauliTomography.UniformKernel
import WUP.PauliTomography.UniformPulseInputs

/-! Controller costs for the saved mixture, slot counter and branch replay. -/
namespace WUP.PauliTomography.UniformKernel
open WUP.Foundations WUP.GeneralTomography WUP.FeedbackInfo WUP.WeakMeasurement
variable {n m k b w : ℕ}

def drawCost (d : ℕ) := (8*d+4)*(d+1)+d

theorem draw_cert (d : ℕ) :
    let P := sramUnifDyadicDraw (R := 2) (M_mem := 0) (W := d) d 0 1
    sramMaxCoins P = d ∧ sramWorstBitOps P ≤ drawCost d ∧
    NatExpr.syntaxNodes P ≤ 16 := by
  intro P
  refine ⟨sramUnifDyadicDraw_maxCoins _ _ _, (sramUnifDyadicDraw_worstBitOps _ _ _).trans ?_, ?_⟩
  · unfold drawCost sramWordWidth
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
  · simp [P,NatExpr.syntaxNodes,sramUnifDyadicDraw]

open UniformMixture NatExpr in
theorem mix_syntax (r p : ℕ) :
    syntaxNodes (machine r p) ≤ 64*(256*r+1)+64 := by
  have hb (k : ℕ) : syntaxNodes (build (N := 256*r+1) (W := width r p) r p 0 k) ≤ 64*k+1 := by
    induction k with
    | zero => simp [build,syntaxNodes]
    | succ k ih =>
      rw [build,syntaxNodes]
      unfold emit evaluate
      split_ifs <;> simp only [prepare,divide,SRamProg.seqList,syntaxNodes] <;> omega
  have h := hb (256*r+1)
  simp only [machine,sample,syntaxNodes,sramBinSearchCumTable,sramUnifDyadicDraw,SRamProg.seqList]
  omega

def mixCost (r b : ℕ) := UniformMixture.polyCost r b +
  (8 + (256*r+1)) * UniformMixture.widthBound r b + (64*(256*r+1)+64)

theorem mix_work (C : DetPauliSavedCircuit n m) (p : ℕ)
    (cs : ℕ → Bool) (st : ExtraCoin.MixState C p) :
    sramBitOps (UniformMixture.machine C.rRot p) cs st +
      (8 + (256*C.rRot+1)) * UniformMixture.width C.rRot p +
      NatExpr.syntaxNodes (UniformMixture.machine C.rRot p) ≤ mixCost C.rRot p :=
  Nat.add_le_add (Nat.add_le_add ((sramBitOps_le_worst _ _ _).trans
    (UniformMixture.machine_cert C.hrRot p).2.2.1)
    (Nat.mul_le_mul_left _ (UniformMixture.width_le _ _))) (mix_syntax _ _)

def slotCost (L m k b : ℕ) :=
  ExtraCoin.bitBudget L m k b + L*m*((12+4*k)*ExtraCoin.width k b) + 128*(k+1)

theorem slot_work {L : ℕ} (h : Fin L → Fin m → ExtraCoin.State k b)
    (cs : Fin L → Fin m → ℕ → Bool) :
    let H := ExtraCoin.hash k b
    let S := ExtraCoin.sign k b
    let X := ExtraCoin.source k b
    let Y := ExtraCoin.rawSign k b
    (∑ t, ∑ i, (sramBitOps H (cs t i) (h t i) + sramBitOps S (cs t i) (h t i) +
      sramBitOps X (cs t i) (h t i) + sramBitOps Y (cs t i) (h t i))) +
      L*m*((12+4*k)*ExtraCoin.width k b) +
      (NatExpr.syntaxNodes H + NatExpr.syntaxNodes S + NatExpr.syntaxNodes X + NatExpr.syntaxNodes Y)
      ≤ slotCost L m k b :=
  Nat.add_le_add (Nat.add_le_add_right (ExtraCoin.bitBudget_le h cs) _) (ExtraCoin.syntax_bound _ _)

lemma midpoint_fits (u : Fin (2^b)) (hw : b+2 ≤ w) :
    PulseFits w (midpointRat b u) := by
  refine PulseFits.mono (w := b+2) ?_ hw
  unfold PulseFits midpointRat
  simp only [pow_succ]
  have := u.isLt
  omega

lemma full_fits (hw : b+2 ≤ w) : PulseFits w (RatPair.ofNat 1) :=
  PulseFits.mono (w := 2) (by norm_num [PulseFits,RatPair.ofNat]) (by omega)

lemma lambda_fits {u t : ℕ} (hw : u+t+2 ≤ w) : PulseFits w (pauliTwoLamRat u t) := by
  refine PulseFits.mono (w := u+t+2) ?_ hw
  unfold PulseFits pauliTwoLamRat pauliLamRat RatPair.ofNat RatPair.ofPow2Neg RatPair.mul
  simp only [pow_succ]
  have := Nat.two_pow_pos (u+t)
  omega



/-- Fixed overhead for a dyadic bit source, including two registers and the
instruction sequence. -/
def tapeCost (d : ℕ) := drawCost d + 2*(d+1) + 16

theorem tape_work (d : ℕ) (cs : ℕ → Bool) (s : SRamState 2 0 d) :
    let P := sramUnifDyadicDraw (R := 2) (M_mem := 0) (W := d) d 0 1
    sramBitOps P cs s + 2*sramWordWidth d + NatExpr.syntaxNodes P ≤ tapeCost d := by
  intro P
  exact Nat.add_le_add (Nat.add_le_add ((sramBitOps_le_worst P cs s).trans (draw_cert d).2.1)
    (Nat.mul_le_mul_left 2 (by unfold sramWordWidth; omega))) (draw_cert d).2.2

/-- A full scan of all Pauli labels and the saved rational field array.
Charge for the lambda construction is quadratic in its unreduced width. -/
def inputCost (n m r w : ℕ) :=
  m*(2*n) + (256*r+1)*m*(2*w+1) + 32*(w+1)^2

theorem input_space (C : DetPauliSavedCircuit n m) (w : ℕ) :
    m*(2*n) + C.nMix*m*(2*w+1) ≤ inputCost n m C.rRot w := by
  have h : C.nMix ≤ 256*C.rRot+1 := by unfold DetPauliSavedCircuit.nMix; split <;> omega
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)) _).trans
    (Nat.le_add_right _ _)

/-- Abstract cost formulas parameterized by a bound G for a single pulse.
The replay includes the final Bell transform and a digit scan for each sign. -/
def slotBudget (n m k L r b w G : ℕ) :=
  inputCost n m r w + mixCost r b + slotCost L m k b + L*G

def replayBudget (n m L r t b w G : ℕ) :=
  inputCost n m r w + mixCost r b + tapeCost (2*t) + tapeCost b +
    L*(tapeCost m + 2*m + G) + 32*(n+b+2)^2

def ceilingCost (U G : ℕ) :=
  slotBudget U U U U U U U G + replayBudget U U U U U U U G

theorem ceilingCost_le {n m k L r t b w G H J U : ℕ}
    (hn : n ≤ U) (hm : m ≤ U) (hk : k ≤ U) (hL : L ≤ U)
    (hr : r ≤ U) (ht : t ≤ U) (hb : b ≤ U) (hw : w ≤ U) (hg : G ≤ J) (hh : H ≤ J) :
    slotBudget n m k L r b w G + replayBudget n m L r t b w H ≤ ceilingCost U J := by
  unfold ceilingCost slotBudget replayBudget inputCost mixCost slotCost tapeCost drawCost
    UniformMixture.polyCost UniformMixture.widthBound ExtraCoin.bitBudget ExtraCoin.work ExtraCoin.width
  dsimp only
  gcongr

private def Poly (f : ℕ → ℕ) := ∃ A d : ℕ, ∀ u : ℕ, f u ≤ A*(u+1)^d
namespace Poly
variable {f g : ℕ → ℕ}

private theorem var : Poly (fun x => x) := ⟨1,1,by simp⟩
private theorem const (a : ℕ) : Poly (fun _ => a) := ⟨a,0,by simp⟩

private theorem add (hf : Poly f) (hg : Poly g) : Poly (fun x => f x + g x) := by
  obtain ⟨a,b,h⟩ := hf
  obtain ⟨c,d,k⟩ := hg
  refine ⟨a+c,max b d,fun u => ?_⟩
  rw [add_mul]
  exact Nat.add_le_add ((h u).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega) (le_max_left b d))))
    ((k u).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega) (le_max_right b d))))

private theorem mul (hf : Poly f) (hg : Poly g) : Poly (fun x => f x * g x) := by
  obtain ⟨a,b,h⟩ := hf
  obtain ⟨c,d,k⟩ := hg
  refine ⟨a*c,b+d,fun u => ?_⟩
  rw [pow_add,mul_mul_mul_comm]
  exact Nat.mul_le_mul (h u) (k u)

private theorem pow (d : ℕ) (hf : Poly f) : Poly (fun x => f x ^ d) := by
  obtain ⟨a,b,h⟩ := hf
  refine ⟨a^d,b*d,fun u => ?_⟩
  rw [pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left (h u) d
end Poly

private theorem width_poly : Poly (fun u => ExtraCoin.width u u) :=
  (Poly.add (Poly.add (Poly.mul (Poly.add Poly.var (Poly.const 2)) (Poly.add Poly.var (Poly.const 1))) Poly.var) (Poly.const 8))

private theorem work_poly : Poly (fun u => ExtraCoin.work u u) :=
  (Poly.mul (Poly.add (Poly.add (Poly.add (Poly.mul (Poly.const 4) Poly.var) (Poly.add Poly.var (Poly.const 1))) (Poly.add Poly.var (Poly.const 1))) (Poly.const 4)) (Poly.mul (Poly.const 256) (Poly.pow 2 width_poly)))

private theorem slot_poly : Poly (fun u => slotCost u u u u) :=
  (Poly.add (Poly.add (Poly.mul (Poly.mul Poly.var Poly.var) (Poly.add (Poly.add (Poly.mul (Poly.const 24) (Poly.pow 2 width_poly)) work_poly) (Poly.mul (Poly.const 20) width_poly))) (Poly.mul (Poly.mul Poly.var Poly.var) (Poly.mul (Poly.add (Poly.const 12) (Poly.mul (Poly.const 4) Poly.var)) width_poly))) (Poly.mul (Poly.const 128) (Poly.add Poly.var (Poly.const 1))))

private theorem input_poly : Poly (fun u => inputCost u u u u) :=
  (Poly.add (Poly.add (Poly.mul Poly.var (Poly.mul (Poly.const 2) Poly.var)) (Poly.mul (Poly.mul (Poly.add (Poly.mul (Poly.const 256) Poly.var) (Poly.const 1)) Poly.var) (Poly.add (Poly.mul (Poly.const 2) Poly.var) (Poly.const 1)))) (Poly.mul (Poly.const 32) (Poly.pow 2 (Poly.add Poly.var (Poly.const 1)))))

private theorem mixwidth_poly : Poly (fun u => UniformMixture.widthBound u u) :=
  (Poly.add (Poly.add Poly.var (Poly.const 3)) (Poly.mul (Poly.const 5) (Poly.mul (Poly.const 256) Poly.var)))

private theorem mix_poly : Poly (fun u => mixCost u u) :=
  (Poly.add (Poly.add (Poly.add (Poly.mul (Poly.add (Poly.mul (Poly.const 256) Poly.var) (Poly.const 1)) (Poly.mul (Poly.const 24) (Poly.add (Poly.add (Poly.mul (Poly.const 4) mixwidth_poly) (Poly.mul (Poly.const 16) (Poly.pow 2 mixwidth_poly))) (Poly.add (Poly.add (Poly.mul (Poly.const 256) Poly.var) (Poly.const 1)) mixwidth_poly)))) (Poly.add (Poly.add (Poly.mul (Poly.add (Poly.mul (Poly.const 8) Poly.var) (Poly.const 4)) mixwidth_poly) Poly.var) (Poly.add (Poly.mul (Poly.add (Poly.mul (Poly.const 25) (Poly.mul (Poly.const 256) Poly.var)) (Poly.const 8)) mixwidth_poly) (Poly.mul (Poly.mul (Poly.const 256) Poly.var) (Poly.add (Poly.add (Poly.mul (Poly.const 256) Poly.var) (Poly.const 1)) mixwidth_poly))))) (Poly.mul (Poly.add (Poly.const 8) (Poly.add (Poly.mul (Poly.const 256) Poly.var) (Poly.const 1))) mixwidth_poly)) (Poly.add (Poly.mul (Poly.const 64) (Poly.add (Poly.mul (Poly.const 256) Poly.var) (Poly.const 1))) (Poly.const 64)))

private theorem tape_poly : Poly (fun u => tapeCost u) :=
  (Poly.add (Poly.add (Poly.add (Poly.mul (Poly.add (Poly.mul (Poly.const 8) Poly.var) (Poly.const 4)) (Poly.add Poly.var (Poly.const 1))) Poly.var) (Poly.mul (Poly.const 2) (Poly.add Poly.var (Poly.const 1)))) (Poly.const 16))

private theorem tape2_poly : Poly (fun u => tapeCost (2*u)) :=
  (Poly.add (Poly.add (Poly.add (Poly.mul (Poly.add (Poly.mul (Poly.const 8) (Poly.mul (Poly.const 2) Poly.var)) (Poly.const 4)) (Poly.add (Poly.mul (Poly.const 2) Poly.var) (Poly.const 1))) (Poly.mul (Poly.const 2) Poly.var)) (Poly.mul (Poly.const 2) (Poly.add (Poly.mul (Poly.const 2) Poly.var) (Poly.const 1)))) (Poly.const 16))


theorem ceiling_poly (a d : ℕ) :
    ∃ A e : ℕ, ∀ u : ℕ, ceilingCost u (a*(5*u+1)^d) ≤ A*(u+1)^e := by
  change Poly (fun u => ceilingCost u (a*(5*u+1)^d))
  have hg : Poly (fun u => a*(5*u+1)^d) :=
    Poly.mul (Poly.const a) (Poly.pow d (Poly.add (Poly.mul (Poly.const 5) Poly.var) (Poly.const 1)))
  exact Poly.add
    (Poly.add (Poly.add (Poly.add input_poly mix_poly) slot_poly) (Poly.mul Poly.var hg))
    (Poly.add (Poly.add (Poly.add (Poly.add (Poly.add input_poly mix_poly) tape2_poly) tape_poly)
      (Poly.mul Poly.var (Poly.add (Poly.add tape_poly (Poly.mul (Poly.const 2) Poly.var)) hg)))
      (Poly.mul (Poly.const 32) (Poly.pow 2 (Poly.add (Poly.add Poly.var Poly.var) (Poly.const 2)))))

end WUP.PauliTomography.UniformKernel
