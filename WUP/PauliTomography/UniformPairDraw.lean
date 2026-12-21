import WUP.PauliTomography.UniformMixture
import WUP.PauliTomography.UniformPairMixture
import WUP.PauliTomography.UniformPulseInputs

/-! Integer dyadic draws for the paired Bell replay. A labeling equivalence
    allows the same proof for sign vectors and time-grid indices. -/
noncomputable section
namespace WUP.PauliTomography.PairDraw
open WUP.Foundations WUP.WeakMeasurement WUP.GeneralTomography WUP.FeedbackInfo
variable {b w : ℕ}

def blank (R M W : ℕ) : SRamState R M W := sramInitState R M W (fun _ => sramWrap W 0)

def draw {N d : ℕ} (e : Fin (2^d) ≃ Fin N) :=
  probMap e (sramOutDistWith d (sramUnifDyadicDraw d 0 1) (blank 2 0 d)
    (fun t => ⟨(t.regs 0).val % 2^d, Nat.mod_lt _ (Nat.two_pow_pos d)⟩))

theorem draw_eq {N d : ℕ} [Nonempty (Fin N)] (e : Fin (2^d) ≃ Fin N) :
    draw e = unifProb (α := Fin N) := by
  have hn : 2^d = N := by simpa using Fintype.card_congr e
  ext i
  rw [draw, sramUnifDyadicDraw_dist le_rfl (show (0 : Fin 2) ≠ 1 by decide) (blank 2 0 d),
    probMap_apply]
  rw [show Finset.univ.filter (fun x => e x = i) = {e.symm i} by
        ext; simp [Equiv.eq_symm_apply], Finset.sum_singleton]
  change (1 : ℝ) / ((2^d : ℕ) : ℝ) = _
  simp [unifProb, hn]; rfl

def qubitCode (m : ℕ) : QubitVec m ≃ Fin (2^m) :=
  (Equiv.arrowCongr (Equiv.refl (Fin m)) WUP.FeedbackInfo.boolToQubit.symm).trans (bitWordFinEquiv m)

def signLabel (m : ℕ) : Fin (2^m) ≃ Fin (Fintype.card (QubitVec m)) :=
  (qubitCode m).symm.trans (Fintype.equivFin (QubitVec m))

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

lemma midpoint_fits (u : Fin (2^b)) (hw : b+2 ≤ w) :
    PulseFits w (midpointRat b u) := by
  refine PulseFits.mono (w := b+2) ?_ hw
  unfold PulseFits midpointRat
  simp only [pow_succ]
  have := u.isLt
  omega

def tapeCost (d : ℕ) := drawCost d + 2*(d+1) + 16

end WUP.PauliTomography.PairDraw

