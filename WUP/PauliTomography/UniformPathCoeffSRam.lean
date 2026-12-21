import WUP.PauliTomography.UniformPathCoeff
import WUP.PauliTomography.UniformRatCompiler

/-! A single deterministic register program per turn count. Memory words zero,
    one and two supply the radius and the time indices, respectively. -/
namespace WUP.PauliTomography
open WUP.Foundations
set_option maxHeartbeats 1800000

namespace PathCircuit

private theorem rot_span {r j i : NatExpr} (hr : r.span ≤ 3)
    (hj : j.span ≤ 3) (hi : i.span ≤ 3) : (rot r j i).span ≤ 3 := by
  simp [rot, block, radius, fraction, residue, arc1, arc2, chooseRat,
    RatExpr.span, RatExpr.ofNat, RatExpr.ofInt, RatExpr.mux, RatExpr.add,
    IntExpr.span, IntExpr.const, IntExpr.mux, IntExpr.ofNat, IntExpr.scale, IntExpr.mul,
    IntExpr.sub, IntExpr.add, IntExpr.negate, IntExpr.natAbs, IntExpr.lt,
    NatExpr.span, hr, hj, hi]

private theorem choose_span {c : NatExpr} {x y : RatExpr} (hc : c.span ≤ 3)
    (hx : x.span ≤ 3) (hy : y.span ≤ 3) : (chooseRat c x y).span ≤ 3 := by
  simp only [chooseRat, RatExpr.mux, IntExpr.mux, NatExpr.span, RatExpr.span,
    IntExpr.span, max_le_iff] at *
  exact ⟨⟨⟨⟨hc,hx.1.1⟩, hy.1.1⟩, ⟨⟨hc,hx.1.2⟩,hy.1.2⟩⟩,⟨⟨hc,hx.2⟩,hy.2⟩⟩

private theorem step_span {r j i : NatExpr} (hr : r.span ≤ 3)
    (hj : j.span ≤ 3) (hi : i.span ≤ 3) :
    (step r j i).span ≤ 3 :=
  choose_span (by simp [NatExpr.span, hj]) (rot_span hr hj hi)
    ((RatExpr.span_add_le _ _).trans (max_le (rot_span hr hj hi) ((RatExpr.span_neg_le _).trans
      (rot_span hr (by simp [NatExpr.span, hj]) hi))))

private theorem sum_span {n : ℕ} (f : Fin n → RatExpr) (hf : ∀ i, (f i).span ≤ 3) :
    (sum f).span ≤ 3 := by
  induction n with
  | zero => exact (by decide : (RatExpr.ofNat (.const 0)).span ≤ 3)
  | succ n ih =>
    rw [sum]
    exact (RatExpr.span_add_le _ _).trans (max_le (ih _ (fun i => hf i.castSucc)) (hf (Fin.last n)))

theorem template_span (g : ℕ) : (template g).span ≤ 3 := by
  have h1 : (NatExpr.load 0).span ≤ 3 := by decide
  have h2 : (NatExpr.load 1).span ≤ 3 := by decide
  have h3 : (NatExpr.load 2).span ≤ 3 := by decide
  have hc (i : Fin (g+1)) : (NatExpr.const i.val).span ≤ 3 := by simp [NatExpr.span]
  unfold template coeff
  refine (RatExpr.span_divSafe_le _ _).trans (max_le ((RatExpr.span_neg_le _).trans ?_) ?_)
  · unfold gram
    refine sum_span _ (fun i => (RatExpr.span_mul_le _ _).trans
      (max_le (step_span h1 h2 (hc i)) (step_span h1 h3 (hc i))))
  · unfold weight
    refine choose_span (by decide) (by decide) ((RatExpr.span_neg_le _).trans ?_)
    refine sum_span _ (fun i => (RatExpr.span_mul_le _ _).trans
      (max_le (step_span h1 h2 (hc i)) (rot_span h1 (by decide) (hc i))))

end PathCircuit
open PathCircuit

def pathCoeffInputBits (r : ℕ) : ℕ := Nat.clog 2 (512*r+257) + 1
def pathCoeffWidth (r : ℕ) : ℕ := pathCoeffInputBits r * pathCoeffSize + 1

theorem pathCoeffInput_fits (r : ℕ) :
    512*r+256 < 2 ^ pathCoeffInputBits r := by
  exact (show 512*r+256 < 512*r+257 by omega).trans_le
    ((Nat.le_pow_clog (by decide : 1 < 2) _).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))

theorem pathCoeffExpr_peak (mem : ℕ → ℕ) (r g : ℕ)
    (j k : Fin (g*(256*r)+1)) (hg : g ≤ 2) :
    (pathCoeffExpr r g j k).peak mem < 2^pathCoeffWidth r := by
  have h := (pathCoeffExpr r g j k).peak_lt (mem := mem)
    (show 0 < pathCoeffInputBits r from Nat.succ_pos _)
    ((pathCoeffExpr_literal r g j k hg).trans_lt (pathCoeffInput_fits r))
    (by rw [pathCoeffExpr_span]; intros; omega)
  exact h.trans_le (Nat.pow_le_pow_right (by decide)
    (le_trans (Nat.mul_le_mul_left _ (pathCoeffExpr_size r g j k hg)) (Nat.le_succ _)))

theorem pathCoeffTemplate_size (g : ℕ) (hg : g ≤ 2) : (template g).size ≤ pathCoeffSize := by
  have h := pathCoeffExpr_size 0 g ⟨0,by simp⟩ ⟨0,by simp⟩ hg
  rw [pathCoeffExpr, close_size] at h
  exact h

def pathCoeffProgram (g R M W : ℕ) := (template g).compile R M W

theorem pathCoeffProgram_cost (g R M W : ℕ) (hg : g ≤ 2) :
    sramMaxCoins (pathCoeffProgram g R M W) = 0 ∧
    sramWorstBitOps (pathCoeffProgram g R M W) ≤ pathCoeffSize * NatExpr.unitCost M W ∧
    NatExpr.syntaxNodes (pathCoeffProgram g R M W) ≤ 7 * pathCoeffSize + 2 := by
  obtain ⟨hc,hw,hs⟩ := (template g).compile_resources R M W
  have h := pathCoeffTemplate_size g hg
  exact ⟨hc, hw.trans (Nat.mul_le_mul_right _ h),
    hs.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) 2)⟩

theorem pathCoeffProgram_runs {r g R M W : ℕ} (j k : Fin (g*(256*r)+1))
    (hg : g ≤ 2) (hR : pathCoeffSize ≤ R) (hW : pathCoeffWidth r ≤ W)
    (cs : ℕ → Bool) (st : SRamState (R+1) M W)
    (hr : (st.readMemNat 0).val = r)
    (hj : (st.readMemNat 1).val = j.val)
    (hk : (st.readMemNat 2).val = k.val) :
    RatExpr.Holds (pathCoeffRat r g j k) st (execSRam (pathCoeffProgram g R M W) cs st).1 := by
  have hb := pathCoeffInput_fits r
  have hsize := pathCoeffTemplate_size g hg
  have hspan := template_span g
  have hg' : g*(256*r) ≤ 2*(256*r) := Nat.mul_le_mul_right _ hg
  have hww : 1 ≤ W := (Nat.succ_pos _).trans_le hW
  have hmax : 2 ≤ W := by
    have hpos : 0 < pathCoeffSize :=
      lt_of_lt_of_le ((template g).den.size_pos.trans_le (Nat.le_add_left _ _)) hsize
    have hw' : 0 < pathCoeffInputBits r * pathCoeffSize := Nat.mul_pos (Nat.succ_pos _) hpos
    unfold pathCoeffWidth at hW
    omega
  refine (template g).compile_bounded (inputs r j.val k.val) cs st ?_
    (hsize.trans hR) hww ?_ ?_ (coeff_rep _ (.load 0) (.load 1) (.load 2) j k rfl rfl rfl)
  · intro i hi
    have h : i ≤ 2 := by omega
    interval_cases i
    · exact hr
    · exact hj
    · exact hk
  · exact hspan.trans_lt ((show 3 < 2^2 by decide).trans_le (Nat.pow_le_pow_right (by decide) hmax))
  · have h := (template g).peak_lt (mem := inputs r j.val k.val)
      (show 0 < pathCoeffInputBits r from Nat.succ_pos _)
      ((template_lit g hg).trans_lt (by omega))
      (by intro i _; unfold inputs; split_ifs <;> omega)
    exact h.trans_le (Nat.pow_le_pow_right (by decide)
      ((Nat.mul_le_mul_left _ hsize).trans ((Nat.le_succ _).trans hW)))

end WUP.PauliTomography

