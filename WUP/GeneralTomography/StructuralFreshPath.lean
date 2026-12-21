import WUP.PauliTomography.UniformFeedback
import WUP.PauliTomography.UniformPathCoeff

/-!
# Rational path coefficients for the fresh controller

The rotation and difference templates have three inputs each. Specializing
the coordinate input along with radius and time avoids a bound on the
number of turns. The two dot products are compiled using the quadratic
syntax-size bound for unreduced rational sums.
-/

namespace WUP.GeneralTomography.FreshPredict
open WUP.PauliTomography WUP.InfoGain

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

def stepTemplate := PathCircuit.step (.load 0) (.load 1) (.load 2)
def rotTemplate := PathCircuit.rot (.load 0) (.load 1) (.load 2)

def atomSize := max stepTemplate.size rotTemplate.size
def termSize (g : ℕ) := RatExpr.sumSize (g+1) (2*(atomSize+atomSize)+7)
def coeffSize (g : ℕ) := 10*(termSize g + termSize g)+40

def diffAt (r j i : ℕ) := PathCircuit.close (PathCircuit.inputs r j i) stepTemplate
def rotAt (r j i : ℕ) := PathCircuit.close (PathCircuit.inputs r j i) rotTemplate

/-- Used for positive time indices, when the weight is given by the negative
inner product with the preceding cumulative rotation. -/
def coeff (r g j k : ℕ) : RatExpr :=
  let gram := RatExpr.sumFin fun i : Fin (g+1) => (diffAt r j i.val).mul (diffAt r k i.val)
  let wt := RatExpr.sumFin fun i : Fin (g+1) => (diffAt r j i.val).mul (rotAt r (j-1) i.val)
  gram.neg.divSafe wt.neg

private lemma input_bound {r g : ℕ} (hgr : g ≤ r) (t : Fin (g*(256*r)+1)) (i : Fin (g+1)) :
    ∀ a, PathCircuit.inputs r t.val i.val a ≤ 256+r+g*(256*r) := by
  intro a
  unfold PathCircuit.inputs
  split_ifs <;> omega

lemma diff_valid {r g D w : ℕ} (hgr : g ≤ r) (hw : 256+r+g*(256*r) < 2^w)
    (mem : ℕ → ℕ) (j : Fin (g*(256*r)+1)) (i : Fin (g+1)) :
    RatExpr.Valid mem D w atomSize (diffAt r j.val i.val) (rotpRat r g j i) := by
  unfold diffAt
  refine ⟨PathCircuit.close_rep mem _ (PathCircuit.step_rep _ (.load 0) (.load 1) (.load 2)
    j i rfl rfl rfl), by rw [PathCircuit.close_span]; omega, ?_, ?_⟩
  · have h : stepTemplate.literal ≤ 256 :=
      PathCircuit.step_lit (by decide) (by decide) (by decide)
    exact (PathCircuit.close_lit _ _ (input_bound hgr j i) (h.trans (by omega))).trans_lt hw
  · rw [PathCircuit.close_size]
    exact le_max_left _ _

lemma rot_valid {r g D w : ℕ} (hgr : g ≤ r) (hw : 256+r+g*(256*r) < 2^w)
    (mem : ℕ → ℕ) (j : Fin (g*(256*r)+1)) (i : Fin (g+1)) :
    RatExpr.Valid mem D w atomSize (rotAt r j.val i.val) (rotPRat r g j i) := by
  unfold rotAt
  refine ⟨PathCircuit.close_rep mem _ (PathCircuit.rot_rep _ (.load 0) (.load 1) (.load 2)
    j i rfl rfl rfl), by rw [PathCircuit.close_span]; omega, ?_, ?_⟩
  · have h : rotTemplate.literal ≤ 256 :=
      PathCircuit.rot_lit (by decide) (by decide) (by decide)
    exact (PathCircuit.close_lit _ _ (input_bound hgr j i) (h.trans (by omega))).trans_lt hw
  · rw [PathCircuit.close_size]
    exact le_max_right _ _


theorem coeff_rat_valid {r g D w : ℕ} (hgr : g ≤ r) (hw : 256+r+g*(256*r) < 2^w)
    (mem : ℕ → ℕ) (j k : Fin (g*(256*r)+1)) (hj : 0 < j.val) :
    RatExpr.Valid mem D w (coeffSize g) (coeff r g j.val k.val) (pathCoeffRat r g j k) := by
  have hw0 : 0 < w := by
    by_contra! h
    rw [show w = 0 by omega, pow_zero] at hw
    omega
  let prev : Fin (g*(256*r)+1) := ⟨j.val-1, by omega⟩
  have h1 := RatExpr.valid_sum hw0 (fun i : Fin (g+1) =>
    (diff_valid (D:=D) hgr hw mem j i).mul (diff_valid hgr hw mem k i))
  have h2 := RatExpr.valid_sum hw0 (fun i : Fin (g+1) =>
    (diff_valid (D:=D) hgr hw mem j i).mul (rot_valid hgr hw mem prev i))
  unfold pathCoeffRat pathWeightRat
  rw [dite_eq_right hj.ne']
  exact h1.neg.divSafe h2.neg hw0

theorem coeff_valid {r g D w : ℕ} (hg : 1 ≤ g) (hgr : g ≤ r)
    (hw : 256 + r + g*rotStep r 1 < 2^w) (mem : ℕ → ℕ)
    (j k : Fin (g*rotStep r 1+1)) (hj : 0 < j.val) :
    ∃ z : RatPair, RatExpr.Valid mem D w (coeffSize g) (coeff r g j.val k.val) z ∧
      z.toReal = pathCoeff (rotp r g 1) j k := by
  have h : g * rotStep r 1 = g * (256 * r) := by simp [rotStep]
  rw [h] at hw
  exact ⟨_, coeff_rat_valid hgr hw mem ⟨j.val, by omega⟩ ⟨k.val, by omega⟩ hj,
    pathCoeffRat_toReal hg hgr j k hj⟩

end WUP.GeneralTomography.FreshPredict

