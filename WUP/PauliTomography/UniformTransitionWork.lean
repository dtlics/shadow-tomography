import WUP.PauliTomography.UniformTransitionExec
import WUP.PauliTomography.UniformPairPolyBase

/-! Polynomial envelopes for one transition. U bounds the counts and widths
at the input. The pulse kernel receives unreduced coefficients at the larger
width childWidth U. -/

namespace WUP.PauliTomography.UniformKernel
open WUP.Foundations WUP.InfoGain UniformPath UniformPair
set_option maxHeartbeats 3000000

def Mfield (U : ℕ) := 6 + (1*(256*U)+1)*(2*(capacity U U*(U+U)))
def Kfield (U : ℕ) := 4*predSize U 1 0 0 (capacity U U) (U+U)+103
def Bfield (U : ℕ) := bits U 0 (capacity U U) (U+U) (U+U+U)
def childWidth (U : ℕ) := 4*U+8+RatExpr.width (Mfield U) (Bfield U) (Kfield U)

theorem childWidth_ge (U : ℕ) : 4*U+8 ≤ childWidth U := Nat.le_add_right _ _

theorem childWidth_poly : Poly childWidth := by
  change Poly (fun u => childWidth u)
  unfold childWidth RatExpr.width Mfield Bfield Kfield bits predSize readingSize
    pathPredSize RatExpr.sumSize capacity
  pair_poly

variable {U n m G a u d : ℕ}

lemma field_envelope {r B t₀ t v : ℕ} (hr : r ≤ U) (hb : B ≤ U)
    (hv : v ≤ U) (hu : u ≤ U) (ho : 4^t₀ ≤ U) (ht : 4^t ≤ U) :
    fieldCells r B t₀ t ≤ Mfield U ∧ fieldBits r B t₀ t v u U ≤ Bfield U ∧
    fieldSize r B t₀ t ≤ Kfield U := by
  have hc : capacity r B ≤ capacity U U := by unfold capacity; gcongr
  have hl : depth t₀ t ≤ U+U := Nat.add_le_add ho ht
  refine ⟨?_,?_,?_⟩
  · unfold fieldCells address stride Mfield
    gcongr
  · unfold fieldBits Bfield bits
    gcongr
  · unfold fieldSize Kfield predSize readingSize pathPredSize RatExpr.sumSize
    gcongr

theorem value_fits (db : DetSavedGroupBundle n m G) (p z : Fin m → RatPair)
    (pref : Prefix a u db d) (i : Fin m) (j : Fin (1*(256*pauliR (Dy a))+1)) (hle : j.val ≤ d)
    (hr : pauliR (Dy a) ≤ U) (hb : pauliB (Dy a) ≤ U) (hv : db.tExp ≤ U) (hu : u ≤ U)
    (ho : 4^old db i ≤ U) (ht : 4^newSlots db u ≤ U)
    (hp : PulseFits U (p i)) (hz : PulseFits U (z i)) :
    PulseFits (childWidth U) (value a u db p z pref i j.val) := by
  rw [Schedule.radius_eq a] at hr
  rw [Schedule.integerBatch a] at hb
  obtain ⟨hM,hw,hK⟩ := field_envelope hr hb hv hu ho ht
  apply (field_exec db p z pref i j hle hp hz).2.1.mono
  refine le_trans ?_ (Nat.le_add_left _ _)
  unfold RatExpr.width
  exact Nat.add_le_add (Nat.add_le_add_left hM _) (Nat.mul_le_mul hw hK)

/-- Includes input staging, register and memory bits, syntax and worst-case bit operations. -/
def arithBudget (M b K : ℕ) :=
  let W := RatExpr.width M b K
  (2*M+K+1)*W + (7*K+2) + K*(40*(M+W+2)^2)

def fieldBudget (U : ℕ) := arithBudget (Mfield U) (Bfield U) (Kfield U)
def bellBudget (U : ℕ) := arithBudget (bellCells U U) (bellBits U U) (bellSize U U)

theorem arithBudget_mono {M b K M' b' K' : ℕ} (hM : M ≤ M') (hb : b ≤ b') (hK : K ≤ K') :
    arithBudget M b K ≤ arithBudget M' b' K' := by
  dsimp only [arithBudget, RatExpr.width]
  gcongr

theorem arithBudget_poly {f g h : ℕ → ℕ} (hf : Poly f) (hg : Poly g) (hh : Poly h) :
    Poly (fun U => arithBudget (f U) (g U) (h U)) := by
  dsimp only [arithBudget,RatExpr.width]
  pair_poly

theorem fieldBudget_poly : Poly fieldBudget := by
  apply arithBudget_poly (f := Mfield) (g := Bfield) (h := Kfield)
  · change Poly fun u => Mfield u
    unfold Mfield capacity
    pair_poly
  · change Poly fun u => Bfield u
    unfold Bfield bits capacity
    pair_poly
  · change Poly fun u => Kfield u
    unfold Kfield predSize readingSize pathPredSize RatExpr.sumSize capacity
    pair_poly

theorem bellBudget_poly : Poly bellBudget := by
  apply arithBudget_poly (f := fun U => bellCells U U) (g := fun U => bellBits U U)
    (h := fun U => bellSize U U)
  · unfold bellCells; pair_poly
  · unfold bellBits; pair_poly
  · unfold bellSize rowTallySize; pair_poly

def ownWork (U : ℕ) :=
  (1+256*U)*U*fieldBudget U + 256*U*U*fieldBudget U + 2*U*bellBudget U

def children (U : ℕ) := (1+256*U)*(256*U*U+U)*(U+U*U+1)+U

/-- A child call may be a group readout, a physical slot train, a sign and
offset extraction, or a fresh comparison. -/
def transitionCost (U child : ℕ) := ownWork U + children U * child

theorem transitionCost_poly {f : ℕ → ℕ} (hc : Poly f) :
    Poly (fun U => transitionCost U (f U)) := by
  have h₁ : Poly (fun U => (1+256*U)*U) := by pair_poly
  have h₂ : Poly (fun U => 256*U*U) := by pair_poly
  have h₃ : Poly (fun U => 2*U) := by pair_poly
  have h₄ : Poly children := by
    change Poly fun U => children U
    unfold children
    pair_poly
  exact (((h₁.mul fieldBudget_poly).add (h₂.mul fieldBudget_poly)).add
    (h₃.mul bellBudget_poly)).add (h₄.mul hc)

end WUP.PauliTomography.UniformKernel

