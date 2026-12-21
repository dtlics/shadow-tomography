import WUP.Paper.PointerNorm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Noisy averages on a reused batch

For a fixed bin, matching the Gram matrices of the pointer amplitudes
suffices to match the entire unnormalized output state. The cross terms
between distinct counts are retained. We use a matrix-valued interval
integral and allow the next family of count projectors to depend on the
whole prefix of bin labels. The zero-probability case needs no division.
-/

noncomputable section

namespace WUP.NoisyAverages

open Finset MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise ComplexOrder

variable {ι : Type} [Fintype ι] {N : ℕ}

/-- The coherent sum over counts for one pointer amplitude. -/
def pointerOp (P : Fin (N+1) → Matrix ι ι ℂ) (u : Fin (N+1) → ℝ) : Matrix ι ι ℂ :=
  ∑ k, u k • P k

/-- The unnormalized state for one Kraus operator. -/
def pointerBranch (P : Fin (N+1) → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ)
    (u : Fin (N+1) → ℝ) : Matrix ι ι ℂ :=
  pointerOp P u * ρ * (pointerOp P u)ᴴ

theorem pointerBranch_expand (P : Fin (N+1) → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ)
    (u : Fin (N+1) → ℝ) :
    pointerBranch P ρ u =
      ∑ k, ∑ l, (u k * u l) • (P k * ρ * (P l)ᴴ) := by
  rw [pointerBranch, pointerOp, Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]

/-- A real two-coordinate Gram representation gives the exact bin instrument.
This holds for all matrices, hence also for arbitrary density matrices and
families of count projectors. -/
theorem instrument_of_gram (P : Fin (N+1) → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ)
    (f : Fin (N+1) → ℝ → ℝ) (c : Fin (N+1) → Bool → ℝ)
    (a b : ℝ) (hf : ∀ k, Continuous (f k))
    (hgram : ∀ k l, (∫ x in a..b, f k x * f l x) = ∑ q, c k q * c l q) :
    (∫ x in a..b, pointerBranch P ρ (fun k => f k x)) =
      ∑ q, pointerBranch P ρ (fun k => c k q) := by
  have hterm (k l : Fin (N+1)) :
      Continuous (fun x => (f k x * f l x) • (P k * ρ * (P l)ᴴ)) :=
    ((hf k).mul (hf l)).smul continuous_const
  have hrow (k : Fin (N+1)) :
      Continuous (fun x => ∑ l, (f k x * f l x) • (P k * ρ * (P l)ᴴ)) :=
    continuous_finsetSum _ fun l _ => hterm k l
  simp_rw [pointerBranch_expand]
  rw [intervalIntegral.integral_finsetSum fun k _ => (hrow k).intervalIntegrable a b,
    Finset.sum_comm (f := fun q k =>
      ∑ l, (c k q * c l q) • (P k * ρ * (P l)ᴴ))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_finsetSum fun l _ => (hterm k l).intervalIntegrable a b,
    Finset.sum_comm (f := fun q l => (c k q * c l q) • (P k * ρ * (P l)ᴴ))]
  simp_rw [intervalIntegral.integral_smul_const, hgram, Finset.sum_smul]

/-- The history is in chronological order. Each bin acts on the state left
by the preceding observations, using the query picked for that history. -/
def runBins (step : (Fin (N+1) → Matrix ι ι ℂ) → Matrix ι ι ℂ → ℤ → Matrix ι ι ℂ)
    (P : List ℤ → Fin (N+1) → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) (hist : List ℤ) :
    List ℤ → Matrix ι ι ℂ
  | [] => ρ
  | b :: bins => runBins step P (step (P hist) ρ b) (hist ++ [b]) bins

section Completeness

variable (P : Fin (N+1) → Matrix ι ι ℂ)
    (horth : ∀ k l, k ≠ l → (P k)ᴴ * P l = 0)

include horth in
theorem pointerOp_gram (u : Fin (N+1) → ℝ) :
    (pointerOp P u)ᴴ * pointerOp P u = ∑ k, (u k)^2 • ((P k)ᴴ * P k) := by
  rw [pointerOp, Matrix.conjTranspose_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_sum]
  simp only [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _) fun l _ h =>
    by rw [horth k l (Ne.symm h), smul_zero], sq]

variable [DecidableEq ι] (hres : ∑ k, (P k)ᴴ * P k = 1)

include horth hres in
/-- Orthogonal count sectors and a normalized pointer in each sector
give the Kraus completeness relation. -/
theorem pointerOp_complete {B : Type} [Fintype B] (c : Fin (N+1) → B → Bool → ℝ)
    (hnorm : ∀ k, ∑ i, ∑ q, (c k i q)^2 = 1) :
    (∑ i, ∑ q, (pointerOp P (fun k => c k i q))ᴴ * pointerOp P (fun k => c k i q)) = 1 := by
  simp_rw [pointerOp_gram P horth]
  have hrow (i : B) :
      (∑ q, ∑ k, (c k i q)^2 • ((P k)ᴴ * P k)) =
        ∑ k, (∑ q, (c k i q)^2) • ((P k)ᴴ * P k) := by
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_smul]
  simp_rw [hrow]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, hnorm, one_smul, hres]

include horth hres in
theorem pointerBranch_trace {B : Type} [Fintype B] (c : Fin (N+1) → B → Bool → ℝ)
    (hnorm : ∀ k, ∑ i, ∑ q, (c k i q)^2 = 1) (ρ : Matrix ι ι ℂ) :
    (∑ i, ∑ q, (pointerBranch P ρ (fun k => c k i q)).trace) = ρ.trace := by
  simp only [pointerBranch]
  have he (U : Matrix ι ι ℂ) : (U * ρ * Uᴴ).trace = (Uᴴ * U * ρ).trace :=
    Matrix.trace_mul_cycle _ _ _
  simp_rw [he, ← Matrix.trace_sum, ← Matrix.sum_mul]
  rw [pointerOp_complete P horth hres c hnorm, Matrix.one_mul]

end Completeness

/-- Integration over one bin in the coordinate x = N y. -/
def integrated (r : ℕ) (P : Fin (N+1) → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) (b : ℤ) :
    Matrix ι ι ℂ :=
  ∫ x in (b : ℝ)..((b : ℝ) + 1), pointerBranch P ρ (fun k => pointer r k.val x)

/-- Reading the bin while tracing out the two-dimensional register. -/
def discrete (r : ℕ) (P : Fin (N+1) → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) (b : ℤ) :
    Matrix ι ι ℂ :=
  ∑ q : Bool, pointerBranch P ρ (fun k => coeff r k.val b q)

variable {r : ℕ}

theorem integrated_eq_discrete (hr : 0 < r) (P : Fin (N+1) → Matrix ι ι ℂ)
    (ρ : Matrix ι ι ℂ) (b : ℤ) :
    integrated r P ρ b = discrete r P ρ b :=
  instrument_of_gram P ρ (fun k => pointer r k.val) (fun k => coeff r k.val b)
    b (b + 1 : ℝ) (fun k => continuous_pointer hr k.val)
    (fun k l => bin_inner hr k.val l.val b)

theorem discrete_posSemidef (r : ℕ) (P : Fin (N+1) → Matrix ι ι ℂ)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (b : ℤ) :
    (discrete r P ρ b).PosSemidef := by
  unfold discrete pointerBranch
  exact Matrix.posSemidef_sum _ fun _ _ => hρ.mul_mul_conjTranspose_same _

/-- The branch states coincide on every adaptive record, including
records of probability zero. The input state is never reset. -/
theorem adaptive_eq (hr : 0 < r) (P : List ℤ → Fin (N+1) → Matrix ι ι ℂ)
    (ρ : Matrix ι ι ℂ) (hist bins : List ℤ) :
    runBins (integrated r) P ρ hist bins = runBins (discrete r) P ρ hist bins := by
  induction bins generalizing ρ hist with
  | nil => rfl
  | cons b bins ih =>
    rw [runBins, runBins, integrated_eq_discrete hr, ih]

/-- Applying the Born rule gives equality of the weights of every
finite event of rounded records. -/
theorem adaptive_event_eq (hr : 0 < r) (P : List ℤ → Fin (N+1) → Matrix ι ι ℂ)
    (ρ : Matrix ι ι ℂ) (E : Finset (List ℤ)) :
    (∑ bins ∈ E, (runBins (integrated r) P ρ [] bins).trace.re) =
      ∑ bins ∈ E, (runBins (discrete r) P ρ [] bins).trace.re := by
  simp_rw [adaptive_eq hr]

/-- The instrument in the paper's original readout units. -/
def waveInstrument (w : ℝ) (P : Fin (N+1) → Matrix ι ι ℂ)
    (ρ : Matrix ι ι ℂ) (b : ℤ) : Matrix ι ι ℂ :=
  ∫ y in (b : ℝ) / N..((b : ℝ) + 1) / N,
    pointerBranch P ρ (fun k => wavefunction N w k.val y)

private theorem continuous_wave {w : ℝ} (hN : 0 < N) (hw : (N : ℝ) * w = r)
    (hr : 0 < r) (k : ℕ) : Continuous (wavefunction N w k) := by
  have he : wavefunction N w k = fun y => Real.sqrt N * pointer r k (N * y) :=
    funext (wavefunction_eq hN hw _)
  rw [he]
  exact continuous_const.mul
    ((continuous_pointer hr k).comp (continuous_const.mul continuous_id))

theorem waveInstrument_eq_discrete {w : ℝ} (hN : 0 < N) (hw : (N : ℝ) * w = r)
    (hr : 0 < r) (P : Fin (N+1) → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) (b : ℤ) :
    waveInstrument w P ρ b = discrete r P ρ b := by
  apply instrument_of_gram P ρ (fun k => wavefunction N w k.val)
    (fun k => coeff r k.val b) ((b : ℝ) / N) (((b : ℝ) + 1) / N)
  · exact fun k => continuous_wave hN hw hr k.val
  · exact fun k l => wavefunction_inner hN hw hr k.val l.val b

/-- Exact reproduction of the rounded continuous protocol under an
arbitrary policy on bin histories. -/
theorem wave_adaptive_eq {w : ℝ} (hN : 0 < N) (hw : (N : ℝ) * w = r)
    (hr : 0 < r) (P : List ℤ → Fin (N+1) → Matrix ι ι ℂ)
    (ρ : Matrix ι ι ℂ) (hist bins : List ℤ) :
    runBins (waveInstrument w) P ρ hist bins = runBins (discrete r) P ρ hist bins := by
  have hstep : waveInstrument (ι := ι) (N := N) w = discrete r :=
    funext fun A => funext fun σ => funext (waveInstrument_eq_discrete hN hw hr A σ)
  rw [hstep]

/-- Continuation on a fixed record is linear in the incoming state. -/
private theorem runBins_linear (r : ℕ) (P : List ℤ → Fin (N+1) → Matrix ι ι ℂ)
    (hist bins : List ℤ) :
    ∃ L : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ, ∀ ρ, L ρ = runBins (discrete r) P ρ hist bins := by
  induction bins generalizing hist with
  | nil => exact ⟨ContinuousLinearMap.id ℝ _, fun _ => rfl⟩
  | cons b bins ih =>
    obtain ⟨L, hL⟩ := ih (hist ++ [b])
    let T : Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ :=
      { toFun := fun ρ => discrete r (P hist) ρ b
        map_add' := by
          intro A B
          simp only [discrete, pointerBranch, Matrix.mul_add, Matrix.add_mul, sum_add_distrib]
        map_smul' := by
          intro c A
          simp only [discrete, pointerBranch, Matrix.mul_smul, Matrix.smul_mul,
            Finset.smul_sum, RingHom.id_apply] }
    exact ⟨L.comp (LinearMap.toContinuousLinearMap T), fun ρ => hL (T ρ)⟩

/-- Keep the exact readout when updating the state. Only the query
choice sees the rounded prefix. The nested integrals marginalize
these exact readouts after the remaining queries have acted. -/
def continuousRecord (w : ℝ) (P : List ℤ → Fin (N+1) → Matrix ι ι ℂ)
    (ρ : Matrix ι ι ℂ) (hist : List ℤ) : List ℤ → Matrix ι ι ℂ
  | [] => ρ
  | b :: bins => ∫ y in (b : ℝ) / N..((b : ℝ) + 1) / N,
      continuousRecord w P
        (pointerBranch (P hist) ρ (fun k => wavefunction N w k.val y)) (hist ++ [b]) bins

/-- Integrating each fine-grained trajectory over its entire record
of bins gives the same state as the adaptive finite circuit. -/
theorem continuousRecord_eq {w : ℝ} (hN : 0 < N) (hw : (N : ℝ) * w = r)
    (hr : 0 < r) (P : List ℤ → Fin (N+1) → Matrix ι ι ℂ)
    (ρ : Matrix ι ι ℂ) (hist bins : List ℤ) :
    continuousRecord w P ρ hist bins = runBins (discrete r) P ρ hist bins := by
  induction bins generalizing ρ hist with
  | nil => rfl
  | cons b bins ih =>
    obtain ⟨L, hL⟩ := runBins_linear r P (hist ++ [b]) bins
    have hc : Continuous
        (fun y => pointerBranch (P hist) ρ (fun k => wavefunction N w k.val y)) := by
      simp_rw [pointerBranch_expand]
      exact continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun l _ =>
        ((continuous_wave hN hw hr k.val).mul (continuous_wave hN hw hr l.val)).smul
          continuous_const
    rw [continuousRecord, runBins]
    simp_rw [ih, ← hL]
    exact (L.intervalIntegral_comp_comm
      (hc.intervalIntegrable (μ := volume) ((b : ℝ) / N) (((b : ℝ) + 1) / N))).trans
        (congrArg L (waveInstrument_eq_discrete hN hw hr (P hist) ρ b))

theorem discrete_outside (hr : 0 < r) (P : Fin (N+1) → Matrix ι ι ℂ)
    (ρ : Matrix ι ι ℂ) {b : ℤ} (hb : b < -(r : ℤ) ∨ (N : ℤ) + r ≤ b) :
    discrete r P ρ b = 0 := by
  have hc (k : Fin (N+1)) (q : Bool) : coeff r k.val b q = 0 :=
    coeff_outside hr (Nat.le_of_lt_succ k.isLt) hb q
  simp [discrete, pointerBranch, pointerOp, hc]

/-- The finite list of bins captures the full trace. -/
theorem discrete_trace [DecidableEq ι] (hr : 0 < r) (P : Fin (N+1) → Matrix ι ι ℂ)
    (horth : ∀ k l, k ≠ l → (P k)ᴴ * P l = 0)
    (hres : ∑ k, (P k)ᴴ * P k = 1) (ρ : Matrix ι ι ℂ) :
    (∑ i : Fin (N + 2*r), (discrete r P ρ ((i.val : ℤ) - r)).trace) = ρ.trace := by
  simp only [discrete, Matrix.trace_sum]
  exact pointerBranch_trace P horth hres
    (fun k (i : Fin (N + 2*r)) => coeff r k.val ((i.val : ℤ) - r))
    (fun k => coeff_norm hr (Nat.le_of_lt_succ k.isLt)) ρ

/-- Decode a sequence of finite register values as bin labels. -/
def recordLabels (N r : ℕ) {m : ℕ} (xs : Fin m → Fin (N + 2*r)) : List ℤ :=
  List.ofFn fun j => ((xs j).val : ℤ) - r

/-- For any number of adaptive queries, the finite record weights sum to
the input trace. Each query may use a different resolution of the identity. -/
theorem adaptive_trace [DecidableEq ι] (hr : 0 < r)
    (P : List ℤ → Fin (N+1) → Matrix ι ι ℂ)
    (horth : ∀ h k l, k ≠ l → (P h k)ᴴ * P h l = 0)
    (hres : ∀ h, ∑ k, (P h k)ᴴ * P h k = 1) (ρ : Matrix ι ι ℂ)
    (hist : List ℤ) (m : ℕ) :
    (∑ xs : Fin m → Fin (N + 2*r),
      (runBins (discrete r) P ρ hist (recordLabels N r xs)).trace) = ρ.trace := by
  induction m generalizing ρ hist with
  | zero => simp [recordLabels, runBins]
  | succ m ih =>
    let e := Fin.consEquiv (fun _ : Fin (m+1) => Fin (N + 2*r))
    have he (i : Fin (N + 2*r)) (xs : Fin m → Fin (N + 2*r)) :
        recordLabels N r (e (i, xs)) = ((i.val : ℤ) - r) :: recordLabels N r xs := by
      simp [e, Fin.consEquiv, recordLabels, List.ofFn_succ]
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    simp_rw [he, runBins, ih]
    exact discrete_trace hr (P hist) (horth hist) (hres hist) ρ

end WUP.NoisyAverages
