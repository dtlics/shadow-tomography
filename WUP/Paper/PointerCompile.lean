import WUP.Paper.PointerCircuit
import WUP.Paper.PointerCount
import WUP.Paper.PointerInstrument
import WUP.Paper.PointerNumeric

/-!
# Clifford+T implementation of the binned pointer

The compiler sees the small register consisting of the count and the pointer.
The N tested copies enter only through reversible count and uncompute.
-/

noncomputable section
namespace WUP.NoisyAverages

open WUP.Foundations WUP.GeneralTomography Matrix
open scoped Matrix.Norms.L2Operator

variable {N r d : ℕ}

abbrev pointerWidth (N r : ℕ) := prepWidth ((N + 2*r)*2)
abbrev pointerBits (N r : ℕ) := prepWidth N + pointerWidth N r

def idealValues (N r : ℕ) (k : QubitVec (prepWidth N)) :=
  pointerState N r (decodeCount N k).val

def finiteValues (N r p : ℕ) (k : QubitVec (prepWidth N))
    (z : Fin (N + 2*r) × Bool) :=
  hat r (decodeCount N k).val ((z.1.val:ℤ) - r) z.2 (finiteEntryBits (pointerBits N r) p + 4)

def pointerUnitary (N r : ℕ) := binaryPrep (binEncoding (N+2*r)) (idealValues N r)

def pointerInput (N r p : ℕ) : FiniteEntryMat (pointerBits N r) (finiteEntryBits (pointerBits N r) p) :=
  prepInput (finiteEntryBits (pointerBits N r) p) (binEncoding (N+2*r)) (finiteValues N r p)

def blankPointer (N r : ℕ) := binEncoding (N+2*r) (.inl none)

def pointerOutput {N r : ℕ} (z : Fin (N + 2*r) × Bool) :=
  binEncoding (N+2*r) (.inl (some z))

theorem idealValues_norm (N : ℕ) (hr : 0 < r) (k : QubitVec (prepWidth N)) :
    ∑ z, (idealValues N r k z)^2 = 1 :=
  pointerState_norm hr (Nat.le_of_lt_succ (decodeCount N k).isLt)

theorem pointerUnitary_mem (N : ℕ) (hr : 0 < r) :
    pointerUnitary N r ∈ Matrix.unitaryGroup (QubitVec (pointerBits N r)) ℂ :=
  binaryPrep_unitary _ _ (idealValues_norm N hr)

/-- Uncomputing the count restores all scratch wires. -/
theorem pointer_attach_support (f : Fin N → Fin d) (x : QubitVec d)
    (y : QubitVec (pointerBits N r + (prepWidth N + d)))
    (hy : attach f (prepWidth N) (pointerWidth N r) (pointerUnitary N r) y
      (packed (0 : QubitVec (prepWidth N)) (blankPointer N r) x) ≠ 0) :
    ∃ u : QubitVec (pointerWidth N r), y = packed (0 : QubitVec (prepWidth N)) u x := by
  refine attach_support f (prepWidth_spec N).1 _ _ ?_ x y hy
  intro k l u h
  obtain ⟨a, rfl⟩ := (binEncoding (N+2*r)).surjective u
  rw [pointerUnitary, blankPointer, binaryPrep_blank]
  rcases a with (_ | a) | t <;> simp [h]

/-- Each conditional amplitude is exactly the coefficient of the binned instrument. -/
theorem pointer_attach_kraus (f : Fin N → Fin d) (z : Fin (N + 2*r) × Bool)
    (T : Matrix (QubitVec d) (QubitVec d) ℂ) :
    Tᴴ * Matrix.of (fun x y =>
      attach f (prepWidth N) (pointerWidth N r) (pointerUnitary N r)
        (packed (0 : QubitVec (prepWidth N)) (pointerOutput (N:=N) (r:=r) z) x)
        (packed (0 : QubitVec (prepWidth N)) (blankPointer N r) y)) * T =
      ∑ k : Fin (N+1), (pointerState N r k.val z : ℂ) • countProjector (fun x => x ∘ f) T k := by
  refine attach_kraus f (prepWidth_spec N).1 _ _ _
    (fun k => (pointerState N r k.val z : ℂ)) ?_ T
  intro k
  rw [pointerUnitary, pointerOutput, blankPointer, binaryPrep_blank]
  simp [idealValues]

def pointerWord (f : Fin N → Fin d) (r p : ℕ) :=
  attachWord f (prepWidth N) (pointerWidth N r)
    (finiteSynth (pointerBits N r) p (pointerInput N r p))

/-- Dimension in the uniform synthesis theorem is polynomial even when the
number of copies is allowed to grow. This bound excludes the test circuits. -/
theorem pointer_compile (f : Fin N → Fin d) (hr : 0 < r) (p : ℕ) (hp : 1 ≤ p) :
    let steps := finiteSynthSteps (pointerBits N r) p (pointerInput N r p)
    (pointerWord f r p).length ≤ steps + 62*N*prepWidth N ∧
    (steps : ℝ) ≤ finiteConstC *
      ((4*(N+1)*((N+2*r)*2+1) : ℕ):ℝ)^finitePolyDeg * (p:ℝ)^finitePolyDeg ∧
    ∃ φ : ℝ, ‖Complex.exp (Complex.I * (φ:ℂ)) • evalCliffordTWord (pointerWord f r p) -
      attach f (prepWidth N) (pointerWidth N r) (pointerUnitary N r)‖ ≤ (2:ℝ)^(-(p:ℝ)) := by
  obtain ⟨hl,hs,φ,hφ⟩ := compilePrep p hp (binEncoding (N+2*r)) (idealValues N r)
    (finiteValues N r p) (idealValues_norm N hr)
    (fun k z => hat_spec hr (decodeCount N k).val _ _ _)
  let body := finiteSynth (pointerBits N r) p (pointerInput N r p)
  refine ⟨(attachWord_length f (prepWidth N) (pointerWidth N r) body).trans (Nat.add_le_add_right hl _), hs.trans ?_,
    φ, (attachWord_error (w:=prepWidth N) (p:=pointerWidth N r) f (prepWidth_spec N).1 body φ (pointerUnitary N r)).trans hφ⟩
  have hdim : (2:ℝ)^(pointerBits N r) ≤ ((4*(N+1)*((N+2*r)*2+1) : ℕ):ℝ) := by
    exact_mod_cast prepDimension_bound N (N+2*r)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdim _) finiteConstC_pos.le)
    (by positivity)


/-- Actual matrix block of the ideal attaching circuit, including both test layers. -/
def circuitBlock (f : Fin N → Fin d) (r : ℕ) (T : Matrix (QubitVec d) (QubitVec d) ℂ)
    (z : Fin (N+2*r) × Bool) :=
  Tᴴ * Matrix.of (fun x y =>
      attach f (prepWidth N) (pointerWidth N r) (pointerUnitary N r)
        (packed (0 : QubitVec (prepWidth N)) (pointerOutput (N:=N) (r:=r) z) x)
        (packed (0 : QubitVec (prepWidth N)) (blankPointer N r) y)) * T

theorem circuitBlock_eq (f : Fin N → Fin d) (r : ℕ)
    (T : Matrix (QubitVec d) (QubitVec d) ℂ) (z : Fin (N+2*r) × Bool) :
    circuitBlock f r T z = pointerOp (countProjector (fun x => x ∘ f) T)
      (fun k => coeff r k.val ((z.1.val:ℤ) - r) z.2) := by
  rw [circuitBlock, pointer_attach_kraus, pointerOp]
  refine Finset.sum_congr rfl fun k _ => ?_
  ext x y
  simp only [pointerState, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]

def circuitStep (f : Fin N → Fin d) (r : ℕ)
    (T ρ : Matrix (QubitVec d) (QubitVec d) ℂ) (i : Fin (N+2*r)) :=
  ∑ q : Bool, circuitBlock f r T (i,q) * ρ * (circuitBlock f r T (i,q))ᴴ

theorem circuitStep_eq (f : Fin N → Fin d) (r : ℕ)
    (T ρ : Matrix (QubitVec d) (QubitVec d) ℂ) (i : Fin (N+2*r)) :
    circuitStep f r T ρ i = discrete r (countProjector (fun x => x ∘ f) T) ρ ((i.val:ℤ)-r) := by
  simp only [circuitStep, circuitBlock_eq, discrete, pointerBranch]

def circuitRecord (f : Fin N → Fin d) (r : ℕ)
    (T : List ℤ → Matrix (QubitVec d) (QubitVec d) ℂ)
    (ρ : Matrix (QubitVec d) (QubitVec d) ℂ) (hist : List ℤ) :
    List (Fin (N+2*r)) → Matrix (QubitVec d) (QubitVec d) ℂ
  | [] => ρ
  | i :: tail => circuitRecord f r T (circuitStep f r (T hist) ρ i)
      (hist ++ [(i.val:ℤ) - r]) tail

/-- The ideal circuit reproduces the whole unnormalized state of the
continuous protocol after every rounded adaptive record. -/
theorem circuitRecord_eq (f : Fin N → Fin d) {w : ℝ}
    (hN : 0 < N) (hw : (N:ℝ)*w = r) (hr : 0 < r)
    (T : List ℤ → Matrix (QubitVec d) (QubitVec d) ℂ)
    (ρ : Matrix (QubitVec d) (QubitVec d) ℂ) (hist : List ℤ) (bins : List (Fin (N+2*r))) :
    circuitRecord f r T ρ hist bins =
      continuousRecord w (fun h => countProjector (fun x => x ∘ f) (T h)) ρ hist
        (bins.map fun i => (i.val:ℤ)-r) := by
  rw [continuousRecord_eq hN hw hr]
  induction bins generalizing ρ hist with
  | nil => rfl
  | cons i tail ih =>
    rw [circuitRecord, List.map_cons, runBins, circuitStep_eq, ih]

abbrev pointerSystem (N r d : ℕ) := QubitVec (pointerBits N r + (prepWidth N + d))

def pointerIdeal (f : Fin N → Fin d) (r : ℕ) :=
  attach f (prepWidth N) (pointerWidth N r) (pointerUnitary N r)

theorem pointerIdeal_mem (f : Fin N → Fin d) (hr : 0 < r) :
    pointerIdeal f r ∈ Matrix.unitaryGroup (pointerSystem N r d) ℂ :=
  attach_unitary (w:=prepWidth N) (p:=pointerWidth N r) f (pointerUnitary_mem N hr)

/-- Uniform over all input states and all continuation POVMs, which may
observe both the displayed bin and the subsequent state of the copies. -/
theorem pointer_compile_tv (f : Fin N → Fin d) (hr : 0 < r) (p : ℕ) (hp : 1 ≤ p)
    {Y : Type} [Fintype Y] (M : POVM Y (pointerSystem N r d))
    (ρ : MState (pointerSystem N r d)) :
    tvDist ((directUnitaryPOVM (evalCliffordTWord (pointerWord f r p))
      (evalCliffordTWord_mem_unitary _) M).measure ρ)
      ((directUnitaryPOVM (pointerIdeal f r) (pointerIdeal_mem f hr) M).measure ρ) ≤
      (2:ℝ)^(-(p:ℝ)) := by
  obtain ⟨φ,hφ⟩ := (pointer_compile f hr p hp).2.2
  exact (directUnitaryPOVM_tvDist_le_opNorm_phase _ _
    (evalCliffordTWord_mem_unitary _) (pointerIdeal_mem f hr) M φ ρ).trans hφ

theorem blankPointer_zero (N r : ℕ) :
    blankPointer N r = (0 : QubitVec (pointerWidth N r)) := by
  unfold blankPointer binEncoding
  exact prepEncoding_blank _

/-- The only outputs of a clean input have the original test bits and
a valid bin and auxiliary qubit. Blank and unused codes have zero weight. -/
theorem pointer_clean_output (f : Fin N → Fin d) (x : QubitVec d)
    (y : pointerSystem N r d)
    (hy : pointerIdeal f r y
      (packed (0 : QubitVec (prepWidth N)) (0 : QubitVec (pointerWidth N r)) x) ≠ 0) :
    ∃ z : Fin (N+2*r) × Bool, y =
      packed (0 : QubitVec (prepWidth N)) (pointerOutput (N:=N) (r:=r) z) x := by
  rw [← blankPointer_zero N r] at hy
  obtain ⟨u, rfl⟩ := pointer_attach_support f x y hy
  obtain ⟨a, rfl⟩ := (binEncoding (N+2*r)).surjective u
  by_cases ha : ∃ z, a = .inl (some z)
  · obtain ⟨z, rfl⟩ := ha
    exact ⟨z, rfl⟩
  exfalso
  apply hy
  have he : ∀ k : QubitVec (prepWidth N),
      pointerUnitary N r (Fin.append k (binEncoding (N+2*r) a))
        (Fin.append k (blankPointer N r)) = (0 : ℂ) := by
    intro k
    rw [pointerUnitary, blankPointer, binaryPrep_blank]
    rcases a with (_ | z) | t
    · rfl
    · exact (ha ⟨z,rfl⟩).elim
    · rfl
  rw [pointerIdeal, attach_clean f (prepWidth_spec N).1 _ _ _ (fun _ => 0) he]
  simp

end WUP.NoisyAverages
