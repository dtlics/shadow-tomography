import WUP.Foundations.SKTraceBudget

/-!
# G.1 with the full synthesis trace

The coefficient and degree in the classical bit bound are fixed before precision,
the finite matrix and all compatible exact targets. The construction adds controls
to the entries first. Thus the allowed phase is one phase of the *whole* operator.
-/
namespace WUP.Foundations.SKTrace
open scoped Matrix.Norms.L2Operator
noncomputable section

def controlledRun (c q p : ℕ) (V : FiniteEntryMat q (finiteEntryBits (c+q) p)) :
    Calc (List (CliffordTGate (c+q))) :=
  (tControlledFiniteEntryMat c q (finiteEntryBits (c+q) p) V).bind
    (tFiniteSynthComp (c+q) p)

theorem controlledRun_raw (c q p : ℕ) (V : FiniteEntryMat q (finiteEntryBits (c+q) p)) :
    (controlledRun c q p V).raw.val =
      finiteSynth (c+q) p (controlledFiniteEntryMat c q (finiteEntryBits (c+q) p) V) := by
  simp only [controlledRun, Calc.bind_raw, SynthComp.bind_val,
    tControlledFiniteEntryMat_raw, SynthComp.pure_val, tFiniteSynthComp_raw, finiteSynth]

def controlledCapacity (c q p : ℕ) :=
  kControlled c q * (finiteEntryBits (c+q) p + 1) + capacity (c+q) p + 1

theorem controlledCapacity_ok {c q p : ℕ} {V : FiniteEntryMat q (finiteEntryBits (c+q) p)}
    (hp : 1 ≤ p) (hV : MFit (finiteEntryBits (c+q) p + 2) V) :
    Executed (controlledCapacity c q p) (controlledRun c q p V) := by
  apply Calc.execute
  obtain ⟨ha,hb⟩ := tControlledFiniteEntryMat_bound (c := c) (q := q)
    (b := finiteEntryBits (c+q) p) (V := V) hV
  simp only [controlledRun, Calc.bind_price, tControlledFiniteEntryMat_raw, SynthComp.pure_val]
  exact Nat.add_le_add_right (Nat.add_le_add ha (capacity_le hp hb)) 1

private theorem controlledCapacity_poly (c q : ℕ) :
    ∃ A d : ℕ, ∀ p, controlledCapacity c q p ≤ A * (p+1)^d := by
  let k := kControlled c q
  let q' := c+q
  let K := 8*q' + 33
  let D := volumeDegree q'
  refine ⟨k*K + volumeFactor q' + 1, D+1, ?_⟩
  intro p
  have h₁ : finiteEntryBits (c+q) p + 1 ≤ K * (p+1)^(D+1) := by
    calc
      _ ≤ K * (p+1) := by
        unfold finiteEntryBits K q'
        nlinarith
      _ ≤ _ := Nat.mul_le_mul_left K (by
        convert Nat.pow_le_pow_right (show 0 < p+1 by omega) (show 1 ≤ D+1 by omega) using 1
        simp)
  have h₂ : capacity (c+q) p ≤ volumeFactor q' * (p+1)^(D+1) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_succ D))
  unfold controlledCapacity
  rw [add_mul, add_mul, mul_assoc k, one_mul]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left k h₁) h₂) (Nat.succ_le_of_lt (by positivity))

/-- A fixed word supports all exact inputs consistent with these entries. No
compatibility witness is passed to the algorithm. An arbitrary unbounded integer
matrix is not presumed to have a short input representation. -/
theorem gate_synthesis_traced (c q : ℕ) :
    ∃ A d : ℕ, ∀ p : ℕ, 1 ≤ p →
    ∀ V : FiniteEntryMat q (finiteEntryBits (c+q) p), MFit (finiteEntryBits (c+q) p + 2) V →
    let t := controlledRun c q p V
    let w := t.raw.val
    Executed (controlledCapacity c q p) t ∧
    t.bitWork (controlledCapacity c q p) ≤ A * (p+1)^d ∧
    (realizedStepOfSynthWord w).stepLiveQubits = c+q ∧
    (realizedStepOfSynthWord w).stepGateCount = w.length ∧
    w.length ≤ finiteGateCount (c+q) p ∧
    (finiteGateCount (c+q) p : ℝ) ≤
      finiteConstC * ((2 ^ (c+q) : ℝ)^finitePolyDeg) * (p:ℝ)^finitePolyDeg ∧
    (finiteEntryBits (c+q) p : ℝ) ≤
      finiteConstC * ((2 ^ (c+q) : ℝ)^finitePolyDeg) * (p:ℝ) ∧
    ∀ U : Matrix (Fin q → Qubit) (Fin q → Qubit) ℂ,
      ∀ hU : U ∈ Matrix.unitaryGroup (Fin q → Qubit) ℂ,
      (∀ i j, ‖decodeFiniteMat q (finiteEntryBits (c+q) p) V i j - U i j‖ ≤
        (2:ℝ)^(-(finiteEntryBits (c+q) p:ℝ))) →
      (∃ φ : ℝ, ‖Complex.exp (Complex.I * (φ:ℂ)) • evalCliffordTWord w -
        controlledUnitaryMat c U‖ ≤ (2:ℝ)^(-(p:ℝ))) ∧
      ∀ (Y : Type) [Fintype Y] (M : POVM Y (Fin (c+q) → Qubit))
        (ρ : MState (Fin (c+q) → Qubit)),
        tvDist ((directUnitaryPOVM (evalCliffordTWord w)
          (evalCliffordTWord_mem_unitary w) M).measure ρ)
          ((directUnitaryPOVM (controlledUnitaryMat c U)
            (controlledUnitaryMat_mem_unitary c hU) M).measure ρ) ≤ (2:ℝ)^(-(p:ℝ)) := by
  obtain ⟨A,d,h⟩ := controlledCapacity_poly c q
  refine ⟨8192 * (A+16)^3,d*3,?_⟩
  intro p hp V hV
  have ht := controlledCapacity_ok (c := c) (q := q) (p := p) (V := V) hp hV
  obtain ⟨hg, _, _, _, hgp, he, _, hU⟩ := finiteLemAppSynthesis c q p hp V
  refine ⟨ht, ht.bill.trans (bound_cubic (h p)), realizedStepOfSynthWord_liveQubits _,
    realizedStepOfSynthWord_gateCount _, ?_, hgp, he, ?_⟩
  · rw [controlledRun_raw]
    exact hg
  · rw [controlledRun_raw]
    exact hU

end
end WUP.Foundations.SKTrace
