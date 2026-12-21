import WUP.FermionicPool.Table3GroupInit
import WUP.FermionicPool.Table3CDFInteger
import WUP.FermionicPool.Table3CDFBits

/-! # Computing objective CDF tables and loading them into group RAM

The finite inputs use the same term order as the shot sampler. A common
positive scale cancels, so it need never be represented in the circuit. -/
namespace WUP.FermionicPool.CDFObjective
open WUP.Foundations
set_option maxHeartbeats 1000000

variable {D w n k : ℕ}

def maskWords (keep : BitWord D) (v : Fin D → BitWord w) :=
  BitComp.mapFin D fun j => wordMux w (keep j) (v j) (zeroWord w)

theorem maskWords_steps (keep : BitWord D) (v : Fin D → BitWord w) :
    (maskWords keep v).steps = D * w := by
  simp [maskWords, BitComp.mapFin_steps_eq, wordMux_steps]

theorem maskWords_val (keep : BitWord D) (v : Fin D → BitWord w) (j : Fin D) :
    wordToNat ((maskWords keep v).val j) = if keep j then wordToNat (v j) else 0 := by
  rw [maskWords, BitComp.mapFin_val, wordMux_val]
  split <;> simp [wordToNat_zeroWord]

def weights (keep : BitWord D) (v : Fin D → BitWord w) (p : ℕ) :
    BitComp (Fin D → BitWord (p+1)) :=
  (maskWords keep v).bind fun u => CDFBits.weights u p

theorem weights_steps (keep : BitWord D) (v : Fin D → BitWord w) (p : ℕ) :
    (weights keep v p).steps ≤ D * w + CDFBits.cost D w p := by
  rw [weights, BitComp.bind_steps, maskWords_steps]
  exact Nat.add_le_add_left (CDFBits.weights_steps _ _) _

def decode (v : Fin D → BitWord w) : Fin D → ℕ := fun j => wordToNat (v j)

theorem decode_weights (keep : BitWord D) (v : Fin D → BitWord w) (p : ℕ)
    (u : Fin D → ℕ) (hu : decode (maskWords keep v).val = u) (h : 0 < ∑ j, u j) :
    decode (weights keep v p).val = CDFInteger.weight u p := by
  subst u
  funext j
  exact CDFBits.weights_val _ p h j

variable (H : FermionicObjective n) (i : Fin (2*n)) (hi : 0 < H.commonWeight i)
    (v : H.ι → BitWord w)

def Scaled : Prop := ∃ d : ℝ, 0 < d ∧ ∀ a, |H.coeff a| = (wordToNat (v a) : ℝ) / d

noncomputable def ordered : Fin (Fintype.card H.ι) → BitWord w :=
  fun j => v ((Fintype.equivFin H.ι).symm j)

noncomputable def membership : BitWord (Fintype.card H.ι) :=
  fun j => decide (i ∈ H.supp ((Fintype.equivFin H.ι).symm j))

include hi in
theorem index_exact (hv : Scaled H v) (p : ℕ) :
    decode (weights (membership H i) (ordered H v) p).val =
      roundCumProbWeightNat (ProbDistribution.congr (Fintype.equivFin H.ι)
        (H.indexTermDist i hi)) p := by
  let a := fun j => wordToNat (v j)
  refine (decode_weights _ _ p (CDFInteger.indexVector H i a) ?_
    (CDFInteger.indexVector_pos H i hi a hv)).trans
      (funext (CDFInteger.indexWeight_eq H i hi a hv p))
  funext j
  simp only [decode, maskWords_val, membership, ordered, decide_eq_true_eq,
    CDFInteger.indexVector, a]

theorem objective_exact (hlam : 0 < H.lambdaH) (hv : Scaled H v) (p : ℕ) :
    decode (weights (fun _ => true) (ordered H v) p).val =
      roundCumProbWeightNat (ProbDistribution.congr (Fintype.equivFin H.ι)
        (objectiveTermDist H hlam)) p := by
  let a := fun j => wordToNat (v j)
  refine (decode_weights _ _ p (CDFInteger.objectiveVector H a) ?_
    (CDFInteger.objectiveVector_pos H hlam a hv)).trans
      (funext (CDFInteger.objectiveWeight_eq H hlam a hv p))
  funext j
  simp [decode, maskWords_val, ordered, CDFInteger.objectiveVector, a]

/-- Finite circuit consuming coefficient words, membership bits, support sets,
signs, pivot masks and the adaptive group. -/
def assemble (idx : Fin (2*n)) (keep : BitWord D) (words : Fin D → BitWord w)
    (supports : Fin D → Finset (Fin (2*n))) (neg : BitWord D) (pivots : Fin D → BitWord n)
    (G : Fin k → Finset (Fin (2*n))) (p : ℕ) :
    BitComp (SRamState 24 (grpMemSize n D k) (shotW n D k p)) :=
  (weights keep words p).bind fun raw =>
  (ObjectiveSource.assemble supports neg pivots).bind fun shifts =>
    GroupLoad.load (n := n) (shotW n D k p) (.H ⟨0, by have := idx.isLt; omega⟩)
      (decode raw) shifts (groupTableau G)

variable (G : Fin k → Finset (Fin (2*n))) (p : ℕ)

/-- Specification of the finite inputs in terms of the objective. -/
noncomputable def init :=
  let e := (Fintype.equivFin H.ι).symm
  assemble i (membership H i) (ordered H v) (fun a => H.supp (e a))
    (fun a => decide (H.coeff (e a) < 0))
    (fun a => ObjectiveSource.pivotMask (H.supp (e a))) G p

theorem init_exact (hv : Scaled H v) :
    (init H i v G p).val = (groupInit H i hi G p).val := by
  simp only [init, assemble, BitComp.bind_val, index_exact H i hi v hv]
  rfl

include hi in
theorem init_steps (hv : Scaled H v) :
    (init H i v G p).steps ≤ Fintype.card H.ι * w + CDFBits.cost (Fintype.card H.ι) w p +
      10^9 * (p + Fintype.card H.ι + k + n + 48)^8 := by
  simp only [init, assemble, BitComp.bind_steps, index_exact H i hi v hv]
  exact Nat.add_le_add (weights_steps _ _ _) (groupInit_steps H i hi G p)

end WUP.FermionicPool.CDFObjective

