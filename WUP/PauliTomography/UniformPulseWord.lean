import WUP.PauliTomography.UniformPulseProgram
import WUP.PauliTomography.StructuralRzWork
import WUP.PauliTomography.StructuralSynthWork

/-! Classical work for the finite deterministic pulse generator. A signed word
operation is charged sixteen quadratic bit operations. Gate records use at most
two wire indices and a tag. Angle conversion and SK have their own precision
and costs and are charged even when the Pauli support is empty. -/
noncomputable section
namespace WUP.PauliTomography
open WUP.Foundations
variable {q s n m k w : ℕ}

def pulseTermBudget (q s R p w : ℕ) :=
  rzEntryBudget (3*w+3+R) (finiteEntryBits 1 p) + finiteSynthBudget p +
    512*(q+s+R+p+3*w+finiteGateCount 1 p+10)^3

def pulseWordBudget (q s R p w : ℕ) :=
  (R+1)*(s+1)*pulseTermBudget q s R p w

theorem pulseWordBudget_mono {q s R p w q' s' R' p' w' : ℕ}
    (hq : q ≤ q') (hs : s ≤ s') (hR : R ≤ R') (hp : p ≤ p') (hw : w ≤ w') :
    pulseWordBudget q s R p w ≤ pulseWordBudget q' s' R' p' w' := by
  unfold pulseWordBudget pulseTermBudget rzEntryBudget finiteEntryBits finiteSynthBudget
    finiteGateCount finiteGatePrecBits
  gcongr

namespace PulseTerm

/-- One read and test per wire for label creation, support search, basis and
ladder scans. Gate passes include inverse, lift, concatenation, wire permutation
and serialization. The widths use actual finite rotation output lengths. -/
def work (u : PulseTerm q) (s R p : ℕ) : ℕ :=
  let θ := u.angle R
  let prec := finiteEntryBits 1 p
  let L := (u.rotation R p).length
  let W := q+s+R+p+u.coeff.width+L+7
  let ops := u.coeff.steps+4+8*q+2*L+3*(u.emit R p).length
  rzEntryWork θ prec + finiteSynthWork p (rzFiniteEntryMat θ prec) + 16*ops*W^2

lemma work_le (u : PulseTerm q) (s R p : ℕ) (hR : 1 ≤ R) (hp : 1 ≤ p)
    (hc : u.coeff.Small w) : u.work s R p ≤ pulseTermBudget q s R p w := by
  have hθ := u.angle_fits hR hc
  have hrot := u.rotation_length R p hp
  have he : (u.emit R p).length ≤ 8*q + finiteGateCount 1 p := by
    rw [emit_eq]
    exact (detPauliExpWord_spec pulseSK u.label (u.angle R) p hp).1
  refine Nat.add_le_add (Nat.add_le_add (rzEntryWork_le _ _ hθ.1 hθ.2)
    (finiteSynthWork_le _ _ hp)) ?_
  let X := q+s+R+p+3*w+finiteGateCount 1 p+10
  have h1 := hc.1
  have h2 := hc.2
  have hw : q+s+R+p+u.coeff.width+(u.rotation R p).length+7 ≤ X := by
    dsimp [X]; omega
  have ho : u.coeff.steps+4+8*q+2*(u.rotation R p).length+3*(u.emit R p).length ≤ 32*X := by
    dsimp [X]; omega
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left 16 ho) (Nat.pow_le_pow_left hw 2)).trans_eq
    (show 16*(32*X)*X^2 = 512*X^3 by ring)

/-- Include a register sweep for preparation/readout and a full scan of each
slice per repetition. This also covers the branch case without ancillas. -/
def pulseWork (U : Fin s → PulseTerm q) (R p : ℕ) : ℕ :=
  (R+1) * (16*(8*q+4)*(q+s+R+p+7)^2 + ∑ i, (U i).work s R p)

lemma pulseWork_le (U : Fin s → PulseTerm q) (R p : ℕ) (hR : 1 ≤ R) (hp : 1 ≤ p)
    (hc : ∀ i, (U i).coeff.Small w) :
    pulseWork U R p ≤ pulseWordBudget q s R p w := by
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => (U i).work_le s R p hR hp (hc i))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
  have hh : 16*(8*q+4)*(q+s+R+p+7)^2 ≤ pulseTermBudget q s R p w := by
    refine le_trans ?_ (Nat.le_add_left _ _)
    let X := q+s+R+p+3*w+finiteGateCount 1 p+10
    have h1 : 8*q+4 ≤ 32*X := by dsimp [X]; omega
    have h2 : q+s+R+p+7 ≤ X := by dsimp [X]; omega
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left 16 h1) (Nat.pow_le_pow_left h2 2)).trans_eq
      (show 16*(32*X)*X^2 = 512*X^3 by ring)
  unfold pulseWordBudget pulseWork
  rw [Nat.mul_assoc (R+1) (s+1), Nat.succ_mul s, Nat.add_comm (s * _)]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add hh hs)
end PulseTerm


def detPhysicalSlotWordWork (Q : Fin s → PauliString n) (c : Fin s → RatPair)
    (P : Fin m → PauliString n) (lam : RatPair) (R p : ℕ) (b : Fin m → Fin (4*k))
    (g : QubitVec m) :=
  PulseTerm.pulseWork (PulseTerm.slot Q c P lam b g) R p

def detBranchWordWork (P : Fin m → PauliString n) (c : Fin m → RatPair)
    (lam : RatPair) (z : QubitVec m) (t : RatPair) (R p : ℕ) :=
  PulseTerm.pulseWork (PulseTerm.branch P c lam z t) R p

theorem detPhysicalSlotWordWork_le (Q : Fin s → PauliString n) (c : Fin s → RatPair)
    (P : Fin m → PauliString n) (lam : RatPair) (R p : ℕ) (b : Fin m → Fin (4*k))
    (g : QubitVec m) (hR : 1 ≤ R) (hp : 1 ≤ p)
    (hc : ∀ i, PulseFits w (c i)) (hl : PulseFits w lam) :
    detPhysicalSlotWordWork Q c P lam R p b g ≤ pulseWordBudget (4*k+n) (s+m) R p w :=
  PulseTerm.pulseWork_le (PulseTerm.slot Q c P lam b g) R p hR hp (PulseRat.slot_small g hc hl)

theorem detBranchWordWork_le (P : Fin m → PauliString n) (c : Fin m → RatPair)
    (lam : RatPair) (z : QubitVec m) (t : RatPair) (R p : ℕ)
    (hR : 1 ≤ R) (hp : 1 ≤ p)
    (hc : ∀ i, PulseFits w (c i)) (hl : PulseFits w lam) (ht : PulseFits w t) :
    detBranchWordWork P c lam z t R p ≤ pulseWordBudget n m R p w :=
  PulseTerm.pulseWork_le (PulseTerm.branch P c lam z t) R p hR hp (PulseRat.branch_small z hc hl ht)


private lemma gateScaleAux (U A B x y : ℕ) (h : x ≤ y * (U+1)) :
    A * (B * x^4 + 6) ≤ A * (B * y^4 + 6) * (U+1)^4 := by
  have h2 := Nat.pow_le_pow_left h 4
  rw [mul_pow] at h2
  rw [Nat.mul_assoc A _ ((U+1)^4), Nat.add_mul _ 6 ((U+1)^4), Nat.mul_assoc B]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ h2)
    (Nat.le_mul_of_pos_right _ (by positivity)))

private lemma pulseGateScale (U q z : ℕ) :
    finiteGateCount q U ≤ finiteGateCount q z * (U+1)^4 := by
  unfold finiteGateCount
  apply gateScaleAux
  unfold finiteGatePrecBits
  rw [Nat.mul_add,Nat.mul_one]
  have h := Nat.le_mul_of_pos_left U (show 0 < z+6*q+16 by omega)
  omega

/-- Uniform degree fourteen in a simultaneous bound on qubits, terms, Trotter
repetitions, synthesis accuracy bits and input numerator/denominator widths. -/
theorem pulseWordBudget_poly :
    ∃ A d : ℕ, ∀ U : ℕ, pulseWordBudget U U U U U ≤ A * (U+1)^d := by
  let a := 128 * (10000 * (107:ℕ)^4)^3
  let g := finiteGateCount 1 0
  let c := 512*(10+g)^3
  refine ⟨a+finiteSynthBudgetC+c,14,fun U => ?_⟩
  let X := U+1
  have h1 : 1 ≤ X := by unfold X; omega
  have h4 : X ≤ X^4 := by simpa using pow_le_pow_right₀ h1 (show 1 ≤ 4 by decide)
  have ha : rzEntryBudget (3*U+3+U) (finiteEntryBits 1 U) ≤ a*X^12 := by
    have h : 3*U+3+U + finiteEntryBits 1 U + 64 ≤ 107*X := by
      unfold finiteEntryBits X; omega
    unfold rzEntryBudget
    calc
      _ ≤ 128 * (10000 * (107*X)^4)^3 := by gcongr
      _ = a*X^12 := by unfold a; ring
  have hb : finiteSynthBudget U ≤ finiteSynthBudgetC*X^12 := by
    unfold finiteSynthBudget finitePolyDeg
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.le_succ U) 10).trans
      (pow_le_pow_right₀ h1 (by decide)))
  have hc : 512*(U+U+U+U+3*U+finiteGateCount 1 U+10)^3 ≤ c*X^12 := by
    have hg : finiteGateCount 1 U ≤ g*X^4 := pulseGateScale U 1 0
    have h : U+U+U+U+3*U+finiteGateCount 1 U+10 ≤ (10+g)*X^4 := by
      rw [Nat.add_mul]
      have : X = U+1 := rfl
      omega
    calc
      _ ≤ 512*((10+g)*X^4)^3 := by gcongr
      _ = c*X^12 := by unfold c; ring
  unfold pulseWordBudget pulseTermBudget
  exact (Nat.mul_le_mul_left (X*X) (Nat.add_le_add (Nat.add_le_add ha hb) hc)).trans_eq
    (show X*X*(a*X^12+finiteSynthBudgetC*X^12+c*X^12) =
      (a+finiteSynthBudgetC+c)*X^14 by ring)





namespace PulseTerm

/-- Integer expression evaluation is the only source of SK input entries. -/
def matrix (u : PulseTerm q) (R p : ℕ) : FiniteEntryMat 1 (finiteEntryBits 1 p) :=
  Matrix.of fun x y =>
    let e := RzWork.entry (u.angle R) (finiteEntryBits 1 p) x y
    (e.1.eval,e.2.eval)

lemma matrix_eq (u : PulseTerm q) (R p : ℕ) :
    u.matrix R p = rzFiniteEntryMat (u.angle R) (finiteEntryBits 1 p) := by
  apply Matrix.ext
  intro x y
  exact (rzEntryWork_spec _ _ x y).1

/-- Exact SK pipeline on the generated matrix, with its finite operand
certificate and both instruction counts charged to this term. -/
theorem rotation_spec (u : PulseTerm q) (s R p : ℕ) (hp : 1 ≤ p) :
    let U := u.matrix R p
    let B := finiteWorkBits 1 p
    let a := fpRescaleMatC 1 (finiteEntryBits 1 p) B U
    let b := fpGivensDecompC (show 2 ≤ 2 ^ 1 by decide) B (finiteGivensCutBits 1 p) a.val
    let c := fpTwoLevelListToElemC 1 B (finiteBarencoCutBits 1 p) b.val
    let d := fpCompileElemWordC (finiteGatePrecBits 1 p) B c.val
    FiniteSynthOperands p U ∧ u.rotation R p = d.val ∧
      rzEntryWork (u.angle R) (finiteEntryBits 1 p) +
      skSramOverhead * (a.steps + (b.steps + (c.steps + d.steps))) ≤ u.work s R p := by
  rw [matrix_eq]
  have h := finiteSynthWork_stages p (rzFiniteEntryMat (u.angle R) (finiteEntryBits 1 p))
  refine ⟨rzFiniteSynthOperands_valid p hp _, h.1, ?_⟩
  exact (congrArg (fun t => rzEntryWork (u.angle R) (finiteEntryBits 1 p) + t)
    h.2.symm).le.trans (Nat.le_add_right _ _)

end PulseTerm
end WUP.PauliTomography




