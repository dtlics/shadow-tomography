import WUP.PauliTomography.StructuralE4Pulse
import WUP.PauliTomography.UniformPulseProgram

/-! Pulse instructions for the paired controller. All scale constants are dyadic.
The empirical square uses two reads of the same saved field entry. -/
noncomputable section
namespace WUP.PauliTomography.UniformPair
open WUP.Foundations
variable {n m U : ℕ}

def trainSource (u : ℕ) (c : Fin m → RatPair) (i : Fin (6*m)) : PulseRat :=
  let p := finProdFinEquiv.symm i
  let x := PulseRat.input (c p.2)
  let a := PulseRat.input (RatPair.ofDyadic (-2) (u+u))
  let b := PulseRat.input (RatPair.ofDyadic (-16) (u+u))
  let d := PulseRat.input (RatPair.ofDyadic 8 (u+u))
  let e := PulseRat.input (RatPair.ofPow2Neg (u+2))
  match p.1 with
  | ⟨0,_⟩ => a.add (b.mul (x.mul x))
  | ⟨1,_⟩ => a
  | ⟨2,_⟩ => d.mul x
  | ⟨3,_⟩ => d.mul x
  | ⟨4,_⟩ => e
  | ⟨5,_⟩ => e

def verifSource (u : ℕ) (c : Fin m → RatPair) (i : Fin (2*m)) : PulseRat :=
  let p := finProdFinEquiv.symm i
  match p.1 with
  | ⟨0,_⟩ => .input (c p.2)
  | ⟨1,_⟩ => .input (RatPair.ofPow2Neg (u+1))

private lemma sameRat (x y : RatPair) (hn : x.num = y.num) (hd : x.den = y.den) : x = y := by
  cases x; cases y; congr

theorem trainSource_eq (u : ℕ) (c : Fin m → RatPair) (i : Fin (6*m)) :
    (trainSource u c i).eval = detPairTrainCoeff u c i := by
  unfold trainSource detPairTrainCoeff
  generalize finProdFinEquiv.symm i = p
  rcases p with ⟨k,j⟩
  fin_cases k <;> apply sameRat <;>
    norm_num [PulseRat.eval, RatPair.ofDyadic, RatPair.ofPow2Neg, RatPair.divSafe,
      RatPair.ofNat, RatPair.sq, RatPair.neg, RatPair.add, RatPair.mul, pow_add]
  ring

theorem verifSource_eq (u : ℕ) (c : Fin m → RatPair) (i : Fin (2*m)) :
    (verifSource u c i).eval = detPairVerifCoeff u c i := by
  unfold verifSource detPairVerifCoeff
  generalize finProdFinEquiv.symm i = p
  rcases p with ⟨k,j⟩
  fin_cases k <;> apply sameRat <;>
    norm_num [PulseRat.eval, RatPair.ofPow2Neg, RatPair.divSafe, RatPair.ofNat, pow_add]

theorem scale_fits {u : ℕ} (hu : u ≤ U) :
    PulseFits (U+1) (RatPair.ofPow2Neg u) := by
  have hm : (2:ℕ)^u < 2^(U+1) := pow_lt_pow_right₀ (by decide) (by omega)
  have hl : 1 ≤ (2:ℕ)^u := Nat.one_le_pow _ _ (by decide)
  exact ⟨hl.trans_lt hm,hm⟩

private lemma dyadicWidth {u : ℕ} {a : ℤ} (hu : u ≤ U) (ha : a.natAbs ≤ 16) :
    pulseWidth (RatPair.ofDyadic a (u+u)) ≤ 2*U+5 := by
  apply pulseWidth_le.mpr
  refine ⟨ha.trans_lt ?_, ?_⟩
  · exact (show 16 < (2:ℕ)^5 by decide).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  · exact pow_lt_pow_right₀ (by decide) (show u+u < 2*U+5 by omega)

theorem trainSmall {u : ℕ} {c : Fin m → RatPair} (hu : u ≤ U)
    (hc : ∀ j, PulseFits U (c j)) (i : Fin (6*m)) :
    (trainSource u c i).Small (8*U+16) := by
  unfold trainSource
  generalize finProdFinEquiv.symm i = p
  rcases p with ⟨k,j⟩
  have hx := pulseWidth_le.mpr (hc j)
  have ha := dyadicWidth (a := -2) hu (by decide)
  have hb := dyadicWidth (a := -16) hu (by decide)
  have hd := dyadicWidth (a := 8) hu (by decide)
  have he := pulseWidth_le.mpr (scale_fits (Nat.add_le_add_right hu 2))
  fin_cases k <;> simp only [PulseRat.Small, PulseRat.steps, PulseRat.width] <;> omega

theorem verifSmall {u : ℕ} {c : Fin m → RatPair} (hu : u ≤ U)
    (hc : ∀ j, PulseFits U (c j)) (i : Fin (2*m)) :
    (verifSource u c i).Small (8*U+16) := by
  unfold verifSource
  generalize finProdFinEquiv.symm i = p
  rcases p with ⟨k,j⟩
  have hx := pulseWidth_le.mpr (hc j)
  have he := pulseWidth_le.mpr (scale_fits (Nat.add_le_add_right hu 1))
  fin_cases k <;> simp only [PulseRat.Small, PulseRat.steps, PulseRat.width] <;> omega

def trainTerms (P : Fin m → PauliString n) (u : ℕ) (c : Fin m → RatPair)
    (i : Fin (6*m)) : PulseTerm (2*n+m) := ⟨pairTrainPulsePauli P i, trainSource u c i⟩

def verifTerms (P : Fin m → PauliString n) (u : ℕ) (c : Fin m → RatPair)
    (i : Fin (2*m)) : PulseTerm (n+m) := ⟨singleVerifPulsePauli P i, verifSource u c i⟩

theorem trainWord_eq (P : Fin m → PauliString n) (u : ℕ) (c : Fin m → RatPair) (R p : ℕ) :
    PulseTerm.pulse (trainTerms P u c) R p =
      detPauliPulseWord pulseSK (pairTrainPulsePauli P) (detPairTrainCoeff u c) R p := by
  rw [PulseTerm.pulse_eq]
  simp only [trainTerms, trainSource_eq]

def trainPOVM (P : Fin m → PauliString n) (u : ℕ) (c : Fin m → RatPair) (R p : ℕ) :
    POVM (QubitVec m) (QubitVec n × QubitVec n) :=
  compiledWeakMeasPOVM (pairTrainRegEquiv n m) (PulseTerm.pulse (trainTerms P u c) R p)

theorem trainPOVM_eq (P : Fin m → PauliString n) (u : ℕ) (c : Fin m → RatPair) (R p : ℕ) :
    trainPOVM P u c R p = detPairTrainPOVM pulseSK P u c R p := by
  rw [trainPOVM, trainWord_eq]; rfl

theorem verifWord_eq (P : Fin m → PauliString n) (u : ℕ) (c : Fin m → RatPair) (R p : ℕ) :
    PulseTerm.pulse (verifTerms P u c) R p =
      detPauliPulseWord pulseSK (singleVerifPulsePauli P) (detPairVerifCoeff u c) R p := by
  rw [PulseTerm.pulse_eq]
  simp only [verifTerms, verifSource_eq]

def verifPOVM (P : Fin m → PauliString n) (u : ℕ) (c : Fin m → RatPair) (R p : ℕ) :
    POVM (QubitVec m) (QubitVec n) :=
  compiledWeakMeasPOVM (singleVerifRegEquiv n m) (PulseTerm.pulse (verifTerms P u c) R p)

theorem verifPOVM_eq (P : Fin m → PauliString n) (u : ℕ) (c : Fin m → RatPair) (R p : ℕ) :
    verifPOVM P u c R p = detPairVerifPOVM pulseSK P u c R p := by
  rw [verifPOVM, verifWord_eq]; rfl

end WUP.PauliTomography.UniformPair

