import WUP.PauliTomography.UniformPulseInputs

/-! Closed arithmetic and emission instructions for the slot and replay pulse. -/
noncomputable section
namespace WUP.PauliTomography
open WUP.Foundations WUP.WeakMeasurement

inductive PulseRat where
  | input (x : RatPair)
  | signHalf (b : Qubit)
  | mul (x y : PulseRat)
  | add (x y : PulseRat)

namespace PulseRat

def eval : PulseRat → RatPair
  | .input x => x
  | .signHalf b => ⟨if b = 0 then 1 else -1, 2, by decide⟩
  | .mul x y => x.eval.mul y.eval
  | .add x y => x.eval.add y.eval

/-- Two word reads per rational, test and two selections for a signed half.
An addition has two cross-products, a signed sum and the denominator product. -/
def steps : PulseRat → ℕ
  | .input _ => 2
  | .signHalf _ => 3
  | .mul x y => x.steps + y.steps + 2
  | .add x y => x.steps + y.steps + 4

def width : PulseRat → ℕ
  | .input x => pulseWidth x
  | .signHalf _ => 2
  | .mul x y => x.width + y.width
  | .add x y => x.width + y.width + 1

theorem fits (x : PulseRat) : PulseFits x.width x.eval := by
  induction x with
  | input x => exact pulseWidth_le.mp le_rfl
  | signHalf b => exact PulseFits.signedHalf b
  | mul x y hx hy => exact hx.mul hy
  | add x y hx hy => exact hx.add hy

def slot {m s : ℕ} (c : Fin s → RatPair) (lam : RatPair) (g : QubitVec m) :
    Fin (s+m) → PulseRat :=
  Fin.append (fun j => .input (c j)) (fun j => .mul (.input lam) (.signHalf (g j)))

def branch {m : ℕ} (c : Fin m → RatPair) (lam : RatPair) (z : QubitVec m)
    (t : RatPair) (i : Fin m) : PulseRat :=
  .mul (.input t) (.add (.input (c i)) (.mul (.input lam) (.signHalf (z i))))


lemma slot_eval {m s : ℕ} (c : Fin s → RatPair) (lam : RatPair) (g : QubitVec m) :
    (fun i => (slot c lam g i).eval) = detSlotCoeffRat c lam g := by
  funext i
  unfold slot detSlotCoeffRat
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left,eval]
  · simp only [Fin.append_right,eval]

def Small (w : ℕ) (x : PulseRat) := x.steps ≤ 17 ∧ x.width ≤ 3*w+3

lemma slot_small {m s w : ℕ} {c : Fin s → RatPair} {lam : RatPair} (g : QubitVec m)
    (hc : ∀ j, PulseFits w (c j)) (hl : PulseFits w lam) (i : Fin (s+m)) :
    Small w (slot c lam g i) := by
  unfold slot
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have := pulseWidth_le.mpr (hc j)
    simp only [Fin.append_left,Small,width,steps]; omega
  · have := pulseWidth_le.mpr hl
    simp only [Fin.append_right,Small,width,steps]; omega

lemma branch_small {m w : ℕ} {c : Fin m → RatPair} {lam t : RatPair} (z : QubitVec m)
    (hc : ∀ j, PulseFits w (c j)) (hl : PulseFits w lam)
    (ht : PulseFits w t) (i : Fin m) : Small w (branch c lam z t i) := by
  have h1 := pulseWidth_le.mpr (hc i)
  have h2 := pulseWidth_le.mpr hl
  have h3 := pulseWidth_le.mpr ht
  simp only [branch,Small,width,steps]; omega
end PulseRat

abbrev pulseSK := uniformFiniteSynth1_of_finiteSK

structure PulseTerm (q : ℕ) where
  label : PauliString q
  coeff : PulseRat

namespace PulseTerm
variable {q s : ℕ}

def angle (u : PulseTerm q) (R : ℕ) := u.coeff.eval.divSafe (RatPair.ofNat R)

def rotation (u : PulseTerm q) (R p : ℕ) :=
  finiteSynth 1 p (rzFiniteEntryMat (u.angle R) (finiteEntryBits 1 p))

def emit (u : PulseTerm q) (R p : ℕ) : List (CliffordTGate q) :=
  match firstSupportQubit u.label with
  | none => []
  | some j =>
    let C := pauliBasisWord u.label ++ cnotLadderWord u.label j
    C ++ liftCliffordTWord j (u.rotation R p) ++ cliffordTInvWord C

lemma emit_eq (u : PulseTerm q) (R p : ℕ) :
    u.emit R p = detPauliExpWord pulseSK u.label (u.angle R) p := by
  unfold emit detPauliExpWord
  cases firstSupportQubit u.label <;> rfl


def slice : {s : ℕ} → (Fin s → PulseTerm q) → ℕ → ℕ → List (CliffordTGate q)
  | 0, _, _, _ => []
  | s+1, U, R, p => (U (Fin.last s)).emit R p ++ slice (fun j => U j.castSucc) R p

lemma slice_eq (U : Fin s → PulseTerm q) (R p : ℕ) :
    slice U R p = detPauliSliceWord pulseSK (fun i => (U i).label)
      (fun i => (U i).coeff.eval) R p := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [slice, detPauliSliceWord, ih, emit_eq]
    rfl

def pulse (U : Fin s → PulseTerm q) (R p : ℕ) := repeatCliffordTWord R (slice U R p)

lemma pulse_eq (U : Fin s → PulseTerm q) (R p : ℕ) :
    pulse U R p = detPauliPulseWord pulseSK (fun i => (U i).label)
      (fun i => (U i).coeff.eval) R p := by
  rw [pulse,slice_eq]; rfl

lemma rotation_length (u : PulseTerm q) (R p : ℕ) (hp : 1 ≤ p) :
    (u.rotation R p).length ≤ finiteGateCount 1 p :=
  (finiteSynth_uniform_spec 1 p hp _).1

lemma angle_fits (u : PulseTerm q) {R w : ℕ} (hR : 1 ≤ R)
    (h : u.coeff.Small w) : PulseFits (3*w+3+R) (u.angle R) :=
  (u.coeff.fits.divNat hR).mono (Nat.add_le_add_right h.2 _)





variable {n m k : ℕ}

def slot (Q : Fin s → PauliString n) (c : Fin s → RatPair)
    (P : Fin m → PauliString n) (lam : RatPair) (b : Fin m → Fin (4*k))
    (g : QubitVec m) (i : Fin (s+m)) : PulseTerm (4*k+n) :=
  ⟨detSlotPauli Q P b i,PulseRat.slot c lam g i⟩

def branch (P : Fin m → PauliString n) (c : Fin m → RatPair)
    (lam : RatPair) (z : QubitVec m) (t : RatPair) (i : Fin m) : PulseTerm n :=
  ⟨P i,PulseRat.branch c lam z t i⟩

def physical (U : Fin s → PulseTerm (4*k+n)) (R p : ℕ) :=
  detSlotBinMeasWord n k ++ reindexCliffordTWord (dataFirstSlotPerm n k) (pulse U R p) ++
    ancillaHWord n (4*k) (4*k) le_rfl

theorem physical_eq (Q : Fin s → PauliString n) (c : Fin s → RatPair)
    (P : Fin m → PauliString n) (lam : RatPair) (R p : ℕ) (b : Fin m → Fin (4*k))
    (g : QubitVec m) :
    physical (k := k) (n := n) (slot Q c P lam b g) R p =
      detPhysicalSlotWord pulseSK Q c P lam R p b g := by
  rw [physical,pulse_eq,detPhysicalSlotWord,detSlotWord,← PulseRat.slot_eval]; rfl

theorem branch_eq (P : Fin m → PauliString n) (c : Fin m → RatPair)
    (lam : RatPair) (z : QubitVec m) (t : RatPair) (R p : ℕ) :
    pulse (branch P c lam z t) R p = detBranchWord pulseSK P c lam z t R p := by
  rw [pulse_eq]; rfl

end PulseTerm
end WUP.PauliTomography
