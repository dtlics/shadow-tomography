import WUP.PauliTomography.UniformKernelWork

/-! # Physical slot execution from finite tapes

For any complete record the reset Kraus product is generated in time order.
The three independent families of classical tapes are integrated conditional
on the measured ancillas, with the hash value bound before the extra draw.
-/
noncomputable section
namespace WUP.PauliTomography.UniformKernel
open WUP.Foundations WUP.GeneralTomography WUP.FeedbackInfo WUP.WeakMeasurement
open scoped Matrix HermitianMat
variable {n m k b w L : ℕ}

def compileSlots (P : Fin m → PauliString n) (c : Fin m → RatPair)
    (lam : RatPair) (R q : ℕ) :
    (L : ℕ) → (Fin L → SlotOutcome m k) → Matrix (QubitVec n) (QubitVec n) ℂ
  | 0, _ => 1
  | l+1, x =>
    let a := x (Fin.last l)
    let v := PulseTerm.physical (k := k) (n := n) (PulseTerm.slot P c P lam a.1 a.2.1) R q
    compResetAncillaKraus n (4*k) (evalCliffordTWord v) a.2.2.1 *
      compileSlots P c lam R q l (Fin.init x)

lemma compileSlots_eq (P : Fin m → PauliString n) (c : Fin m → RatPair)
    (lam : RatPair) (R q : ℕ) (x : Fin L → SlotOutcome m k) :
    compileSlots P c lam R q L x = physicalTrajectory pulseSK P c P lam R q L x := by
  induction L with
  | zero => rfl
  | succ l ih =>
    rw [compileSlots, physicalTrajectory]
    rw [PulseTerm.physical_eq,ih]

open ExtraCoin in
def rowMass (hk : k = 2^Nat.clog 2 k) (b : ℕ) (x : SlotOutcome m k) : ℝ :=
  let st : State k b := blank _ _ _
  (∏ i, (probMap (fun u => readHash hk (sramFinalState (hash k b)
    (sramCoinStream 0 (bits k) u) st)) (ramUnifBitWordDist (bits k)) (x.1 i) : ℝ)) *
  (∏ i, (probMap (fun u => readSign (sramFinalState (sign k b)
    (sramCoinStream 0 1 u) st)) (ramUnifBitWordDist 1) (x.2.1 i) : ℝ)) *
  (∏ i, (probMap (fun u => readBit (sramFinalState (source k b)
    (sramCoinStream 0 (b+1) u) (receive st (x.1 i) x.2.2.1)))
    (ramUnifBitWordDist (b+1)) (x.2.2.2 i) : ℝ))

theorem compiled_effect (C : DetPauliSavedCircuit n m) (hk : C.k = 2^Nat.clog 2 C.k)
    (R q : ℕ) (u : BitWord b) (x : Fin C.L → SlotOutcome m C.k) :
    let c := C.fieldCoeffsRat (pick C u)
    let lam := pauliTwoLamRat C.uExp C.slotExp
    let K := compileSlots C.P_pos c lam R q C.L x
    ((∏ i, rowMass hk b (x i) : ℝ) : ℂ) • (Kᴴ*K) =
      ((multi pulseSK C.hk C.P_pos c C.P_pos lam R q b C.L).mats x).mat := by
  dsimp only
  rw [multi_eq,← effect_eq pulseSK C.hk hk _ _ _ _ R q
    (fun _ _ => blank _ _ _),compileSlots_eq]
  rfl

theorem compiled_readout_cert (C : DetPauliSavedCircuit n m) (R q : ℕ)
    (hk : C.k = 2^Nat.clog 2 C.k) (x : ReadoutTape C b) (o : Fin C.L → QubitVec (4*C.k))
    (hR : 1 ≤ R) (hq : 1 ≤ q) (h : SavedFits C b w) :
    readoutWork C R q w hk x o ≤ readoutCost C R q b w ∧
    ResetTreeCert (readout pulseSK C R q b)
      1 (C.L*(16*C.k + R*(m+m)*(8*(4*C.k+n)+pulseSK.gateCount q))) (n+4*C.k)
      (b+(C.L*(m*(Nat.clog 2 C.k+3)+4*C.k+m)+(C.L*(m*(Nat.clog 2 C.k+3)+4*C.k+m*(b+1))+n))) := by
  rw [readout_eq]
  exact ⟨readoutWork_le C R q hk x o hR hq h, C.detReadoutProto_cert pulseSK R q b hR hq hk⟩

end WUP.PauliTomography.UniformKernel
