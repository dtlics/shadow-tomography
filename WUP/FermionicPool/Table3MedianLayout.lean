import WUP.FermionicPool.Table3Argmax

/-! Static wiring from two's-complement median outputs to the fixed-point
gradient RAM layout. A memory cell is constant or reads a fixed sign or
magnitude. The wiring does not depend on the measurement history. -/
namespace WUP.FermionicPool.RetainedRow
open WUP.Foundations

inductive Cell (M W : ℕ) where
  | constant (v : Fin (2 ^ W))
  | sign (i : Fin M)
  | magnitude (i : Fin M)

def padWord {b W : ℕ} (h : b ≤ W) (x : BitWord b) : BitWord W :=
  fun i => wordConcat b (W-b) x (zeroWord _) ⟨i.val, by omega⟩

lemma padWord_nat {b W : ℕ} (h : b ≤ W) (x : BitWord b) :
    wordToNat (padWord h x) = wordToNat x := by
  unfold padWord
  rw [wordToNat_cast (show b+(W-b)=W by omega), wordToNat_concat, wordToNat_zeroWord]
  simp

def copyWord {W : ℕ} (x : BitWord W) : BitComp (Fin (2^W)) :=
  (BitComp.mapFin W fun i => bXor (x i) false).map fun y => sramWrap W (wordToNat y)

lemma copyWord_val {W : ℕ} (x : BitWord W) :
    (copyWord x).val = sramWrap W (wordToNat x) := by
  unfold copyWord
  rw [BitComp.map_val, funext (BitComp.mapFin_val _ _)]
  simp [bXor]

lemma copyWord_steps {W : ℕ} (x : BitWord W) : (copyWord x).steps = W := by
  simp [copyWord, BitComp.mapFin_steps_eq, bXor]

def emitCell {M W w : ℕ} (h : w+1 ≤ W) (x : Fin M → BitWord (w+1)) :
    Cell M W → BitComp (Fin (2^W))
  | .constant v => copyWord (natToWord W v.val)
  | .sign i => copyWord (padWord (by omega : 1 ≤ W) (consBit (x i (Fin.last w)) (zeroWord 0)))
  | .magnitude i => (intAbsWord w (x i)).bind fun y => copyWord (padWord h y)

lemma emitCell_steps {M W w : ℕ} (h : w+1 ≤ W) (x : Fin M → BitWord (w+1)) (c : Cell M W) :
    (emitCell h x c).steps ≤ 8 * W := by
  cases c <;> simp only [emitCell, BitComp.bind_steps, intAbsWord_steps, copyWord_steps] <;> omega

def field {M W : ℕ} (z : Fin M → ℤ) : Cell M W → Fin (2^W)
  | .constant v => v
  | .sign i => (intToSRamSigned W (z i)).1
  | .magnitude i => (intToSRamSigned W (z i)).2

lemma emitCell_val {M W w : ℕ} (h : w+1 ≤ W) (x : Fin M → BitWord (w+1)) (c : Cell M W) :
    (emitCell h x c).val = field (fun i => intWordToInt (x i)) c := by
  cases c with
  | constant v =>
    rw [emitCell, copyWord_val, wordToNat_natToWord_of_lt v.isLt]
    exact Fin.ext (sramWrap_val_of_lt v.isLt)
  | magnitude i =>
    rw [emitCell, BitComp.bind_val, copyWord_val, padWord_nat]
    have ha := wordToNat_intAbsWord w (x i)
    rw [← Int.natCast_natAbs] at ha
    rw [Int.ofNat_inj.mp ha]
    rfl
  | sign i =>
    have ht := wordToNat_lt (fun j : Fin w => x i j.castSucc)
    have hg : (wordToNat (fun j : Fin w => x i j.castSucc) : ℤ) < 2 ^ w := by exact_mod_cast ht
    rw [emitCell, copyWord_val, padWord_nat, wordToNat_consBit, wordToNat_zeroWord]
    unfold field intToSRamSigned
    cases hs : x i (Fin.last w) <;> simp [intWordToInt, hs, sub_neg.mpr hg, not_lt.mpr (Int.natCast_nonneg _)]

def loadLayout {C M W w : ℕ} (h : w+1 ≤ W) (code : Fin (42*C) → Cell M W)
    (x : Fin M → BitWord (w+1)) : BitComp (SRamState 15 (42*C) W) :=
  (BitComp.mapFin (42*C) fun a => emitCell h x (code a)).map (sramInitState 15 (42*C) W)

lemma loadLayout_steps {C M W w : ℕ} (h : w+1 ≤ W) (code : Fin (42*C) → Cell M W)
    (x : Fin M → BitWord (w+1)) :
    (loadLayout h code x).steps ≤ 42*C*(8*W) := by
  unfold loadLayout
  rw [BitComp.map_steps]
  exact BitComp.mapFin_steps_le _ _ _ (fun a => emitCell_steps h x (code a))


theorem loadLayout_exists {n M C W w : ℕ} {isOcc : Fin n → Bool}
    (h : w+1 ≤ W) (labels : Fin C → ExcitationCandidate n isOcc)
    (lookup : (Fin M → ℤ) → Finset (Fin (2*n)) → ℤ)
    (hl : ∀ T : Finset (Fin (2*n)), (T.card = 2 ∨ T.card = 4) → ∃ i, ∀ z, lookup z T = z i) :
    ∃ code : Fin (42*C) → Cell M W, ∀ x : Fin M → BitWord (w+1),
      (loadLayout h code x).val =
        signedArgmaxFPInit W labels (lookup (fun i => intWordToInt (x i))) ∧
      (loadLayout h code x).steps ≤ 42*C*(8*W) := by
  have he (a : Fin (42*C)) : ∃ c : Cell M W, ∀ z,
      field z c = (signedArgmaxFPInit W labels (lookup z)).mem a := by
    rcases signedArgmaxFPInit_mem W labels a with ⟨v,hv⟩ | ⟨T,ht,hh⟩
    · exact ⟨.constant v, fun z => (hv _).symm⟩
    obtain ⟨i,hi⟩ := hl T ht
    rcases hh with hs|hm
    · exact ⟨.sign i, fun z => by rw [hs, hi]; rfl⟩
    · exact ⟨.magnitude i, fun z => by rw [hm, hi]; rfl⟩
  choose code hc using he
  refine ⟨code, fun x => ⟨?_, loadLayout_steps h code x⟩⟩
  unfold loadLayout
  rw [BitComp.map_val, funext (BitComp.mapFin_val _ _)]
  have hmem : (fun a => (emitCell h x (code a)).val) =
      (signedArgmaxFPInit W labels (lookup (fun i => intWordToInt (x i)))).mem := by
    funext a
    exact (emitCell_val h x (code a)).trans (hc a _)
  rw [hmem]
  rfl

end WUP.FermionicPool.RetainedRow

