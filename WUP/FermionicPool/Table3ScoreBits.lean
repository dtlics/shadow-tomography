import WUP.FermionicPool.Table3Quantized

/-! Boolean implementation of the score-to-RAM interface.
A sample block carries a bounded length and individual sign bits. Its coefficient
is supplied by the normalized objective oracle as a (Q+1)-bit dyadic numerator. -/
namespace WUP.FermionicPool
open WUP.Foundations
variable {M N n W Q : ℕ}
set_option maxHeartbeats 1800000

/-- Each query returns the lower Q fractional bits and one integral bit.
This is a specification of the finite objective data supplied to the circuit. -/
noncomputable def scoreOracle (Q : ℕ) (H : FermionicObjective n) (b : Bool)
    (T : PreloadWord n) (j : Fin 4) : BitWord (Q+1) :=
  natToWord (Q+1) (scoreNumerator Q (scoreWeight H b T j) H.lambdaH)

lemma scoreOracle_val (Q : ℕ) (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    (b : Bool) (T : PreloadWord n) (j : Fin 4) :
    wordToNat (scoreOracle Q H b T j) = scoreNumerator Q (scoreWeight H b T j) H.lambdaH := by
  apply wordToNat_natToWord_of_lt
  refine lt_of_le_of_lt (scoreNumerator_le Q (scoreWeight_nonneg H b T j) hlam
    (scoreWeight_le_lambdaH H b T j)) ?_
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

namespace ScoreCircuit

/-- Sign-preserving truncation of the low d bits implements floor division,
including for negative dot products. -/
lemma shiftFloor (d r : ℕ) (x : BitWord (d+(r+1))) :
    intWordToInt (wordHigh d (r+1) x) = ⌊(intWordToInt x : ℝ) / 2^d⌋ := by
  have he : intWordToInt x = (wordToNat (wordLow d (r+1) x) : ℤ) +
      2^d * intWordToInt (wordHigh d (r+1) x) := by
    rw [intWordToInt_eq_sub (w := d+r), intWordToInt_eq_sub, wordToNat_split d (r+1)]
    have hsign : wordHigh d (r+1) x (Fin.last r) = x (Fin.last (d+r)) := rfl
    rw [hsign, show (2:ℤ)^(d+r+1) = 2^d * 2^(r+1) by rw [← pow_add, Nat.add_assoc]]
    push_cast
    split <;> ring
  have hl : (wordToNat (wordLow d (r+1) x) : ℝ) < (2 : ℝ)^d :=
    by exact_mod_cast wordToNat_lt (wordLow d (r+1) x)
  symm
  rw [Int.floor_eq_iff, he, le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  push_cast
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (wordToNat (wordLow d (r+1) x))]

def emit (W : ℕ) {r : ℕ} (x : BitWord (r+1)) : BitComp (Fin (2^W)) :=
  (intAbsWord r x).bind fun y =>
    (BitComp.mapFin (r+2) fun i => bXor (consBit (x (Fin.last r)) y i) false).map
      fun a => sramWrap W (wordToNat a)

lemma emit_val (W : ℕ) {r : ℕ} (x : BitWord (r+1)) :
    (emit W x).val = signedRecord W (intWordToInt x) := by
  have ha := wordToNat_intAbsWord r x
  rw [← Int.natCast_natAbs] at ha
  have ht := wordToNat_lt (fun j : Fin r => x j.castSucc)
  have hg : (wordToNat (fun j : Fin r => x j.castSucc) : ℤ) < 2 ^ r := by exact_mod_cast ht
  rw [emit, BitComp.bind_val, BitComp.map_val, funext (BitComp.mapFin_val _ _)]
  simp only [bXor, Bool.xor_false, wordToNat_consBit, Int.ofNat_inj.mp ha, signedRecord]
  cases hs : x (Fin.last r) <;>
    simp [intWordToInt, hs, sub_neg.mpr hg, not_lt.mpr (Int.natCast_nonneg _), add_comm]

lemma emit_steps (W : ℕ) {r : ℕ} (x : BitWord (r+1)) :
    (emit W x).steps ≤ 8*(r+2) := by
  simp [emit, intAbsWord_steps, BitComp.mapFin_steps_eq, bXor]
  omega


/-- Fixed-length representation of each sign stream. Validity bits distinguish
unmeasured positions from observed minus signs. -/
def paddedSign (s : EmpiricalScore N) (i : Fin N) : Option Bool :=
  if hi : i.val < s.count then some (s.pos ⟨i.val, hi⟩) else none

def signVal (x : Option Bool) : ℤ :=
  if x.isSome then (if x.getD false then 1 else -1) else 0

lemma sum_padded (s : EmpiricalScore N) (a : ℤ) :
    ∑ i : Fin N, a * signVal (paddedSign s i) =
    ∑ i : Fin s.count, a * (if s.pos i then 1 else -1) := by
  let f : Fin s.count → Fin N := Fin.castLE s.le
  have hf : Function.Injective f := fun _ _ h => Fin.ext (congrArg (fun i : Fin N => i.val) h)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
  · rw [Finset.sum_image hf.injOn]
    exact Finset.sum_congr rfl fun i _ => by simp [signVal,paddedSign,f]
  · intro i _ hi
    have h : ¬ i.val < s.count :=
      fun h => hi (Finset.mem_image.mpr ⟨⟨i.val,h⟩,Finset.mem_univ _,rfl⟩)
    simp [paddedSign,h,signVal]

def signWord (Q : ℕ) (x : Option Bool) : BitComp (BitWord (Q+3)) :=
  (wordMux _ (x.getD false) (intToWord (Q+3) 1) (intToWord (Q+3) (-1))).bind
    fun z => wordMux _ x.isSome z (zeroWord _)

lemma signWord_val (Q : ℕ) (x : Option Bool) :
    intWordToInt (signWord Q x).val = signVal x := by
  have hp : (1:ℤ) < 2^(Q+2) := one_lt_pow₀ (by decide) (by omega)
  simp only [signWord, BitComp.bind_val, wordMux_val, signVal]
  split
  · split <;> apply intWordToInt_intToWord <;> omega
  · exact intWordToInt_zeroWord _

lemma signWord_steps (Q : ℕ) (x : Option Bool) :
    (signWord Q x).steps = 2*(Q+3) := by
  simp [signWord,wordMux_steps,two_mul]

def unitWord (Q : ℕ) (A : BitWord (Q+1)) (count : BitWord (Q+1)) :
    BitComp (BitWord (Q+3)) :=
  (binDivMod (Q+1) A count).map fun z => snocBit (snocBit z.1 false) false

lemma unitWord_val (Q : ℕ) (A : BitWord (Q+1)) (c : ℕ) (hc : 0 < c) (hle : c ≤ Q) :
    intWordToInt (unitWord Q A (natToWord (Q+1) c)).val = ((wordToNat A / c : ℕ) : ℤ) := by
  have he := wordToNat_natToWord_of_lt (show c < 2^(Q+1) from
    lt_of_le_of_lt (by omega) Nat.lt_two_pow_self)
  have hd := (binDivMod_spec (Q+1) A (natToWord (Q+1) c) (he.symm ▸ hc)).1
  rw [he] at hd
  rw [unitWord,BitComp.map_val,intWordToInt_eq_sub,wordToNat_snocBit,wordToNat_snocBit,hd]
  simp [snocBit]

def scoreDot (Q : ℕ) (A : Fin 4 → BitWord (Q+1)) (s : Fin 4 → EmpiricalScore N) :
    BitComp (BitWord (2*(Q+3)+4*N)) :=
  (BitComp.mapFin 4 fun j => unitWord Q (A j) (natToWord _ (s j).count)).bind fun u =>
  (BitComp.mapFin (4*N) fun i =>
    let p := finProdFinEquiv.symm i
    signWord Q (paddedSign (s p.1) p.2)).bind fun v =>
  bitSignedDotAux (Q+3) (4*N) (fun i => u (finProdFinEquiv.symm i).1) v


lemma scoreDot_val (h : N ≤ Q) (A : Fin 4 → BitWord (Q+1)) (s : Fin 4 → EmpiricalScore N) :
    intWordToInt (scoreDot Q A s).val = ∑ j, empiricalInt (wordToNat (A j)) (s j) := by
  rw [scoreDot, BitComp.bind_val, BitComp.bind_val, bitSignedDotAux_spec,
    ← Equiv.sum_comp (finProdFinEquiv : Fin 4 × Fin N ≃ Fin (4*N)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Equiv.symm_apply_apply, BitComp.mapFin_val, signWord_val]
  unfold empiricalInt
  rw [← sum_padded]
  by_cases hc : 0 < (s j).count
  · rw [unitWord_val Q _ _ hc ((s j).le.trans h)]
  · have hz : (s j).count = 0 := Nat.eq_zero_of_not_pos hc
    have hv (i : Fin N) : signVal (paddedSign (s j) i) = 0 := by
      simp [signVal,paddedSign,hz]
    simp [hv]

def dotCost (Q N : ℕ) :=
  4*(32*(Q+1)^2) + 4*N*(2*(Q+3)) + 32*(4*N)*(Q+3+4*N+1)^2

lemma scoreDot_steps (Q : ℕ) (A : Fin 4 → BitWord (Q+1)) (s : Fin 4 → EmpiricalScore N) :
    (scoreDot Q A s).steps ≤ dotCost Q N := by
  rw [scoreDot,BitComp.bind_steps,BitComp.bind_steps,dotCost,add_assoc]
  refine Nat.add_le_add (BitComp.mapFin_steps_le _ _ _ ?_)
    (Nat.add_le_add (BitComp.mapFin_steps_le _ _ _ ?_) (bitSignedDotAux_steps_le _ _ _ _))
  · intro j; rw [unitWord,BitComp.map_steps]; exact binDivMod_steps_le _ _ _
  · intro j; exact (signWord_steps _ _).le

def shifted (Q N : ℕ) (x : BitWord (2*(Q+3)+4*N)) :
    BitWord (2*Q + 3*N + 1 + 1) :=
  wordHigh (N+4) _ (fun i => x ⟨i.val,by omega⟩)

lemma shifted_val (Q N : ℕ) (x : BitWord (2*(Q+3)+4*N)) :
    intWordToInt (shifted Q N x) = ⌊(intWordToInt x : ℝ) / 2^(N+4)⌋ := by
  unfold shifted
  rw [shiftFloor,intWordToInt_cast (show 2*(Q+3)+4*N = N+4+(2*Q+3*N+1+1) by omega)]

def scoreCell (W Q : ℕ) (A : Fin 4 → BitWord (Q+1)) (s : Fin 4 → EmpiricalScore N) :
    BitComp (Fin (2^W)) :=
  (scoreDot Q A s).bind fun x => emit W (shifted Q N x)

lemma scoreCell_steps (W Q : ℕ) (A : Fin 4 → BitWord (Q+1)) (s : Fin 4 → EmpiricalScore N) :
    (scoreCell W Q A s).steps ≤ dotCost Q N + 8 * (2*Q+3*N+1+2) := by
  rw [scoreCell,BitComp.bind_steps]
  exact Nat.add_le_add (scoreDot_steps _ _ _) (emit_steps _ _)

end ScoreCircuit


def scoreInit (W Q : ℕ) (f : Fin M → Option (PreloadWord n))
    (A : PreloadWord n → Fin 4 → BitWord (Q+1)) (s : Rows12Scores N n) :
    BitComp (SRamState 15 M W) :=
  (BitComp.mapFin M fun i =>
    match f i with
    | none => BitComp.pure (sramZero W)
    | some T => ScoreCircuit.scoreCell W Q (A T) (s T)).map (sramInitState _ _ _)

def scoreInitCost (M W Q N : ℕ) :=
  M * (W + (ScoreCircuit.dotCost Q N + 8 * (2*Q+3*N+1+2)))

theorem scoreInit_steps (W Q : ℕ) (f : Fin M → Option (PreloadWord n))
    (A : PreloadWord n → Fin 4 → BitWord (Q+1)) (s : Rows12Scores N n) :
    (scoreInit W Q f A s).steps ≤ scoreInitCost M W Q N := by
  rw [scoreInit,BitComp.map_steps,scoreInitCost]
  refine BitComp.mapFin_steps_le _ _ _ fun i => ?_
  split
  · exact Nat.zero_le _
  · exact (ScoreCircuit.scoreCell_steps _ _ _ _).trans (Nat.le_add_left _ _)

theorem scoreInit_val (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε) (b : Bool) (s : Rows12Scores N n)
    (W : ℕ) (f : Fin M → Option (PreloadWord n)) :
    let Q := scoreBits N (H.lambdaH/ε)
    (scoreInit W Q f (scoreOracle Q H b) s).val =
      signedRecordInit W f (normInput H ε (quantizedEstimate H ε b s)) := by
  intro Q
  rw [scoreInit,BitComp.map_val,signedRecordInit]
  congr 1
  funext i
  rw [BitComp.mapFin_val]
  cases he : f i with
  | none => rfl
  | some T =>
    have hq : N ≤ Q := by unfold Q scoreBits; omega
    simp only [ScoreCircuit.scoreCell, BitComp.bind_val, ScoreCircuit.emit_val,
      ScoreCircuit.shifted_val, ScoreCircuit.scoreDot_val hq, scoreOracle_val Q H hlam,
      normInput_quantizedEstimate H hlam hε hL b s T]
    rfl

/-- Real polynomial majorant in record count, target width, shot cap and λ_H/ε. -/
def scorePrepareWork (M W N L : ℝ) : ℝ :=
  let Q := N+4+(8*L+1)
  M * (W + (4*(32*(Q+1)^2) + 4*N*(2*(Q+3)) + 32*(4*N)*(Q+3+4*N+1)^2 +
    8 * (2*Q+3*N+1+2)))

theorem scoreInitCost_le (M W N : ℕ) {L : ℝ} (hL : 1 ≤ L) :
    (scoreInitCost M W (scoreBits N L) N : ℝ) ≤ scorePrepareWork M W N L := by
  have h0 : 0 ≤ L := by linarith
  have hclog (a : ℕ) : Nat.clog 2 a ≤ a :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
  have hp : (normBits L : ℝ) ≤ 8*L+1 :=
    (Nat.cast_le.mpr (hclog _)).trans (Nat.ceil_lt_add_one (by positivity : 0 ≤ 8*L)).le
  unfold scoreInitCost scorePrepareWork ScoreCircuit.dotCost scoreBits
  dsimp only
  push_cast
  gcongr

theorem scorePrepareWork_mono {M W N L M' W' N' L' : ℝ}
    (hM : 0 ≤ M) (hW : 0 ≤ W) (hN : 0 ≤ N) (hL : 0 ≤ L)
    (hm : M ≤ M') (hw : W ≤ W') (hn : N ≤ N') (hl : L ≤ L') :
    scorePrepareWork M W N L ≤ scorePrepareWork M' W' N' L' := by
  have := hM.trans hm
  have := hW.trans hw
  have := hN.trans hn
  have := hL.trans hl
  unfold scorePrepareWork
  dsimp only
  gcongr

end WUP.FermionicPool
