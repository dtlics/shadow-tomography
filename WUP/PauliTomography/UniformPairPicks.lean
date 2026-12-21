import WUP.PauliTomography.StructuralE4Run
import WUP.PauliTomography.UniformPairPolyBase
import WUP.PauliTomography.UniformNatCompiler

/-! Position draws for paired votes. Given the positive count D in register 2,
a p-bit draw u selects floor(((u+1)*D - 1)/2^p). This inverts the rounded
cumulative table even when some cells have zero weight. -/
namespace WUP.PauliTomography.UniformPair
open WUP.Foundations WUP.WeakMeasurement WUP.GeneralTomography
set_option maxHeartbeats 1200000

namespace Pick
variable {D W p : ℕ}

def finish (p : ℕ) : SRamProg 3 0 W :=
  SRamProg.seqList [
    .instr (.loadConst 1 (sramWrap W 1)),
    .instr (.addMod 0 0 1),
    .instr (.mulLo 0 0 2),
    .instr (.subMod 0 0 1),
    .instr (.shr 0 0 p)]

def machine (p W : ℕ) : SRamProg 3 0 W :=
  .seq (sramUnifDyadicDraw p 0 1) (finish p)

def input (D W : ℕ) : SRamState 3 0 W :=
  (sramInitState 3 0 W (fun _ => sramZero W)).setReg 2 (sramWrap W D)

def result (hD : 0 < D) (s : SRamState 3 0 W) : Fin D :=
  if h : (s.regs 0).val < D then ⟨_,h⟩ else ⟨0,hD⟩

private lemma sub_one {a : ℕ} (h : 1 ≤ a) (ha : a < 2^W) :
    (a + 2^W - 1) % 2^W = a-1 := by
  rw [show a + 2^W - 1 = a - 1 + 2^W by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

lemma finish_spec (hD : 0 < D) (hw : p + D + 1 ≤ W) (cs : ℕ → Bool)
    (s : SRamState 3 0 W) (h2 : (s.regs 2).val = D) (u : Fin (2^p)) (hu : (s.regs 0).val = u.val) :
    ((sramFinalState (finish p) cs s).regs 0).val = ((u.val+1)*D-1)/2^p := by
  have h1 : 1 < 2^W := by have := Nat.lt_two_pow_self (n := W); omega
  have h3 : u.val+1 < 2^W := (show u.val+1 ≤ 2^p from u.isLt).trans_lt
    (Nat.pow_lt_pow_right (by decide) (by omega))
  have h4 : (u.val+1)*D < 2^W := calc
    _ ≤ 2^p * 2^D := Nat.mul_le_mul u.isLt Nat.lt_two_pow_self.le
    _ < _ := by rw [← pow_add]; exact Nat.pow_lt_pow_right (by decide) (by omega)
  have h5 : 1 ≤ (u.val+1)*D := Nat.mul_pos (Nat.succ_pos _) hD
  have h6 : ((u.val+1)*D-1)/2^p < 2^W := (Nat.div_le_self _ _).trans_lt (by omega)
  simp [finish,sramFinalState,SRamProg.seqList,execSRam,execSRamInstr,SRamState.setReg,
    hu,h2,min_eq_right (by omega : p ≤ W),Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h3,
    Nat.mod_eq_of_lt h4,sub_one h5 h4,Nat.mod_eq_of_lt h6]

private lemma table (hD : 0 < D) (k : Fin (D+1)) :
    wordToNat (cumTableNatToWords (unifCumTableNat D p) p k) = k.val * 2^p / D := by
  have ht : unifCumTableNat D p k = k.val*2^p/D := by
    unfold unifCumTableNat
    split
    · subst k
      simp [Nat.mul_div_cancel_left _ hD]
    · rfl
  have hb : k.val*2^p/D ≤ 2^p := by
    exact (Nat.div_le_div_right (Nat.mul_le_mul_right (2^p) (show k.val ≤ D by omega))).trans
      (Nat.mul_div_cancel_left _ hD).le
  rw [← ht]
  exact wordToNat_natToWord_of_lt (ht.trans_le hb |>.trans_lt
    (Nat.pow_lt_pow_right (by decide) (by omega)))

lemma machine_eq (hD : 0 < D) (hw : p+D+1 ≤ W) (bits : BitWord p) :
    result hD (sramFinalState (machine p W) (sramCoinStream 0 p bits) (input D W)) =
      (ramSampleCDF_RAM D p hD (cumTableNatToWords (unifCumTableNat D p) p)
        (revBitWordEquiv p bits)).val := by
  let cs := sramCoinStream 0 p bits
  let s := sramFinalState (sramUnifDyadicDraw p 0 1) cs (input D W)
  let u := msbWordToFinEquiv p bits
  obtain ⟨h0,_,_,hr⟩ := sramUnifDyadicDraw_spec (by omega : p ≤ W)
    (by decide : (0:Fin 3) ≠ 1) cs (input D W)
  have hbits : (fun j : Fin p => cs ((input D W).coinIdx+j.val)) = bits := by
    funext j
    simp [cs,input,SRamState.setReg,sramInitState,sramCoinStream,j.isLt]
  have hu : (s.regs 0).val = u.val := by
    dsimp only [s,u]
    rw [h0,msbWordToFinEquiv_val]
    simp only [← hbits]
  have h2 : (s.regs 2).val = D := by
    dsimp only [s]
    rw [hr 2 (by decide) (by decide)]
    simp [input,SRamState.setReg,Nat.mod_eq_of_lt (by have := Nat.lt_two_pow_self (n := W); omega : D < 2^W)]
  let t := sramFinalState (finish p) cs s
  have he : (t.regs 0).val = ((u.val+1)*D-1)/2^p := finish_spec hD hw cs s h2 u hu
  have ht : (t.regs 0).val < D := by
    rw [he,Nat.div_lt_iff_lt_mul (Nat.two_pow_pos p),mul_comm D]
    have := Nat.mul_le_mul_right D (show u.val+1 ≤ 2^p from u.isLt)
    have : 0 < 2^p*D := Nat.mul_pos (Nat.two_pow_pos _) hD
    omega
  let i : Fin D := ⟨_,ht⟩
  change result hD t = _
  rw [show result hD t = i from dite_eq_left ht]
  symm
  apply (ramSampleCDF_RAM_val_eq_iff hD _
    (by rw [table hD]; simp) (by rw [table hD]; simp [Nat.mul_div_cancel_left _ hD])
    (by
      intro k
      rw [table hD, table hD]
      exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ k.val))) _ _).mpr
  rw [table hD,table hD]
  change i.val * 2^p / D ≤ u.val ∧ u.val < (i.val+1)*2^p / D
  have hi : i.val = ((u.val+1)*D-1)/2^p := he
  have hl := Nat.div_mul_le_self ((u.val+1)*D-1) (2^p)
  have hu' := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos p)).mp (Nat.lt_succ_self (((u.val+1)*D-1)/2^p))
  rw [← hi] at hl hu'
  have hp : 0 < (u.val+1)*D := Nat.mul_pos (Nat.succ_pos u.val) hD
  change (u.val+1)*D-1 < (i.val+1)*2^p at hu'
  constructor
  · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hD).mpr (hl.trans_lt (Nat.sub_lt hp (by decide))))
  · exact (Nat.le_div_iff_mul_le hD).mpr (show (u.val+1)*D ≤ (i.val+1)*2^p by omega)

noncomputable def law (hD : 0 < D) (p W : ℕ) :=
  sramOutDistWith p (machine p W) (input D W) (result hD)

lemma law_eq (hD : 0 < D) (hw : p+D+1 ≤ W) [Nonempty (Fin D)] :
    law hD p W = roundCumProbDist (unifProb (α := Fin D)) p := by
  rw [← ramSampleCDF_RAM_unifCumTable_eq_roundCumProbDist hD p]
  ext i
  rw [law,sramOutDistWith,probMap_apply,probMap_apply,Finset.sum_filter,Finset.sum_filter]
  conv_rhs => rw [← Equiv.sum_comp (revBitWordEquiv p)]
  refine Finset.sum_congr rfl fun b _ => ?_
  change (if result hD (sramFinalState (machine p W) (sramCoinStream 0 p b) (input D W)) = i
    then _ else _) = _
  rw [machine_eq hD hw b]
  rfl

end Pick

noncomputable def picksAt {d : Type} [Fintype d] [DecidableEq d] {B : ℕ} (W : ℕ) :
    (S : ℕ) → (Ms : Fin S → ℕ) → (∀ q, 0 < Ms q) → (p : ℕ) →
      AdaptiveBatchProtocol d (∀ q : Fin S, Fin (Ms q)) B
  | 0, _, _, _ => .halt (fun q => Fin.elim0 q)
  | S+1, Ms, h, p =>
      protoBind (picksAt W S (fun q => Ms q.castSucc) (fun q => h q.castSucc) p) fun pref =>
        protoMap (fun last => Fin.snoc pref last)
          (protoConstRand (h (Fin.last S)) (Pick.law (h (Fin.last S)) p W))

theorem picksAt_eq {d : Type} [Fintype d] [DecidableEq d] {B W : ℕ}
    (S : ℕ) (Ms : Fin S → ℕ) (h : ∀ q, 0 < Ms q) (p : ℕ) (hw : ∀ i, p+Ms i+1 ≤ W) :
    picksAt (d := d) (B := B) W S Ms h p = detPairPicks S Ms h p := by
  rw [detPairPicks_eq]
  induction S with
  | zero => rfl
  | succ S ih =>
    have : Nonempty (Fin (Ms (Fin.last S))) := ⟨⟨0,h (Fin.last S)⟩⟩
    dsimp only [picksAt,compiledOffsetCellsProto]
    rw [ih _ _ (fun q => hw q.castSucc)]
    exact congrArg (protoBind _) (funext fun pref => by rw [Pick.law_eq _ (hw (Fin.last S))])

def picksWidth (S : ℕ) (Ms : Fin S → ℕ) (p : ℕ) := p + max (2*S) (Finset.univ.sup Ms) + 1

noncomputable def picks {d : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (S : ℕ) (Ms : Fin S → ℕ) (h : ∀ q, 0 < Ms q) (p : ℕ) :=
  picksAt (d := d) (B := B) (picksWidth S Ms p) S Ms h p

theorem picks_eq {d : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (S : ℕ) (Ms : Fin S → ℕ) (h : ∀ q, 0 < Ms q) (p : ℕ) :
    picks (d := d) (B := B) S Ms h p = detPairPicks S Ms h p :=
  picksAt_eq _ _ _ _ fun i => by
    have hi := Finset.le_sup (f := Ms) (Finset.mem_univ i)
    unfold picksWidth
    omega

/-- Under the allocation bound, all labels use a common word width determined
by the row count and precision alone. -/
theorem picks_fixed {d : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (S : ℕ) (Ms : Fin S → ℕ) (h : ∀ q, 0 < Ms q) (p : ℕ)
    (hm : ∀ i, Ms i ≤ 2*S) :
    picks (d := d) (B := B) S Ms h p = picksAt (p+2*S+1) S Ms h p := by
  rw [picks,picksWidth,max_eq_left (Finset.sup_le fun i _ => hm i)]

def picksWork (S : ℕ) (Ms : Fin S → ℕ) (p : ℕ) :=
  let W := picksWidth S Ms p
  let P := Pick.machine p W
  S * (sramWorstBitOps P + NatExpr.syntaxNodes P + 3*W + sramMaxCoins P)

def picksBudget (U : ℕ) :=
  let w := 3*U+1
  U * ((8*U+4)*w + U + (16*w+16*w^2) + 32 + 3*w + U)

theorem picksBudget_poly : Poly picksBudget := by
  unfold picksBudget
  pair_poly

theorem picksWork_le {S U p : ℕ} {Ms : Fin S → ℕ}
    (hS : S ≤ U) (hm : ∀ i, Ms i ≤ U) (hp : p ≤ U) :
    picksWork S Ms p ≤ picksBudget U := by
  let W := picksWidth S Ms p
  have hW : W ≤ 3*U+1 := by
    have h : Finset.univ.sup Ms ≤ U := Finset.sup_le (fun i _ => hm i)
    unfold W picksWidth
    omega
  have hwidth : sramWordWidth W ≤ 3*U+1 := by unfold sramWordWidth; omega
  have h₁ := sramUnifDyadicDraw_worstBitOps (R := 3) (M_mem := 0) (W := W) p 0 1
  have h₂ : sramWorstBitOps (Pick.finish (W := W) p) ≤ 16*(3*U+1) + 16*(3*U+1)^2 := by
    have hsq := Nat.pow_le_pow_left hwidth 2
    simp only [Pick.finish,SRamProg.seqList,sramWorstBitOps,sramInstrCost,sramAluCost,sramMulCost]
    omega
  have hc : sramMaxCoins (Pick.machine p W) = p := by
    simp [Pick.machine,Pick.finish,SRamProg.seqList,sramMaxCoins,sramInstrCoins,sramUnifDyadicDraw_maxCoins]
  have hn : NatExpr.syntaxNodes (Pick.machine p W) ≤ 32 := by
    simp [Pick.machine,Pick.finish,SRamProg.seqList,NatExpr.syntaxNodes,sramUnifDyadicDraw]
  have hb : sramWorstBitOps (Pick.machine p W) ≤ (8*U+4)*(3*U+1) + U + (16*(3*U+1)+16*(3*U+1)^2) :=
    Nat.add_le_add (h₁.trans (Nat.add_le_add (Nat.mul_le_mul (by omega) hwidth) hp)) h₂
  exact Nat.mul_le_mul hS (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hb hn)
    (Nat.mul_le_mul_left 3 hW)) (hc.trans_le hp))

end WUP.PauliTomography.UniformPair
