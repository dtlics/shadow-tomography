import WUP.FermionicPool.Table3ScoreBits
import WUP.FermionicPool.Table3EmpiricalAssembly
import WUP.FermionicPool.Table3DecisionController

/-! Signed candidate records for the dedicated selection stage. The inputs
are empirical sign streams and finite dyadic objective coefficients.
No real-valued gradient is rounded or compared by the controller. -/
namespace WUP.FermionicPool
open WUP.Foundations ScoreCircuit
set_option maxHeartbeats 1800000
variable {n N : ℕ} {isOcc : Fin n → Bool}

abbrev DedicatedSamples (n N : ℕ) := Fin (2*n) → Finset (Fin (2*n)) → EmpiricalScore N

noncomputable def dedicatedBits (N : ℕ) (L : ℝ) := scoreBits N (2*L)+5

noncomputable def dedicatedScale (N : ℕ) (H : FermionicObjective n) (ε : ℝ) : ℝ :=
  H.lambdaH / (4*2^scoreBits N (2*(H.lambdaH/ε)))

lemma dedicatedScale_pos (N : ℕ) (H : FermionicObjective n) (hlam : 0 < H.lambdaH) (ε : ℝ) :
    0 < dedicatedScale N H ε := by unfold dedicatedScale; positivity

namespace Dedicated

abbrev width (Q N : ℕ) := 2*(Q+3)+4*N

/-- Weighted dot product at the exact common scale. Each term uses the
four signed component streams for its support. -/
def dot (Q : ℕ) {m : ℕ} (a : Fin m → BitWord (width Q N))
    (A : Fin m → Fin 4 → BitWord (Q+1)) (s : Fin m → Fin 4 → EmpiricalScore N) :
    BitComp (BitWord (2*width Q N+m)) :=
  (BitComp.mapFin m fun i => scoreDot Q (A i) (s i)).bind fun y =>
    bitSignedDotAux (width Q N) m a y

def perCost (Q N : ℕ) : ℕ :=
  8*dotCost Q N + 32*8*(width Q N+8+1)^2 + 8*(2*width Q N+8+1)

lemma dot_steps (Q : ℕ) {m : ℕ} (hm : m ≤ 8) (a : Fin m → BitWord (width Q N))
    (A : Fin m → Fin 4 → BitWord (Q+1)) (s : Fin m → Fin 4 → EmpiricalScore N) :
    (dot Q a A s).steps ≤ 8*dotCost Q N + 32*8*(width Q N+8+1)^2 := by
  rw [dot,BitComp.bind_steps]
  refine Nat.add_le_add ((BitComp.mapFin_steps_le m _ _ (fun i => scoreDot_steps Q (A i) (s i))).trans
    (Nat.mul_le_mul_right _ hm)) ((bitSignedDotAux_steps_le _ _ _ _).trans ?_)
  gcongr

noncomputable def supp (c : ExcitationCandidate n isOcc) (j : Fin c.numWords) : PreloadWord n :=
  ⟨c.wordSupp j,c.wordSupp_card_two_or_four j⟩

noncomputable def candidate (Q : ℕ) (A : PreloadWord n → Fin 4 → BitWord (Q+1))
    (out : DedicatedSamples n N) (c : ExcitationCandidate n isOcc) :
    BitComp (BitWord (2*width Q N+c.numWords)) :=
  dot Q (fun j => intToWord _ (excWordCoeffInt c j)) (fun j => A (supp c j))
    (fun j => indexRows out (supp c j))

lemma candidate_val (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    (ε : ℝ) (out : DedicatedSamples n N) (c : ExcitationCandidate n isOcc) :
    let Q := scoreBits N (2*(H.lambdaH/ε))
    intWordToInt (candidate Q (scoreOracle Q H false) out c).val =
      ∑ j, excWordCoeffInt c j * quantizedSum H (ε/2) false (indexRows out) (supp c j) := by
  intro Q
  have hq : N ≤ Q := by unfold Q scoreBits; omega
  rw [candidate,dot,BitComp.bind_val,bitSignedDotAux_spec]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcoef : intWordToInt (intToWord (width Q N) (excWordCoeffInt c j)) =
      excWordCoeffInt c j := by
    have h := excWordCoeffInt_natAbs_le_four c j
    have hw : 5 ≤ width Q N := by unfold width; omega
    have hp : 4 < (2:ℤ)^(width Q N-1) :=
      lt_of_lt_of_le (by norm_num : (4:ℤ)<2^4)
        (pow_le_pow_right₀ (by norm_num) (by omega))
    have h' := intWordToInt_intToWord (w := width Q N-1) (z := excWordCoeffInt c j)
      (by omega) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ width Q N)] at h'
  rw [hcoef,BitComp.mapFin_val,scoreDot_val hq]
  have he : H.lambdaH / (ε/2) = 2*(H.lambdaH/ε) := by ring
  simp only [quantizedSum,he,scoreOracle_val Q H hlam]
  rfl


noncomputable def signed (Q W : ℕ) (A : PreloadWord n → Fin 4 → BitWord (Q+1))
    (out : DedicatedSamples n N) (c : ExcitationCandidate n isOcc) : BitComp (Fin (2^W)) :=
  (candidate Q A out c).bind fun x =>
    emit W (r := 2*width Q N+c.numWords-1) (fun i => x ⟨i.val,by
      have : 0 < width Q N := by unfold width; omega
      omega⟩)

lemma signed_val (Q W : ℕ) (A : PreloadWord n → Fin 4 → BitWord (Q+1))
    (out : DedicatedSamples n N) (c : ExcitationCandidate n isOcc) :
    (signed Q W A out c).val = signedRecord W (intWordToInt (candidate Q A out c).val) := by
  have hw : 0 < width Q N := by unfold width; omega
  rw [signed,BitComp.bind_val,emit_val,
    intWordToInt_cast (show 2*width Q N+c.numWords = 2*width Q N+c.numWords-1+1 by omega)]

lemma signed_steps (Q W : ℕ) (A : PreloadWord n → Fin 4 → BitWord (Q+1))
    (out : DedicatedSamples n N) (c : ExcitationCandidate n isOcc) :
    (signed Q W A out c).steps ≤ perCost Q N := by
  rw [signed,BitComp.bind_steps,perCost]
  refine Nat.add_le_add (dot_steps Q c.numWords_le_eight _ _ _) ((emit_steps _ _).trans ?_)
  have := c.numWords_le_eight
  have hw : 0 < width Q N := by unfold width; omega
  omega

lemma card_le (n : ℕ) (isOcc : Fin n → Bool) :
    Fintype.card (ExcitationCandidate n isOcc) ≤ n*n + (n*n)*(n*n) := by
  classical
  rw [Fintype.card_congr ExcitationCandidate.equivSubtype, Fintype.card_sum]
  have h (α : Type) [Fintype α] (p : α → Prop) [Fintype (Subtype p)] :
      Fintype.card (Subtype p) ≤ Fintype.card α :=
    Fintype.card_le_of_injective _ Subtype.val_injective
  refine Nat.add_le_add ((h _ _).trans ?_) ((h _ _).trans ?_) <;>
    simp only [Fintype.card_prod, Fintype.card_fin, le_refl]

end Dedicated
open Dedicated
noncomputable section

def dedicatedRecordCost (n N : ℕ) (L : ℝ) : ℕ :=
  3*(n*n+(n*n)*(n*n)) * perCost (scoreBits N (2*L)) N

def dedicatedRecords (isOcc : Fin n → Bool) (H : FermionicObjective n) (ε : ℝ)
    (out : DedicatedSamples n N) : BitComp (ExcitationCandidate n isOcc → ℤ) :=
  let e := Fintype.equivFin (ExcitationCandidate n isOcc)
  let Q := scoreBits N (2*(H.lambdaH/ε))
  (BitComp.mapFin _ (fun i =>
    (candidate Q (scoreOracle Q H false) out (e.symm i)).map intWordToInt)).map
    fun v c => v (e c)

lemma dedicatedRecords_val (H : FermionicObjective n) (ε : ℝ)
    (out : DedicatedSamples n N) (c : ExcitationCandidate n isOcc) :
    let Q := scoreBits N (2*(H.lambdaH/ε))
    (dedicatedRecords isOcc H ε out).val c =
      intWordToInt (candidate Q (scoreOracle Q H false) out c).val := by
  intro Q
  simp only [dedicatedRecords,BitComp.map_val,BitComp.mapFin_val]
  exact congrArg (fun d => intWordToInt (candidate Q (scoreOracle Q H false) out d).val)
    ((Fintype.equivFin _).symm_apply_apply c)

theorem dedicatedRecords_steps (isOcc : Fin n → Bool) (H : FermionicObjective n) (ε : ℝ)
    (out : DedicatedSamples n N) :
    (dedicatedRecords isOcc H ε out).steps ≤ dedicatedRecordCost n N (H.lambdaH/ε) := by
  unfold dedicatedRecords dedicatedRecordCost
  dsimp only [BitComp.map_steps]
  refine (BitComp.mapFin_steps_le _ _ _ ?_).trans (Nat.mul_le_mul_right _
    ((Dedicated.card_le n isOcc).trans (by omega)))
  intro i
  rw [BitComp.map_steps,perCost]
  exact (dot_steps _ (ExcitationCandidate.numWords_le_eight _) _ _ _).trans (Nat.le_add_right _ _)


def dedicatedSubsetState (C : Finset (ExcitationCandidate n isOcc)) (H : FermionicObjective n) (ε : ℝ)
    (out : DedicatedSamples n N) (W : ℕ) :
    BitComp (SRamState 11 (3*C.toList.length) W) :=
  let S := C
  let Q := scoreBits N (2*(H.lambdaH/ε))
  (BitComp.mapFin (3*S.toList.length) fun i =>
    if hi : i.val < S.toList.length then
      signed Q W (scoreOracle Q H false) out (S.toList.get ⟨i.val,hi⟩)
    else BitComp.pure (sramZero W)).map (sramInitState _ _ _)

theorem dedicatedSubsetState_val (C : Finset (ExcitationCandidate n isOcc)) (H : FermionicObjective n) (ε : ℝ)
    (out : DedicatedSamples n N) (W : ℕ) :
    (dedicatedSubsetState C H ε out W).val =
      decisionState W C (dedicatedRecords isOcc H ε out).val := by
  rw [dedicatedSubsetState,BitComp.map_val,decisionState]
  congr 1
  funext i
  rw [BitComp.mapFin_val]
  split
  · rw [signed_val,dedicatedRecords_val]
  · rfl

theorem dedicatedSubsetState_steps (C : Finset (ExcitationCandidate n isOcc)) (H : FermionicObjective n) (ε : ℝ)
    (out : DedicatedSamples n N) (W : ℕ) :
    (dedicatedSubsetState C H ε out W).steps ≤ dedicatedRecordCost n N (H.lambdaH/ε) := by
  unfold dedicatedSubsetState dedicatedRecordCost
  dsimp only [BitComp.map_steps]
  refine (BitComp.mapFin_steps_le _ _ _ ?_).trans (Nat.mul_le_mul_right _ ?_)
  · intro i
    split
    · exact signed_steps _ _ _ _ _
    · exact Nat.zero_le _
  · rw [Finset.length_toList]
    exact Nat.mul_le_mul_left _ ((Finset.card_le_univ C).trans (Dedicated.card_le n isOcc))

def dedicatedState (isOcc : Fin n → Bool) (H : FermionicObjective n) (ε : ℝ)
    (out : DedicatedSamples n N) (W : ℕ) :
    BitComp (SRamState 11 (3*(Finset.univ : Finset (ExcitationCandidate n isOcc)).toList.length) W) :=
  let S := (Finset.univ : Finset (ExcitationCandidate n isOcc))
  let Q := scoreBits N (2*(H.lambdaH/ε))
  (BitComp.mapFin (3*S.toList.length) fun i =>
    if hi : i.val < S.toList.length then
      signed Q W (scoreOracle Q H false) out (S.toList.get ⟨i.val,hi⟩)
    else BitComp.pure (sramZero W)).map (sramInitState _ _ _)

theorem dedicatedState_val (isOcc : Fin n → Bool) (H : FermionicObjective n) (ε : ℝ)
    (out : DedicatedSamples n N) (W : ℕ) :
    (dedicatedState isOcc H ε out W).val =
      decisionState W Finset.univ (dedicatedRecords isOcc H ε out).val := by
  rw [dedicatedState,BitComp.map_val,decisionState]
  congr 1
  funext i
  rw [BitComp.mapFin_val]
  split
  · rw [signed_val,dedicatedRecords_val]
  · rfl

theorem dedicatedState_steps (isOcc : Fin n → Bool) (H : FermionicObjective n) (ε : ℝ)
    (out : DedicatedSamples n N) (W : ℕ) :
    (dedicatedState isOcc H ε out W).steps ≤ dedicatedRecordCost n N (H.lambdaH/ε) := by
  unfold dedicatedState dedicatedRecordCost
  dsimp only [BitComp.map_steps]
  refine (BitComp.mapFin_steps_le _ _ _ ?_).trans (Nat.mul_le_mul_right _ ?_)
  · intro i
    split
    · exact signed_steps _ _ _ _ _
    · exact Nat.zero_le _
  · rw [Finset.length_toList,Finset.card_univ]
    exact Nat.mul_le_mul_left _ (Dedicated.card_le n isOcc)

lemma dedicatedRecords_eq (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    (ε : ℝ) (out : DedicatedSamples n N) (c : ExcitationCandidate n isOcc) :
    dedicatedScale N H ε * ((dedicatedRecords isOcc H ε out).val c : ℝ) =
      ∑ j, c.wordCoeff j * quantizedEstimate H (ε/2) false (indexRows out) (c.wordSupp j) := by
  rw [dedicatedRecords_val,candidate_val H hlam]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [excWordCoeffInt_eq,quantizedEstimate,dite_eq_left (c.wordSupp_card_two_or_four j)]
  unfold dedicatedScale
  rw [show H.lambdaH / (ε/2) = 2*(H.lambdaH/ε) by ring]
  unfold Dedicated.supp
  field_simp

theorem dedicatedRecords_err (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε)
    (out : DedicatedSamples n N) (c : ExcitationCandidate n isOcc) :
    |dedicatedScale N H ε * ((dedicatedRecords isOcc H ε out).val c : ℝ) -
      c.estGrad H (fun i T => (out i T).mean)| ≤ ε/16 := by
  rw [dedicatedRecords_eq H hlam,ExcitationCandidate.estGrad,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun j => |c.wordCoeff j| * ((ε/2)/16)) ?_).trans ?_)
  · intro j _
    rw [← mul_sub,abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h' : 1 ≤ H.lambdaH / (ε/2) := by rw [show H.lambdaH / (ε/2) = 2*(H.lambdaH/ε) by ring]; linarith
    have h := quantizedEstimate_err H hlam (by positivity : 0 < ε/2) h' false (indexRows out) (Dedicated.supp c j)
    rw [scoreEstimate_index] at h
    exact h
  · rw [← Finset.sum_mul,c.wordExpansion_spec.2.2.1]
    exact le_of_eq (by ring)


private lemma empiricalInt_abs (A : ℕ) (s : EmpiricalScore N) :
    |(empiricalInt A s : ℝ)| ≤ A := by
  unfold empiricalInt
  rw [Int.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun _ => ((A / s.count : ℕ) : ℝ)) ?_).trans ?_)
  · intro i _
    rw [Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    split <;> simp
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Nat.cast_mul]
    exact Nat.cast_le.mpr (Nat.mul_div_le A s.count)

private lemma quantizedSum_abs (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    (ε : ℝ) (s : Rows12Scores N n) (T : PreloadWord n) :
    |(quantizedSum H ε false s T : ℝ)| ≤ 4 * 2^scoreBits N (H.lambdaH/ε) := by
  let Q := scoreBits N (H.lambdaH/ε)
  unfold quantizedSum
  rw [Int.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun _ => (2 : ℝ)^Q) ?_).trans ?_)
  · intro j _
    refine (empiricalInt_abs _ _).trans ?_
    exact_mod_cast scoreNumerator_le Q (scoreWeight_nonneg H false T j) hlam
      (scoreWeight_le_lambdaH H false T j)
  · simp [Q]

theorem dedicatedRecords_le (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε : ℝ} (_hε : 0 < ε) (_hL : 1 ≤ H.lambdaH / ε)
    (out : DedicatedSamples n N) (c : ExcitationCandidate n isOcc) :
    ((dedicatedRecords isOcc H ε out).val c).natAbs ≤ 2^dedicatedBits N (H.lambdaH/ε) := by
  let Q := scoreBits N (2*(H.lambdaH/ε))
  apply (Nat.cast_le (α := ℝ)).mp
  have hz (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
    rw [← Int.cast_abs,Int.abs_eq_natAbs]; simp
  rw [hz,dedicatedRecords_val,candidate_val H hlam,Int.cast_sum,Nat.cast_pow,Nat.cast_ofNat]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun j => |c.wordCoeff j| * (16 * (2 : ℝ)^Q)) ?_).trans ?_)
  · intro j _
    rw [Int.cast_mul,excWordCoeffInt_eq,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
    have h := quantizedSum_abs H hlam (ε/2) (indexRows out) (Dedicated.supp c j)
    rw [show H.lambdaH/(ε/2) = 2*(H.lambdaH/ε) by ring] at h
    refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4 * |c.wordCoeff j|)).trans ?_
    exact le_of_eq (by unfold Q; ring)
  · rw [← Finset.sum_mul,c.wordExpansion_spec.2.2.1,dedicatedBits,pow_add]
    exact le_of_eq (by unfold Q; ring)


private lemma dedicatedQ_le (N : ℕ) {L : ℝ} (hL : 1 ≤ L) :
    (scoreBits N (2*L) : ℝ) ≤ N + 16*L + 5 := by
  have h0 : 0 ≤ L := by linarith
  have hclog (a : ℕ) : Nat.clog 2 a ≤ a :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
  have hp : (normBits (2*L) : ℝ) ≤ 8*(2*L)+1 :=
    (Nat.cast_le.mpr (hclog _)).trans (Nat.ceil_lt_add_one (by positivity : 0 ≤ 8*(2*L))).le
  unfold scoreBits
  push_cast
  linarith

theorem dedicatedBits_le (N : ℕ) {L : ℝ} (hL : 1 ≤ L) :
    (dedicatedBits N L : ℝ) ≤ N + 16*L + 10 := by
  unfold dedicatedBits
  push_cast
  linarith [dedicatedQ_le N hL]

def dedicatedRecordWork (n N L : ℝ) : ℝ :=
  let Q := N + 16*L + 5
  let D := 4*(32*(Q+1)^2) + 4*N*(2*(Q+3)) + 32*(4*N)*(Q+3+4*N+1)^2
  let B := 2*(Q+3)+4*N
  3*(n*n+(n*n)*(n*n)) * (8*D + 32*8*(B+8+1)^2 + 8*(2*B+8+1))

theorem dedicatedRecordCost_le (n N : ℕ) {L : ℝ} (hL : 1 ≤ L) :
    (dedicatedRecordCost n N L : ℝ) ≤ dedicatedRecordWork n N L := by
  have h0 : 0 ≤ L := by linarith
  have h := dedicatedQ_le N hL
  unfold dedicatedRecordCost dedicatedRecordWork perCost width dotCost
  dsimp only
  push_cast
  gcongr
  norm_num

theorem dedicatedRecordWork_mono {n N L n' N' L' : ℝ}
    (hn : 0 ≤ n) (hN : 0 ≤ N) (hL : 0 ≤ L)
    (hn' : n ≤ n') (hN' : N ≤ N') (hL' : L ≤ L') :
    dedicatedRecordWork n N L ≤ dedicatedRecordWork n' N' L' := by
  have := hn.trans hn'
  have := hN.trans hN'
  have := hL.trans hL'
  unfold dedicatedRecordWork
  dsimp only
  gcongr

end
end WUP.FermionicPool
