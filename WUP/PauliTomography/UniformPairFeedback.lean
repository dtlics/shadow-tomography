import WUP.PauliTomography.UniformPairPrediction

namespace WUP.PauliTomography.UniformPair
open WUP.Foundations WUP.InfoGain WUP.FeedbackInfo FeedbackRecord UniformPath

variable {n m G U : ℕ} {a : ℝ} {u : ℕ} {db : DetPairSavedBundle n m G}
    {p z : Fin m → RatPair} {d : ℕ}

def predict (r B t u i : ℕ) (j : Fin (2*(256*r)+1)) : RatExpr :=
  prediction r 2 j (fun k => observation r B t u i k.val)

variable {j : Fin (2*rotStep (pauliR a) 1+1)}
noncomputable abbrev readings (a : ℝ) (u : ℕ) (db : DetPairSavedBundle n m G) (p z : Fin m → RatPair)
    (h : Prefix a u db d) (k : Fin d) :=
  detPairReading a db.tExp u db.toIdeal p z k.val (depGet k.val k.isLt h)

theorem pred_valid (p z : Fin m → RatPair) (h : Prefix a u db d)
    (hd : d ≤ 2*(256*pauliR a)+1) (hj : j.val ≤ d)
    (Y : Fin (2*rotStep (pauliR a) 1+1) → Fin m → RatPair)
    (hY : ∀ (k : Fin j.val), Y ⟨k.val,k.isLt.trans j.isLt⟩ =
      readings a u db p z h ⟨k.val, k.isLt.trans_le hj⟩)
    (ht : db.tExp ≤ U) (hu : u ≤ U) (hR : pauliR a ≤ U) (hB : pairB a ≤ U) (i : Fin m) :
    RatExpr.Valid (tape a u db p z h) (memory m (pauliR a) (pairB a))
      (inputBits U) (predBound U)
      (predict (pauliR a) (pairB a) db.tExp u i.val (pairIndex j)) (detPairPred Y j i) := by
  unfold predict prediction detPairPred
  have hb := inputBits_lb U
  refine (pathPredExpr_valid (C := pathCoeffSize) (S := readingSize 0 0 (capacity U U) 1)
    (pairIndex j) (by omega) ?_ ?_).mono ?_
  · intro k
    refine ⟨pathCoeffExpr_rep .., ?_, ?_, pathCoeffExpr_size _ _ _ _ (by decide)⟩
    · rw [pathCoeffExpr_span]; exact Nat.zero_le _
    · exact (pathCoeffExpr_literal _ _ _ _ (by decide)).trans_lt
        (lt_of_le_of_lt (by unfold inputBits bits; omega :
          512*pauliR a+256 ≤ inputBits U) Nat.lt_two_pow_self)
  · intro k
    have hk := k.isLt.trans_le hj
    have hm := obs_bound i (hk.trans_le hd) hR hB ht hu
    refine ⟨?_, hm.1,hm.2.1,hm.2.2⟩
    dsimp only
    rw [hY k]
    exact observation_rep p z h hd ⟨_,hk⟩ i
  · unfold predBound predSize pathPredSize RatExpr.sumSize
    gcongr

theorem valid_fits {mem : ℕ → ℕ} {M K : ℕ} {q : RatPair} {x : RatExpr}
    (hv : RatExpr.Valid mem M (inputBits U) K x q) (hk : K ≤ syntaxBound U)
    (hm : ∀ i, mem i < 2^inputBits U) : Fits U q := by
  have hb := inputBits_lb U
  have hp := x.peak_lt (by omega : 0 < inputBits U) hv.lit (fun i _ => hm i)
  have hl : x.peak mem < 2^fieldBits U :=
    hp.trans_le (Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left _ (hv.size.trans hk)).trans
      (Nat.le_add_left _ _)))
  obtain ⟨hn,hd⟩ := hv.rep
  have hp₁ := x.num.pos.eval_le_peak mem
  have hp₂ := x.num.neg.eval_le_peak mem
  have hp₃ := x.den.eval_le_peak mem
  unfold Fits
  unfold IntExpr.eval at hn
  unfold RatExpr.peak IntExpr.peak at hl
  omega

theorem build_fits {U n m G : ℕ} (a : ℝ) (uExp : ℕ) (hr : 2 ≤ pauliR a)
    (db : DetPairSavedBundle n m G) (p z : Fin m → RatPair)
    (h : Prefix a uExp db (2*rotStep (pauliR a) 1+1))
    (hM : m ≤ U) (ht : db.tExp ≤ U) (hu : uExp ≤ U)
    (hR : pauliR a ≤ U) (hB : pairB a ≤ U)
    (hp : ∀ i, Small U (p i)) (hz : ∀ i, Small U (z i)) :
    let cc := detPairTransitionBuildCircuits a uExp hr db p z h
    (∀ j i, Fits U (cc.1.cHat j i)) ∧ (∀ j, Fits U (cc.2.c0 j)) ∧
      (∀ j i, Fits U (cc.2.cF j i)) := by
  let y := readings a uExp db p z h
  let P := fun j => detPairPred y j
  have hd : 2*rotStep (pauliR a) 1+1 ≤ 2*(256*pauliR a)+1 := by rw [rotStep_one_eq]
  have hv := fun (j : Fin (2*rotStep (pauliR a) 1+1)) =>
    pred_valid p z h hd (j := j) j.isLt.le y (fun _ => rfl) ht hu hR hB
  have hm := tape_lt h ht hu hp hz
  have hb := inputBits_lb U
  have hs : ∀ j i, Fits U (P j i) := fun j i =>
    valid_fits (hv j i) (by dsimp only [syntaxBound]; omega) hm
  have hF : ∀ j i, Fits U (fieldCoeffRat uExp (P j i)) := fun j i =>
    valid_fits (uniformFieldExpr_valid (by omega) (by omega) (hv j i))
      (by dsimp only [syntaxBound]; omega) hm
  have hC (j) : Fits U (pairVerifC0Rat uExp (P j)) := by
    have hc : 4*m < 2^inputBits U := lt_of_le_of_lt (by omega : 4*m ≤ inputBits U)
      Nat.lt_two_pow_self
    refine valid_fits (verifConstantExpr_valid (by omega) (by omega) hc (hv j)) ?_ hm
    unfold syntaxBound
    apply Nat.le_trans _ (Nat.le_add_left _ _)
    unfold RatExpr.sumSize
    gcongr
  dsimp only [detPairTransitionBuildCircuits]
  exact ⟨fun j i => hs ⟨j.val+1, by have hj : j.val < 256*pauliR a := j.isLt; have := rotStep_one_eq (pauliR a); omega⟩ i,
    fun j => hC ⟨rotStep (pauliR a) 1+j.val+1, by have hj : j.val < 256*pauliR a := j.isLt; have := rotStep_one_eq (pauliR a); omega⟩,
    fun j i => hF ⟨rotStep (pauliR a) 1+j.val+1, by have hj : j.val < 256*pauliR a := j.isLt; have := rotStep_one_eq (pauliR a); omega⟩ i⟩

end WUP.PauliTomography.UniformPair
