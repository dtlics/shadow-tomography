import WUP.PauliTomography.UniformReadoutTotal

namespace WUP.PauliTomography.FeedbackRecord
open WUP.Foundations

def updateWidth (n J V : ℕ) := off n J V + rowPassPeak J V + 3

def updateInput {n J V : ℕ} (P : PauliString n) (xs : Fin J → Fin n → Qubit × Qubit)
    (ys : Fin V → Fin n → Qubit × Qubit) :=
  state (rowPassSize n J V) (off n J V) (updateWidth n J V) (encode P xs ys (fun _ => 0))

def codeP (n J V : ℕ) :=
  (rowTallyExpr n 0 J n).compile (rowPassSize n J V) (off n J V) (updateWidth n J V)

def codeZ (n J V : ℕ) :=
  (rowTallyExpr n 0 V (n+J*(2*n))).compile (rowPassSize n J V) (off n J V) (updateWidth n J V)

def codePass (n J V : ℕ) :=
  (rowPassExpr n 0 J V n (n+J*(2*n))).compile (rowPassSize n J V) (off n J V) (updateWidth n J V) 0

theorem update_resources (n J V : ℕ) :
    let S := rowPassSize n J V
    let M := off n J V
    let W := updateWidth n J V
    ∀ code ∈ [codeP n J V, codeZ n J V, codePass n J V],
      sramMaxCoins code = 0 ∧ sramWorstBitOps code ≤ S * NatExpr.unitCost M W ∧
      NatExpr.syntaxNodes code ≤ 7*S + 2 := by
  intro S M W code hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  have h : ∀ e : RatExpr, e.size ≤ S →
      sramMaxCoins (e.compile S M W) = 0 ∧
      sramWorstBitOps (e.compile S M W) ≤ S * NatExpr.unitCost M W ∧
      NatExpr.syntaxNodes (e.compile S M W) ≤ 7*S + 2 := by
    intro e he
    obtain ⟨ha,hb,hc⟩ := e.compile_resources S M W
    exact ⟨ha,hb.trans (Nat.mul_le_mul_right _ he),hc.trans (by omega)⟩
  rcases hc with rfl|rfl|rfl
  · exact h _ ((rowTallyExpr_bound n 0 J n).1.trans (by unfold S rowPassSize; omega))
  · exact h _ ((rowTallyExpr_bound n 0 V (n+J*(2*n))).1.trans (by unfold S rowPassSize; omega))
  · have he := (rowPassExpr_bound n 0 J V n (n+J*(2*n))).1
    obtain ⟨ha,hb,hc⟩ := (rowPassExpr n 0 J V n (n+J*(2*n))).compile_resources S M W 0
    exact ⟨ha,hb.trans (Nat.mul_le_mul_right _ he),hc.trans (Nat.le.step (Nat.le.step (Nat.mul_le_mul_left _ he)))⟩

theorem update_all {n J V : ℕ} (P : PauliString n) (xs : Fin J → Fin n → Qubit × Qubit)
    (ys : Fin V → Fin n → Qubit × Qubit) (hJ : 0 < J) (hV : 0 < V) :
    let st := updateInput P xs ys
    let p := bellTallyRat hJ P xs
    let z := bellTallyRat hV P ys
    ∀ cs,
      RatExpr.Holds p st (execSRam (codeP n J V) cs st).1 ∧
      RatExpr.Holds z st (execSRam (codeZ n J V) cs st).1 ∧
      NatExpr.Holds 0 (((p.mul ⟨1,2,by decide⟩).leCheck z.abs).toNat) st
        (execSRam (codePass n J V) cs st).1 := by
  intro st p z cs
  let m := encode P xs ys (fun _ => 0)
  let W := updateWidth n J V
  have hW : 3 ≤ W := by unfold W updateWidth; omega
  have h4 : 4 ≤ 2^W := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ W)
  obtain ⟨hL,hX,hY,_⟩ := encode_spec P xs ys (fun _ => 0)
  have hl : PauliRow (words st) 0 P := by
    intro i
    exact read_state m _ (by unfold off; omega) (hL i) ((pauliDigit_lt _).trans_le h4)
  have hx : BellRows (words st) n xs := state_bell hX (by unfold off; omega) (le_trans (by decide : 2 ≤ 4) h4)
  have hy : BellRows (words st) (n+J*(2*n)) ys := state_bell hY le_rfl (le_trans (by decide : 2 ≤ 4) h4)
  have ha : rowPassSpan n 0 J V n (n+J*(2*n)) < 2^W := by
    refine lt_of_le_of_lt ?_ (Nat.lt_two_pow_self : W < 2^W)
    unfold rowPassSpan rowTallySpan W updateWidth off
    omega
  have hk : rowPassPeak J V < 2^W := (show rowPassPeak J V ≤ W by unfold W updateWidth; omega).trans_lt
    Nat.lt_two_pow_self
  obtain ⟨hz,hp,hpass⟩ := retry_update (M := off n J V) hl hJ hV hx hy rfl
    le_rfl (by omega : 1 ≤ W) ha hk
  exact ⟨hp.2.2.2 cs st (fun _ _ => rfl), hz.2.2.2 cs st (fun _ _ => rfl),
    hpass cs st (fun _ _ => rfl)⟩

/-- All coordinates of a reached transition use one comparison record, including
    the coordinates that did not pass. The three programs are independent of
    the labels, the pilot, the transcript and the comparison outcomes. -/
theorem transition_all {n m G J : ℕ} (synth : UniformFiniteSynth1)
    (aExp uExp E : ℕ) (dbun : DetSavedGroupBundle n m G) (p z : Fin m → RatPair)
    (R_trot p_sk p_bits : ℕ) (xs : Fin J → Fin n → Qubit × Qubit) (hJ : 0 < J)
    (hp : ∀ i, p i = bellTallyRat hJ (dbun.P_pos i) xs)
    (τ : AdaptiveBatchProtocol.Transcript
      (detOneTransitionProto synth aExp uExp E dbun p z R_trot p_sk p_bits)) :
    let V := pauliV ((2 : ℝ) ^ (-(aExp : ℤ))) E
    let o := AdaptiveBatchProtocol.transcriptOut τ
    ∃ ys : Fin V → Fin n → Qubit × Qubit, ∀ i,
      let st := updateInput (dbun.P_pos i) xs ys
      ∀ cs,
        RatExpr.Holds (p i) st (execSRam (codeP n J V) cs st).1 ∧
        RatExpr.Holds (o.zNewRat i) st (execSRam (codeZ n J V) cs st).1 ∧
        NatExpr.Holds 0 (o.passed i).toNat st (execSRam (codePass n J V) cs st).1 := by
  intro V o
  obtain ⟨ys,hys⟩ := transition_record synth aExp uExp E dbun p z R_trot p_sk p_bits τ
  refine ⟨ys,fun i => ?_⟩
  unfold o
  rw [(hys i).2, (hys i).1, hp]
  exact update_all (dbun.P_pos i) xs ys hJ (le_max_left 1 _)

end WUP.PauliTomography.FeedbackRecord

