import WUP.FermionicPool.Table3TournamentSamples

/-! # Stable shortlist computation on bounded empirical records -/
namespace WUP.FermionicPool.Tournament
open WUP.Foundations DecisionRound Table3Schedule
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

variable {n N : ℕ} {isOcc : Fin n → Bool}

def finiteEstimate (H : FermionicObjective n) (τ : ℝ)
    (out : DedicatedSamples n N) (c : ExcitationCandidate n isOcc) :=
  dedicatedScale N H τ * ((dedicatedRecords isOcc H τ out).val c : ℝ)

lemma finiteEstimate_retains (H : FermionicObjective n) (hl : 0 < H.lambdaH)
    (C : Finset (ExcitationCandidate n isOcc)) (hc : 1 < C.card)
    {a ε τ : ℝ} (ht : 0 < τ) (ht' : τ ≤ a*ε) (hL : 1 ≤ H.lambdaH / τ)
    {star : ExcitationCandidate n isOcc} (hstar : star ∈ C)
    (ρ : MState (QubitVec n)) (out : DedicatedSamples n (2*N))
    (hg : GoodScores H ρ C star (a/2*ε) (means (N := N) out)) :
    ∃ c ∈ keepTopK C (fun c => |finiteEstimate H τ out c|) ((C.card+1)/2),
      |star.grad H ρ| ≤ |c.grad H ρ| + 2*a*ε := by
  have he (c : ExcitationCandidate n isOcc)
      (h : |c.estGrad H (means (N := N) out) - c.grad H ρ| ≤ a/2*ε) :
      |finiteEstimate H τ out c - c.grad H ρ| ≤ a*ε := by
    refine (abs_sub_le _ (c.estGrad H (means (N := N) out)) _).trans ?_
    exact (add_le_add (dedicatedRecords_err H hl ht hL out c) h).trans (by linarith)
  rw [mul_assoc]
  refine keepTopK_approx_max C (finiteEstimate H τ out) (fun c => c.grad H ρ)
    (by omega) hstar (ht.le.trans ht') (he star hg.1) ?_
  refine lt_of_le_of_lt (Finset.card_le_card ?_) hg.2
  intro c h
  obtain ⟨hm,hbad⟩ := Finset.mem_filter.mp h
  exact Finset.mem_filter.mpr ⟨hm, lt_of_not_ge (fun h => hbad.not_ge (he c h))⟩

def recordWidth (K N : ℕ) (L : ℝ) := decisionWidth K (dedicatedBits (2*N) L)

def ingest (C : Finset (ExcitationCandidate n isOcc)) (H : FermionicObjective n)
    (τ : ℝ) (N : ℕ) (out : DedicatedSamples n (2*N)) :=
  dedicatedSubsetState C H τ out (recordWidth C.toList.length N (H.lambdaH/τ))

def paidRound (hn : 1 ≤ n) (H : FermionicObjective n) (I : Finset (Fin (2*n)))
    (C : Finset (ExcitationCandidate n isOcc)) (ε a p : ℝ)
    (P : CostedBatchProtocol (QubitVec n) (Finset (ExcitationCandidate n isOcc)) 1) : Prop :=
  let N := tournamentCopies hn H I C ε a p
  let K := C.toList.length
  let τ := min (a*ε) H.lambdaH
  let W := recordWidth K N (H.lambdaH/τ)
  let k := (C.card+1)/2
  ∃ (Q : Table3Controller n 1 (DedicatedSamples n (2*N))) (q : SRamProg 11 (3*K) W),
    Captured hn H I C ε a p Q ∧
    sramMaxCoins q = 0 ∧ sramWorstBitOps q ≤ decisionWork K W ∧
    (∀ out, decisionTop C k (sramFinalState q (fun _ => false) (ingest C H τ N out).val) =
      keepTopK C (fun c => |finiteEstimate H τ out c|) k) ∧
    P = finishDecision (appendBitComputation Q.erase (ingest C H τ N)) q id (decisionTop C k)

def paidWork (n D N K bits : ℕ) (L : ℝ) :=
  sampleWork n D N bits + dedicatedRecordCost n (2*N) L + decisionWork K (recordWidth K N L)

theorem paidRound_exists (hn : 1 ≤ n) (H : FermionicObjective n)
    (hl : 0 < H.lambdaH) (I : Finset (Fin (2*n)))
    (C : Finset (ExcitationCandidate n isOcc)) (hc : 1 < C.card)
    (hCI : ∀ c ∈ C, c.majoranaIndices ⊆ I)
    {ε a p : ℝ} (hε : 0 < ε) (ha : 0 < a) (hp : 0 < p) (hp' : p < 1) :
    let N := tournamentCopies hn H I C ε a p
    let D := Fintype.card H.ι
    let bits := dyadicPrecisionBits n D N p
    let K := C.toList.length
    let τ := min (a*ε) H.lambdaH
    let k := (C.card+1)/2
    ∃ P, paidRound hn H I C ε a p P ∧ ∀ star ∈ C,
      Rows12Spec P N (paidWork n D N K bits (H.lambdaH/τ)) (97*p)
        (fun ρ out => out ⊆ C ∧ out.card = k ∧
          ∃ c ∈ out, |star.grad H ρ| ≤ |c.grad H ρ| + 2*a*ε) := by
  intro N D bits K τ k
  obtain ⟨Q,hQ⟩ := captured_exists hn H I C ε a p
  let W := recordWidth K N (H.lambdaH/τ)
  have ht : 0 < τ := lt_min (mul_pos ha hε) hl
  have hL : 1 ≤ H.lambdaH / τ := (one_le_div ht).mpr (min_le_right _ _)
  have hs := dedicatedScale_pos (2*N) H hl τ
  obtain ⟨hm, hw, hfit⟩ := decisionWidth_spec K (dedicatedBits (2*N) (H.lambdaH/τ))
  have hcut : decisionCut 0 (dedicatedScale (2*N) H τ) < 2^W := by
    simp only [decisionCut, zero_div, Nat.floor_zero, zero_add]
    exact lt_trans (by decide : 1 < 2) hw
  obtain ⟨q,hq,hcost,hspec⟩ := decisionController C hm hw hcut
  have hexact (out) : decisionTop C k
      (sramFinalState q (fun _ => false) (ingest C H τ N out).val) =
      keepTopK C (fun c => |finiteEstimate H τ out c|) k := by
    unfold ingest
    rw [dedicatedSubsetState_val]
    let z := (dedicatedRecords isOcc H τ out).val
    have hz (c) (_ : c ∈ C) : 32 * (z c).natAbs < 2^W :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (dedicatedRecords_le H hl ht hL out c)) hfit
    have hout := hspec z hz (fun _ => false) _ (decisionState_spec W C z)
    exact (hout.exact le_rfl hs (finiteEstimate H τ out)
      (fun c _ => by unfold finiteEstimate; rw [abs_mul, abs_of_pos hs, ← Int.cast_abs,
        Int.abs_eq_natAbs]; simp [z])).2 k
  let R := appendBitComputation Q.erase (ingest C H τ N)
  refine ⟨finishDecision R q id (decisionTop C k), ⟨Q,q,hQ,hq,hcost,hexact,rfl⟩, ?_⟩
  intro star hstar
  have h := hQ.spec hc hCI hε ha hp hp' star hstar
  have hr : Rows12Spec R N ((sampleWork n D N bits : ℝ) +
      dedicatedRecordCost n (2*N) (H.lambdaH/τ)) (97*p)
      (fun ρ s => ∃ out, s = (ingest C H τ N out).val ∧
        GoodScores H ρ C star (a/2*ε) (means (N := N) out)) :=
    h.compute (ingest C H τ N) (fun out =>
      Nat.cast_le.mpr (dedicatedSubsetState_steps C H τ out W)) (fun _ out h => ⟨out,rfl,h⟩)
  unfold paidWork
  rw [Nat.cast_add, Nat.cast_add]
  refine hr.finish q hq id (decisionTop C k) (Nat.cast_le.mpr hcost) ?_
  rintro ρ s ⟨out,rfl,hg⟩
  rw [id_eq, hexact]
  exact ⟨keepTopK_subset _ _ _, keepTopK_card _ _ (by unfold k; omega),
    finiteEstimate_retains H hl C hc ht (min_le_left _ _) hL hstar ρ out hg⟩

end
end WUP.FermionicPool.Tournament
