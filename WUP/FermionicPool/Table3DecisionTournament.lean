import WUP.FermionicPool.Table3DecisionBounds
import WUP.FermionicPool.Table3DecisionPrune
import WUP.FermionicPool.Table3DecisionIndices

/-! # Stable tournament decisions with one rounding allowance

A half-sized raw tolerance leaves enough room for one tick of the clipped
signed record. The comparator and its tie rule are exact on those records.
-/
namespace WUP.FermionicPool
open WUP.Foundations DecisionRound
open scoped Classical
noncomputable section
variable {n B : ℕ} {isOcc : Fin n → Bool}

lemma candidateGradientBound (H : FermionicObjective n) (ρ : MState (QubitVec n))
    (c : ExcitationCandidate n isOcc) : |c.grad H ρ| ≤ 8 * H.lambdaH := by
  have h := c.estGrad_error_le H ρ (fun _ _ => 0)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) H.lambdaH_nonneg)
  simp only [ExcitationCandidate.estGrad, mul_zero, Finset.sum_const_zero, zero_sub, abs_neg] at h
  apply h
  intro p _
  have hz := H.componentZ_anticomm_sum_sq_le_one ρ p.1 {p.2}
    (fun _ h₁ _ h₂ hne => False.elim (hne ((Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm)))
  rw [Finset.sum_singleton] at hz
  have hza : |H.componentZ ρ p.1 p.2| ≤ 1 := by
    nlinarith only [hz, sq_abs (H.componentZ ρ p.1 p.2), abs_nonneg (H.componentZ ρ p.1 p.2)]
  exact (mul_le_mul_of_nonneg_left hza (H.commonWeight_nonneg _)).trans (by
    linarith [H.commonWeight_le_lambdaH p.1])

/-- Explicit polynomial envelope including signed loads and stable sorting. -/
theorem decisionWork_poly (K P : ℕ) :
    let W := P + 8 + 3*K
    decisionWork K (decisionWidth K P) ≤
      K*(5*(4*W) + 2*(W+W) + 16*W^2) +
      ((32*K*W^2 + (32*K+24)*W + 2*K*(W+W)) +
      ((33*K*K+4*K+4)*W + 8*K*K*(W+W))) := by
  intro W
  have hW : 1 ≤ W := by unfold W; omega
  have haddr : sramAddrWidth (3*K) ≤ W := by
    refine max_le hW ?_
    exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
      (decisionWidth_spec K P).1.le
  unfold decisionWork preloadCellCost sramAluCost sramMulCost table3ThresholdSortCost
    sramMemOpCost sramWordWidth
  rw [max_eq_right (show 1 ≤ decisionWidth K P from hW)]
  change K*(5*(4*W) + 2*(sramAddrWidth (3*K)+W) + 16*W^2) +
      ((32*K*W^2 + (32*K+24)*W + 2*K*(sramAddrWidth (3*K)+W)) +
      ((33*K*K+4*K+4)*W + 8*K*K*(sramAddrWidth (3*K)+W))) ≤ _
  gcongr

def tournamentBits (H : FermionicObjective n) (τ : ℝ) :=
  normBits (8*H.lambdaH/τ)

lemma tournamentScale_le (H : FermionicObjective n) {τ : ℝ} (ht : 0 < τ) :
    decisionScale (8*H.lambdaH) (tournamentBits H τ) ≤ τ/2 := by
  have hpow : 8 * (8*H.lambdaH / τ) ≤ (2 : ℝ) ^ tournamentBits H τ := by
    refine (Nat.le_ceil _).trans ?_
    have h : ⌈8 * (8*H.lambdaH / τ)⌉₊ ≤ 2 ^ tournamentBits H τ :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl
    exact_mod_cast h
  rw [← mul_div_assoc, div_le_iff₀ ht] at hpow
  rw [decisionScale, div_le_iff₀ (by positivity)]
  linarith [H.lambdaH_nonneg]


abbrev ComponentEstimates (n : ℕ) := Fin (2*n) → Finset (Fin (2*n)) → ℝ

def tournamentRecord (H : FermionicObjective n) (τ : ℝ) (est : ComponentEstimates n)
    (c : ExcitationCandidate n isOcc) : ℤ :=
  decisionRound (8*H.lambdaH) (tournamentBits H τ) (c.estGrad H est)

def tournamentState (C : Finset (ExcitationCandidate n isOcc)) (H : FermionicObjective n)
    (τ : ℝ) (est : ComponentEstimates n) :=
  decisionState (decisionWidth C.toList.length (tournamentBits H τ)) C (tournamentRecord H τ est)

def tournamentAcquisition (hn : 1 ≤ n) (H : FermionicObjective n) (I : Finset (Fin (2*n)))
    (C : Finset (ExcitationCandidate n isOcc)) (ε a p : ℝ) :=
  Table3Schedule.schedSeqFin (tournIndexSched hn H I C ε (a/2) p)

def tournamentCopies (hn : 1 ≤ n) (H : FermionicObjective n) (I : Finset (Fin (2*n)))
    (C : Finset (ExcitationCandidate n isOcc)) (ε a p : ℝ) :=
  ∑ i, tournIndexCopies hn H I C ε (a/2) p i

/-- Halving the raw tolerance costs a constant factor of four. -/
theorem tournamentCopies_le (hn : 1 ≤ n) (H : FermionicObjective n)
    (I : Finset (Fin (2*n))) (C : Finset (ExcitationCandidate n isOcc)) {ε a p : ℝ}
    (hε : 0 < ε) (ha : 0 < a) (hp : 0 < p) (hp' : p < 1) :
    (tournamentCopies hn H I C ε a p : ℝ) ≤
      52000 * Real.sqrt ((n : ℝ) * C.card) * a ^ (-2 : ℤ) * (Real.log (2 / p) + 1) *
        ∑ i ∈ I, (H.commonWeight i / ε) ^ 2 := by
  unfold tournamentCopies
  rw [Nat.cast_sum]
  refine (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => tournIndexCopies_real_le hn H I C hε (show 0 < a/2 by positivity) hp hp' i)).trans ?_
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
  have he : (a/2) ^ (-2 : ℤ) = 4 * a ^ (-2 : ℤ) := by
    norm_num [zpow_neg]; field_simp; norm_num
  rw [he]
  exact le_of_eq (by ring)

def tournamentPost (hn : 1 ≤ n) (H : FermionicObjective n) (I : Finset (Fin (2*n)))
    (C : Finset (ExcitationCandidate n isOcc)) (ε a p : ℝ) :=
  ∑ i, 32 * (2*n)^3 * (tournIndexCopies hn H I C ε (a/2) p i + 1)

def tournamentSamplingWork (hn : 1 ≤ n) (H : FermionicObjective n) (I : Finset (Fin (2*n)))
    (C : Finset (ExcitationCandidate n isOcc)) (ε a p : ℝ) (bits : ℕ) :=
  tournamentCopies hn H I C ε a p * realizedShotWorkCap n (Fintype.card H.ι) ((2*n)^3+1) bits +
    tournamentPost hn H I C ε a p

theorem tournamentAcquisition_spec (hn : 1 ≤ n) (H : FermionicObjective n) (I : Finset (Fin (2*n)))
    (C : Finset (ExcitationCandidate n isOcc)) (hc : 1 < C.card)
    (hCI : ∀ c ∈ C, c.majoranaIndices ⊆ I)
    {ε a p : ℝ} (hε : 0 < ε) (ha : 0 < a) (hp : 0 < p) (hp' : p < 1)
    (star : ExcitationCandidate n isOcc) (hs : star ∈ C) :
    let N := tournamentCopies hn H I C ε a p
    let bits := Table3Schedule.dyadicPrecisionBits n (Fintype.card H.ι) N p
    Rows12Spec ((tournamentAcquisition hn H I C ε a p).toPureCliffordRealized bits) N
      (tournamentSamplingWork hn H I C ε a p bits) (97*p)
      (fun ρ => GoodScores H ρ C star (a/2*ε)) := by
  intro N bits
  have hB := Table3Schedule.schedSeqFin_bounded
    (tournIndexSched hn H I C ε (a/2) p)
    (tournIndexCopies hn H I C ε (a/2) p)
    ((2*n)^3 + 1)
    (fun i => 32*(2*n)^3*(tournIndexCopies hn H I C ε (a/2) p i + 1))
    (fun i => tournIndexSched_bounded hn H I C ε (a/2) p i)
  obtain ⟨ht, hcop, hpk, ho, hw, htv⟩ :=
    Table3Schedule.toPureCliffordRealized_sound _ bits (Nat.succ_pos _) hB
  refine ⟨ht, fun t => Nat.cast_le.mpr (hcop t), hpk, ho, fun t => Nat.cast_le.mpr (hw t), ?_⟩
  intro ρ
  have hstat := scores_fail_le hn H I C (not_le.mpr hc) hCI hε (by positivity : 0 < a/2) hp hp' ρ hs
  let E := GoodScores H ρ C star (a/2*ε)
  have hsl := Table3Schedule.dyadicPrecisionBits_slack_le n (Fintype.card H.ι) N hp
  have htv' := (abs_sub_le_iff.mp ((htv ρ E).trans hsl)).2
  rw [probEvent_protocol_eq (Table3Schedule.schedSeqFin_toIdeal _) _ E] at htv'
  rw [probEvent_compl] at hstat
  unfold tournamentAcquisition
  unfold E at htv'
  linarith only [htv', hstat, hp]


/-- The same compilation gives a marginal bound for each reference candidate.
It keeps exactly half (rounded up), with the retention probability of the
median-elimination round up to the dyadic sampling allowance. -/
theorem realizedTournamentRound (hn : 1 ≤ n) (H : FermionicObjective n)
    (hl : 0 < H.lambdaH) (I : Finset (Fin (2*n)))
    (C : Finset (ExcitationCandidate n isOcc)) (hc : 1 < C.card)
    (hCI : ∀ c ∈ C, c.majoranaIndices ⊆ I)
    {ε a p : ℝ} (hε : 0 < ε) (ha : 0 < a) (hp : 0 < p) (hp' : p < 1) :
    let N := tournamentCopies hn H I C ε a p
    let bits := Table3Schedule.dyadicPrecisionBits n (Fintype.card H.ι) N p
    let Q := (tournamentAcquisition hn H I C ε a p).toPureCliffordRealized bits
    let K := C.toList.length
    let W := decisionWidth K (tournamentBits H (a*ε))
    let k := (C.card+1)/2
    ∃ q : SRamProg 11 (3*K) W, sramMaxCoins q = 0 ∧ sramWorstBitOps q ≤ decisionWork K W ∧
      (∀ est : ComponentEstimates n, decisionTop C k
        (sramFinalState q (fun _ => false) (tournamentState C H (a*ε) est)) =
        keepTopK C (fun c => |decisionEstimate (8*H.lambdaH) (tournamentBits H (a*ε))
          (c.estGrad H est)|) k) ∧
      ∀ star ∈ C, Rows12Spec (finishDecision Q q (tournamentState C H (a*ε)) (decisionTop C k))
        N ((tournamentSamplingWork hn H I C ε a p bits : ℝ) + decisionWork K W) (97*p)
        (fun ρ out => out ⊆ C ∧ out.card = k ∧
          ∃ c ∈ out, |star.grad H ρ| ≤ |c.grad H ρ| + 2*a*ε) := by
  intro N bits Q K W k
  let A := 8*H.lambdaH
  let P := tournamentBits H (a*ε)
  have hA : 0 < A := by unfold A; positivity
  have hs : 0 < decisionScale A P := by unfold decisionScale; positivity
  obtain ⟨hm, hw, hfit⟩ := decisionWidth_spec K P
  have hcut : decisionCut 0 (decisionScale A P) < 2^W := by
    have : decisionCut 0 (decisionScale A P) = 1 := by simp [decisionCut]
    rw [this]
    exact lt_trans (by decide : 1 < 2) hw
  obtain ⟨q, hq, hcost, hspec⟩ := decisionController C hm hw hcut
  refine ⟨q, hq, hcost, ?_, fun star hstar => ?_⟩
  · intro est
    let z : ExcitationCandidate n isOcc → ℤ := tournamentRecord H (a*ε) est
    have hz (c) (_ : c ∈ C) : 32 * (z c).natAbs < 2^W :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (decisionRound_bound hA P _)) hfit
    have hout := hspec z hz (fun _ => false) _ (decisionState_spec W C z)
    exact (hout.exact le_rfl hs (fun c => decisionScale A P * (z c : ℝ))
      (fun c _ => by rw [abs_mul, abs_of_pos hs, ← Int.cast_abs, Int.abs_eq_natAbs]; simp)).2 k
  have hh := tournamentAcquisition_spec hn H I C hc hCI hε ha hp hp' star hstar
  refine hh.finish q hq (tournamentState C H (a*ε)) (decisionTop C k)
    (Nat.cast_le.mpr hcost) ?_
  intro ρ est hgood
  let z : ExcitationCandidate n isOcc → ℤ := tournamentRecord H (a*ε) est
  have hz (c) (_ : c ∈ C) : 32 * (z c).natAbs < 2^W :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (decisionRound_bound hA P _)) hfit
  have hout := hspec z hz (fun _ => false) _ (decisionState_spec W C z)
  have hk : k ≤ C.card := by unfold k; omega
  have htop := (hout.exact le_rfl hs (fun c => decisionScale A P * (z c : ℝ))
    (fun c _ => by rw [abs_mul, abs_of_pos hs, ← Int.cast_abs, Int.abs_eq_natAbs]; simp)).2 k
  refine ⟨?_, ?_, ?_⟩
  · unfold tournamentState
    rw [htop]
    exact keepTopK_subset _ _ _
  · unfold tournamentState
    rw [htop]
    exact keepTopK_card _ _ hk
  · obtain ⟨c, hmem, hcomp⟩ := DecisionOutputs.retains
      (est := fun c => c.estGrad H est) (val := fun c => c.grad H ρ) (A := A) (P := P)
      hout hA (fun c _ => candidateGradientBound H ρ c) hk hstar
      (show 0 ≤ a/2*ε by positivity) hgood.1 hgood.2
    refine ⟨c, hmem, hcomp.trans ?_⟩
    have hscale : decisionScale A P ≤ a*ε/2 := tournamentScale_le H (mul_pos ha hε)
    linarith only [hscale]

end
end WUP.FermionicPool




