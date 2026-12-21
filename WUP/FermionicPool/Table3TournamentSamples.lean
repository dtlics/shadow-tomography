import WUP.FermionicPool.Table3TournamentGenerated
import WUP.FermionicPool.Table3DedicatedQuantized
import WUP.FermionicPool.Table3DecisionTournament
import WUP.FermionicPool.Table3BitController

/-! # Empirical acquisition and paid finite records for one tournament round -/
namespace WUP.FermionicPool.Tournament
open WUP.Foundations DecisionRound Table3Schedule
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {n : ℕ} {isOcc : Fin n → Bool}

def means {N : ℕ} (out : DedicatedSamples n (2*N)) : ComponentEstimates n :=
  fun i T => (out i T).mean

def Captured (hn : 1 ≤ n) (H : FermionicObjective n) (I : Finset (Fin (2*n)))
    (C : Finset (ExcitationCandidate n isOcc)) (ε a p : ℝ)
    (Q : Table3Controller n 1 (DedicatedSamples n (2*tournamentCopies hn H I C ε a p))) : Prop :=
  let N := tournamentCopies hn H I C ε a p
  let D := Fintype.card H.ι
  ∃ S : Table3Schedule H (DedicatedSamples n (2*N)) 1,
    schedMap (means (N := N)) 0 S = tournamentAcquisition hn H I C ε a p ∧
    ShotTreeSound D (dyadicPrecisionBits n D N p) N ((2*n)^3+1)
      (2*n * indexPlanWork n + N * row1RouteUnit n D) Q.erase S.toIdeal

theorem captured_exists (hn : 1 ≤ n) (H : FermionicObjective n) (I : Finset (Fin (2*n)))
    (C : Finset (ExcitationCandidate n isOcc)) (ε a p : ℝ) :
    ∃ Q, Captured hn H I C ε a p Q := by
  let N := tournamentCopies hn H I C ε a p
  let D := Fintype.card H.ι
  let Ns := tournIndexCopies hn H I C ε (a/2) p
  have hle (i) : Ns i ≤ N := Finset.single_le_sum
    (f := Ns) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  obtain ⟨V,hv,ev⟩ := planLibrary.seqLift hn H I C ε (a/2) p N hle
  obtain ⟨Q,hQ⟩ := ev (dyadicPrecisionBits n D N p) (Nat.succ_pos _)
  exact ⟨Q,V,hv,hQ⟩

def sampleWork (n D N bits : ℕ) :=
  N * realizedShotWorkCap n D ((2*n)^3+1) bits + (2*n * indexPlanWork n + N * row1RouteUnit n D)

theorem Captured.spec {hn : 1 ≤ n} {H : FermionicObjective n} {I : Finset (Fin (2*n))}
    {C : Finset (ExcitationCandidate n isOcc)} {ε a p : ℝ} {Q}
    (h : Captured hn H I C ε a p Q) (hc : 1 < C.card)
    (hCI : ∀ c ∈ C, c.majoranaIndices ⊆ I)
    (hε : 0 < ε) (ha : 0 < a) (hp : 0 < p) (hp' : p < 1)
    (star : ExcitationCandidate n isOcc) (hs : star ∈ C) :
    let N := tournamentCopies hn H I C ε a p
    let D := Fintype.card H.ι
    Rows12Spec Q.erase N (sampleWork n D N (dyadicPrecisionBits n D N p)) (97*p)
      (fun ρ out => GoodScores H ρ C star (a/2*ε) (means out)) := by
  intro N D
  obtain ⟨S,hS,ht,hcop,hpk,ho,hw,htv⟩ := h
  refine ⟨ht, fun t => Nat.cast_le.mpr (hcop t), hpk, ho, fun t => Nat.cast_le.mpr (hw t), ?_⟩
  intro ρ
  have hstat := scores_fail_le hn H I C (not_le.mpr hc) hCI hε (by positivity : 0 < a/2) hp hp' ρ hs
  let E := GoodScores H ρ C star (a/2*ε)
  have hsl := Table3Schedule.dyadicPrecisionBits_slack_le n (Fintype.card H.ι) N hp
  have htv' := (abs_sub_le_iff.mp ((htv ρ (fun x => E (means x))).trans hsl)).2
  have he := congrArg Table3Schedule.toIdeal hS
  unfold tournamentAcquisition at he
  rw [schedMap_toIdeal, schedSeqFin_toIdeal] at he
  rw [probEvent_compl, probEvent_protocol_eq he.symm _ E, probEvent_protocolMap (E := E)] at hstat
  unfold E at hstat htv'
  linarith only [htv', hstat, hp]

end
end WUP.FermionicPool.Tournament
