import WUP.FermionicPool.Table3DedicatedAcquisition
import WUP.FermionicPool.Table3DedicatedRates
import WUP.FermionicPool.Table3EmpiricalAssembly

noncomputable section
namespace WUP.FermionicPool.Dedicated
open WUP.Foundations Table3Schedule CostedBatchProtocol
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {n N : ℕ} {isOcc : Fin n → Bool}

abbrev Samples (n N : ℕ) :=
  (Finset (Fin (2*n)) → ℝ) × (Finset (Fin (2*n)) → EmpiricalScore N)

def means (y : Samples n N) : PairEstimates n := (y.1, fun T => (y.2 T).mean)

def firstPost (n D N : ℕ) := 2*n*pairsSelPost n D N

theorem firstSchedule (hn : 2 ≤ n) (H : FermionicObjective n) (ε δ : ℝ)
    (p : ℕ) (hp : 1 ≤ p) :
    let N := firstN H ε δ
    ∃ S : Table3Schedule H (Fin (2*n) → Samples n (2*N)) 2,
      S.Executed p N (2*(2*n)^3+1) (firstPost n (Fintype.card H.ι) N) ∧
      (schedMap (fun x j => means (x j)) 0 S).toIdeal =
        protocolSeqFin (fun i => (pairsSelIndexSched (by omega) H i ε (H.lambdaH/ε) δ).toIdeal) := by
  intro N
  let L := H.lambdaH/ε
  let Ni := fun i => pairsSelIndexCopies H i ε L δ
  let D := Fintype.card H.ι
  choose Si hbi hei using fun i => pairsSelIndexExecuted hn H i ε L δ p hp
  have hi : ∀ i, Ni i ≤ N := fun i =>
    Finset.single_le_sum (f := Ni) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  let f : (i : Fin (2*n)) → Samples n (2*Ni i) → Samples n (2*N) :=
    fun i x => (x.1, resizeRows (Nat.mul_le_mul_left 2 (hi i)) x.2)
  let W := fun i => schedMap (f i) 0 (Si i)
  refine ⟨schedSeqFin W, ?_, ?_⟩
  · have hw : ∀ i, (W i).Executed p (Ni i) (2*(2*n)^3+1) (pairsSelPost n D N) := fun i =>
      ((hbi i).mapWire (f i) 0).mono le_rfl le_rfl (pairsSelPost_mono le_rfl le_rfl (hi i))
    have hh := Executed.seqFinSum W Ni (fun _ => pairsSelPost n D N) hw
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hh
    exact hh
  · rw [scoreMap_seqFin means, schedSeqFin_toIdeal]
    apply congrArg protocolSeqFin
    funext i
    dsimp only [W]
    rw [scoreMap_map]
    exact hei i

def firstWork (H : FermionicObjective n) (ε δ : ℝ) : ℕ :=
  let N := firstN H ε δ
  let D := Fintype.card H.ι
  N * realizedShotWorkCap n D (2*(2*n)^3+1) (dyadicPrecisionBits n D N δ) +
    firstPost n D N

def firstGood (isOcc : Fin n → Bool) (H : FermionicObjective n) (ε : ℝ)
    (ρ : MState (QubitVec n)) (x : Fin (2*n) → Samples n N) : Prop :=
  ∃ c : ExcitationCandidate n isOcc, (∀ d : ExcitationCandidate n isOcc,
    |d.grad H ρ| ≤ |c.grad H ρ|) ∧ reliable H ρ c ε (fun i => means (x i))

theorem firstSpec (hn : 2 ≤ n)
    (hne : (Finset.univ : Finset (ExcitationCandidate n isOcc)).Nonempty)
    (H : FermionicObjective n) {ε δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH/ε)
    (hLn : H.lambdaH/ε < n) (hd : 0 < δ) (hd' : δ < 1) :
    let N := firstN H ε δ
    ∃ P : Table3Controller n 2 (Fin (2*n) → Samples n (2*N)),
      Rows12Spec P.erase N (firstWork H ε δ) δ (firstGood isOcc H ε) := by
  intro N
  let p := dyadicPrecisionBits n (Fintype.card H.ι) N δ
  obtain ⟨S, ⟨P, ht,hc,hq,ho,hw,hev⟩, heq⟩ :=
    firstSchedule hn H ε δ p (Nat.succ_pos _)
  refine ⟨P, ht, fun t => Nat.cast_le.mpr (hc t), hq, ho,
    fun t => Nat.cast_le.mpr (hw t), fun ρ => ?_⟩
  obtain ⟨c,_,hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (ExcitationCandidate n isOcc))
    (fun d => |d.grad H ρ|) hne
  let G : (Fin (2*n) → PairEstimates n) → Prop := reliable H ρ c ε
  let F : (Fin (2*n) → Samples n (2*N)) → Prop := fun y => G (fun i => means (y i))
  let sup := AdaptiveBatchProtocol.iidSupply (B := 2) ρ
  have hbad := reliable_fail_le hn H hε hL hLn hd hd' ρ c
  have hm : probEvent (S.toIdeal.transcriptLaw sup)
      (fun t => ¬ F (AdaptiveBatchProtocol.transcriptOut t)) ≤ δ/2 := by
    rw [← probEvent_protocolMap (fun x j => means (x j)) S.toIdeal sup (fun y => ¬ G y),
      ← schedMap_toIdeal _ 0, probEvent_protocol_eq heq _ (fun y => ¬ G y)]
    exact hbad
  rw [probEvent_compl] at hm
  have htv := (abs_le.mp ((hev ρ F).trans
    (dyadicPrecisionBits_slack_le n (Fintype.card H.ι) N hd))).1
  refine le_trans ?_ (probEvent_mono (P.erase.transcriptLaw sup)
    (E := fun t => F (transcriptOut t)) (fun _ hh => ⟨c, fun d => hmax d (Finset.mem_univ d), hh⟩))
  dsimp only [sup] at *
  linarith only [hm,htv]

end WUP.FermionicPool.Dedicated
