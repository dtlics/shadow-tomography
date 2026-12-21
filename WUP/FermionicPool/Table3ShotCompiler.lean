import WUP.FermionicPool.Table3GroupInit
import WUP.FermionicPool.Table3ShotSchedule

namespace WUP.FermionicPool
open WUP.Foundations CostedBatchProtocol
set_option maxHeartbeats 1500000

/-- Exact shot specifications used by schedule induction. -/
structure PureShotLibrary : Prop where
  groupShot : ∀ {n B k : ℕ} (h1 : 1 ≤ B) (H : FermionicObjective n)
    (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    (G : Fin k → Finset (Fin (2 * n)))
    (hcomm : ∀ r s : Fin k, majoranaWord n (G r) * majoranaWord n (G s) =
      majoranaWord n (G s) * majoranaWord n (G r))
    {pBits : ℕ} (hp : 1 ≤ pBits),
    let M_mem := grpMemSize n (Fintype.card H.ι) k
    let W := shotW n (Fintype.card H.ι) k pBits
    let init := (groupInit H i hi G pBits).val
    ∃ (P : RealizedProtocol n B 24 M_mem W)
      (extract : SRamState 24 M_mem W → Fin (Fintype.card (H.ι × (Fin k → Bool)))),
      isPureCliffordStatic P ∧
      AllExecutedCircuitsPureClifford P init ∧
      P.worstCopies = 1 ∧
      P.worstPeakQubits = n ∧
      P.worstGates = 4 * n ^ 2 + 8 * n + 2 ∧
      2 * Fintype.card H.ι * sramMemOpCost M_mem W ≤ P.worstBitOps ∧
      P.worstBitOps + (groupInit H i hi G pBits).steps ≤ realizedShotBitOpsCap n (Fintype.card H.ι) k pBits ∧
      ∀ ρ : MState (QubitVec n),
        tvDist
          (probMap (fun τ => extract (CostedBatchProtocol.transcriptOut τ))
            ((P.toCosted init).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)))
          ((shiftedGroupPOVM H i hi G hcomm).measure (ρ ⊗ᴹ^ 1)) ≤
          (Fintype.card H.ι : ℝ) * (2 : ℝ) ^ (-(pBits : ℝ))
  bellShot : ∀ {n B m : ℕ} (h2 : 2 ≤ B) (H : FermionicObjective n)
    (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    (L : Fin m → Finset (Fin (2 * n)))
    {pBits : ℕ} (hp : 1 ≤ pBits),
    ∃ (M_mem W : ℕ) (P : RealizedProtocol n B 24 M_mem W) (init : SRamState 24 M_mem W)
      (extract : SRamState 24 M_mem W → Fin (Fintype.card ((H.ι × H.ι) × (Fin m → Bool)))),
      isPureCliffordStatic P ∧
      AllExecutedCircuitsPureClifford P init ∧
      P.worstCopies = 2 ∧
      P.worstPeakQubits = 2 * n ∧
      P.worstGates = 18 * n + 4 ∧
      2 * Fintype.card H.ι * sramMemOpCost M_mem W ≤ P.worstBitOps ∧
      P.worstBitOps ≤ realizedShotBitOpsCap n (Fintype.card H.ι) m pBits ∧
      ∀ ρ : MState (QubitVec n),
        tvDist
          (probMap (fun τ => extract (CostedBatchProtocol.transcriptOut τ))
            ((P.toCosted init).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)))
          ((shiftedBellPOVM H i hi L).measure (ρ ⊗ᴹ^ 2)) ≤
          2 * (Fintype.card H.ι : ℝ) * (2 : ℝ) ^ (-(pBits : ℝ))
  matchShot : ∀ {n B : ℕ} (h1 : 1 ≤ B) (H : FermionicObjective n)
    (hlam : 0 < H.lambdaH) {pBits : ℕ} (hp : 1 ≤ pBits),
    ∃ (M_mem W : ℕ) (P : RealizedProtocol n B 24 M_mem W) (init : SRamState 24 M_mem W)
      (extract : SRamState 24 M_mem W →
        Fin (Fintype.card ((Equiv.Perm (Fin (2 * n)) × (H.ι × Bool)) × (Fin n → Bool)))),
      isPureCliffordStatic P ∧
      AllExecutedCircuitsPureClifford P init ∧
      P.worstCopies = 1 ∧
      P.worstPeakQubits = n ∧
      P.worstGates = 16 * n ^ 2 + 12 * n + 2 ∧
      2 * Fintype.card H.ι * sramMemOpCost M_mem W ≤ P.worstBitOps ∧
      P.worstBitOps ≤ realizedShotBitOpsCap n (Fintype.card H.ι) n pBits ∧
      ∀ ρ : MState (QubitVec n),
        tvDist
          (probMap (fun τ => extract (CostedBatchProtocol.transcriptOut τ))
            ((P.toCosted init).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)))
          ((randomMatchingPOVM H hlam).measure (ρ ⊗ᴹ^ 1)) ≤
          ((Fintype.card H.ι : ℝ) + 4 * (n : ℝ) ^ 2) * (2 : ℝ) ^ (-(pBits : ℝ))

namespace Table3Schedule

theorem pureShotTree_exists (lib : PureShotLibrary)
    {n : ℕ} {H : FermionicObjective n} {Out : Type} {B : ℕ}
    (S : Table3Schedule H Out B) (p : ℕ) (hp : 1 ≤ p) :
    ∃ P : CostedBatchProtocol (QubitVec n) Out B, ∀ {N M Post : ℕ}, S.Bounded N M Post →
      ShotTreeSound (Fintype.card H.ι) p N M Post P S.toIdeal := by
  induction S with
  | halt out b =>
    exact ⟨.halt out b 0, fun {_ _ _} hb => shotTreeSound_halt out hb⟩
  | groupStep h1 i hi G hcomm next ih =>
    let init := (groupInit H i hi G p).val
    obtain ⟨Q, dec, hs, hd, hc, hq, hg, _, hgen, htv⟩ := lib.groupShot h1 H i hi G hcomm hp
    have hb := (Nat.le_add_right Q.worstBitOps (groupInit H i hi G p).steps).trans hgen
    choose C hC using ih
    refine ⟨costedBind (Q.toCosted init) (fun st => C (dec st)), ?_⟩
    intro N M Post ⟨hN, hM, hn⟩
    refine shotTreeSound_step h1 (card_shiftedGroup_pos H i hi) (shiftedGroupPOVM H i hi G hcomm)
      (fun y => (next y).toIdeal) Q init dec C hs hd hc ?_ ?_ ?_ (by decide) hN (fun y => hC y (hn y))
    · rw [hq]; exact by simpa only [one_mul] using Nat.mul_le_mul_right n h1
    · unfold realizedShotWorkCap
      exact Nat.add_le_add (by rw [hg]; omega) (hb.trans (realizedShotBitOpsCap_mono_obs hM))
    · intro ρ
      unfold shotSlack
      refine (htv ρ).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card H.ι)]
  | bellStep h2 i hi L next ih =>
    obtain ⟨mem, W, Q, init, dec, hs, hd, hc, hq, hg, _, hb, htv⟩ := lib.bellShot h2 H i hi L hp
    choose C hC using ih
    refine ⟨costedBind (Q.toCosted init) (fun st => C (dec st)), ?_⟩
    intro N M Post ⟨hN, hM, hn⟩
    refine shotTreeSound_step h2 (card_shiftedBell_pos H i hi) (shiftedBellPOVM H i hi L)
      (fun y => (next y).toIdeal) Q init dec C hs hd hc ?_ ?_ ?_ (by decide) hN (fun y => hC y (hn y))
    · rw [hq]; exact Nat.mul_le_mul_right n h2
    · unfold realizedShotWorkCap
      exact Nat.add_le_add (by rw [hg]; omega) (hb.trans (realizedShotBitOpsCap_mono_obs hM))
    · intro ρ
      unfold shotSlack
      refine (htv ρ).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card H.ι)]
  | matchStep h1 hlam next ih =>
    obtain ⟨mem, W, Q, init, dec, hs, hd, hc, hq, hg, _, hb, htv⟩ := lib.matchShot h1 H hlam hp
    choose C hC using ih
    refine ⟨costedBind (Q.toCosted init) (fun st => C (dec st)), ?_⟩
    intro N M Post ⟨hN, hM, hn⟩
    haveI : Nonempty H.ι := (objectiveTermDist H hlam).nonempty
    refine shotTreeSound_step h1 (Fintype.card_pos) (randomMatchingPOVM H hlam)
      (fun y => (next y).toIdeal) Q init dec C hs hd hc ?_ ?_ ?_ (by decide) hN (fun y => hC y (hn y))
    · rw [hq]; exact by simpa only [one_mul] using Nat.mul_le_mul_right n h1
    · unfold realizedShotWorkCap
      exact Nat.add_le_add (by rw [hg]; omega) (hb.trans (realizedShotBitOpsCap_mono_obs hM))
    · intro ρ
      unfold shotSlack
      refine (htv ρ).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card H.ι)]


noncomputable def toPureCliffordRealizedWith (lib : PureShotLibrary)
    {n : ℕ} {H : FermionicObjective n} {Out : Type} {B : ℕ}
    (S : Table3Schedule H Out B) (pBits : ℕ) : CostedBatchProtocol (QubitVec n) Out B :=
  (pureShotTree_exists lib S (max 1 pBits) (le_max_left _ _)).choose

theorem toPureCliffordRealizedWith_sound (lib : PureShotLibrary)
    {n : ℕ} {H : FermionicObjective n} {Out : Type} {B : ℕ}
    (S : Table3Schedule H Out B) (pBits : ℕ) (hp : 1 ≤ pBits)
    {N_max M_obs Post_max : ℕ} (hB : S.Bounded N_max M_obs Post_max) :
    ShotTreeSound (Fintype.card H.ι) pBits N_max M_obs Post_max
      (S.toPureCliffordRealizedWith lib pBits) S.toIdeal := by
  unfold toPureCliffordRealizedWith
  simpa only [max_eq_right hp] using
    (pureShotTree_exists lib S (max 1 pBits) (le_max_left _ _)).choose_spec hB

end Table3Schedule
end WUP.FermionicPool
