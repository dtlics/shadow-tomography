import WUP.FermionicPool.Table3DecisionReadout
import WUP.FermionicPool.Table3Magnitudes
import WUP.FermionicPool.Table3StableTopK

/-! # One uniform controller for thresholding and stable shortlist selection -/
namespace WUP.FermionicPool
open WUP.Foundations

variable {α : Type} {W K : ℕ}

def decisionWork (K W : ℕ) :=
  K * preloadCellCost (3*K) W + table3ThresholdSortCost (3*K) W K

theorem decisionController (S : Finset α) {cut : ℕ}
    (hm : 3*S.toList.length < 2^W) (hw : 2 < 2^W) (hc : cut < 2^W) :
    ∃ p : SRamProg 11 (3*S.toList.length) W,
      sramMaxCoins p = 0 ∧ sramWorstBitOps p ≤ decisionWork S.toList.length W ∧
      ∀ (z : α → ℤ), (∀ i ∈ S, 32*(z i).natAbs < 2^W) →
      ∀ coins (s : SRamState 11 (3*S.toList.length) W), DecisionRecords S z s →
        DecisionOutputs S z cut (sramFinalState p coins s) := by
  let K := S.toList.length
  obtain ⟨load, hcoin, hcost, hload⟩ := loadSignedMagnitudes le_rfl hm hw
  let sort : SRamProg 11 (3*K) W := table3ThresholdSort (3*K) W K 1 cut 1
  obtain ⟨hsc, hsb⟩ := table3ThresholdSort_cost (3*K) W K 1 cut 1
  refine ⟨.seq load sort, ?_, ?_, ?_⟩
  · rw [sramMaxCoins, hcoin, show sramMaxCoins sort = 0 from hsc]
  · exact Nat.add_le_add hcost hsb
  intro z hz coins s hs
  let t := sramFinalState load coins s
  let u := sramFinalState sort coins t
  have hW : 1 ≤ W := by by_contra! h; interval_cases W; simp at hw
  have hz' (i : Fin K) : 32 * (z (S.toList.get i)).natAbs < 2^W :=
    hz _ (Finset.mem_toList.mp (S.toList.get_mem i))
  have ht := hload (fun i => z (S.toList.get i)) hz' coins s hs
  have htmag (i : Fin K) : table3Mag (show 3*K ≤ 3*K from le_rfl) t i =
      (z (S.toList.get i)).natAbs := by
    unfold table3Mag
    simpa only [Nat.zero_add] using (ht i).1
  have hu : Table3StableThresholdResult (show 3*K ≤ 3*K from le_rfl) 1 cut 1 t u := by
    exact table3StableThresholdSort_spec le_rfl hW hm (by omega) hc (by omega)
      (by simpa only [Nat.mul_one] using hc) t
      (fun i => by rw [Nat.mul_one, htmag]; have := hz' i; omega) coins
  obtain ⟨hflag, π, hπ, hstable⟩ := hu
  change DecisionOutputs S z cut u
  constructor
  · intro i
    simpa only [Nat.mul_one, htmag] using hflag.1 i
  · have he : decisionIndex u = π := by
      funext i
      have hj : (u.mem ⟨K+i.val, by omega⟩).val = (π i).val :=
        (congrArg Fin.val (hπ i).2).trans (ht (π i)).2
      unfold decisionIndex
      simp only [hj, dite_eq_left (π i).isLt]
    rw [he, hstable]
    simp only [htmag, K]


/-- A realized terminal RAM stage with one fixed coin-free program for every
signed record array. The charge is the actual run, bounded by decisionWork. -/
theorem realizedDecisionController (n B : ℕ) (S : Finset α) {cut : ℕ}
    (hm : 3*S.toList.length < 2^W) (hw : 2 < 2^W) (hc : cut < 2^W) :
    ∃ P : RealizedProtocol n B 11 (3*S.toList.length) W,
      isPureCliffordStatic P ∧ (∀ s, AllExecutedCircuitsPureClifford P s) ∧
      P.worstCopies = 0 ∧ P.worstPeakQubits = 0 ∧ P.worstGates = 0 ∧
      P.worstBitOps ≤ decisionWork S.toList.length W ∧
      ∀ (z : α → ℤ), (∀ i ∈ S, 32*(z i).natAbs < 2^W) →
      ∀ s, DecisionRecords S z s →
        ∃ t cost, P.toCosted s = .halt t cost 0 ∧ cost ≤ P.worstBitOps ∧
          DecisionOutputs S z cut t := by
  obtain ⟨p, hp, hcost, hspec⟩ := decisionController S hm hw hc
  obtain ⟨hs, hd, hcop, hq, hg, hb, he⟩ := realizedDetRAM_spec n B p hp
  exact ⟨_, hs, hd, hcop, hq, hg, hb.le.trans hcost, fun z hz s h =>
    ⟨_, _, he s, (sramBitOps_le_worst p _ s).trans hb.ge, hspec z hz _ s h⟩⟩

noncomputable def decisionState (W : ℕ) (S : Finset α) (z : α → ℤ) : SRamState 11 (3*S.toList.length) W :=
  sramInitState _ _ _ fun j =>
    if h : j.val < S.toList.length then signedRecord W (z (S.toList.get ⟨j.val,h⟩))
    else sramZero W

theorem decisionState_spec (W : ℕ) (S : Finset α) (z : α → ℤ) :
    DecisionRecords S z (decisionState W S z) := by
  intro i
  simp only [decisionState, sramInitState, dite_eq_left i.isLt]

def decisionWidth (K P : ℕ) : ℕ := P + 8 + 3*K

theorem decisionWidth_spec (K P : ℕ) :
    3*K < 2^decisionWidth K P ∧ 2 < 2^decisionWidth K P ∧ 32*2^P < 2^decisionWidth K P := by
  have hw := Nat.lt_two_pow_self (n := decisionWidth K P)
  have he : 32*2^P < 2^decisionWidth K P := by
    rw [Nat.mul_comm, show 32 = 2^5 by decide, ← pow_add]
    exact Nat.pow_lt_pow_right (by omega) (by unfold decisionWidth; omega)
  exact ⟨lt_of_le_of_lt (by unfold decisionWidth; omega) hw,
    lt_of_le_of_lt (by unfold decisionWidth; omega) hw, he⟩

end WUP.FermionicPool



