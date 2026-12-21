import WUP.FermionicPool.Table3GroupOrderScores

/-! The singleton supports are separate experiments. They use the same
packing circuit, now on the smaller universe of at most 2n labels. Even
charging the whole packing pass to each shot fits its one-observable cap. -/
noncomputable section
namespace WUP.FermionicPool.GroupOrder
open WUP.Foundations LinkTable

variable {n p B U : ℕ}

lemma singletonCost_le (hn : n ≤ U) :
    packCost n (2*n) + readCost (2*n) ≤ 10^8 * U^8 := by
  have h : packCost n (2*n) + readCost (2*n) ≤ packCost U (2*U) + readCost (2*U) := by
    simp only [packCost,readCost,bitCost,pickCost]
    gcongr
  refine h.trans ?_
  by_cases hU : U = 0
  · subst U; decide
  have hp : 1 ≤ U := Nat.one_le_iff_ne_zero.mpr hU
  have hpow (m : ℕ) (hm : m ≤ 8) : U^m ≤ U^8 := Nat.pow_le_pow_right hp hm
  simp only [packCost,readCost,bitCost,pickCost]
  linarith only [hpow 1 (by decide),hpow 2 (by decide),hpow 3 (by decide),hpow 4 (by decide),
    Nat.zero_le (U^8)]

variable (H : FermionicObjective n) (i : Fin (2*n)) (hi : 0 < H.commonWeight i)
    (S : Finset (Edge n)) (m : ↥(singletonsAt n i) → Bool)
    (hS : S ⊆ singletonsAt n i) (hm : ∀ e, m e = true ↔ e.val ∈ S)

def packedSingletons := pack i (singletonsAt n i) m (card_singletonsAt_le n i)

include hS hm in
theorem packedSingletonShot_exists (hB : 1 ≤ B) (hp : 1 ≤ p) :
    let D := Fintype.card H.ι
    let M := grpMemSize n D 1
    let W := shotW n D 1 p
    (packedSingletons i m).val = ⟨S.card,fun r => (traversal S r).val⟩ ∧
    ∀ j : Fin S.card,
    let G := fun _ : Fin 1 => (traversal S j).val
    let init := (groupInit H i hi G p).val
    ∃ (P : RealizedProtocol n B 24 M W) (extract : SRamState 24 M W → Outcome H 1),
      isPureCliffordStatic P ∧ AllExecutedCircuitsPureClifford P init ∧
      P.worstCopies = 1 ∧ P.worstPeakQubits = n ∧
      P.worstGates = 4*n^2 + 8*n + 2 ∧
      2 * D * sramMemOpCost M W ≤ P.worstBitOps ∧
      (packedSingletons i m).steps + (groupInit H i hi G p).steps + P.worstBitOps +
        readCost (2*n) ≤ realizedShotBitOpsCap n D 1 p ∧
      ∀ ρ : MState (QubitVec n),
        tvDist
          (probMap (fun τ => extract (CostedBatchProtocol.transcriptOut τ))
            ((P.toCosted init).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)))
          ((shiftedGroupPOVM H i hi G (fun _ _ => rfl)).measure (ρ ⊗ᴹ^ 1)) ≤
          (D : ℝ) * (2 : ℝ) ^ (-(p : ℝ)) := by
  intro D M W
  refine ⟨pack_singletons i S hS m hm,?_⟩
  intro j G init
  obtain ⟨P,ext,hc₁,hc₂,h1,hq,hg,hl,hw,ht⟩ :=
    realizedGroupShot_slack hB H i hi G (fun _ _ => rfl) hp
  refine ⟨P,ext,hc₁,hc₂,h1,hq,hg,hl,?_,ht⟩
  have hm' : (packedSingletons i m).steps ≤ packCost n (2*n) :=
    pack_steps i _ m (card_singletonsAt_le n i)
  have hc := singletonCost_le (n:=n) (U:=p + Fintype.card H.ι + 1 + n + 48) (by omega)
  unfold D
  omega

end WUP.FermionicPool.GroupOrder
end
