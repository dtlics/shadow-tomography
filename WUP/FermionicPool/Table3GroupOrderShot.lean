import WUP.FermionicPool.Table3GroupOrderSharp
import WUP.FermionicPool.Table3GroupShots

/-! A mask-driven adaptive triple shot. The aggregate bound pays for
traversal, RAM initialization, the physical shot and the return to static
support labels. No relabeling permutation is evaluated by the controller. -/
noncomputable section
namespace WUP.FermionicPool.GroupOrder
open WUP.Foundations LinkTable
open scoped Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

variable {n B k p : ℕ} (H : FermionicObjective n) (i : Fin (2*n)) (hi : 0 < H.commonWeight i)
    (S : Finset (Edge n))
    (hc : ∀ r s, majoranaWord n (logical i S r) * majoranaWord n (logical i S s) =
      majoranaWord n (logical i S s) * majoranaWord n (logical i S r))

include hc in
lemma physical_comm (r s : Fin S.card) :
    majoranaWord n (physical i S r) * majoranaWord n (physical i S s) =
      majoranaWord n (physical i S s) * majoranaWord n (physical i S r) := by
  rw [physical_eq]
  exact hc _ _

lemma physical_law (ρ : MState (Fin 1 → QubitVec n)) :
    probMap (relabel H (slots S))
      ((shiftedGroupPOVM H i hi (physical i S) (physical_comm i S hc)).measure ρ) =
      (shiftedGroupPOVM H i hi (logical i S) hc).measure ρ := by
  generalize_proofs h
  revert h
  rw [physical_eq]
  intro _
  exact law_perm H i hi (logical i S) hc (slots S) ρ

abbrev RAM (n D p k : ℕ) := SRamState 24 (grpMemSize n D k) (shotW n D k p)

variable (signal : ↥(triplesAt n i) → Bool)
    (hs : S ⊆ triplesAt n i) (he : ∀ e, signal e = true ↔ e.val ∈ S)

def loadMask (p : ℕ) : BitComp (Σ k, RAM n (Fintype.card H.ι) p k) :=
  (pack i (triplesAt n i) signal (card_triplesAt_le n i)).bind fun a =>
    (groupInit H i hi a.groups p).map (Sigma.mk a.size)

include hs he in
theorem loadMask_val (p : ℕ) :
    (loadMask H i hi signal p).val =
      ⟨S.card, (groupInit H i hi (physical i S) p).val⟩ := by
  rw [loadMask,BitComp.bind_val,pack_val i S _ signal hs he]
  rfl

include hs he in
theorem loadMask_steps (p : ℕ) :
    (loadMask H i hi signal p).steps =
      (pack i (triplesAt n i) signal (card_triplesAt_le n i)).steps +
      (groupInit H i hi (physical i S) p).steps := by
  rw [loadMask,BitComp.bind_steps,pack_val i S _ signal hs he,BitComp.map_steps]

/- The returned bank is indexed by the fixed ambient triples and can be
read at the support itself, both for the partition and the halving schedule. -/
include hs he in
theorem packedShot_exists (hB : 1 ≤ B) (hp : 1 ≤ p) :
    let D := Fintype.card H.ι
    let M := grpMemSize n D S.card
    let W := shotW n D S.card p
    let init := (groupInit H i hi (physical i S) p).val
    let reader := unpack H (triplesAt n i) signal (card_triplesAt_le n i) (k:=S.card)
    (loadMask H i hi signal p).val = ⟨S.card, init⟩ ∧
    ∃ (P : RealizedProtocol n B 24 M W)
      (extract : SRamState 24 M W → Outcome H S.card),
      isPureCliffordStatic P ∧ AllExecutedCircuitsPureClifford P init ∧
      P.worstCopies = 1 ∧ P.worstPeakQubits = n ∧
      P.worstGates = 4*n^2 + 8*n + 2 ∧
      2 * D * sramMemOpCost M W ≤ P.worstBitOps ∧
      (∀ x, (loadMask H i hi signal p).steps + P.worstBitOps + (reader x).steps ≤
        realizedShotBitOpsCap n D S.card p) ∧
      ∀ ρ : MState (QubitVec n),
        tvDist
          (probMap (fun τ => (reader (extract (CostedBatchProtocol.transcriptOut τ))).val)
            ((P.toCosted init).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)))
          (probMap (ideal H S (triplesAt n i))
            ((shiftedGroupPOVM H i hi (logical i S) hc).measure (ρ ⊗ᴹ^ 1))) ≤
          (D : ℝ) * (2 : ℝ) ^ (-(p : ℝ)) := by
  intro D M W init reader
  obtain ⟨P,ext,hc₁,hc₂,h1,hq,hg,hl,hw,ht⟩ :=
    realizedGroupShot_slack hB H i hi (physical i S) (physical_comm i S hc) hp
  refine ⟨loadMask_val H i hi S signal hs he p,P,ext,hc₁,hc₂,h1,hq,hg,hl,?_,?_⟩
  · intro x
    have hr := mask_steps H i S _ signal hs he (card_triplesAt_le n i) x
      (U := p + Fintype.card H.ι + S.card + n + 48) (by omega) (by omega)
    rw [loadMask_steps H i hi S signal hs he p]
    unfold D reader
    omega
  intro ρ
  let μ := (P.toCosted init).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)
  let f := fun t : (P.toCosted init).Transcript => ext (CostedBatchProtocol.transcriptOut t)
  let g := ideal H S (triplesAt n i)
  have hmap : probMap (fun t => (reader (f t)).val) μ =
      probMap g (probMap (relabel H (slots S)) (probMap f μ)) := by
    apply probMap_eq_of_expect_eq
    intro z
    rw [probExpect_map,probExpect_map,probExpect_map]
    exact congrArg (probExpect μ) (funext fun t =>
      congrArg z (unpack_val H S _ signal hs he _ (f t)))
  rw [hmap, ← physical_law H i hi S hc (ρ ⊗ᴹ^ 1)]
  exact (WUP.GeneralTomography.tvDist_probMap_le g _ _).trans
    ((WUP.GeneralTomography.tvDist_probMap_le _ _ _).trans (ht ρ))

end WUP.FermionicPool.GroupOrder
end
