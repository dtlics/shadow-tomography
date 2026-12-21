import WUP.PauliTomography.StructuralMain1Bridge
import WUP.PauliTomography.StructuralResetBind

namespace WUP.PauliTomography
open WUP.Foundations WUP.WeakMeasurement AdaptiveBatchProtocol

/-- A finite classical draw implemented by reading exactly k unbiased bits. -/
theorem protoConstRand_bits_cert {n B m Q k : ℕ} (hm : 0 < m)
    (μ : ProbDistribution (Fin m)) (read : BitWord k → Fin m)
    (he : probMap read (ramUnifBitWordDist k) = μ) :
    ResetTreeCert (protoConstRand (d := QubitVec n) (B := B) hm μ) 0 0 Q k := by
  have hdraw (ρ : MState (QubitVec n)) (g : Fin m → ℝ) :
      probExpect (ramUnifBitWordDist k) (fun b => g (read b)) =
        probExpect (transcriptLaw (protoConstRand (d := QubitVec n) (B := B) hm μ)
          (iidSupply ρ)) (fun τ => g (transcriptOut τ)) := by
    rw [← probExpect_map read, he, ← probExpect_map transcriptOut]
    exact congrArg (fun p => probExpect p g) (protoConstRand_outputLaw hm μ (iidSupply ρ)).symm
  cases k with
  | zero =>
    let u : BitWord 0 := fun i => Fin.elim0 i
    refine ⟨.halt (read u), by simp [ResetFreshTree.Bounds], fun ρ g => ?_⟩
    rw [← hdraw, ResetFreshTree.expect]
    have hh : (fun b : BitWord 0 => g (read b)) = (fun _ => g (read u)) :=
      funext fun b => by rw [show b = u from funext fun i => Fin.elim0 i]
    rw [hh, probExpect_const]
  | succ k =>
    exact ⟨.coin k (fun b => .halt (read b)), by simp [ResetFreshTree.Bounds],
      fun ρ g => by simpa only [ResetFreshTree.expect] using hdraw ρ g⟩

theorem detOffsetCellsProto_cert {n B : ℕ} (S : ℕ) (cellExp M : Fin S → ℕ)
    (hM : ∀ q, M q = 2 ^ (cellExp q)) {Q E : ℕ} (hE : ∀ q, cellExp q ≤ E) :
    ResetTreeCert (detOffsetCellsProto (d := QubitVec n) (B := B) S cellExp M hM) 0 0 Q (S*E) := by
  induction S with
  | zero => rw [detOffsetCellsProto]; exact ResetTreeCert.halt _
  | succ S ih =>
    rw [detOffsetCellsProto, Nat.succ_mul]
    apply ResetTreeCert.bind (C' := 0) (G' := 0)
      (ih (fun q => cellExp q.castSucc) (fun q => M q.castSucc)
        (fun q => hM q.castSucc) (fun q => hE q.castSucc))
    intro pref
    apply ResetTreeCert.map
    refine ResetTreeCert.mono (D := cellExp (Fin.last S)) ?_ le_rfl le_rfl le_rfl (hE _)
    apply protoConstRand_bits_cert (read := fun b => (ramUnifGridSample _ b).val)
    rw [ramUnifGridSample_probMap_eq]
    ext j
    change (1 : ℝ) / ↑(2 ^ cellExp (Fin.last S) : ℕ) =
      (Fintype.card (Fin (2 ^ cellExp (Fin.last S))) : ℝ)⁻¹
    rw [Fintype.card_fin, one_div]

end WUP.PauliTomography
