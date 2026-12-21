import WUP.Foundations.StructuralResetModel

/-!
# Per-transcript resource bounds for protocols with reset

We bound cost in continuation form so a loop may reuse its body with different
machine states on different iterations. A reset step charges the number of bits
written across its readouts separately from the peak number of live qubits.
-/

namespace WUP.Foundations.RealizedResetProtocol

noncomputable section

private lemma forall_ite_prop {α : Type 1} {P : α → Prop} {c : Prop} [Decidable c]
    {a b : α} (ha : c → P a) (hb : ¬c → P b) : P (if c then a else b) := by
  split_ifs with h
  · exact ha h
  · exact hb h

lemma toCostedK_transcriptCopies_le {n B R M_mem W : ℕ} {Out : Type} :
    ∀ (P : RealizedResetProtocol n B R M_mem W) (st : SRamState R M_mem W)
      (k : SRamState R M_mem W → CostedBatchProtocol (QubitVec n) Out B) (C : ℕ),
      (∀ s τ, CostedBatchProtocol.transcriptCopies (P := k s) τ ≤ C) →
      ∀ (τ : (toCostedK P st k).Transcript),
      CostedBatchProtocol.transcriptCopies τ ≤ P.worstCopies + C
  | .halt, st, k, C, hk, τ => by simpa [toCostedK, worstCopies] using hk st τ
  | .runSRam prog cont, st, k, C, hk, τ => by
      dsimp only [toCostedK, worstCopies] at τ ⊢
      refine forall_ite_prop (P := fun Q => ∀ τ : CostedBatchProtocol.Transcript Q,
          CostedBatchProtocol.transcriptCopies τ ≤ cont.worstCopies + C) ?_ ?_ τ
      · intro _ τ
        rw [addRootBitOps_transcriptCopies]
        exact toCostedK_transcriptCopies_le cont _ k C hk _
      · intro _ ⟨i, t⟩
        change 0 + CostedBatchProtocol.transcriptCopies t ≤ cont.worstCopies + C
        rw [Nat.zero_add, addRootBitOps_transcriptCopies]
        exact toCostedK_transcriptCopies_le cont _ k C hk _
  | .ifRegNz rCond thenP elseP, st, k, C, hk, τ => by
      dsimp only [toCostedK, worstCopies] at τ ⊢
      refine forall_ite_prop (P := fun Q => ∀ τ : (addRootBitOps (sramWordWidth W) Q).Transcript,
          CostedBatchProtocol.transcriptCopies τ ≤ max thenP.worstCopies elseP.worstCopies + C) ?_ ?_ τ
      · intro _ τ
        rw [addRootBitOps_transcriptCopies]
        exact (toCostedK_transcriptCopies_le thenP st k C hk _).trans
          (Nat.add_le_add_right (le_max_left _ _) C)
      · intro _ τ
        rw [addRootBitOps_transcriptCopies]
        exact (toCostedK_transcriptCopies_le elseP st k C hk _).trans
          (Nat.add_le_add_right (le_max_right _ _) C)
  | .seqLoop iters body cont, st, k, C, hk, τ => by
      dsimp only [toCostedK, worstCopies] at τ ⊢
      have hiter : ∀ m s (τm : (iterK (toCostedK body) m s (fun st' => toCostedK cont st' k)).Transcript),
          CostedBatchProtocol.transcriptCopies τm ≤ m * body.worstCopies + (cont.worstCopies + C) := by
        intro m
        induction m with
        | zero =>
            intro s τ0
            simpa [iterK] using toCostedK_transcriptCopies_le cont s k C hk τ0
        | succ m ih =>
            intro s τm
            have hstep := toCostedK_transcriptCopies_le body s
              (fun st' => iterK (toCostedK body) m st' (fun st'' => toCostedK cont st'' k))
              (m * body.worstCopies + (cont.worstCopies + C)) ih τm
            calc CostedBatchProtocol.transcriptCopies τm
                ≤ body.worstCopies + (m * body.worstCopies + (cont.worstCopies + C)) := hstep
              _ = (m + 1) * body.worstCopies + (cont.worstCopies + C) := by ring
      have := hiter iters st τ; omega
  | .qReset step outAddr cont, st, k, C, hk, τ => by
      dsimp only [toCostedK, worstCopies] at τ ⊢
      have h := CostedBatchProtocol.measure_transcriptCopies_le step.hk step.stepPOVM
        step.stepGateCount 0 (step.stepBits * sramMemOpCost M_mem W + step.stepBitOps) step.stepLiveQubits
        (cont.worstCopies + C) (fun y => toCostedK cont (writeMeasBits outAddr y st) k)
        (fun y τy => toCostedK_transcriptCopies_le cont _ k C hk τy) τ
      omega
  | .qMeasureStatic step outAddr cont, st, k, C, hk, τ => by
      dsimp only [toCostedK, worstCopies] at τ ⊢
      have h := CostedBatchProtocol.measure_transcriptCopies_le step.hk step.stepPOVM
        step.stepGateCount 0 (step.stepLiveQubits * sramMemOpCost M_mem W) step.stepLiveQubits
        (cont.worstCopies + C) (fun y => toCostedK cont (writeMeasBits outAddr y st) k)
        (fun y τy => toCostedK_transcriptCopies_le cont _ k C hk τy) τ
      omega
  | .qMeasureDynamic k_c hk_c q_anc gateBufAddr rLen maxLen outAddr cont, st, k, C, hk, τ => by
      dsimp only [toCostedK, worstCopies] at τ ⊢
      have h := CostedBatchProtocol.measure_transcriptCopies_le hk_c _ _ _ _ _
        (cont.worstCopies + C) (fun y => toCostedK cont (writeMeasBits outAddr y st) k)
        (fun y τy => toCostedK_transcriptCopies_le cont _ k C hk τy) τ
      omega

lemma toCostedK_transcriptGates_le {n B R M_mem W : ℕ} {Out : Type} :
    ∀ (P : RealizedResetProtocol n B R M_mem W) (st : SRamState R M_mem W)
      (k : SRamState R M_mem W → CostedBatchProtocol (QubitVec n) Out B) (C : ℕ),
      (∀ s τ, CostedBatchProtocol.transcriptGates (P := k s) τ ≤ C) →
      ∀ (τ : (toCostedK P st k).Transcript),
      CostedBatchProtocol.transcriptGates τ ≤ P.worstGates + C
  | .halt, st, k, C, hk, τ => by simpa [toCostedK, worstGates] using hk st τ
  | .runSRam prog cont, st, k, C, hk, τ => by
      dsimp only [toCostedK, worstGates] at τ ⊢
      refine forall_ite_prop (P := fun Q => ∀ τ : CostedBatchProtocol.Transcript Q,
          CostedBatchProtocol.transcriptGates τ ≤ cont.worstGates + C) ?_ ?_ τ
      · intro _ τ
        rw [addRootBitOps_transcriptGates]
        exact toCostedK_transcriptGates_le cont _ k C hk _
      · intro _ ⟨i, t⟩
        change 0 + CostedBatchProtocol.transcriptGates t ≤ cont.worstGates + C
        rw [Nat.zero_add, addRootBitOps_transcriptGates]
        exact toCostedK_transcriptGates_le cont _ k C hk _
  | .ifRegNz rCond thenP elseP, st, k, C, hk, τ => by
      dsimp only [toCostedK, worstGates] at τ ⊢
      refine forall_ite_prop (P := fun Q => ∀ τ : (addRootBitOps (sramWordWidth W) Q).Transcript,
          CostedBatchProtocol.transcriptGates τ ≤ max thenP.worstGates elseP.worstGates + C) ?_ ?_ τ
      · intro _ τ
        rw [addRootBitOps_transcriptGates]
        exact (toCostedK_transcriptGates_le thenP st k C hk _).trans
          (Nat.add_le_add_right (le_max_left _ _) C)
      · intro _ τ
        rw [addRootBitOps_transcriptGates]
        exact (toCostedK_transcriptGates_le elseP st k C hk _).trans
          (Nat.add_le_add_right (le_max_right _ _) C)
  | .seqLoop iters body cont, st, k, C, hk, τ => by
      dsimp only [toCostedK, worstGates] at τ ⊢
      have hiter : ∀ m s (τm : (iterK (toCostedK body) m s (fun st' => toCostedK cont st' k)).Transcript),
          CostedBatchProtocol.transcriptGates τm ≤ m * body.worstGates + (cont.worstGates + C) := by
        intro m
        induction m with
        | zero => intro s τ0; simpa [iterK] using toCostedK_transcriptGates_le cont s k C hk τ0
        | succ m ih =>
            intro s τm
            have hstep := toCostedK_transcriptGates_le body s _
              (m * body.worstGates + (cont.worstGates + C)) ih τm
            calc CostedBatchProtocol.transcriptGates τm
                ≤ body.worstGates + (m * body.worstGates + (cont.worstGates + C)) := hstep
              _ = (m + 1) * body.worstGates + (cont.worstGates + C) := by ring
      have := hiter iters st τ; omega
  | .qReset step outAddr cont, st, k, C, hk, τ => by
      dsimp only [toCostedK, worstGates] at τ ⊢
      have h := CostedBatchProtocol.measure_transcriptGates_le step.hk step.stepPOVM
        step.stepGateCount 0 (step.stepBits * sramMemOpCost M_mem W + step.stepBitOps) step.stepLiveQubits
        (cont.worstGates + C) (fun y => toCostedK cont (writeMeasBits outAddr y st) k)
        (fun y τy => toCostedK_transcriptGates_le cont _ k C hk τy) τ
      omega
  | .qMeasureStatic step outAddr cont, st, k, C, hk, τ => by
      dsimp only [toCostedK, worstGates] at τ ⊢
      have h := CostedBatchProtocol.measure_transcriptGates_le step.hk step.stepPOVM
        step.stepGateCount 0 (step.stepLiveQubits * sramMemOpCost M_mem W) step.stepLiveQubits
        (cont.worstGates + C) (fun y => toCostedK cont (writeMeasBits outAddr y st) k)
        (fun y τy => toCostedK_transcriptGates_le cont _ k C hk τy) τ
      omega
  | .qMeasureDynamic k_c hk_c q_anc gateBufAddr rLen maxLen outAddr cont, st, k, C, hk, τ => by
      dsimp only [toCostedK, worstGates] at τ ⊢
      have hlen : (readGateBuf st gateBufAddr (min (st.regs rLen).val maxLen) (k_c * n + q_anc)).length ≤ maxLen :=
        (readGateBuf_length_le st gateBufAddr _ _).trans (min_le_right _ _)
      have h := CostedBatchProtocol.measure_transcriptGates_le hk_c _ _ _ _ _
        (cont.worstGates + C) (fun y => toCostedK cont (writeMeasBits outAddr y st) k)
        (fun y τy => toCostedK_transcriptGates_le cont _ k C hk τy) τ
      change CostedBatchProtocol.transcriptGates τ ≤ maxLen + cont.worstGates + C
      have h1 : (readGateBuf st gateBufAddr (min (st.regs rLen).val maxLen) (k_c * n + q_anc)).length +
          (cont.worstGates + C) ≤ maxLen + cont.worstGates + C := by omega
      exact h.trans h1

lemma toCostedK_transcriptOracleCalls_eq_zero {n B R M_mem W : ℕ} {Out : Type} :
    ∀ (P : RealizedResetProtocol n B R M_mem W) (st : SRamState R M_mem W)
      (k : SRamState R M_mem W → CostedBatchProtocol (QubitVec n) Out B),
      (∀ s τ, CostedBatchProtocol.transcriptOracleCalls (P := k s) τ = 0) →
      ∀ (τ : (toCostedK P st k).Transcript),
      CostedBatchProtocol.transcriptOracleCalls τ = 0
  | .halt, st, k, hk, τ => hk st τ
  | .runSRam prog cont, st, k, hk, τ => by
      dsimp only [toCostedK] at τ ⊢
      refine forall_ite_prop (P := fun Q => ∀ τ : CostedBatchProtocol.Transcript Q,
          CostedBatchProtocol.transcriptOracleCalls τ = 0) ?_ ?_ τ
      · intro _ τ
        rw [addRootBitOps_transcriptOracleCalls]
        exact toCostedK_transcriptOracleCalls_eq_zero cont _ k hk _
      · intro _ ⟨i, t⟩
        change 0 + CostedBatchProtocol.transcriptOracleCalls t = 0
        rw [Nat.zero_add, addRootBitOps_transcriptOracleCalls]
        exact toCostedK_transcriptOracleCalls_eq_zero cont _ k hk _
  | .ifRegNz rCond thenP elseP, st, k, hk, τ => by
      dsimp only [toCostedK] at τ ⊢
      refine forall_ite_prop (P := fun Q => ∀ τ : (addRootBitOps (sramWordWidth W) Q).Transcript,
          CostedBatchProtocol.transcriptOracleCalls τ = 0) ?_ ?_ τ
      · intro _ τ
        rw [addRootBitOps_transcriptOracleCalls]
        exact toCostedK_transcriptOracleCalls_eq_zero thenP st k hk _
      · intro _ τ
        rw [addRootBitOps_transcriptOracleCalls]
        exact toCostedK_transcriptOracleCalls_eq_zero elseP st k hk _
  | .seqLoop iters body cont, st, k, hk, τ => by
      dsimp only [toCostedK] at τ ⊢
      have hiter : ∀ m s (τm : (iterK (toCostedK body) m s (fun st' => toCostedK cont st' k)).Transcript),
          CostedBatchProtocol.transcriptOracleCalls τm = 0 := by
        intro m
        induction m with
        | zero => intro s τ0; exact toCostedK_transcriptOracleCalls_eq_zero cont s k hk τ0
        | succ m ih => intro s τm; exact toCostedK_transcriptOracleCalls_eq_zero body s _ ih τm
      exact hiter iters st τ
  | .qReset step outAddr cont, st, k, hk, τ => by
      dsimp only [toCostedK] at τ ⊢
      rcases τ with ⟨i, t⟩
      change 0 + CostedBatchProtocol.transcriptOracleCalls t = 0
      rw [Nat.zero_add]
      exact toCostedK_transcriptOracleCalls_eq_zero cont _ k hk t
  | .qMeasureStatic step outAddr cont, st, k, hk, τ => by
      dsimp only [toCostedK] at τ ⊢
      rcases τ with ⟨i, t⟩
      change 0 + CostedBatchProtocol.transcriptOracleCalls t = 0
      rw [Nat.zero_add]
      exact toCostedK_transcriptOracleCalls_eq_zero cont _ k hk t
  | .qMeasureDynamic k_c hk_c q_anc gateBufAddr rLen maxLen outAddr cont, st, k, hk, τ => by
      dsimp only [toCostedK] at τ ⊢
      rcases τ with ⟨i, t⟩
      change 0 + CostedBatchProtocol.transcriptOracleCalls t = 0
      rw [Nat.zero_add]
      exact toCostedK_transcriptOracleCalls_eq_zero cont _ k hk t

lemma toCostedK_transcriptBitOps_le {n B R M_mem W : ℕ} {Out : Type} :
    ∀ (P : RealizedResetProtocol n B R M_mem W) (st : SRamState R M_mem W)
      (k : SRamState R M_mem W → CostedBatchProtocol (QubitVec n) Out B) (C : ℕ),
      (∀ s τ, CostedBatchProtocol.transcriptBitOps (P := k s) τ ≤ C) →
      ∀ (τ : (toCostedK P st k).Transcript),
      CostedBatchProtocol.transcriptBitOps τ ≤ P.worstBitOps + C
  | .halt, st, k, C, hk, τ => by simpa [toCostedK, worstBitOps] using hk st τ
  | .runSRam prog cont, st, k, C, hk, τ => by
      dsimp only [toCostedK, worstBitOps] at τ ⊢
      refine forall_ite_prop (P := fun Q => ∀ τ : CostedBatchProtocol.Transcript Q,
          CostedBatchProtocol.transcriptBitOps τ ≤ sramWorstBitOps prog + cont.worstBitOps + C) ?_ ?_ τ
      · intro _ τ
        rw [addRootBitOps_transcriptBitOps]
        have h1 : (execSRam prog (fun _ => false) st).2 ≤ sramWorstBitOps prog :=
          sramBitOps_le_worst prog (fun _ => false) st
        exact (Nat.add_le_add h1 (toCostedK_transcriptBitOps_le cont _ k C hk _)).trans_eq
          (Nat.add_assoc _ _ _).symm
      · intro _ ⟨i, t⟩
        change 0 + CostedBatchProtocol.transcriptBitOps t ≤ sramWorstBitOps prog + cont.worstBitOps + C
        rw [Nat.zero_add, addRootBitOps_transcriptBitOps]
        have h1 := sramBitOps_le_worst prog
          (sramCoinStream st.coinIdx (sramMaxCoins prog)
            ((Fintype.equivFin (BitWord (sramMaxCoins prog))).symm i)) st
        exact (Nat.add_le_add h1 (toCostedK_transcriptBitOps_le cont _ k C hk _)).trans_eq
          (Nat.add_assoc _ _ _).symm
  | .ifRegNz rCond thenP elseP, st, k, C, hk, τ => by
      dsimp only [toCostedK, worstBitOps] at τ ⊢
      refine forall_ite_prop (P := fun Q => ∀ τ : (addRootBitOps (sramWordWidth W) Q).Transcript,
          CostedBatchProtocol.transcriptBitOps τ ≤
            sramWordWidth W + max thenP.worstBitOps elseP.worstBitOps + C) ?_ ?_ τ
      · intro _ τ
        rw [addRootBitOps_transcriptBitOps]
        exact (Nat.add_le_add_left ((toCostedK_transcriptBitOps_le thenP st k C hk _).trans
          (Nat.add_le_add_right (le_max_left _ _) C)) _).trans_eq (Nat.add_assoc _ _ _).symm
      · intro _ τ
        rw [addRootBitOps_transcriptBitOps]
        exact (Nat.add_le_add_left ((toCostedK_transcriptBitOps_le elseP st k C hk _).trans
          (Nat.add_le_add_right (le_max_right _ _) C)) _).trans_eq (Nat.add_assoc _ _ _).symm
  | .seqLoop iters body cont, st, k, C, hk, τ => by
      dsimp only [toCostedK, worstBitOps] at τ ⊢
      have hiter : ∀ m s (τm : (iterK (toCostedK body) m s (fun st' => toCostedK cont st' k)).Transcript),
          CostedBatchProtocol.transcriptBitOps τm ≤ m * body.worstBitOps + (cont.worstBitOps + C) := by
        intro m
        induction m with
        | zero => intro s τ0; simpa [iterK] using toCostedK_transcriptBitOps_le cont s k C hk τ0
        | succ m ih =>
            intro s τm
            have hstep := toCostedK_transcriptBitOps_le body s _
              (m * body.worstBitOps + (cont.worstBitOps + C)) ih τm
            calc CostedBatchProtocol.transcriptBitOps τm
                ≤ body.worstBitOps + (m * body.worstBitOps + (cont.worstBitOps + C)) := hstep
              _ = (m + 1) * body.worstBitOps + (cont.worstBitOps + C) := by ring
      have := hiter iters st τ; omega
  | .qReset step outAddr cont, st, k, C, hk, τ => by
      dsimp only [toCostedK, worstBitOps] at τ ⊢
      have h := CostedBatchProtocol.measure_transcriptBitOps_le step.hk step.stepPOVM
        step.stepGateCount 0 (step.stepBits * sramMemOpCost M_mem W + step.stepBitOps) step.stepLiveQubits
        (cont.worstBitOps + C) (fun y => toCostedK cont (writeMeasBits outAddr y st) k)
        (fun y τy => toCostedK_transcriptBitOps_le cont _ k C hk τy) τ
      omega
  | .qMeasureStatic step outAddr cont, st, k, C, hk, τ => by
      dsimp only [toCostedK, worstBitOps] at τ ⊢
      have h := CostedBatchProtocol.measure_transcriptBitOps_le step.hk step.stepPOVM
        step.stepGateCount 0 (step.stepLiveQubits * sramMemOpCost M_mem W) step.stepLiveQubits
        (cont.worstBitOps + C) (fun y => toCostedK cont (writeMeasBits outAddr y st) k)
        (fun y τy => toCostedK_transcriptBitOps_le cont _ k C hk τy) τ
      omega
  | .qMeasureDynamic k_c hk_c q_anc gateBufAddr rLen maxLen outAddr cont, st, k, C, hk, τ => by
      dsimp only [toCostedK, worstBitOps] at τ ⊢
      have hmin : min (st.regs rLen).val maxLen ≤ maxLen := min_le_right _ _
      have h := CostedBatchProtocol.measure_transcriptBitOps_le hk_c _ _ _ _ _
        (cont.worstBitOps + C) (fun y => toCostedK cont (writeMeasBits outAddr y st) k)
        (fun y τy => toCostedK_transcriptBitOps_le cont _ k C hk τy) τ
      have hmul : (min (st.regs rLen).val maxLen + (k_c * n + q_anc)) * sramMemOpCost M_mem W ≤
          (maxLen + (k_c * n + q_anc)) * sramMemOpCost M_mem W :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_right hmin _)
      omega

lemma toCostedK_transcriptPeakQubits_le {n B R M_mem W : ℕ} {Out : Type} :
    ∀ (P : RealizedResetProtocol n B R M_mem W) (st : SRamState R M_mem W)
      (k : SRamState R M_mem W → CostedBatchProtocol (QubitVec n) Out B) (Q : ℕ),
      P.worstPeakQubits ≤ Q →
      (∀ s τ, CostedBatchProtocol.transcriptPeakQubits (P := k s) τ ≤ Q) →
      ∀ (τ : (toCostedK P st k).Transcript),
      CostedBatchProtocol.transcriptPeakQubits τ ≤ Q
  | .halt, st, k, Q, _, hk, τ => hk st τ
  | .runSRam prog cont, st, k, Q, hPQ, hk, τ => by
      dsimp only [toCostedK, worstPeakQubits] at hPQ τ ⊢
      refine forall_ite_prop (P := fun Qp => ∀ τ : CostedBatchProtocol.Transcript Qp,
          CostedBatchProtocol.transcriptPeakQubits τ ≤ Q) ?_ ?_ τ
      · intro _ τ
        rw [addRootBitOps_transcriptPeakQubits]
        exact toCostedK_transcriptPeakQubits_le cont _ k Q hPQ hk _
      · intro _ ⟨i, t⟩
        change max 0 (CostedBatchProtocol.transcriptPeakQubits t) ≤ Q
        rw [Nat.zero_max, addRootBitOps_transcriptPeakQubits]
        exact toCostedK_transcriptPeakQubits_le cont _ k Q hPQ hk _
  | .ifRegNz rCond thenP elseP, st, k, Q, hPQ, hk, τ => by
      dsimp only [toCostedK, worstPeakQubits] at hPQ τ ⊢
      refine forall_ite_prop (P := fun Qp => ∀ τ : (addRootBitOps (sramWordWidth W) Qp).Transcript,
          CostedBatchProtocol.transcriptPeakQubits τ ≤ Q) ?_ ?_ τ
      · intro _ τ
        rw [addRootBitOps_transcriptPeakQubits]
        exact toCostedK_transcriptPeakQubits_le thenP st k Q ((le_max_left _ _).trans hPQ) hk _
      · intro _ τ
        rw [addRootBitOps_transcriptPeakQubits]
        exact toCostedK_transcriptPeakQubits_le elseP st k Q ((le_max_right _ _).trans hPQ) hk _
  | .seqLoop iters body cont, st, k, Q, hPQ, hk, τ => by
      dsimp only [toCostedK, worstPeakQubits] at hPQ τ ⊢
      by_cases hm0 : iters = 0
      · subst hm0; simp only [↓reduceIte] at hPQ; exact toCostedK_transcriptPeakQubits_le cont st k Q hPQ hk τ
      · simp only [hm0, ↓reduceIte] at hPQ
        have hbQ : body.worstPeakQubits ≤ Q := (le_max_left _ _).trans hPQ
        have hcQ : cont.worstPeakQubits ≤ Q := (le_max_right _ _).trans hPQ
        have hiter : ∀ m s (τm : (iterK (toCostedK body) m s (fun st' => toCostedK cont st' k)).Transcript),
            CostedBatchProtocol.transcriptPeakQubits τm ≤ Q := by
          intro m
          induction m with
          | zero => intro s τ0; exact toCostedK_transcriptPeakQubits_le cont s k Q hcQ hk τ0
          | succ m ih => intro s τm; exact toCostedK_transcriptPeakQubits_le body s _ Q hbQ ih τm
        exact hiter iters st τ
  | .qReset step outAddr cont, st, k, Q, hPQ, hk, τ => by
      dsimp only [toCostedK, worstPeakQubits] at hPQ τ ⊢
      exact CostedBatchProtocol.measure_transcriptPeakQubits_le step.hk step.stepPOVM
        step.stepGateCount 0 (step.stepBits * sramMemOpCost M_mem W + step.stepBitOps) step.stepLiveQubits Q _
        ((le_max_left _ _).trans hPQ)
        (fun y τy => toCostedK_transcriptPeakQubits_le cont _ k Q ((le_max_right _ _).trans hPQ) hk τy) τ
  | .qMeasureStatic step outAddr cont, st, k, Q, hPQ, hk, τ => by
      dsimp only [toCostedK, worstPeakQubits] at hPQ τ ⊢
      exact CostedBatchProtocol.measure_transcriptPeakQubits_le step.hk step.stepPOVM
        step.stepGateCount 0 (step.stepLiveQubits * sramMemOpCost M_mem W) step.stepLiveQubits Q _
        ((le_max_left _ _).trans hPQ)
        (fun y τy => toCostedK_transcriptPeakQubits_le cont _ k Q ((le_max_right _ _).trans hPQ) hk τy) τ
  | .qMeasureDynamic k_c hk_c q_anc gateBufAddr rLen maxLen outAddr cont, st, k, Q, hPQ, hk, τ => by
      dsimp only [toCostedK, worstPeakQubits] at hPQ τ ⊢
      exact CostedBatchProtocol.measure_transcriptPeakQubits_le hk_c _ _ _ _ _ Q _
        ((le_max_left _ _).trans hPQ)
        (fun y τy => toCostedK_transcriptPeakQubits_le cont _ k Q ((le_max_right _ _).trans hPQ) hk τy) τ

/-- Every transcript of `P.toCosted init` uses at most `P.worstCopies` copies. -/
theorem toCosted_transcriptCopies_le {n B R M_mem W : ℕ} (P : RealizedResetProtocol n B R M_mem W)
    (init : SRamState R M_mem W) (τ : (P.toCosted init).Transcript) :
    CostedBatchProtocol.transcriptCopies τ ≤ P.worstCopies :=
  (toCostedK_transcriptCopies_le P init (fun st => .halt st 0 0) 0 (fun _ _ => le_rfl) τ).trans (by omega)

/-- Every transcript of `P.toCosted init` uses at most `P.worstGates` Clifford+T gates. -/
theorem toCosted_transcriptGates_le {n B R M_mem W : ℕ} (P : RealizedResetProtocol n B R M_mem W)
    (init : SRamState R M_mem W) (τ : (P.toCosted init).Transcript) :
    CostedBatchProtocol.transcriptGates τ ≤ P.worstGates :=
  (toCostedK_transcriptGates_le P init (fun st => .halt st 0 0) 0 (fun _ _ => le_rfl) τ).trans (by omega)

/-- Every transcript of an oracle-free `RealizedResetProtocol` makes `0` oracle calls. -/
theorem toCosted_transcriptOracleCalls_eq_zero {n B R M_mem W : ℕ}
    (P : RealizedResetProtocol n B R M_mem W) (init : SRamState R M_mem W)
    (τ : (P.toCosted init).Transcript) :
    CostedBatchProtocol.transcriptOracleCalls τ = 0 :=
  toCostedK_transcriptOracleCalls_eq_zero P init (fun st => .halt st 0 0) (fun _ _ => rfl) τ

/-- Every transcript of `P.toCosted init` uses at most `P.worstBitOps` classical bit-operations. -/
theorem toCosted_transcriptBitOps_le {n B R M_mem W : ℕ} (P : RealizedResetProtocol n B R M_mem W)
    (init : SRamState R M_mem W) (τ : (P.toCosted init).Transcript) :
    CostedBatchProtocol.transcriptBitOps τ ≤ P.worstBitOps :=
  (toCostedK_transcriptBitOps_le P init (fun st => .halt st 0 0) 0 (fun _ _ => le_rfl) τ).trans (by omega)

/-- Every transcript of `P.toCosted init` uses at most `P.worstPeakQubits` simultaneously live qubits. -/
theorem toCosted_transcriptPeakQubits_le {n B R M_mem W : ℕ} (P : RealizedResetProtocol n B R M_mem W)
    (init : SRamState R M_mem W) (τ : (P.toCosted init).Transcript) :
    CostedBatchProtocol.transcriptPeakQubits τ ≤ P.worstPeakQubits :=
  toCostedK_transcriptPeakQubits_le P init (fun st => .halt st 0 0) P.worstPeakQubits le_rfl
    (fun _ _ => Nat.zero_le _) τ

/-- **TV-Simulation Success Transfer for `RealizedResetProtocol`:**
    If `P.toAdaptive init` simulates an ideal protocol `Ideal` up to TV error `ε` via extraction `π`,
    and `Ideal` succeeds with probability `≥ 1 - δ`, then `P.toCosted init` succeeds with
    probability `≥ 1 - δ - ε`. -/
theorem realized_protocol_transfer_of_tv {n B R M_mem W : ℕ} {Out : Type}
    (P : RealizedResetProtocol n B R M_mem W) (init : SRamState R M_mem W)
    (π : SRamState R M_mem W → Out)
    (Ideal : AdaptiveBatchProtocol (QubitVec n) Out B)
    (sup : AdaptiveBatchProtocol.BatchSupply (QubitVec n) B)
    (ε δ : ℝ) (E : Out → Prop) [DecidablePred E]
    (htv : BatchProtoTVLe π (P.toAdaptive init) Ideal sup ε)
    (hIdeal : 1 - δ ≤ probEvent (Ideal.transcriptLaw sup) (fun τ => E (AdaptiveBatchProtocol.transcriptOut τ))) :
    1 - δ - ε ≤ probEvent ((P.toCosted init).transcriptLaw sup)
      (fun τ => E (π (CostedBatchProtocol.transcriptOut τ))) := by
  have hge := htv.probEvent_ge E
  exact le_trans (by linarith) hge

/-- Every branch pays for the full reset step, including all measured bits,
    even when later code ignores the outcome. -/
theorem qReset_transcript_lower_bounds {n B R M_mem W : ℕ}
    (step : RealizedResetStep n B) (outAddr : ℕ)
    (cont : RealizedResetProtocol n B R M_mem W) (init : SRamState R M_mem W)
    (τ : ((qReset step outAddr cont).toCosted init).Transcript) :
    step.k ≤ CostedBatchProtocol.transcriptCopies τ ∧
    step.stepGateCount ≤ CostedBatchProtocol.transcriptGates τ ∧
    step.stepBits * sramMemOpCost M_mem W + step.stepBitOps ≤
      CostedBatchProtocol.transcriptBitOps τ ∧
    step.stepLiveQubits ≤ CostedBatchProtocol.transcriptPeakQubits τ := by
  rcases τ with ⟨_, t⟩
  exact ⟨Nat.le_add_right _ (CostedBatchProtocol.transcriptCopies t),
    Nat.le_add_right _ (CostedBatchProtocol.transcriptGates t),
    Nat.le_add_right _ (CostedBatchProtocol.transcriptBitOps t),
    le_max_left _ (CostedBatchProtocol.transcriptPeakQubits t)⟩

end

end WUP.Foundations.RealizedResetProtocol
