import WUP.Foundations.StructuralResetModel

/-! Sequential execution and classical RAM rules for reset protocols. -/

noncomputable section

namespace WUP.Foundations.RealizedResetProtocol

lemma toCostedK_compose {n B R M_mem W : ℕ} {Out : Type} :
    ∀ (P Q : RealizedResetProtocol n B R M_mem W) (st : SRamState R M_mem W)
      (k : SRamState R M_mem W → CostedBatchProtocol (QubitVec n) Out B),
      toCostedK (P.compose Q) st k = toCostedK P st (fun st' => toCostedK Q st' k)
  | .halt, _, _, _ => rfl
  | .runSRam prog cont, Q, st, k => by
      dsimp only [compose, toCostedK]
      split_ifs
      · rw [toCostedK_compose cont Q]
      · congr 1; funext cs; rw [toCostedK_compose cont Q]
  | .ifRegNz rCond thenP elseP, Q, st, k => by
      dsimp only [compose, toCostedK]
      split_ifs
      · rw [toCostedK_compose thenP Q]
      · rw [toCostedK_compose elseP Q]
  | .seqLoop iters body cont, Q, st, k => by
      dsimp only [compose, toCostedK]
      have hiter : ∀ m s, iterK (toCostedK body) m s (fun st' => toCostedK (cont.compose Q) st' k) =
          iterK (toCostedK body) m s (fun st' => toCostedK cont st' (fun st'' => toCostedK Q st'' k)) := by
        intro m
        induction m with
        | zero => intro s; exact toCostedK_compose cont Q s k
        | succ m ih => intro s; dsimp only [iterK]; congr 1; funext st'; exact ih st'
      exact hiter iters st
  | .qMeasureStatic step outAddr cont, Q, st, k => by
      dsimp only [compose, toCostedK]
      congr 1; funext y; exact toCostedK_compose cont Q _ k
  | .qMeasureDynamic k_c hk q_anc gateBufAddr rLen maxLen outAddr cont, Q, st, k => by
      dsimp only [compose, toCostedK]
      congr 1; funext y; exact toCostedK_compose cont Q _ k
  | .qReset step outAddr cont, Q, st, k => by
      dsimp only [compose, toCostedK]
      congr 1; funext y; exact toCostedK_compose cont Q _ k

lemma toCostedK_runSRam_ne {n B R M_mem W : ℕ} {Out : Type}
    (prog : SRamProg R M_mem W) (hCoins : sramMaxCoins prog ≠ 0)
    (cont : RealizedResetProtocol n B R M_mem W) (init : SRamState R M_mem W)
    (k_cont : SRamState R M_mem W → CostedBatchProtocol (QubitVec n) Out B) :
    RealizedResetProtocol.toCostedK (.runSRam prog cont) init k_cont =
      CostedBatchProtocol.measure (Nat.zero_le B) (realizedCoinPOVM n (sramMaxCoins prog))
        0 0 0 0
        (fun cs =>
          addRootBitOps (execSRam prog (sramCoinStream init.coinIdx (sramMaxCoins prog) cs) init).2
            (RealizedResetProtocol.toCostedK cont
              (execSRam prog (sramCoinStream init.coinIdx (sramMaxCoins prog) cs) init).1 k_cont)) := by
  simp [RealizedResetProtocol.toCostedK, hCoins]

lemma toCostedK_runSRam_eq {n B R M_mem W : ℕ} {Out : Type}
    (prog : SRamProg R M_mem W) (hCoins : sramMaxCoins prog = 0)
    (cont : RealizedResetProtocol n B R M_mem W) (init : SRamState R M_mem W)
    (k_cont : SRamState R M_mem W → CostedBatchProtocol (QubitVec n) Out B) :
    RealizedResetProtocol.toCostedK (.runSRam prog cont) init k_cont =
      addRootBitOps (execSRam prog (fun _ => false) init).2
        (RealizedResetProtocol.toCostedK cont (execSRam prog (fun _ => false) init).1 k_cont) := by
  simp [RealizedResetProtocol.toCostedK, hCoins]

variable {n B R M_mem W : ℕ}

lemma worstCopies_compose (P Q : RealizedResetProtocol n B R M_mem W) :
    (P.compose Q).worstCopies = P.worstCopies + Q.worstCopies := by
  induction P <;> simp only [compose, worstCopies, *] <;> omega

lemma worstGates_compose (P Q : RealizedResetProtocol n B R M_mem W) :
    (P.compose Q).worstGates = P.worstGates + Q.worstGates := by
  induction P <;> simp only [compose, worstGates, *] <;> omega

lemma worstBitOps_compose (P Q : RealizedResetProtocol n B R M_mem W) :
    (P.compose Q).worstBitOps = P.worstBitOps + Q.worstBitOps := by
  induction P <;> simp only [compose, worstBitOps, *] <;> omega

lemma worstPeakQubits_compose (P Q : RealizedResetProtocol n B R M_mem W) :
    (P.compose Q).worstPeakQubits = max P.worstPeakQubits Q.worstPeakQubits := by
  induction P <;> simp only [compose, worstPeakQubits, *] <;> (try split) <;> omega

/-- A change of final continuation by postprocessing propagates through the entire
compiler, including the body of every iteration. -/
lemma toCostedK_toProtocol_bind {α β : Type}
    (P : RealizedResetProtocol n B R M_mem W)
    (f : α → AdaptiveBatchProtocol (QubitVec n) β B)
    (k : SRamState R M_mem W → CostedBatchProtocol (QubitVec n) α B)
    (l : SRamState R M_mem W → CostedBatchProtocol (QubitVec n) β B)
    (h : ∀ st, (l st).toProtocol = batchBind (k st).toProtocol f)
    (st : SRamState R M_mem W) :
    (P.toCostedK st l).toProtocol = batchBind (P.toCostedK st k).toProtocol f := by
  induction P generalizing k l st with
  | halt => exact h st
  | runSRam prog cont ih =>
    dsimp only [toCostedK]
    split_ifs
    · rw [addRootBitOps_toProtocol, addRootBitOps_toProtocol]
      exact ih k l h _
    · dsimp only [CostedBatchProtocol.measure, CostedBatchProtocol.toProtocol, batchBind]
      congr 1
      funext i
      rw [addRootBitOps_toProtocol, addRootBitOps_toProtocol]
      exact ih k l h _
  | ifRegNz r t e iht ihe =>
    dsimp only [toCostedK]
    rw [addRootBitOps_toProtocol, addRootBitOps_toProtocol]
    split_ifs
    · exact iht k l h _
    · exact ihe k l h _
  | seqLoop m body cont ihb ihc =>
    dsimp only [toCostedK]
    induction m generalizing st with
    | zero => exact ihc k l h st
    | succ m ih =>
      dsimp only [iterK]
      apply ihb
      exact ih
  | qMeasureStatic _ _ _ ih
  | qMeasureDynamic _ _ _ _ _ _ _ _ ih
  | qReset _ _ _ ih =>
    dsimp only [toCostedK, CostedBatchProtocol.measure, CostedBatchProtocol.toProtocol, batchBind]
    congr 1
    funext i
    exact ih k l h _

lemma toAdaptive_compose (P Q : RealizedResetProtocol n B R M_mem W) (st : SRamState R M_mem W) :
    (P.compose Q).toAdaptive st = batchBind (P.toAdaptive st) Q.toAdaptive := by
  unfold toAdaptive toCosted
  rw [toCostedK_compose]
  apply toCostedK_toProtocol_bind
  intro s
  rfl

lemma toAdaptive_runSRam_eq (prog : SRamProg R M_mem W) (hCoins : sramMaxCoins prog = 0)
    (st : SRamState R M_mem W) :
    (runSRam prog .halt : RealizedResetProtocol n B R M_mem W).toAdaptive st =
      .halt (execSRam prog (fun _ => false) st).1 := by
  unfold toAdaptive toCosted
  rw [toCostedK_runSRam_eq _ hCoins, addRootBitOps_toProtocol]
  rfl

end WUP.Foundations.RealizedResetProtocol

end
