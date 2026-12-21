import WUP.Foundations.StructuralResetTrees
import WUP.PauliTomography.MainCore

noncomputable section
namespace WUP.Foundations.ResetTreeCert
open WUP.PauliTomography AdaptiveBatchProtocol
variable {n B C G Q D C' G' D' : ℕ} {α β : Type}
  {P : AdaptiveBatchProtocol (QubitVec n) α B}
  {f : α → AdaptiveBatchProtocol (QubitVec n) β B}

theorem bind (h : ResetTreeCert P C G Q D)
    (hf : ∀ a, ResetTreeCert (f a) C' G' Q D') :
    ResetTreeCert (protoBind P f) (C+C') (G+G') Q (D+D') := by
  obtain ⟨T,b,e⟩ := h
  unfold ResetTreeCert at hf
  choose F hb he using hf
  refine ⟨T.bind F,b.bind hb,fun ρ g => ?_⟩
  rw [ResetFreshTree.expect_bind, e, protoBind_probExpect_out (g := g)]
  exact congrArg _ (funext fun τ => he (transcriptOut τ) ρ g)

theorem map (h : ResetTreeCert P C G Q D) (g : α → β) :
    ResetTreeCert (protoMap g P) C G Q D :=
  bind (C' := 0) (G' := 0) (D' := 0) (f := fun x => .halt (g x)) h (fun x => halt _)

theorem seq {N : ℕ} {Ps : Fin N → AdaptiveBatchProtocol (QubitVec n) α B}
    (h : ∀ i, ResetTreeCert (Ps i) C G Q D) :
    ResetTreeCert (protoSeq N Ps) (N*C) (N*G) Q (N*D) := by
  induction N with
  | zero => rw [protoSeq]; exact halt _
  | succ N ih =>
    rw [protoSeq, Nat.succ_mul, Nat.succ_mul, Nat.succ_mul]
    apply bind (ih (Ps := fun i => Ps i.castSucc) (fun i => h i.castSucc))
    intro pref
    exact map (h (Fin.last N)) _

theorem «repeat» (h : ResetTreeCert P C G Q D) (N : ℕ) :
    ResetTreeCert (protoRepeat N P) (N*C) (N*G) Q (N*D) :=
  seq (Ps := fun _ : Fin N => P) (fun _ => h)

end WUP.Foundations.ResetTreeCert
