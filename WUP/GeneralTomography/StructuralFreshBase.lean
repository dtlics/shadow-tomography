import WUP.GeneralTomography.StructuralFreshSampler
import WUP.GeneralTomography.StructuralRetainedBE
import WUP.GeneralTomography.StructuralRetainedLayout

/-! Exact controlled indexed effects on the retained block-encoding wire layout. -/
noncomputable section
namespace WUP.GeneralTomography
open BigOperators Matrix WUP.Foundations WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

private lemma freshFlat_eq (K n : ℕ) (xs : Fin K → QubitVec n) :
    batchFlatEquiv K n xs = retainedFlatEquiv K n xs := by
  funext i
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h => by subst n; simp at i; exact Fin.elim0 i)
  simp [batchFlatEquiv, batchAncEquiv, hn, Equiv.piCongrLeft', retainedFlatEquiv,
    retainedDomEquiv, finProdFinEquiv]
  rfl

private theorem freshBaseCtrl {N q d : ℕ}
    (addr : Fin q ↪ Fin N) (y : Fin d ↪ Fin N) (w : List (CliffordTGate N))
    (acc : Fin (2 ^ q) → Fin (2 ^ d) → ℕ) :
    RetainedCtrl (2*w.length + 2*q + 2^q * 2^d * (108*(q+d)+96)) 0
      (evalCliffordTWord (coherentIndexedEffectWord (b_acc := 0) addr y w acc true)) where
  unitary := evalCliffordTWord_mem_unitary _
  word := by
    intro N' c e hd
    refine ⟨ctrlCoherentIndexedEffectWord (b_acc := 0) c e hd addr y w acc true, ?_, 0, ?_⟩
    · simpa using ctrlCoherentIndexedEffectWord_length_le (b_acc := 0) c e hd addr y w acc true
    · rw [evalCliffordTWord_ctrlCoherentIndexedEffect]
      simp

theorem FreshLevelSampler.retainedBE {n M a S k_q j l : ℕ} {ε : ℝ} {fsk : FiniteSynthSpec}
    {C : Fin M → LocalGateCircuitDesc a n S} {O : Fin M → HermitianMat (QubitVec n) ℂ}
    (s : FreshLevelSampler (ε := ε) fsk C O k_q j l)
    (acc : Fin M → Fin (2 ^ s.base.q_D) → ℕ) (hacc : ∀ i y, acc i y ≤ 1) :
    RetainedBE (s.base.w_anc + s.base.q_D + effExtraWidth (s.base.q_M + s.base.q_D) 0)
      (2 * s.base.w_idx.length + 2 * s.base.q_M + 2 ^ s.base.q_M * 2 ^ s.base.q_D *
        (108 * (s.base.q_M + s.base.q_D) + 96)) 0
      (retainedIndexed s.base.q_M (retainedFlatEquiv (peelingK M k_q j l) n) s.hqM_le
        (fun i => (compiledEffect (b := 0) s.base.V_real s.base.hV_u acc i).mat)) := by
  let K := peelingK M k_q j l
  let A := s.base.w_anc + s.base.q_D + effExtraWidth (s.base.q_M + s.base.q_D) 0
  let q := s.base.q_M
  let z : Fin (cohEffTotal s.base.N_idx q s.base.q_D 0) ≃ Fin (A + (q + K*n)) :=
    s.e_coh_wire.symm.trans ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv)
  let e := ((splitAddEquiv q (K*n)).symm.trans
    (Equiv.prodCongr (qubitVecEquivFin q) (retainedFlatEquiv K n).symm))
  obtain ⟨eA, hA, hal⟩ := s.hAlign
  have hwire : ∀ x : QubitVec (q+K*n),
      (fun i => splitAddEquiv A (q+K*n) (0,x) (z i)) =
        cohEffSplitEquiv (q_M := q) (b_acc := 0) s.base.e_s (0,e x) := by
    intro x
    obtain ⟨⟨idx, xs⟩, rfl⟩ := e.symm.surjective x
    rw [Equiv.apply_symm_apply]
    funext i
    rw [hal, hA, freshFlat_eq]
    obtain ⟨r,rfl⟩ := s.e_coh_wire.surjective i
    rcases r with (r|r|r) <;>
      simp [z, e, splitAddEquiv, r.isLt, q, K, A]
  have hctrl := freshBaseCtrl s.addrEmb s.base.yEmb s.base.w_idx (padAccTable M s.hqM_le acc)
  refine ⟨_, hctrl.lift z.toEmbedding, ?_⟩
  intro x y
  have hzero := (s.hcoh_effect 0 0 (Nat.zero_le _) acc hacc true).2.2.2
  rw [Complex.ofReal_one, one_smul, norm_le_zero_iff, sub_eq_zero] at hzero
  have hentry := congrFun (congrFun hzero.symm (e x)) (e y)
  unfold liftSubsetMat
  rw [ite_eq_left (fun j hj => False.elim (hj (z.surjective j)))]
  simp only [Equiv.toEmbedding_apply]
  erw [hwire x, hwire y]
  exact hentry

end WUP.GeneralTomography
