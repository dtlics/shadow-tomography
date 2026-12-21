import WUP.GeneralTomography.StructuralSpaceH8Bind
import WUP.GeneralTomography.StructuralSpaceH8Core
import WUP.GeneralTomography.StructuralFreshSampler

/-! The counter pilot of Appendix H.8, including physical data placement. -/
noncomputable section
namespace WUP.GeneralTomography
open BigOperators Matrix WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker RealInnerProductSpace
set_option maxHeartbeats 1600000

private lemma pilotNatZero : ∀ (k : ℕ) (r : Fin k), natToQubitVec k 0 r = 0
  | 0, r => r.elim0
  | k + 1, r => by
      refine Fin.cases ?_ ?_ r
      · rfl
      · intro j; exact pilotNatZero k j

private lemma pilotAncZero (w m d : ℕ) :
    (lcuAncVecEquiv w m d 0).symm 0 = 0 := by
  apply (lcuAncVecEquiv w m d 0).symm_apply_eq.mpr
  symm
  have hfin0 : ∀ k : ℕ, (qubitVecEquivFin k).symm 0 = (0 : QubitVec k) := fun k => funext (pilotNatZero k)
  have hsp0 : ∀ a b : ℕ, splitAddEquiv a b (0, 0) = (0 : QubitVec (a + b)) := fun a b => funext fun r => by
    dsimp only [splitAddEquiv, Equiv.coe_fn_mk]; split_ifs <;> rfl
  change splitAddEquiv _ _ (splitAddEquiv _ _ (splitAddEquiv _ _ (splitAddEquiv _ _ (0, (qubitVecEquivFin d).symm 0), 0),
    (qubitVecEquivFin m).symm 0), 0) = 0
  rw [hfin0, hfin0, hsp0, hsp0, hsp0, hsp0]

def pilotRoute {a m d N p : ℕ} (e : Fin a ⊕ (Fin m ⊕ Fin d) ≃ Fin N) :
    Fin (N + p) ≃ Fin (a + m + p + d) :=
  finSumFinEquiv.symm.trans <|
    (Equiv.sumCongr (e.symm.trans <| (Equiv.sumAssoc _ _ _).symm.trans <|
      Equiv.sumCongr finSumFinEquiv (Equiv.refl _)) (Equiv.refl _)).trans <|
    (Equiv.sumAssoc _ _ _).trans <|
    (Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans <|
    (Equiv.sumAssoc _ _ _).symm.trans <|
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv

private lemma pilotSplitL {a b : ℕ} (x : QubitVec a) (y : QubitVec b) (i : Fin a) :
    splitAddEquiv a b (x,y) (finSumFinEquiv (.inl i)) = x i := by
  dsimp only [splitAddEquiv, Equiv.coe_fn_mk]
  split
  · rfl
  · rename_i h; exact (h i.isLt).elim

private lemma pilotSplitR {a b : ℕ} (x : QubitVec a) (y : QubitVec b) (i : Fin b) :
    splitAddEquiv a b (x,y) (finSumFinEquiv (.inr i)) = y i := by
  dsimp only [splitAddEquiv, Equiv.coe_fn_mk]
  split
  · rename_i h; change a + i.val < a at h; omega
  exact congrArg y (Fin.ext (by change a+i.val-a = i.val; omega))

private lemma pilotRoute_init {a m d N p : ℕ} (e : Fin a ⊕ (Fin m ⊕ Fin d) ≃ Fin N)
    (x : QubitVec d) (z : QubitVec N)
    (hz : ∀ u, z u = match e.symm u with
      | .inl _ => 0
      | .inr (.inl _) => 0
      | .inr (.inr r) => x r) :
    (wireRelabelEquiv (pilotRoute (p := p) e)).symm (splitAddEquiv (a+m+p) d (0,x)) =
      splitAddEquiv N p (z,0) := by
  funext u
  change splitAddEquiv _ _ (0,x) (pilotRoute e u) = _
  obtain ⟨s,rfl⟩ := finSumFinEquiv.surjective u
  cases s with
  | inl i =>
    rw [pilotSplitL, hz]
    simp only [pilotRoute, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
      Sum.map_inl]
    cases e.symm i with
    | inl r => exact pilotSplitL _ _ _
    | inr t =>
      cases t with
      | inl r => exact pilotSplitL _ _ _
      | inr r => exact pilotSplitR _ _ _
  | inr i =>
    rw [pilotSplitR]
    simp only [pilotRoute, Equiv.trans_apply, Equiv.symm_apply_apply]
    exact pilotSplitL _ _ _

theorem pilotLCUPlacement {N w m d K n : ℕ}
    (e_s : (QubitVec w × Fin (2 ^ d)) × (Fin K → QubitVec n) ≃ QubitVec N)
    (e : Fin (w+d+effExtraWidth (m+d) 0) ⊕ (Fin m ⊕ Fin (K*n)) ≃ Fin (cohEffTotal N m d 0))
    (h : CohWireAligned e_s e) (x : Fin K → QubitVec n) :
    (wireRelabelEquiv (pilotRoute (p := m+1) e)).symm
      (splitAddEquiv (lcuAncWidth w m d 0) (K*n) (0,batchFlatEquiv K n x)) =
      lcuSplitVecEquiv (q_M := m) (b_acc := 0) e_s (0,x) := by
  obtain ⟨ea, ha, he⟩ := h
  simp only [lcuSplitVecEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, pilotAncZero, Equiv.refl_apply]
  apply pilotRoute_init
  intro u
  have ht := he 0 0 x u
  rw [ha] at ht
  have hm : (qubitVecEquivFin m).symm 0 = (0 : QubitVec m) := funext (pilotNatZero m)
  rw [hm] at ht
  change (cohEffSplitEquiv (q_M := m) (b_acc := 0) e_s) (0,0,x) u = _
  rw [ht]
  rcases e.symm u with r | (r|r) <;> rfl

private lemma pilotTrace {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (e : A ≃ B) (ω : MState A) (F : Matrix B B ℂ) :
    (F.submatrix e e * ω.m).trace = (F * (ω.relabel e.symm).m).trace := by
  have hr : ω.m = (ω.relabel e.symm).m.submatrix e e := by
    ext; simp only [MState.relabel_m, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rw [hr, Matrix.submatrix_mul_equiv]
  exact e.sum_comp (fun x => (F * (ω.relabel e.symm).m) x x)

theorem pilotReindexSeq {A B R S : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Fintype R] [DecidableEq R] [Zero R] [Fintype S] [DecidableEq S] [Zero S]
    {X : ℕ} (hX : 1 ≤ X) (e : A ≃ B) (ω : MState A)
    (U : Matrix (R × A) (R × A) ℂ) (hU : U ∈ Matrix.unitaryGroup (R × A) ℂ)
    (V : Matrix (S × B) (S × B) ℂ) (hV : V ∈ Matrix.unitaryGroup (S × B) ℂ)
    (hz : zeroBlock U = reindexMat e (zeroBlock V)) :
    (seqZeroCheckPOVM V hV hX).measure (ω.relabel e.symm) =
      (seqZeroCheckPOVM U hU hX).measure ω := by
  have hp : ∀ t : ℕ, zeroBlock U ^ t = reindexMat e (zeroBlock V ^ t) := by
    intro t; induction t with
    | zero => ext i j; simp [reindexMat, Matrix.one_apply]
    | succ t ih => rw [pow_succ, pow_succ, ih, hz, reindexMat_mul]
  ext j
  change ((((seqZeroCheckPOVM V hV hX).mats j).mat * (ω.relabel e.symm).m).trace).re = ((((seqZeroCheckPOVM U hU hX).mats j).mat * ω.m).trace).re
  have he : ((seqZeroCheckPOVM U hU hX).mats j).mat =
      reindexMat e ((seqZeroCheckPOVM V hV hX).mats j).mat := by
    rw [seqZeroCheckPOVM_mats_eq, seqZeroCheckPOVM_mats_eq]
    split_ifs <;> simp only [hp, reindexMat_sub, reindexMat_mul, reindexMat_conjTranspose]
  rw [he]
  exact congrArg Complex.re (pilotTrace e ω _).symm

private lemma pilotMeasure {A B Y Z T : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Fintype T] [DecidableEq T]
    (e : A ≃ B) (f : Y ≃ Z) (g : Z → T) (ω : MState A)
    (U : Matrix Y A ℂ) (hU : Uᴴ * U = 1)
    (V : Matrix Z B ℂ) (hV : Vᴴ * V = 1)
    (h : U = V.submatrix f e) :
    probMap (fun y => g (f y)) ((isoPullbackPOVM U hU (stdBasisPOVM Y)).measure ω) =
      probMap g ((isoPullbackPOVM V hV (stdBasisPOVM Z)).measure (ω.relabel e.symm)) := by
  ext j
  rw [probMap_apply, probMap_apply, Finset.sum_filter, Finset.sum_filter, ← f.sum_comp]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · have hb : ((stdBasisPOVM Y).mats y).mat =
        ((stdBasisPOVM Z).mats (f y)).mat.submatrix f f := by
      ext i k; simp only [stdBasisPOVM, Matrix.submatrix_apply, MState.mat_M, MState.pure_apply, stdBasisKet_apply, Equiv.apply_eq_iff_eq]
    change ((Uᴴ * ((stdBasisPOVM Y).mats y).mat * U * ω.m).trace).re =
      ((Vᴴ * ((stdBasisPOVM Z).mats (f y)).mat * V * (ω.relabel e.symm).m).trace).re
    rw [h, hb, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      pilotTrace]
  · rfl

def pilotDataLayout (a K n : ℕ) : QubitVec a × (Fin K → QubitVec n) ≃ QubitVec (a + K*n) :=
  (Equiv.prodCongr (Equiv.refl (QubitVec a)) (batchFlatEquiv K n)).trans (splitAddEquiv a (K*n))

theorem pilotLCU_reindex {N w m d K n : ℕ}
    (e_s : (QubitVec w × Fin (2 ^ d)) × (Fin K → QubitVec n) ≃ QubitVec N)
    (e : Fin (w+d+effExtraWidth (m+d) 0) ⊕ (Fin m ⊕ Fin (K*n)) ≃ Fin (cohEffTotal N m d 0))
    (h : CohWireAligned e_s e) (c : List (CliffordTGate (lcuTotal N m d 0))) :
    zeroBlock (reindexMat (pilotDataLayout (lcuAncWidth w m d 0) K n)
      (evalCliffordTWord (embedCliffordTWord (pilotRoute (p := m+1) e).toEmbedding c))) =
      zeroBlock (reindexMat (lcuSplitVecEquiv (q_M := m) (b_acc := 0) e_s)
        (evalCliffordTWord c)) := by
  rw [evalCliffordTWord_relabelEquiv]
  ext x y
  change evalCliffordTWord c ((wireRelabelEquiv (pilotRoute (p := m+1) e)).symm
      (splitAddEquiv (lcuAncWidth w m d 0) (K*n) (0,batchFlatEquiv K n x)))
      ((wireRelabelEquiv (pilotRoute (p := m+1) e)).symm
      (splitAddEquiv (lcuAncWidth w m d 0) (K*n) (0,batchFlatEquiv K n y))) = _
  rw [pilotLCUPlacement e_s e h x, pilotLCUPlacement e_s e h y]
  rfl

private lemma pilotBatchInit {K n a : ℕ} (x : Fin K → QubitVec n) :
    batchAncEquiv K n a (x,0) = splitAddEquiv (K*n) a (batchFlatEquiv K n x,0) := by
  funext i
  by_cases hi : i.val < K*n
  · have hn : 0 < n := Nat.pos_of_ne_zero (fun h => by subst n; simp at hi)
    simp [batchAncEquiv, splitAddEquiv, batchFlatEquiv, Equiv.piCongrLeft', hi, hn]
  · simp only [batchAncEquiv, splitAddEquiv, Equiv.coe_fn_mk, hi, ↓reduceDIte]

private lemma pilotAncSub {K n X a : ℕ} :
    batchAncEmbed K n (pilotAncWidth X a) =
      (pilotAncEmbed X a (K*n)).submatrix
        (wireRelabelEquiv (pilotDataFirstWireEquiv X a (K*n))) (batchFlatEquiv K n) := by
  ext y x
  simp only [batchAncEmbed, pilotAncEmbed, Matrix.submatrix_apply, Matrix.of_apply]
  have hiff : (batchAncEquiv K n (pilotAncWidth X a)).symm y = (x,0) ↔
      wireRelabelEquiv (pilotDataFirstWireEquiv X a (K*n)) y =
        pilotInitVec X a (K*n) (batchFlatEquiv K n x) := by
    rw [Equiv.symm_apply_eq, pilotBatchInit, ← pilotDataFirstWireEquiv_init, Equiv.apply_eq_iff_eq]
  exact if_congr hiff rfl rfl

def pilotRealizedStep {K n a B : ℕ} (hK : K ≤ B) (X : ℕ)
    (fsk : FiniteSynthSpec) (p : ℕ) (w : List (CliffordTGate (a+K*n))) :
    RealizedQuantumStep n B where
  k := K
  hk := hK
  q_anc := pilotAncWidth X a
  circuit := embedCliffordTWord (pilotDataFirstWireEquiv X a (K*n)).symm.toEmbedding
    (compiledPilotStepWord (X := X) (a_C := a) (d := K*n) fsk p w)

def pilotRealizedDecode {K n a B X : ℕ} (hK : K ≤ B) (hX : 1 ≤ X)
    (fsk : FiniteSynthSpec) (p : ℕ) (w : List (CliffordTGate (a+K*n))) :
    QubitVec (pilotRealizedStep hK X fsk p w).stepLiveQubits → Fin X :=
  fun y => pilotDecodeOutcome (a_C := a) (d := K*n) hX
    (wireRelabelEquiv (pilotDataFirstWireEquiv X a (K*n)) y)

theorem pilotRealizedStep_tv {K n a B X : ℕ} (hK : K ≤ B) (hX : 1 ≤ X)
    (fsk : FiniteSynthSpec) (p : ℕ) (hp : 1 ≤ p) (w : List (CliffordTGate (a+K*n)))
    (P : HermitianMat (Fin K → QubitVec n) ℂ) (h0 : 0 ≤ P) (h1 : P ≤ 1)
    {δ : ℝ} (hz : ‖zeroBlock (reindexMat (pilotDataLayout a K n) (evalCliffordTWord w)) -
      (1-P).mat‖ ≤ δ) (ω : MState (Fin K → QubitVec n)) :
    tvDist (probMap (pilotRealizedDecode hK hX fsk p w)
        ((pilotRealizedStep hK X fsk p w).stepPOVM.measure ω))
      ((pilotStepPOVM P h0 h1 hX).measure ω) ≤
      ((X-1 : ℕ) : ℝ) * (w.length : ℝ) * (2 : ℝ) ^ (-(p : ℝ)) +
        (X : ℝ) * ((X-1 : ℕ) : ℝ) * δ := by
  let e := batchFlatEquiv K n
  let f := wireRelabelEquiv (pilotDataFirstWireEquiv X a (K*n))
  let c := compiledPilotStepWord (X := X) (a_C := a) (d := K*n) fsk p w
  let V := evalCliffordTWord c * pilotAncEmbed X a (K*n)
  have hv : Vᴴ * V = 1 := by
    have hu := (Matrix.mem_unitaryGroup_iff').mp (evalCliffordTWord_mem_unitary c)
    rw [Matrix.star_eq_conjTranspose] at hu
    unfold V
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (evalCliffordTWord c)ᴴ,
      hu, Matrix.one_mul, pilotAncEmbed_isometry]
  let s := pilotRealizedStep hK X fsk p w
  let U : Matrix (QubitVec (K*n+pilotAncWidth X a)) (QubitVec (K*n+pilotAncWidth X a)) ℂ :=
    evalCliffordTWord s.circuit
  have hu : U * batchAncEmbed K n (pilotAncWidth X a) = V.submatrix f e := by
    have hU : U = (evalCliffordTWord c).submatrix f f :=
      evalCliffordTWord_relabelEquiv (pilotDataFirstWireEquiv X a (K*n)).symm c
    rw [hU, pilotAncSub]
    rw [Matrix.submatrix_mul_equiv]
  have he := pilotMeasure e f (pilotDecodeOutcome (a_C := a) (d := K*n) hX) ω
    (U * batchAncEmbed K n (pilotAncWidth X a))
    (by rw [hu, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hv];
        ext i j; simp [Matrix.one_apply])
    V hv hu
  have htv := (evalCliffordTWord_compiledPilotStep (a_C := a) (d := K*n) hX fsk p hp w).2 (ω.relabel e.symm)
  have hseq := pilotReindexSeq hX e ω _
    (reindexMat_mem_unitary (pilotDataLayout a K n) (evalCliffordTWord_mem_unitary w)) _
    (reindexMat_mem_unitary (splitAddEquiv a (K*n)) (evalCliffordTWord_mem_unitary w)) rfl
  rw [hseq] at htv
  refine (tvDist_triangle _ _ _).trans (add_le_add ?_
    (seqZeroCheckPOVM_tvDist_le P h0 h1 _ (reindexMat_mem_unitary (pilotDataLayout a K n)
      (evalCliffordTWord_mem_unitary w)) hz hX ω))
  exact le_trans (le_of_eq (congrArg (fun μ => tvDist μ _) he)) htv

open ResetFreshTree
/-- Realize the independent product by repeated calls on disjoint fresh copies. -/
private theorem pilotRepeat {n B : ℕ} {C G Q D : ℝ} {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {T : ResetFreshTree n B α} (h : T.BoundsR C G Q D) (m : ℕ) :
    ∃ U : ResetFreshTree n B (Fin m → α), U.BoundsR (m*C) (m*G) Q (m*D) ∧
      ∀ ρ, U.law ρ = probProdPi (fun _ : Fin m => T.law ρ) := by
  induction m with
  | zero =>
    refine ⟨.halt Fin.elim0, ⟨by trivial, by simp, by simp, h.width, by simp⟩, ?_⟩
    intro ρ
    ext f
    have hf : f = Fin.elim0 := funext fun i => Fin.elim0 i
    subst hf
    simp [law, ProbDistribution.constant, probProdPi_apply]
  | succ m ih =>
    obtain ⟨U, hu, hlub⟩ := ih
    let e : α × (Fin m → α) → Fin (m+1) → α := fun p => Fin.cons p.1 p.2
    refine ⟨(T.bind fun a => U.map (Prod.mk a)).map e, ?_, ?_⟩
    · convert (h.bind (f := fun a => U.map (Prod.mk a)) (fun a => hu.map (Prod.mk a))).map e using 1 <;>
        push_cast <;> ring
    intro ρ
    rw [law_map, law_bind_pair, hlub]
    ext x
    rw [probMap_apply, probProdPi_apply, Fin.prod_univ_succ]
    have hf : Finset.univ.filter (fun p : α × (Fin m → α) => e p = x) =
        {(x 0, fun i : Fin m => x i.succ)} := by
      ext ⟨a,b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · intro hh
        exact ⟨by simpa [e] using congrFun hh 0, funext fun i => by simpa [e] using congrFun hh i.succ⟩
      · rintro ⟨rfl,rfl⟩
        funext i
        cases i using Fin.cases <;> simp [e]
    rw [hf, Finset.sum_singleton, probBind_apply, probProdPi_apply]

/-- Repeating the counter pilot uses H fresh batches with no growth in live width. -/
theorem exists_pilotTree {K n a B X : ℕ} (hK : K ≤ B) (hX : 1 ≤ X) (k_q : ℕ)
    (fsk : FiniteSynthSpec) (p : ℕ) (hp : 1 ≤ p) (w : List (CliffordTGate (a+K*n)))
    (P : HermitianMat (Fin K → QubitVec n) ℂ) (h0 : 0 ≤ P) (h1 : P ≤ 1)
    {δ : ℝ} (hz : ‖zeroBlock (reindexMat (pilotDataLayout a K n) (evalCliffordTWord w)) -
      (1-P).mat‖ ≤ δ) :
    let H := 4096*(1+k_q)
    let G := (X - 1) * (w.length * max 15 (ctrlLocalGateCount fsk p) +
      108 * a + 139 * counterBits (X-1) + 36)
    let Q := K*n+pilotAncWidth X a
    ∃ T : ResetFreshTree n B (Fin X), T.BoundsR ((H:ℝ)*K) ((H:ℝ)*G) Q ((H:ℝ)*Q) ∧
      ∀ ρ, tvDist (T.law ρ) ((pilotOrderStatProto P h0 h1 hX k_q).protocolLaw (ρ ⊗ᴹ^ K)) ≤
        (H:ℝ) * (((X-1 : ℕ) : ℝ) * (w.length : ℝ) * (2 : ℝ) ^ (-(p : ℝ)) +
          (X : ℝ) * ((X-1 : ℕ) : ℝ) * δ) := by
  intro H G Q
  let s := pilotRealizedStep hK X fsk p w
  let dec := pilotRealizedDecode hK hX fsk p w
  let T : ResetFreshTree n B (Fin X) := .measure s fun y => .halt (dec y)
  have hG : s.stepGateCount ≤ G := by
    unfold RealizedQuantumStep.stepGateCount
    dsimp only [s, pilotRealizedStep]
    rw [embedCliffordTWord_length]
    exact compiledPilotStepWord_length_le (X := X) (a_C := a) (d := K*n) fsk p hp w
  have hb : T.BoundsR K G Q Q := by
    refine ⟨?_, by positivity, by positivity, by positivity, by positivity⟩
    simp only [Nat.floor_natCast]
    exact ⟨le_rfl, hG, le_rfl, le_rfl, fun _ => trivial⟩
  let _ : Nonempty (Fin X) := ⟨⟨0,hX⟩⟩
  obtain ⟨U,hU,hu⟩ := pilotRepeat hb H
  let k_ord := 1 + H / 1024
  refine ⟨U.map (kthOrderStat hX k_ord), hU.map _, ?_⟩
  intro ρ
  let ω := ρ ⊗ᴹ^ K
  have hid :
      (pilotOrderStatProto P h0 h1 hX k_q).protocolLaw ω =
        probMap (kthOrderStat hX k_ord)
          (probProdPi (fun _ : Fin H => (pilotStepPOVM P h0 h1 hX).measure ω)) := by
    unfold pilotOrderStatProto AdaptiveBatchProtocol.protocolLaw
    rw [outputLaw_protoMapOut, outputLaw_protoRepeatIndep]
    congr 1; congr 1; funext _
    ext j
    have hpt : ∀ {β : Type} [Fintype β] [DecidableEq β] (μ : ProbDistribution β) (a : β),
        (μ a : ℝ) = probExpect μ (fun x => if x = a then (1 : ℝ) else 0) := fun μ a => by
      unfold probExpect; rw [Finset.sum_eq_single a]; · simp
      · intro x _ hx; simp [hx]
      · simp
    rw [hpt, hpt]
    unfold AdaptiveBatchProtocol.outputLaw
    rw [probExpect_map, probExpect_transcriptLaw_protoSingleStep (h := fun x => if x = j then (1 : ℝ) else 0)]
    change probExpect ((singleCopyPOVM (pilotStepPOVM P h0 h1 hX)).measure (ω ⊗ᴹ^ 1)) _ = _
    rw [singleCopyPOVM_measure]; rfl

  have ht : T.law ρ = probMap dec (s.stepPOVM.measure ω) := by
    ext j
    have hpt : ∀ (μ : ProbDistribution (Fin X)),
        (μ j : ℝ) = probExpect μ (fun x => if x = j then (1 : ℝ) else 0) := fun μ => by
      simp [probExpect]
    rw [hpt, hpt, probExpect_law]
    exact (probExpect_map dec (s.stepPOVM.measure ω) (fun x => if x = j then (1 : ℝ) else 0)).symm
  rw [law_map, hu, hid]
  refine (tvDist_probMap_le _ _ _).trans ?_
  refine (tvDist_probProdPi_fin_le _ _).trans ?_
  simp only [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (pilotRealizedStep_tv hK hX fsk p hp w P h0 h1 hz ω)
    (Nat.cast_nonneg H)


private lemma pilotEffect_congr {M : ℕ} {W Y d : Type} [Fintype W] [DecidableEq W] [Zero W]
    [Fintype Y] [DecidableEq Y] [Zero Y] [Fintype d] [DecidableEq d]
    {U V : Fin M → Matrix ((W × Y) × d) ((W × Y) × d) ℂ} (h : U = V)
    (hU : ∀ i, U i ∈ Matrix.unitaryGroup ((W × Y) × d) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup ((W × Y) × d) ℂ)
    (acc : Fin M → Y → ℕ) (i : Fin M) :
    compiledEffect (b := 0) U hU acc i = compiledEffect (b := 0) V hV acc i := by
  subst V
  rfl

/-- The LCU word routed to a clean ancilla prefix and row-major data suffix. -/
theorem exists_pilotLCU {n M a S k_q j l : ℕ} {ε : ℝ} {fsk : FiniteSynthSpec}
    {C : Fin M → LocalGateCircuitDesc a n S} {O : Fin M → HermitianMat (QubitVec n) ℂ}
    (r : FreshLevelSampler (ε := ε) fsk C O k_q j l)
    (hM : 1 ≤ M) (p_prep : ℕ) (hp : 1 ≤ p_prep)
    (acc : Fin M → Fin (2 ^ r.base.q_D) → ℕ) (hacc : ∀ i y, acc i y ≤ 2 ^ 0) :
    let K := peelingK M k_q j l
    let a_C := lcuAncWidth r.base.w_anc r.base.q_M r.base.q_D 0
    let E := fun i => compiledEffect (b := 0) r.base.V_real r.base.hV_u acc i
    let P := ((M : ℝ)⁻¹) • ∑ i, E i
    ∃ w_C : List (CliffordTGate (a_C + K*n)),
      w_C.length ≤ 2 * r.base.w_idx.length + 2 * r.base.q_M + 2 * 0 +
        2 ^ r.base.q_M * 2 ^ r.base.q_D * (108 * (r.base.q_M + r.base.q_D) + 120 * 0 + 51) +
        2 * (2 ^ r.base.q_M * (fsk.gateCount 2 p_prep + 108 * r.base.q_M + 12)) ∧
      (zeroBlock (reindexMat (pilotDataLayout a_C K n) (evalCliffordTWord w_C))).IsHermitian ∧
      ‖zeroBlock (reindexMat (pilotDataLayout a_C K n) (evalCliffordTWord w_C)) - (1-P).mat‖ ≤
        2 * ((2 : ℝ) ^ r.base.q_M * (2 : ℝ) ^ (-(p_prep : ℝ))) := by
  intro K a_C E P
  let c := compiledPaddedLCUWord (b_acc := 0) r.hqM_le fsk p_prep r.addrEmb r.base.yEmb r.base.w_idx acc
  have h := evalCliffordTWord_compiledPaddedLCU (b_acc := 0) hM r.hqM_le fsk p_prep hp
    r.base.e_s r.addrEmb r.base.yEmb r.base.hyEmb r.hAddrPerm r.hAddrZero r.base.w_idx acc hacc
  refine ⟨embedCliffordTWord (pilotRoute (p := r.base.q_M+1) r.e_coh_wire).toEmbedding c, ?_, ?_⟩
  · rw [embedCliffordTWord_length]; exact h.1
  rw [pilotLCU_reindex r.base.e_s r.e_coh_wire r.hAlign c]
  refine ⟨h.2.2.1, ?_⟩
  have hV : r.base.V_real = fun i =>
      let w_x := xorPatternWord r.addrEmb (natToQubitVec r.base.q_M i.val)
      reindexMat r.base.e_s (evalCliffordTWord (w_x ++ r.base.w_idx ++ w_x)) := by
    funext i; rw [r.base.hV_eq, r.w_at_eq]
  dsimp only [P, E]
  simp only [pilotEffect_congr hV r.base.hV_u (fun i => reindexMat_mem_unitary _ (evalCliffordTWord_mem_unitary _)) acc]
  exact h.2.2.2

private def pilotERoute {a m d N : ℕ} (e : Fin a ⊕ (Fin m ⊕ Fin d) ≃ Fin N) :
    Fin N ≃ Fin (a+(m+d)) :=
  e.symm.trans ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv)

private lemma pilotEInit {N w m d K n : ℕ}
    (e_s : (QubitVec w × Fin (2 ^ d)) × (Fin K → QubitVec n) ≃ QubitVec N)
    (e : Fin (w+d+effExtraWidth (m+d) 0) ⊕ (Fin m ⊕ Fin (K*n)) ≃ Fin (cohEffTotal N m d 0))
    (h : CohWireAligned e_s e) (i : Fin (2^m)) (x : Fin K → QubitVec n) :
    (wireRelabelEquiv (pilotERoute e)).symm
      (splitAddEquiv (w+d+effExtraWidth (m+d) 0) (m+K*n)
        (0,splitAddEquiv m (K*n) ((qubitVecEquivFin m).symm i,batchFlatEquiv K n x))) =
      cohEffSplitEquiv (q_M := m) (b_acc := 0) e_s (0,i,x) := by
  obtain ⟨ea,ha,he⟩ := h
  funext u
  rw [he,ha]
  change splitAddEquiv (w+d+effExtraWidth (m+d) 0) (m+K*n)
    (0,splitAddEquiv m (K*n) ((qubitVecEquivFin m).symm i,batchFlatEquiv K n x))
    (pilotERoute e u) = _
  dsimp only [pilotERoute, Equiv.trans_apply]
  rcases e.symm u with r | (r|r)
  · exact pilotSplitL _ _ _
  · exact (pilotSplitR _ _ _).trans (pilotSplitL _ _ _)
  · exact (pilotSplitR _ _ _).trans (pilotSplitR _ _ _)

/-- Exact indexed effect with label and batch data on adjacent wire ranges. -/
theorem exists_pilotE {n M a S k_q j l : ℕ} {ε : ℝ} {fsk : FiniteSynthSpec}
    {C : Fin M → LocalGateCircuitDesc a n S} {O : Fin M → HermitianMat (QubitVec n) ℂ}
    (r : FreshLevelSampler (ε := ε) fsk C O k_q j l)
    (acc : Fin M → Fin (2 ^ r.base.q_D) → ℕ) (hacc : ∀ i y, acc i y ≤ 2 ^ 0) :
    let K := peelingK M k_q j l
    let a_E := r.base.w_anc + r.base.q_D + effExtraWidth (r.base.q_M + r.base.q_D) 0
    let E := fun i => compiledEffect (b := 0) r.base.V_real r.base.hV_u acc i
    ∃ w_E : List (CliffordTGate (a_E + (r.base.q_M + K*n))),
      w_E.length ≤ 2 * r.base.w_idx.length + 2 * r.base.q_M + 2 ^ r.base.q_M * 2 ^ r.base.q_D *
        (108 * (r.base.q_M + r.base.q_D) + 96) ∧
      let eAD := (Equiv.prodCongr (qubitVecEquivFin r.base.q_M).symm (batchFlatEquiv K n)).trans
        (splitAddEquiv r.base.q_M (K*n))
      reindexMat eAD (zeroBlock (reindexMat (splitAddEquiv a_E (r.base.q_M + K*n))
        (evalCliffordTWord w_E))) = paddedIndexedBlockDiag M r.hqM_le (fun i => (E i).mat) 0 := by
  intro K a_E E
  let c := coherentIndexedEffectWord (b_acc := 0) r.addrEmb r.base.yEmb r.base.w_idx
    (padAccTable M r.hqM_le acc) true
  refine ⟨embedCliffordTWord (pilotERoute r.e_coh_wire).toEmbedding c, ?_, ?_⟩
  · rw [embedCliffordTWord_length]
    refine (coherentIndexedEffectWord_length_le (b_acc := 0) r.addrEmb r.base.yEmb r.base.w_idx
      (padAccTable M r.hqM_le acc) true).trans ?_
    simp only [mul_zero, add_zero]
    exact Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (Nat.add_le_add le_rfl (by decide)))
  intro eAD
  rw [evalCliffordTWord_relabelEquiv]
  have h := (r.hcoh_effect 0 0 (by simp) acc hacc true).2.2.2
  have h0 := sub_eq_zero.mp (norm_le_zero_iff.mp h)
  simp only [Complex.ofReal_one, one_smul, ↓reduceIte] at h0
  refine Eq.trans ?_ h0.symm
  ext ⟨i,x⟩ ⟨j,y⟩
  change evalCliffordTWord c ((wireRelabelEquiv (pilotERoute r.e_coh_wire)).symm
      (splitAddEquiv a_E (r.base.q_M + K*n)
        (0,splitAddEquiv r.base.q_M (K*n) ((qubitVecEquivFin r.base.q_M).symm i,batchFlatEquiv K n x))))
      ((wireRelabelEquiv (pilotERoute r.e_coh_wire)).symm
      (splitAddEquiv a_E (r.base.q_M + K*n)
        (0,splitAddEquiv r.base.q_M (K*n) ((qubitVecEquivFin r.base.q_M).symm j,batchFlatEquiv K n y)))) = _
  rw [pilotEInit r.base.e_s r.e_coh_wire r.hAlign i x, pilotEInit r.base.e_s r.e_coh_wire r.hAlign j y]
  rfl

end WUP.GeneralTomography
