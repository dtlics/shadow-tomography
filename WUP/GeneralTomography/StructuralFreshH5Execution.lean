import WUP.GeneralTomography.StructuralFreshH5Lowering

noncomputable section
namespace WUP.GeneralTomography.FreshTree
open WUP.Foundations
variable {n B M W q : ℕ} {Out : Type}

lemma measure_law [Fintype Out] [DecidableEq Out]
    {k : ℕ} (hk : k ≤ B) {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (A : POVM α (Fin k → QubitVec n)) (g o b l : ℕ)
    (next : α → CostedBatchProtocol (QubitVec n) Out B) (ρ : MState (QubitVec n)) :
    (CostedBatchProtocol.measure hk A g o b l next).protocolLaw ρ =
      probMap Prod.snd (probBind (A.measure (ρ ⊗ᴹ^ k)) (fun y => (next y).protocolLaw ρ)) := by
  have h : ∀ f : Out → ℝ,
      probExpect ((CostedBatchProtocol.measure hk A g o b l next).protocolLaw ρ) f =
      probExpect (probMap Prod.snd (probBind (A.measure (ρ ⊗ᴹ^ k))
        (fun y => (next y).protocolLaw ρ))) f := by
    intro f
    rw [probExpect_map, probExpect_bind]
    have h1 := CostedBatchProtocol.measure_probExpect_out hk A g o b l next
      (AdaptiveBatchProtocol.iidSupply ρ) f
    unfold CostedBatchProtocol.protocolLaw AdaptiveBatchProtocol.protocolLaw AdaptiveBatchProtocol.outputLaw
    simp only [probExpect_map]
    exact h1
  ext x
  simpa [probExpect] using h (fun y => if y = x then 1 else 0)

lemma extra_law [Fintype Out] [DecidableEq Out] (a : ℕ)
    (P : CostedBatchProtocol (QubitVec n) Out B) (ρ : MState (QubitVec n)) :
    (addRootBitOps a P).protocolLaw ρ = P.protocolLaw ρ := by
  cases P <;> rfl

theorem costed_law [Fintype Out] [DecidableEq Out] (T : FreshTree n B Out)
    (M W : ℕ) (ρ : MState (QubitVec n)) : (T.costed M W).protocolLaw ρ = T.law ρ := by
  induction T with
  | halt x =>
    ext y
    have he := probExpect_map (fun _ : PUnit => x)
      (ProbDistribution.constant PUnit.unit) (fun z => if z = y then 1 else 0)
    change ((probMap (fun _ : PUnit => x) (ProbDistribution.constant PUnit.unit)) y : ℝ) =
      (ProbDistribution.constant x y : ℝ)
    by_cases h : x = y <;> simpa [probExpect, ProbDistribution.constant, h, Ne.symm, eq_comm] using he
  | measure s next ih =>
    simp only [costed, law, measure_law, extra_law]
    congr 2
    exact funext ih
  | coin k next ih =>
    simp only [costed, law, measure_law, realizedCoinPOVM_measure, extra_law, ih]


def Within (P : CostedBatchProtocol (QubitVec n) Out B) (C G Q L : ℕ) : Prop :=
  ∀ τ : P.Transcript, P.transcriptCopies τ ≤ C ∧ P.transcriptGates τ ≤ G ∧
    P.transcriptPeakQubits τ ≤ Q ∧ P.transcriptBitOps τ ≤ L ∧ P.transcriptOracleCalls τ ≤ 0

lemma extra_within {C G Q L : ℕ} (a : ℕ)
    {P : CostedBatchProtocol (QubitVec n) Out B} (h : Within P C G Q L) :
    Within (addRootBitOps a P) C G Q (a+L) := by
  intro τ
  rw [addRootBitOps_transcriptCopies, addRootBitOps_transcriptGates,
    addRootBitOps_transcriptPeakQubits, addRootBitOps_transcriptBitOps,
    addRootBitOps_transcriptOracleCalls]
  have h' := h (cast (congrArg AdaptiveBatchProtocol.Transcript (addRootBitOps_toProtocol a P)) τ)
  exact ⟨h'.1, h'.2.1, h'.2.2.1, Nat.add_le_add_left h'.2.2.2.1 a, h'.2.2.2.2⟩

lemma measure_within {k : ℕ} (hk : k ≤ B) {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (A : POVM α (Fin k → QubitVec n)) (g b l : ℕ)
    (next : α → CostedBatchProtocol (QubitVec n) Out B) {C G Q L L' : ℕ}
    (hc : k ≤ C) (hg : g ≤ G) (hq : l ≤ Q) (hl : b + L' ≤ L)
    (ht : ∀ y, Within (next y) (C-k) (G-g) Q L') :
    Within (CostedBatchProtocol.measure hk A g 0 b l next) C G Q L := by
  intro τ
  exact ⟨(CostedBatchProtocol.measure_transcriptCopies_le hk A g 0 b l (C-k) next
      (fun y t => (ht y t).1) τ).trans (by omega),
    (CostedBatchProtocol.measure_transcriptGates_le hk A g 0 b l (G-g) next
      (fun y t => (ht y t).2.1) τ).trans (by omega),
    CostedBatchProtocol.measure_transcriptPeakQubits_le hk A g 0 b l Q next hq
      (fun y t => (ht y t).2.2.1) τ,
    (CostedBatchProtocol.measure_transcriptBitOps_le hk A g 0 b l L' next
      (fun y t => (ht y t).2.2.2.1) τ).trans hl,
    CostedBatchProtocol.measure_transcriptOracleCalls_le hk A g 0 b l 0 next
      (fun y t => (ht y t).2.2.2.2) τ⟩


def bitBound (M W D : ℕ) := D * (drawCost M W + readCost M W) + sramAluCost W

theorem costed_bounds (T : FreshTree n B Out) (M W : ℕ)
    {C G Q D : ℕ} (hb : T.Bounds C G Q D) :
    Within (T.costed M W) C G Q (bitBound M W D) := by
  induction T generalizing C G Q D with
  | halt x =>
    rw [costed]
    intro τ
    exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.le_add_left _ _, Nat.zero_le _⟩
  | measure s next ih =>
    rw [Bounds] at hb
    obtain ⟨hc,hg,hq,hd,ht⟩ := hb
    rw [costed]
    refine measure_within _ _ _ _ _ _ hc hg hq ?_
      (fun y => extra_within _ (ih y (ht y)))
    have h : sramMemOpCost M W ≤ drawCost M W := by unfold drawCost; omega
    have h1 := Nat.mul_le_mul_left s.stepLiveQubits h
    unfold bitBound
    rw [Nat.sub_mul, Nat.mul_add s.stepLiveQubits]
    have h2 := Nat.mul_le_mul_right (drawCost M W + readCost M W) hd
    rw [Nat.mul_add s.stepLiveQubits] at h2
    omega
  | coin k next ih =>
    rw [Bounds] at hb
    obtain ⟨hd, ht⟩ := hb
    rw [costed]
    refine measure_within _ _ _ _ _ _ (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) ?_
      (fun y => extra_within _ (ih y (ht y)))
    unfold bitBound
    rw [Nat.sub_mul]
    have h2 := Nat.mul_le_mul_right (drawCost M W + readCost M W) hd
    omega




def StaticWithin (P : RealizedProtocol n B 2 M W) (C G Q L : ℕ) : Prop :=
  P.worstCopies ≤ C ∧ P.worstGates ≤ G ∧ P.worstPeakQubits ≤ Q ∧ P.worstBitOps ≤ L

lemma dispatch_bounds {C G Q L : ℕ} (k : ℕ)
    (next : BitWord k → RealizedProtocol n B 2 M W) (h : ∀ y, StaticWithin (next y) C G Q L) :
    StaticWithin (dispatch k next) C G Q (k * readCost M W + L) := by
  induction k with
  | zero => simpa only [dispatch, Nat.zero_mul, Nat.zero_add] using h Fin.elim0
  | succ k ih =>
    have ht := ih (fun x => next (Fin.snoc x true)) fun x => h _
    have hf := ih (fun x => next (Fin.snoc x false)) fun x => h _
    simp only [StaticWithin, dispatch, RealizedProtocol.worstCopies, RealizedProtocol.worstGates,
      RealizedProtocol.worstPeakQubits, RealizedProtocol.worstBitOps, sramWorstBitOps,
      sramInstrCost, Nat.succ_mul]
    refine ⟨max_le ht.1 hf.1, max_le ht.2.1 hf.2.1, max_le ht.2.2.1 hf.2.2.1, ?_⟩
    have ha := ht.2.2.2
    have hb := hf.2.2.2
    unfold readCost at *
    omega

lemma drawBits_worst (k : ℕ) :
    sramWorstBitOps (drawBits (M := M) (W := W) k) = k * drawCost M W := by
  induction k <;> simp [drawBits, sramWorstBitOps, sramInstrCost, Nat.succ_mul, drawCost, *]


theorem lower_bounds (T : FreshTree n B Out) (encode : Out → Fin (2^W))
    {C G Q D : ℕ} (hb : T.Bounds C G Q D) :
    StaticWithin (T.lower (M := M) encode) C G Q (bitBound M W D) := by
  induction T generalizing C G Q D with
  | halt x =>
    simp [StaticWithin, lower, RealizedProtocol.worstCopies, RealizedProtocol.worstGates,
      RealizedProtocol.worstPeakQubits, RealizedProtocol.worstBitOps, sramWorstBitOps,
      sramInstrCost, bitBound]
  | measure s next ih =>
    rw [Bounds] at hb
    obtain ⟨hc,hg,hq,hd,ht⟩ := hb
    have h := dispatch_bounds s.stepLiveQubits
      (fun y => lower (M := M) encode (next (toQ y))) (fun y => ih _ (ht _))
    simp only [StaticWithin, lower, RealizedProtocol.worstCopies, RealizedProtocol.worstGates,
      RealizedProtocol.worstPeakQubits, RealizedProtocol.worstBitOps]
    refine ⟨(Nat.add_le_add_left h.1 _).trans (by omega),
      (Nat.add_le_add_left h.2.1 _).trans (by omega), max_le hq h.2.2.1, ?_⟩
    refine (Nat.add_le_add (Nat.mul_le_mul_left s.stepLiveQubits
      (show sramMemOpCost M W ≤ drawCost M W by unfold drawCost; omega)) h.2.2.2).trans ?_
    unfold bitBound
    rw [← Nat.add_assoc, ← Nat.add_assoc, ← Nat.mul_add, ← Nat.add_mul,
      Nat.add_sub_of_le hd]
  | coin k next ih =>
    rw [Bounds] at hb
    obtain ⟨hd, ht⟩ := hb
    have h := dispatch_bounds (k+1)
      (fun y => lower (M := M) encode (next y)) (fun y => ih _ (ht _))
    simp only [StaticWithin, lower, RealizedProtocol.worstCopies, RealizedProtocol.worstGates,
      RealizedProtocol.worstPeakQubits, RealizedProtocol.worstBitOps, drawBits_worst]
    refine ⟨h.1, h.2.1, h.2.2.1, (Nat.add_le_add_left h.2.2.2 _).trans ?_⟩
    unfold bitBound
    rw [← Nat.add_assoc, ← Nat.add_assoc, ← Nat.mul_add, ← Nat.add_mul,
      Nat.add_sub_of_le hd]


lemma bitBound_le (D w : ℕ) :
    (bitBound D (D+w+1) D : ℝ) ≤ 16 * (D+1 : ℝ) * (D+w+1 : ℝ) := by
  have ha : Nat.clog 2 D ≤ D := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    (Nat.lt_two_pow_self (n := D)).le
  have hb : drawCost D (D+w+1) + readCost D (D+w+1) ≤ 14 * (D+w+1) := by
    unfold drawCost readCost sramAluCost sramMemOpCost sramAddrWidth sramWordWidth
    omega
  have hc : sramAluCost (D+w+1) ≤ 4 * (D+w+1) := by
    unfold sramAluCost sramWordWidth; omega
  have hd : bitBound D (D+w+1) D ≤ 16 * (D+1) * (D+w+1) :=
    (Nat.add_le_add (Nat.mul_le_mul_left D hb) hc).trans (by nlinarith)
  exact_mod_cast hd

theorem execute [Fintype Out] [DecidableEq Out] [Nonempty Out] (T : FreshTree n B Out)
    {C G Q D w : ℕ} (hb : T.Bounds C G Q D) (ho : Fintype.card Out ≤ 2^w) :
    ∃ (P : RealizedProtocol n B 2 D (D+w+1)) (decode : Fin (2^(D+w+1)) → Out),
      P.worstCopies ≤ C ∧ P.worstGates ≤ G ∧ P.worstPeakQubits ≤ Q ∧
      (P.worstBitOps : ℝ) ≤ 16 * (D+1 : ℝ) * (D+w+1 : ℝ) ∧
      ∀ st ρ, (P.toCostedK st (decodeK decode)).protocolLaw ρ = T.law ρ := by
  let h : Fintype.card Out ≤ 2^(D+w+1) :=
    ho.trans (Nat.pow_le_pow_right (by decide) (by omega))
  let enc := fun x : Out => Fin.castLE h (Fintype.equivFin Out x)
  have hi : Function.Injective enc := by
    intro x y he
    exact (Fintype.equivFin Out).injective (Fin.ext (congrArg (fun z : Fin (2^(D+w+1)) => z.val) he))
  have hs := lower_bounds (M := D) T enc hb
  refine ⟨T.lower enc, Function.invFun enc, hs.1, hs.2.1, hs.2.2.1,
    (Nat.cast_le.mpr hs.2.2.2).trans (bitBound_le D w), ?_⟩
  intro st ρ
  have hm : D ≤ 2^(D+w+1) := le_trans (by omega : D ≤ D+w+1) (Nat.lt_two_pow_self).le
  rw [lower_spec enc _ (Function.leftInverse_invFun hi) hm (by omega) T hb le_rfl, costed_law]

end WUP.GeneralTomography.FreshTree


