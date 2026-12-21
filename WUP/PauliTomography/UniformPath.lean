import WUP.PauliTomography.UniformFeedback
import WUP.PauliTomography.UniformPathCoeff
import WUP.PauliTomography.UniformReadoutBounds
import WUP.PauliTomography.StructuralE4Bridge

/-! Read-only controller for the measured prefix of a Pauli transition.
A row layout gives the addresses of the two Bell records and the shots
of one position. Only earlier steps are accessed. No feedback values are
required in memory. -/

namespace WUP.PauliTomography
open WUP.InfoGain WUP.FeedbackInfo WUP.Foundations

namespace UniformPath

structure Layout where
  label : ℕ
  pilot : ℕ
  compareBase : ℕ
  shots : ℕ → ℕ

def reading (n J E : ℕ) (a : Layout) (k u t B : ℕ) : RatExpr :=
  readTransitionExpr (UniformRatio.tally n a.label J a.pilot)
    (UniformRatio.tally n a.label E a.compareBase) (a.shots k) k u t B

def readingSize (n V H L : ℕ) :=
  2*((10*(2*(5+V*(3+25*n)))+40)+(7+H*(4+L*11)))+7

def bits (r V H L U : ℕ) := 512*r+256+4*V+H+2*L+U+8

structure Within (a : Layout) (n J E M : ℕ) : Prop where
  lab : a.label+n ≤ M
  first : a.pilot+J*(2*n) ≤ M
  second : a.compareBase+E*(2*n) ≤ M

private lemma dyn_literal (n addr V base : ℕ) : (dynCount n addr V base).literal ≤ 2 := by
  have hr (x z : ℕ) : (dynRow n addr x z).literal ≤ 2 := by
    induction n generalizing x z addr with
    | zero => simp [dynRow, NatExpr.literal]
    | succ n ih =>
      rw [dynRow, NatExpr.literal]
      exact max_le (by simp [dynLocal, bellLocalPlus, NatExpr.literal]) (ih _ _ _)
  induction V generalizing base with
  | zero => simp [dynCount, NatExpr.literal]
  | succ V ih =>
    rw [dynCount, NatExpr.literal]
    exact max_le (hr _ _) (ih _)

private lemma tally_literal (n addr V base : ℕ) :
    (UniformRatio.tally n addr V base).literal ≤ 2+4*V := by
  simp only [UniformRatio.tally, RatExpr.literal, IntExpr.literal, NatExpr.literal]
  have := dyn_literal n addr V base
  omega

private lemma read_literal (B u t : ℕ) :
    2+2*2^(t+u)+2^u+2*B*2^t*2^(t+u) < 2^(B+t+(t+u)+4) := by
  let r := 2^(B+t+(t+u))
  have h₁ : 2^u ≤ r := Nat.pow_le_pow_right (by decide) (by omega)
  have h₂ : 2^(t+u) ≤ r := Nat.pow_le_pow_right (by decide) (by omega)
  have h₃ : B*2^t*2^(t+u) ≤ r := by
    dsimp only [r]
    rw [pow_add 2 (B+t), pow_add 2 B]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)
  have h₄ : 0 < r := by unfold r; positivity
  rw [pow_add _ _ 4, Nat.mul_assoc 2 B, Nat.mul_assoc 2 (B*2^t)]
  omega

variable {n J E M V H L U k t u B r g : ℕ} {a : Layout} {mem : ℕ → ℕ}

structure ShotBound (a : Layout) (M H L U k u t B : ℕ) : Prop where
  room : a.shots k + 2*(B*4^t) ≤ M
  probes : 4^t ≤ L
  count : B ≤ H
  exp : u ≤ U

theorem reading_valid {q : RatPair} (h : Within a n J E M) (hJ : J ≤ V) (hE : E ≤ V)
    (hd : ShotBound a M H L U k u t B) (r : ℕ)
    (he : (reading n J E a k u t B).Rep mem q) :
    RatExpr.Valid mem M (bits r V H L U) (readingSize n V H L) (reading n J E a k u t B) q := by
  let p := UniformRatio.tally n a.label J a.pilot
  let z := UniformRatio.tally n a.label E a.compareBase
  obtain ⟨hs,hspan,hl⟩ := readTransitionExpr_bound p z (a.shots k) k u t B
  obtain ⟨hp,hp'⟩ := UniformRatio.tally_bounds n a.label J a.pilot
  obtain ⟨hz,hz'⟩ := UniformRatio.tally_bounds n a.label E a.compareBase
  refine ⟨he, hspan.trans (max_le (max_le (hp'.trans (max_le h.lab h.first))
    (hz'.trans (max_le h.lab h.second))) hd.room), hl.trans_lt ?_, hs.trans ?_⟩
  · have ht : t ≤ L := (Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_left (by decide : 2 ≤ 4) t)).trans hd.probes
    have hn : 2+4*V < 2^(bits r V H L U) :=
      lt_of_le_of_lt (by unfold bits; omega : 2+4*V ≤ bits r V H L U) Nat.lt_two_pow_self
    have hb := hd.count
    have hu := hd.exp
    refine max_lt (max_lt (by omega) (max_lt ?_ ?_)) ((read_literal B u t).trans_le
      (Nat.pow_le_pow_right (by decide) (by unfold bits; omega)))
    · exact (tally_literal n _ J _).trans_lt (by omega)
    · exact (tally_literal n _ E _).trans_lt (by omega)
  · have hs1 : p.size + z.size ≤ 2*(5+V*(3+25*n)) := by
      have ha := Nat.mul_le_mul_right (3+25*n) hJ
      have hb := Nat.mul_le_mul_right (3+25*n) hE
      unfold p z
      omega
    have hb := hd.count
    have ht := hd.probes
    unfold readTransitionSize readingSize
    gcongr

def prediction (r g : ℕ) (j : Fin (g*(256*r)+1)) (read : Fin j.val → RatExpr) : RatExpr :=
  pathPredExpr j (fun k => pathCoeffExpr r g j ⟨k.val, k.isLt.trans j.isLt⟩) read

def predSize (r g n V H L : ℕ) :=
  pathPredSize (g*(256*r)) pathCoeffSize (readingSize n V H L)

theorem prediction_valid (hg : g ≤ 2) (j : Fin (g*(256*r)+1))
    {read : Fin j.val → RatExpr} {Y : Fin (g*(256*r)+1) → RatPair}
    (hy : ∀ k, RatExpr.Valid mem M (bits r V H L U) (readingSize n V H L)
      (read k) (Y ⟨k.val, k.isLt.trans j.isLt⟩)) :
    RatExpr.Valid mem M (bits r V H L U) (predSize r g n V H L)
      (prediction r g j read) (pathPredRat r g Y j) := by
  refine pathPredExpr_valid j (by unfold bits; omega) ?_ hy
  intro k
  refine ⟨pathCoeffExpr_rep .., ?_, ?_, pathCoeffExpr_size _ _ _ _ hg⟩
  · rw [pathCoeffExpr_span]; exact Nat.zero_le _
  · exact (pathCoeffExpr_literal _ _ _ _ hg).trans_lt
      (lt_of_le_of_lt (by unfold bits; omega : 512*r+256 ≤ bits r V H L U) Nat.lt_two_pow_self)


structure History (mem : ℕ → ℕ) (a : Layout) (n J E : ℕ) (p z : RatPair) : Prop where
  pilotPos : 0 < J
  cmpPos : 0 < E
  data : ∃ (P : PauliString n) (pj : Fin J → Fin n → Qubit × Qubit)
      (pe : Fin E → Fin n → Qubit × Qubit),
    PauliRow mem a.label P ∧ BellRows mem a.pilot pj ∧ BellRows mem a.compareBase pe ∧
    p = bellTallyRat pilotPos P pj ∧ z = bellTallyRat cmpPos P pe

lemma History.reps {p z : RatPair} (h : History mem a n J E p z) :
    (UniformRatio.tally n a.label J a.pilot).Rep mem p ∧
    (UniformRatio.tally n a.label E a.compareBase).Rep mem z := by
  obtain ⟨P,pj,pe,hl,hj,he,eq1,eq2⟩ := h.data
  constructor
  · rw [eq1]; exact (UniformRatio.tally_spec h.pilotPos hl hj).1
  · rw [eq2]; exact (UniformRatio.tally_spec h.cmpPos hl he).1

/-- Batch and exponent values are public schedule indices. Local observations
are read from memory, with the two Bell records accessed only in step zero. -/
def pairedInput (n J E : ℕ) (a : Layout) (s B tExp uExp k : ℕ) : RatExpr :=
  reading n J E a k (if k = 0 then tExp else uExp) 0 (if k = 0 then s*B else B)

def pairedRows {m G : ℕ} (mem : ℕ → ℕ) (base : ℕ) (α : ℝ) (uExp : ℕ)
    (db : DetPairSavedBundle n m G) (k : ℕ)
    (out : pairTransitionStepV α ((2:ℝ)^(-(uExp : ℤ))) db.toIdeal k) (i : Fin m) : Prop :=
  let e : (Σ _ : Fin m, Fin 1) ≃ Fin (∑ _ : Fin m, (1 : ℕ)) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
  ∀ l : Fin (if k = 0 then rotStep (pauliR α) 1 * pairB α else pairB α), mem (base+2*l.val) = (out l (e ⟨i,0⟩)).1.toNat ∧
    mem (base+2*l.val+1) = (out l (e ⟨i,0⟩)).2.val

theorem pairedInput_rep {m G uExp : ℕ} (α : ℝ) (db : DetPairSavedBundle n m G)
    (p z : Fin m → RatPair)
    (out : pairTransitionStepV α ((2:ℝ)^(-(uExp : ℤ))) db.toIdeal k) (i : Fin m)
    (hh : History mem a n J E (p i) (z i)) (h : pairedRows mem (a.shots k) α uExp db k out i) :
    (pairedInput n J E a (rotStep (pauliR α) 1) (pairB α) db.tExp uExp k).Rep mem
      (detPairReading α db.tExp uExp db.toIdeal p z k out i) := by
  unfold pairedInput reading readTransitionExpr
  dsimp only [detPairReading]
  rw [Nat.zero_add]
  have hM : (if k = 0 then max 1 (Nat.ceil (1/db.toIdeal.t))
      else max 1 (Nat.ceil (1/((2:ℝ)^(-(uExp : ℤ)))))) =
      2^(if k = 0 then db.tExp else uExp) := by
    split_ifs <;> exact pairOffsetCellCount_eq_pow2 _
  have hh' := hh.reps
  let d : RatExpr := if k = 0 then (UniformRatio.tally n a.label J a.pilot).divSafe
    (UniformRatio.tally n a.label E a.compareBase) else .ofNat (.const 1)
  have hd : d.Rep mem (if k = 0 then (p i).divSafe (z i) else RatPair.ofNat 1) := by
    unfold d
    split_ifs
    · exact hh'.1.divSafe hh'.2
    · exact RatExpr.rep_ofNat mem (.const 1)
  rw [← hM]
  exact pairReadoutExpr_rep hd _ _ h

def pairUpdate (n J E : ℕ) (a : Layout) (r B tExp uExp : ℕ) (j : Fin (2*(256*r)+1)) : RatExpr :=
  prediction r 2 j fun k => pairedInput n J E a (256*r) B tExp uExp k.val

def pairEmpirical {m : ℕ} (n J E : ℕ) (a : Fin m → Layout) (r B tExp uExp : ℕ)
    (j : Fin (2*(256*r)+1)) : Fin (6*m) → RatExpr :=
  empiricalExpr uExp (fun i => pairUpdate n J E (a i) r B tExp uExp j)

section Paired
variable {m G uExp : ℕ} {α : ℝ} {db : DetPairSavedBundle n m G}
  {p z : Fin m → RatPair} {A : Fin m → Layout}

noncomputable def pairExt (α : ℝ) (uExp : ℕ) (db : DetPairSavedBundle n m G) (p z : Fin m → RatPair)
    (j : Fin (2*rotStep (pauliR α) 1+1))
    (pref : DepPrefix (pairTransitionStepV α ((2:ℝ)^(-(uExp : ℤ))) db.toIdeal) j.val) :
    Fin (2*rotStep (pauliR α) 1+1) → Fin m → RatPair :=
  fun k i => if hk : k.val < j.val then
    detPairReading α db.tExp uExp db.toIdeal p z k.val (depGet k.val hk pref) i
    else RatPair.ofNat 0

def pairIndex {r : ℕ} (j : Fin (2*rotStep r 1+1)) : Fin (2*(256*r)+1) :=
  ⟨j.val, by rw [← rotStep_one_eq]; exact j.isLt⟩

structure PairRecord (mem : ℕ → ℕ) (A : Fin m → Layout) (J E M V H U : ℕ)
    (α : ℝ) (uExp : ℕ) (db : DetPairSavedBundle n m G) (p z : Fin m → RatPair)
    (j : Fin (2*rotStep (pauliR α) 1+1))
    (pref : DepPrefix (pairTransitionStepV α ((2:ℝ)^(-(uExp : ℤ))) db.toIdeal) j.val) : Prop where
  jle : J ≤ V
  ele : E ≤ V
  ule : uExp ≤ U
  addr : ∀ i, Within (A i) n J E M
  bell : ∀ i, History mem (A i) n J E (p i) (z i)
  limits : ∀ i (k : Fin j.val), ShotBound (A i) M H 1 U k.val
    (if k.val = 0 then db.tExp else uExp) 0
    (if k.val = 0 then rotStep (pauliR α) 1 * pairB α else pairB α)
  shots : ∀ i (k : Fin j.val), pairedRows mem ((A i).shots k.val) α uExp db k.val
    (depGet k.val k.isLt pref) i

variable {j : Fin (2*rotStep (pauliR α) 1+1)}
  {pref : DepPrefix (pairTransitionStepV α ((2:ℝ)^(-(uExp : ℤ))) db.toIdeal) j.val}


theorem PairRecord.pred (h : PairRecord mem A J E M V H U α uExp db p z j pref) (i : Fin m) :
    RatExpr.Valid mem M (bits (pauliR α) V H 1 U) (predSize (pauliR α) 2 n V H 1)
      (pairUpdate n J E (A i) (pauliR α) (pairB α) db.tExp uExp (pairIndex j))
      (detPairPred (pairExt α uExp db p z j pref) j i) := by
  unfold pairUpdate detPairPred
  refine prediction_valid (by decide : 2 ≤ 2) (pairIndex j) ?_
  intro k
  have hk : k.val < j.val := k.isLt
  dsimp only [pairExt]
  rw [dite_eq_left hk]
  have hl := h.limits i k
  have he := pairedInput_rep α db p z _ i (h.bell i) (h.shots i k)
  simp only [rotStep_one_eq] at hl he
  exact reading_valid (h.addr i) h.jle h.ele hl _ he

theorem PairRecord.empirical (h : PairRecord mem A J E M V H U α uExp db p z j pref)
    (idx : Fin (6*m)) :
    RatExpr.Valid mem M (bits (pauliR α) V H 1 U)
      (empiricalSize (predSize (pauliR α) 2 n V H 1))
      (pairEmpirical n J E A (pauliR α) (pairB α) db.tExp uExp (pairIndex j) idx)
      (detPairTrainCoeff uExp (detPairPred (pairExt α uExp db p z j pref) j) idx) := by
  exact empiricalExpr_valid (by unfold bits; omega) (by have := h.ule; unfold bits; omega) h.pred idx

theorem PairRecord.field (h : PairRecord mem A J E M V H U α uExp db p z j pref) (i : Fin m) :
    RatExpr.Valid mem M (bits (pauliR α) V H 1 U)
      (4*predSize (pauliR α) 2 n V H 1 + 103)
      (uniformFieldExpr uExp (pairUpdate n J E (A i) (pauliR α) (pairB α) db.tExp uExp (pairIndex j)))
      (fieldCoeffRat uExp (detPairPred (pairExt α uExp db p z j pref) j i)) :=
  uniformFieldExpr_valid (by unfold bits; omega) (by have := h.ule; unfold bits; omega) (h.pred i)

theorem PairRecord.verifConstant (h : PairRecord mem A J E M V H U α uExp db p z j pref)
    (hm : 4*m < 2^(bits (pauliR α) V H 1 U)) :
    RatExpr.Valid mem M (bits (pauliR α) V H 1 U)
      (12*RatExpr.sumSize m (4*predSize (pauliR α) 2 n V H 1 + 7) + 469)
      (verifConstantExpr uExp (fun i =>
        pairUpdate n J E (A i) (pauliR α) (pairB α) db.tExp uExp (pairIndex j)))
      (pairVerifC0Rat uExp (detPairPred (pairExt α uExp db p z j pref) j)) :=
  verifConstantExpr_valid (by unfold bits; omega) (by have := h.ule; unfold bits; omega) hm h.pred


def pairMachine {m : ℕ} (n J E M V H U : ℕ) (A : Fin m → Layout)
    (r B tExp uExp : ℕ) (j : Fin (2*(256*r)+1)) (idx : Fin (6*m)) :=
  let K := empiricalSize (predSize r 2 n V H 1)
  (pairEmpirical n J E A r B tExp uExp j idx).compile K M
    (RatExpr.width M (bits r V H 1 U) K)

theorem PairRecord.exec (h : PairRecord mem A J E M V H U α uExp db p z j pref)
    (idx : Fin (6*m)) (cs : ℕ → Bool) :
    let r := pauliR α
    let K := empiricalSize (predSize r 2 n V H 1)
    let b := bits r V H 1 U
    let W := RatExpr.width M b K
    let code := pairMachine n J E M V H U A r (pairB α) db.tExp uExp (pairIndex j) idx
    ∀ s : SRamState (K+1) M W,
      (∀ i < M, (s.readMemNat i).val = mem i) → (∀ i < M, mem i < 2^b) →
      RatExpr.Holds (detPairTrainCoeff uExp
        (detPairPred (pairExt α uExp db p z j pref) j) idx) s (execSRam code cs s).1 ∧
      sramMaxCoins code = 0 ∧ sramBitOps code cs s ≤ K*(40*(M+W+2)^2) ∧
      NatExpr.syntaxNodes code ≤ 7*K+2 := by
  intro r K b W code s hs hm
  have hc := h.empirical idx
  obtain ⟨hx, hy, hz⟩ := hc.resources
  exact ⟨hc.exec (by unfold bits; omega) hm cs s hs, hx, (sramBitOps_le_worst code cs s).trans hy, hz⟩

end Paired


def mainField (n J E : ℕ) (a : Layout) (r B tExp uExp tOld tNew : ℕ)
    (j : Fin (1*(256*r)+1)) : RatExpr :=
  uniformFieldExpr uExp (prediction r 1 j (fun k =>
    reading n J E a k.val (if k.val = 0 then tExp else uExp)
      (if k.val = 0 then tOld else tNew) (if k.val = 0 then 256*r*B else B)))

section Main
variable {m G aExp uExp : ℕ} {db : DetSavedGroupBundle n m G}
  {p z : Fin m → RatPair} {i : Fin m}

noncomputable def mainRawField (aExp uExp : ℕ) (db : DetSavedGroupBundle n m G)
    (p z : Fin m → RatPair) (i : Fin m)
    (j : Fin (1*(256*pauliR ((2:ℝ)^(-(aExp:ℤ))))+1))
    (pref : DepPrefix (oneTransitionStepV ((2:ℝ)^(-(aExp:ℤ))) ((2:ℝ)^(-(uExp:ℤ))) db.toIdeal) j.val) :
    RatPair :=
  let r := pauliR ((2:ℝ)^(-(aExp:ℤ)))
  let y : Fin (1*(256*r)+1) → RatPair := fun k =>
    if hk : k.val < j.val then
      detReadoutStepRat aExp uExp db p z k.val (depGet k.val hk pref) i
    else RatPair.ofNat 0
  fieldCoeffRat uExp (pathPredRat r 1 y j)

structure MainRecord (mem : ℕ → ℕ) (a : Layout) (J E M V H L U : ℕ)
    (aExp uExp : ℕ) (db : DetSavedGroupBundle n m G) (p z : Fin m → RatPair)
    (i : Fin m) (j : Fin (1*(256*pauliR ((2:ℝ)^(-(aExp:ℤ))))+1))
    (pref : DepPrefix (oneTransitionStepV ((2:ℝ)^(-(aExp:ℤ))) ((2:ℝ)^(-(uExp:ℤ))) db.toIdeal) j.val) : Prop where
  jle : J ≤ V
  ele : E ≤ V
  ule : uExp ≤ U
  addr : Within a n J E M
  bell : History mem a n J E (p i) (z i)
  limits : ∀ k : Fin j.val,
    let α := (2:ℝ)^(-(aExp:ℤ))
    ShotBound a M H L U k.val (if k.val = 0 then db.tExp else uExp)
      (if k.val = 0 then (db.circ (db.grp i)).slotExp else pauliSlotCountExp m db.k uExp)
      (if k.val = 0 then rotStep (pauliR α) 1 * pauliB α else pauliB α)
  shots : ∀ k : Fin j.val, TransitionRows mem (a.shots k.val) aExp uExp db k.val
    (depGet k.val k.isLt pref) i

variable {j : Fin (1*(256*pauliR ((2:ℝ)^(-(aExp:ℤ))))+1)}
  {pref : DepPrefix (oneTransitionStepV ((2:ℝ)^(-(aExp:ℤ))) ((2:ℝ)^(-(uExp:ℤ))) db.toIdeal) j.val}

theorem MainRecord.field (h : MainRecord mem a J E M V H L U aExp uExp db p z i j pref) :
    let α := (2:ℝ)^(-(aExp:ℤ))
    let r := pauliR α
    RatExpr.Valid mem M (bits r V H L U) (4*predSize r 1 n V H L+103)
      (mainField n J E a r (pauliB α) db.tExp uExp (db.circ (db.grp i)).slotExp
        (pauliSlotCountExp m db.k uExp) j) (mainRawField aExp uExp db p z i j pref) := by
  intro α r
  unfold mainRawField mainField
  refine uniformFieldExpr_valid (by unfold bits; omega) (by have := h.ule; unfold bits; omega)
    (prediction_valid (by decide : 1 ≤ 2) j ?_)
  intro k
  have hl := h.limits k
  have he := readTransitionExpr_rep db p z _ i h.bell.reps.1 h.bell.reps.2 (h.shots k)
  dsimp only at hl he ⊢
  rw [dite_eq_left k.isLt]
  simp only [rotStep_one_eq] at hl he
  exact reading_valid h.addr h.jle h.ele hl _ he

end Main
end UniformPath
end WUP.PauliTomography
