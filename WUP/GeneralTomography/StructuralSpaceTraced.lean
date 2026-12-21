import WUP.GeneralTomography.StructuralSpaceTracedControl
import WUP.GeneralTomography.StructuralSpaceH8PilotSynth
import WUP.GeneralTomography.StructuralSpacePublicShotSpec
import WUP.GeneralTomography.StructuralSpacePrecisionRun

/-! Additional trace charges for the H.8 adaptive controller. The pilot uses
one preparation, a slot uses two, and each has one controlled-gate cache.
The same polynomial applies to every history and every choice of weights. -/
noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations WUP.BlockEncoding WUP.WeakMeasurement SynthesisWork SKTrace
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

def pilotExtra (M q p c : ℕ) :=
  prepExtra p (finitePilotWeights M q) + 3 * rotationExtra c

def slotExtra {M : ℕ} (ps pc pg r m q : ℕ) (w : Fin M → ℤ) (l f : ℕ) :=
  prepExtra ps (finiteSlotMass q w l) + 3 * rotationExtra pc +
    prepExtra pg (taylorPrepWeight m (∑ i, ((w i).natAbs + l)) (2 * 2^f * r))

theorem controlExtra_covers {p : ℕ} (hp : 1 ≤ p) :
    let setup := fun o : PilotOp => (tControlledFiniteEntryMat 1 1 (finiteEntryBits 2 p)
      (o.entries (finiteEntryBits 2 p))).bitWork (controlVolume p)
    setup .h + setup .t + setup .td + pilotTraceCost p ≤ 3 * rotationExtra p := by
  intro setup
  have hw (o : PilotOp) : setup o + tracedBits 2 p (o.input p) ≤ rotationExtra p :=
    (o.request hp).2.1.work
  have hh := hw .h
  have ht := hw .t
  have hd := hw .td
  unfold pilotTraceCost
  omega

private theorem jointBounds : ∃ A d : ℕ, ∀ T : ℕ,
    (∀ {q p : ℕ} (w : QubitVec q → ℕ), 1 ≤ p → prepWork p w ≤ T →
      prepExtra p w ≤ prepWork p w * (A * (T+1)^d)) ∧
    (∀ {c : ℕ}, 1 ≤ c → pilotControlCacheWork c ≤ T →
      3 * rotationExtra c ≤ pilotControlCacheWork c * (A * (T+1)^d)) := by
  obtain ⟨A,d,h⟩ := prepExtra_le
  obtain ⟨B,e,g⟩ := rotationExtra_le
  refine ⟨A+3*B,d+e,fun T => ⟨?_,?_⟩⟩
  · intro q p w hp hw
    exact (h w hp hw).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega)
      (Nat.pow_le_pow_right (by omega) (by omega))))
  · intro c hc ht
    have hu := Nat.mul_le_mul_left 3 (g hc (pilotControlCacheWork_precision c) ht)
    rw [mul_left_comm, ← mul_assoc 3 B] at hu
    exact hu.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega)
      (Nat.pow_le_pow_right (by omega) (by omega))))

theorem pilotExtra_le : ∃ A d : ℕ, ∀ {M q p c T : ℕ},
    1 ≤ p → 1 ≤ c → finitePilotCacheWork M q p c ≤ T →
    pilotExtra M q p c ≤ finitePilotCacheWork M q p c * (A * (T+1)^d) := by
  obtain ⟨A,d,h⟩ := jointBounds
  refine ⟨A,d,?_⟩
  intro M q p c T hp hc ht
  unfold finitePilotCacheWork at ht ⊢
  rw [add_mul]
  exact Nat.add_le_add ((h T).1 _ hp (by omega)) ((h T).2 hc (by omega))

theorem slotExtra_le : ∃ A d : ℕ, ∀ {M ps pc pg r m q G l f T : ℕ} (w : Fin M → ℤ),
    1 ≤ ps → 1 ≤ pc → 1 ≤ pg → 4 ≤ G →
    finiteSlotWork ps pc pg r m q G w l f ≤ T →
    slotExtra ps pc pg r m q w l f ≤ finiteSlotWork ps pc pg r m q G w l f * (A * (T+1)^d) := by
  obtain ⟨A,d,h⟩ := jointBounds
  refine ⟨A,d,?_⟩
  intro M ps pc pg r m q G l f T w hs hc hg hG ht
  have hu := finiteSlotCacheWork_le ps pg r m q w l f hc hG
  refine le_trans ?_ (Nat.mul_le_mul_right _ hu)
  have ht' := hu.trans ht
  unfold finiteSlotCacheWork at ht' ⊢
  unfold slotExtra
  rw [add_mul, add_mul]
  exact Nat.add_le_add (Nat.add_le_add ((h T).1 _ hs (by omega))
    ((h T).2 hc (by omega))) ((h T).1 _ hg (by omega))

theorem integerSlotExtra_le : ∃ A d : ℕ, ∀ {M q X den qM a j C E r m l f T : ℕ}
    (w : Fin M → ℤ),
    let ps := PublicSchedule.publicPrecisions M q X den qM a j C E
    let old := integerSlotWork j a qM C E ps.1 ps.2 ps.1 r m w l f
    old ≤ T → slotExtra ps.1 ps.2 ps.1 r m qM w l f ≤ old * (A * (T+1)^d) := by
  obtain ⟨A,d,h⟩ := slotExtra_le
  refine ⟨A,d,?_⟩
  intro M q X den qM a j C E r m l f T w ps old ht
  have hs : 1 ≤ ps.1 := Nat.succ_pos _
  have hc : 1 ≤ ps.2 := Nat.succ_pos _
  unfold old integerSlotWork at ht ⊢
  dsimp only at ht ⊢
  refine h w hs hc hs ?_ ht
  have hu := Nat.mul_le_mul_right (108 * a + 31 * counterBits (2*j+1) + 24)
    (show 1 ≤ 2*j+1 by omega)
  omega



/-- Scale the extra work by the actual multiplicity. In particular, an unused
slot incurs no synthesis work even when its precision is arbitrarily large. -/
private lemma scaleExtra {A d old extra L : ℕ} {G : ℝ}
    (h : ∀ T : ℕ, old ≤ T → extra ≤ old * (A * (T+1)^d))
    (hG : (L:ℝ) * old ≤ G) :
    (L:ℝ) * extra ≤ G * (A * (G+1)^d) := by
  have hg : 0 ≤ G := le_trans (by positivity) hG
  by_cases hl : L = 0
  · rw [hl, Nat.cast_zero, zero_mul]
    positivity
  have ho : (old:ℝ) ≤ G := (le_mul_of_one_le_left (Nat.cast_nonneg _)
    (show (1:ℝ) ≤ L by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hl)).trans hG
  have hx := Nat.cast_le (α:=ℝ) |>.mpr (h ⌊G⌋₊ (Nat.le_floor ho))
  push_cast at hx
  refine (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)).trans ?_
  rw [← mul_assoc]
  have hf := Nat.floor_le hg
  gcongr

theorem pilotTrace_budget : ∃ A d : ℕ, ∀ (M q r e : ℕ) (G : ℝ),
    let p := pilotPrepPrec r
    let c := pilotCtrlPrec r e
    (finitePilotCacheWork M q p c : ℝ) ≤ G →
    ((finitePilotCacheWork M q p c + pilotExtra M q p c : ℕ) : ℝ) ≤
      G + G * (A * (G+1)^d) := by
  obtain ⟨A,d,h⟩ := pilotExtra_le
  refine ⟨A,d,?_⟩
  intro M q r e G p c hg
  rw [Nat.cast_add]
  refine add_le_add hg ?_
  simpa only [Nat.cast_one, one_mul] using
    (scaleExtra (A:=A) (d:=d) (old:=finitePilotCacheWork M q p c)
      (extra:=pilotExtra M q p c) (L:=1) (G:=G)
      (fun _ => h (le_max_left _ _) (le_max_left _ _)) (by simpa using hg))

/-- The shot budget includes the original tree depth, feedback computation,
scheduled precision calculation, and all copies of the integer slot. -/
theorem slotTrace_budget : ∃ A d : ℕ, ∀ {M q X den qM a j C E r m l f : ℕ}
    (w : Fin M → ℤ) (L steps : ℕ) (depth G : ℝ),
    let ps := PublicSchedule.publicPrecisions M q X den qM a j C E
    let old := integerSlotWork j a qM C E ps.1 ps.2 ps.1 r m w l f
    let extra := slotExtra ps.1 ps.2 ps.1 r m qM w l f
    let calcWork := PublicSchedule.precisionWork M q X den qM a j C E
    0 ≤ depth → depth + steps + (L:ℝ)*old + calcWork ≤ G →
    depth + steps + (L:ℝ)*(old + extra : ℕ) + calcWork ≤ G + G * (A * (G+1)^d) := by
  obtain ⟨A,d,h⟩ := integerSlotExtra_le
  refine ⟨A,d,?_⟩
  intro M q X den qM a j C E r m l f w L steps depth G ps old extra calcWork hd hg
  have hu : (L:ℝ)*old ≤ G := by
    linarith only [hd,hg,Nat.cast_nonneg (α:=ℝ) steps,Nat.cast_nonneg (α:=ℝ) calcWork]
  have hx := scaleExtra (A:=A) (d:=d) (extra:=extra)
    (fun _ => h (q:=q) (X:=X) (den:=den) (qM:=qM) (a:=a) (j:=j) (C:=C)
      (E:=E) (r:=r) (m:=m) (l:=l) (f:=f) w) hu
  rw [Nat.cast_add, mul_add]
  linarith only [hg,hx]

end WUP.GeneralTomography
