import WUP.GeneralTomography.StructuralFiniteRetainedLeafCost
import WUP.GeneralTomography.StructuralFiniteRetainedCT

/-! Finite input syntax for a retained controlled block. A program contains
wire indices, Clifford+T words, bounded natural coefficients and discrete
column phases. Ideal matrices and error certificates do not occur in it. -/
noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations Matrix WUP.BlockEncoding
set_option maxHeartbeats 1600000

inductive RetainedRequest (B : ℕ) : ℕ → Type where
  | ratio (u v : ℕ) (h : u+v < 2^B) : RetainedRequest B 1
  | out (u v : ℕ) (z₀ z₁ : RetainedPhase) (h : u+v < 2^B) : RetainedRequest B 1
  | flip : RetainedRequest B 1
  | scaled (Q m : ℕ) (h : Q^2 < 2^B) (hm : m ≤ Q^2) : RetainedRequest B 2

variable {p B n d q : ℕ}

def RetainedRequest.entries (b : ℕ) : {k : ℕ} → RetainedRequest B k → DyadicMat k
  | _, .ratio u v _ => rySqrtRatioEntryMat b u v
  | _, .out u v z₀ z₁ _ => retainedOutEntry u v z₀ z₁ b
  | _, .flip => retainedXEntry b
  | _, .scaled Q m _ _ => retainedScaledRotEntry Q m b

def RetainedRequest.entryWork (b : ℕ) : {k : ℕ} → RetainedRequest B k → ℕ
  | _, .ratio u v _ => sramWorstBitOps (sramRySqrtRatioProg b u v)
  | _, .out u v _ _ _ => sramWorstBitOps (sramRySqrtRatioProg b v u)
  | _, .flip => 0
  | _, .scaled Q m _ _ => sramWorstBitOps (sramRySqrtRatioProg b (Q^2-m) m)

inductive RetainedPlan (B n : ℕ) : Type where
  | exactCT (w : List (CliffordTGate n))
  | controlled {d : ℕ} (c : Fin n) (e : Fin d ↪ Fin n) (hd : ∀ i, c ≠ e i)
      (w : List (CliffordTGate d))
  | request {k : ℕ} (e : Fin (k+1) ↪ Fin n) (r : RetainedRequest B k)
  | compose (x y : RetainedPlan B n)
  | adjoint (x : RetainedPlan B n)

/-- The two entries shared by all controlled Clifford+T calls at precision p.
The initialization is charged once by retainedCTSetup. -/
def retainedDispatchAt (p : ℕ) (c : Fin n) (e : Fin d ↪ Fin n) (hd : ∀ i, c ≠ e i) :=
  let b := finiteEntryBits 2 p
  let st := sramInitState 3 0 (2*b+3) Fin.elim0
  let u := sramFinalState (retainedCTConstants b) (fun _ => false) st
  retainedCTDispatch p (u.regs 0).val (u.regs 1).val c e hd

def RetainedPlan.word (p : ℕ) : RetainedPlan B n → List (CliffordTGate n)
  | .exactCT w => w
  | .controlled c e hd w => w.flatMap (fun g => (retainedDispatchAt p c e hd g).1)
  | .request (k:=k) e r =>
    let b := unconditionalFiniteSynthSpec.entryBits (k+1) p
    embedCliffordTWord e (unconditionalFiniteSynthSpec.synth (k+1) p (ctrl1DyadicMat b (r.entries b)))
  | .compose x y => x.word p ++ y.word p
  | .adjoint x => adjointCliffordTWord (x.word p)

def RetainedPlan.work (p : ℕ) : RetainedPlan B n → ℕ
  | .exactCT w => w.length
  | .controlled c e hd w => (w.map (fun g => (retainedDispatchAt p c e hd g).2)).sum
  | .request (k:=k) _ r =>
    let b := finiteEntryBits (k+1) p
    r.entryWork b + skSramOverhead * finiteSynthSteps (k+1) p (ctrl1DyadicMat b (r.entries b))
  | .compose x y => x.work p + y.work p
  | .adjoint x => x.work p

theorem RetainedRequest.cost (r : RetainedRequest B q) (hp : 1 ≤ p)
    (e : Fin (q+1) ↪ Fin n) :
    (RetainedPlan.request e r).work p ≤ retainedUnitCap p B := by
  have hq : q+1 ≤ 4 := by cases r <;> decide
  let b := finiteEntryBits (q+1) p
  have he : r.entryWork b ≤ 128 * 300 * (2*(p+64)+B+40)^2 := by
    cases r with
    | flip => exact Nat.zero_le _
    | ratio u v h => exact retainedRatioCap (p:=p) hq h
    | out u v z₀ z₁ h =>
      exact retainedRatioCap (p:=p) (u:=v) (v:=u) hq (by omega)
    | scaled Q m h hm =>
      exact retainedRatioCap (p:=p) (u:=Q^2-m) (v:=m) hq (by omega)
  have hc := (structuralSKBitOps_ge_mul_steps (q+1) p hp
    (ctrl1DyadicMat b (r.entries b))).trans (RetainedSynth.skCap_le hq hp le_rfl)
  rw [RetainedPlan.work]
  exact (Nat.add_le_add he hc).trans (by unfold retainedUnitCap; omega)

theorem RetainedLeaf.run (hp : 1 ≤ p) (c : Fin n) (e : Fin d ↪ Fin n) (hd : ∀ i, c ≠ e i)
    {g : LocalGate d} (hg : RetainedLeaf B g) :
    ∃ r : RetainedPlan B n, r.word p =
      compiledCtrlLocalGateWord unconditionalFiniteSynthSpec p c e hd g ∧
      r.work p ≤ retainedUnitCap p B := by
  cases hg with
  | @ratio u v h i U hu he =>
    exact ⟨.request (pairEmb c (e i) (hd i)) (.ratio u v h), by
        simp only [RetainedPlan.word, RetainedRequest.entries, compiledCtrlLocalGateWord],
      RetainedRequest.cost _ hp _⟩
  | @out u v z₀ z₁ h i U hu he =>
    exact ⟨.request (pairEmb c (e i) (hd i)) (.out u v z₀ z₁ h), by
        simp only [RetainedPlan.word, RetainedRequest.entries, compiledCtrlLocalGateWord],
      RetainedRequest.cost _ hp _⟩
  | @flip i U hu he =>
    exact ⟨.request (pairEmb c (e i) (hd i)) .flip, by
        simp only [RetainedPlan.word, RetainedRequest.entries, compiledCtrlLocalGateWord],
      RetainedRequest.cost _ hp _⟩
  | @scaled Q m h hm i j hij U hu he =>
    exact ⟨.request (tripleEmb c (e i) (e j) (hd i) (hd j) (e.injective.ne hij)) (.scaled Q m h hm), by
        simp only [RetainedPlan.word, RetainedRequest.entries, compiledCtrlLocalGateWord],
      RetainedRequest.cost _ hp _⟩

variable {G t : ℕ} {δ : ℝ} {U : RetainedMat d} {w : List (CliffordTGate d)}

theorem FiniteTrace.run (h : FiniteTrace p B G δ U w t) :
    ∃ r : RetainedPlan B d, r.word p = w ∧ r.work p ≤ t := by
  induction h with
  | exactCT he => exact ⟨.exactCT _,rfl,le_rfl⟩
  | compiledCT hp c e hd v =>
    have hs := retainedCTRun_spec p hp c e hd v (fun _ => false)
      (sramInitState 3 0 _ Fin.elim0)
    exact ⟨.controlled c e hd v,hs.1,hs.2.1⟩
  | localGate hp c e hd g hg => exact hg.run hp c e hd
  | mul _ _ _ ih ik =>
    obtain ⟨x,hx,hxc⟩ := ih
    obtain ⟨y,hy,hyc⟩ := ik
    exact ⟨.compose x y,by rw [RetainedPlan.word,hx,hy],Nat.add_le_add hxc hyc⟩
  | adjoint _ ih =>
    obtain ⟨x,hx,hxc⟩ := ih
    exact ⟨.adjoint x,by rw [RetainedPlan.word,hx],hxc⟩
  | mono _ _ _ ih => exact ih

theorem GeneratedCtrl.run (h : GeneratedCtrl p B G δ U w) (hp : 1 ≤ p) :
    ∃ r : RetainedPlan B d, r.word p = w ∧
      retainedCTSetup p + r.work p ≤ (G+1) * retainedUnitCap p B := by
  obtain ⟨t,ht,hle⟩ := h.work
  obtain ⟨r,hr,hc⟩ := ht.run
  refine ⟨r,hr,?_⟩
  rw [Nat.succ_mul,Nat.add_comm (retainedCTSetup p)]
  exact Nat.add_le_add (hc.trans hle) ((retainedCTSetup_le p hp).trans
    (by unfold retainedUnitCap; omega))

end WUP.GeneralTomography


