import WUP.FermionicPool.Table3ControllerPoly
import WUP.FermionicPool.Table3TournamentGeneratedBudget

/-! A single univariate polynomial dominates all four fixed-batch work
bounds. Its argument is the sum of the four integer input parameters. -/
noncomputable section
namespace WUP.FermionicPool.WorkBound
open WUP.Foundations Table3Schedule Tournament Dedicated BellRouting EmpiricalPrune
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

structure Size where
  n : ℕ
  D : ℕ
  R : ℕ
  L : ℕ

def Size.total (s : Size) : ℕ := s.n + s.D + s.R + s.L

def B (f : Size → ℝ) : Prop :=
  ∃ p : Polynomial ℝ, ∀ s (x : ℝ), (s.total : ℝ) ≤ x → 0 ≤ f s ∧ f s ≤ p.eval x

theorem B.const (c : ℝ) (hc : 0 ≤ c) : B (fun _ => c) :=
  ⟨Polynomial.C c, fun _ _ _ => ⟨hc, by simp⟩⟩

theorem B.coord (f : Size → ℕ) (h : ∀ s, f s ≤ s.total) : B (fun s => (f s : ℝ)) :=
  ⟨Polynomial.X, fun s _ ht => ⟨by positivity, by rw [Polynomial.eval_X]; exact (Nat.cast_le.mpr (h s)).trans ht⟩⟩

theorem B.add {f g : Size → ℝ} (hf : B f) (hg : B g) : B (fun s => f s + g s) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  refine ⟨p+q,fun s x ht => ⟨add_nonneg (hp s x ht).1 (hq s x ht).1,?_⟩⟩
  rw [Polynomial.eval_add]
  exact add_le_add (hp s x ht).2 (hq s x ht).2

theorem B.mul {f g : Size → ℝ} (hf : B f) (hg : B g) : B (fun s => f s * g s) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  refine ⟨p*q,fun s x ht => ⟨mul_nonneg (hp s x ht).1 (hq s x ht).1,?_⟩⟩
  rw [Polynomial.eval_mul]
  exact mul_le_mul (hp s x ht).2 (hq s x ht).2 (hq s x ht).1 ((hp s x ht).1.trans (hp s x ht).2)

theorem B.pow {f : Size → ℝ} (k : ℕ) (hf : B f) : B (fun s => f s ^ k) := by
  obtain ⟨p,hp⟩ := hf
  refine ⟨p^k,fun s x ht => ⟨pow_nonneg (hp s x ht).1 _,?_⟩⟩
  rw [Polynomial.eval_pow]
  exact pow_le_pow_left₀ (hp s x ht).1 (hp s x ht).2 _

def N (f : Size → ℕ) := B (fun s => (f s : ℝ))

theorem N.cast {f : Size → ℕ} (hf : N f) : B (fun s => (f s : ℝ)) := hf

theorem N.add {f g : Size → ℕ} (hf : N f) (hg : N g) : N (fun s => f s + g s) := by
  simp only [N, Nat.cast_add]
  exact hf.cast.add hg.cast

theorem N.mul {f g : Size → ℕ} (hf : N f) (hg : N g) : N (fun s => f s * g s) := by
  simp only [N, Nat.cast_mul]
  exact hf.cast.mul hg.cast

theorem N.pow {f : Size → ℕ} (k : ℕ) (hf : N f) : N (fun s => f s ^ k) := by
  simp only [N, Nat.cast_pow]
  exact hf.cast.pow k

theorem N.const (k : ℕ) : N (fun _ => k) := B.const _ (by positivity)

local macro "sum_prod_bound" : tactic =>
  `(tactic| first
    | with_reducible assumption
    | with_reducible apply N.const
    | with_reducible apply B.const; positivity
    | with_reducible apply N.cast
    | with_reducible apply N.add
    | with_reducible apply N.mul
    | with_reducible apply N.pow
    | with_reducible apply B.add
    | with_reducible apply B.mul
    | with_reducible apply B.pow)

theorem row1FixedPost_bound {n D U : Size → ℕ} (hn : N n) (hD : N D) (hU : N U) :
    N (fun s => row1FixedPost (n s) (D s) (U s)) := by
  simp only [row1FixedPost, row1Unit, recoveryGuardWork, pairCapWork, row1RouteUnit, partitionWork, empiricalPruneWork, testWork]
  repeat' sum_prod_bound

theorem row2FixedPost_bound {n D U : Size → ℕ} (hn : N n) (hD : N D) (hU : N U) :
    N (fun s => row2FixedPost (n s) (D s) (U s)) := by
  simp only [row2FixedPost, bellScreenPost, row2SignedPost, signedPost, bellFilterSteps, halvingCost, GreedyScan.scanCost, halvingWidth, bellCapSteps, lowCost]
  repeat' sum_prod_bound

theorem matchingPost_bound {n D U : Size → ℕ} (hn : N n) (_hD : N D) (hU : N U) :
    N (fun s => matchingPost (n s) (D s) (U s)) := by
  simp only [matchingPost]
  repeat' sum_prod_bound

theorem realizedShotWorkCap_bound {n D M p : Size → ℕ} (hn : N n) (hD : N D) (hM : N M) (hp : N p) :
    N (fun s => realizedShotWorkCap (n s) (D s) (M s) (p s)) := by
  simp only [realizedShotWorkCap, realizedShotBitOpsCap]
  repeat' sum_prod_bound

theorem decisionPoly_bound {m W : Size → ℕ} (hm : N m) (hW : N W) :
    N (fun s => decisionPoly (m s) (W s)) := by
  simp only [decisionPoly]
  repeat' sum_prod_bound

theorem perCost_bound {Q U : Size → ℕ} (hQ : N Q) (hU : N U) :
    N (fun s => perCost (Q s) (U s)) := by
  simp only [perCost, Dedicated.width, ScoreCircuit.dotCost]
  repeat' sum_prod_bound

theorem jointDecisionWork_bound {n L U : Size → ℝ} (hn : B n) (hL : B L) (hU : B U) :
    B (fun s => jointDecisionWork (n s) (L s) (U s)) := by
  simp only [jointDecisionWork, scorePrepareWork, normalizedArgmaxWork]
  repeat' sum_prod_bound

theorem rows12Work_bound {n D R L : Size → ℝ} (hn : B n) (hD : B D) (hR : B R) (hL : B L) :
    B (fun s => rows12Work (n s) (D s) (R s) (L s)) := by
  simp only [rows12Work]
  repeat' sum_prod_bound

theorem dedicatedRecordWork_bound {n U L : Size → ℝ} (hn : B n) (hU : B U) (hL : B L) :
    B (fun s => dedicatedRecordWork (n s) (U s) (L s)) := by
  simp only [dedicatedRecordWork]
  repeat' sum_prod_bound

local macro "component_bound" : tactic =>
  `(tactic| first
    | sum_prod_bound
    | with_reducible apply row1FixedPost_bound
    | with_reducible apply row2FixedPost_bound
    | with_reducible apply matchingPost_bound
    | with_reducible apply realizedShotWorkCap_bound
    | with_reducible apply decisionPoly_bound
    | with_reducible apply perCost_bound
    | with_reducible apply jointDecisionWork_bound
    | with_reducible apply rows12Work_bound
    | with_reducible apply dedicatedRecordWork_bound)

theorem freqWork_bound {n : Size → ℕ} (hn : N n) :
    N (fun s => freqWork (n s)) := by
  simp only [freqWork, Freq.splitCost, Freq.assignCost, Freq.minCost, Freq.lowCost,
    Freq.highCost, Freq.noneCost, Freq.fCost, Freq.pairCost, Freq.tCost, Freq.W, Freq.M,
    Freq.tallyCost]
  repeat' sum_prod_bound

theorem indexPlanWork_bound {n : Size → ℕ} (hn : N n) :
    N (fun s => indexPlanWork (n s)) := by
  have hf := freqWork_bound hn
  simp only [indexPlanWork, maskWork, smallWork, singleDecodeWork, groupDecodeWork,
    decodeWork, linkWork]
  repeat' sum_prod_bound

theorem roundsPoly_bound {n D m R L : Size → ℕ} (hn : N n) (hD : N D) (hm : N m) (hR : N R) (hL : N L) :
    N (fun s => roundsPoly (n s) (D s) (m s) (R s) (L s)) := by
  have hi := indexPlanWork_bound hn
  simp only [roundsPoly, stagePoly, sampleWork, precisionPoly, copiesPoly, row1RouteUnit, decisionWidth]
  repeat' component_bound

theorem listPoly_bound {n D R L : Size → ℕ} (hn : N n) (hD : N D) (hR : N R) (hL : N L) :
    B (fun s => listPoly (n s) (D s) (R s) (L s)) := by
  simp only [listPoly]
  repeat' component_bound

theorem shortPoly_bound {n D R L : Size → ℕ} (hn : N n) (hD : N D) (hR : N R) (hL : N L) :
    B (fun s => shortPoly (n s) (D s) (R s) (L s)) := by
  simp only [shortPoly, firstPost, pairsSelPost, bellFilterSteps]
  repeat' component_bound

theorem selectionPoly_bound {n D R L : Size → ℕ} (hn : N n) (hD : N D) (hR : N R) (hL : N L) :
    B (fun s => selectionPoly (n s) (D s) (R s) (L s)) := by
  simp only [selectionPoly, rowPoly]
  repeat' first
    | component_bound
    | with_reducible apply roundsPoly_bound
    | with_reducible apply shortPoly_bound


theorem both :
    ∃ p : Polynomial ℝ, ∀ (n D : ℕ) (R L : ℝ), 0 ≤ R → 0 ≤ L →
      let x := (n : ℝ) + D + R + L
      listPoly n D ⌈R⌉₊ ⌈L⌉₊ ≤ p.eval x ∧ selectionPoly n D ⌈R⌉₊ ⌈L⌉₊ ≤ p.eval x := by
  have hn : N Size.n := B.coord _ (by intro s; unfold Size.total; omega)
  have hd : N Size.D := B.coord _ (by intro s; unfold Size.total; omega)
  have hr : N Size.R := B.coord _ (by intro s; unfold Size.total; omega)
  have hl : N Size.L := B.coord _ (by intro s; unfold Size.total; omega)
  obtain ⟨p,hp⟩ := listPoly_bound hn hd hr hl
  obtain ⟨q,hq⟩ := selectionPoly_bound hn hd hr hl
  refine ⟨(p+q).comp (Polynomial.X + Polynomial.C 2),?_⟩
  intro n D R L hr0 hl0 x
  let s : Size := ⟨n,D,⌈R⌉₊,⌈L⌉₊⟩
  have ht : (s.total : ℝ) ≤ x + 2 := by
    simp only [s,Size.total,Nat.cast_add,x]
    linarith [Nat.ceil_lt_add_one hr0, Nat.ceil_lt_add_one hl0]
  obtain ⟨hp0,hp1⟩ := hp s _ ht
  obtain ⟨hq0,hq1⟩ := hq s _ ht
  simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  exact ⟨hp1.trans (le_add_of_nonneg_right (hq0.trans hq1)),
    hq1.trans (le_add_of_nonneg_left (hp0.trans hp1))⟩

end WUP.FermionicPool.WorkBound
