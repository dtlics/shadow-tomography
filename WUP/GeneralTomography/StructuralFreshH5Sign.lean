import WUP.GeneralTomography.StructuralFreshH5Arithmetic
import WUP.GeneralTomography.FeedbackControllerR4

/-! Exact integer cross multiplication for the terminal quarter-test.
All rotation numerators and denominators are synthesized from integer
parameters by the expression compiler. No rounded sign decisions. -/
noncomputable section
namespace WUP.GeneralTomography.FreshExpr
open WUP.Foundations WUP.InfoGain WUP.FeedbackInfo

local infixl:65 " ⊞ " => FreshExpr.bin FreshOp.plus
local infixl:70 " ⊠ " => FreshExpr.bin FreshOp.times

variable {α : Type}

def aggregate (prod : Bool) (f : α → FreshExpr) : List α → FreshExpr
  | [] => lit (if prod then 1 else 0)
  | j :: t => bin (if prod then .times else .plus) (f j) (aggregate prod f t)

def agg (prod : Bool) (s : Finset α) (f : α → FreshExpr) := aggregate prod f s.toList

lemma agg_sum (s : Finset α) (f : α → FreshExpr) (x : ℕ → Bool) :
    ((agg false s f).val x : ℝ) = ∑ j ∈ s, ((f j).val x : ℝ) := by
  classical
  have hl : ∀ l : List α, l.Nodup →
      ((aggregate false f l).val x : ℝ) = ∑ j ∈ l.toFinset, ((f j).val x : ℝ) := by
    intro l
    induction l with
    | nil => simp [aggregate, val]
    | cons i l ih =>
      simp only [List.nodup_cons] 
      intro h
      simp [aggregate, val, opVal, ih h.2, Finset.sum_insert, h.1]
  simpa [agg] using hl s.toList s.nodup_toList

lemma agg_prod (s : Finset α) (f : α → FreshExpr) (x : ℕ → Bool) :
    ((agg true s f).val x : ℝ) = ∏ j ∈ s, ((f j).val x : ℝ) := by
  classical
  have hl : ∀ l : List α, l.Nodup →
      ((aggregate true f l).val x : ℝ) = ∏ j ∈ l.toFinset, ((f j).val x : ℝ) := by
    intro l
    induction l with
    | nil => simp [aggregate, val]
    | cons i l ih =>
      simp only [List.nodup_cons]
      intro h
      simp [aggregate, val, opVal, ih h.2, Finset.prod_insert, h.1]
  simpa [agg] using hl s.toList s.nodup_toList

lemma agg_size (p : Bool) (s : Finset α) (f : α → FreshExpr) (L : ℕ)
    (h : ∀ j ∈ s, (f j).size ≤ L) : (agg p s f).size ≤ s.card * (L+1) + 2 := by
  have hl : ∀ l : List α, (∀ j ∈ l, (f j).size ≤ L) →
      (aggregate p f l).size ≤ l.length * (L+1) + 2 := by
    intro l
    induction l with
    | nil => cases p <;> simp [aggregate, size]
    | cons i l ih =>
      intro ht
      have ha := ht i (by simp)
      have hb := ih fun j hj => ht j (by simp [hj])
      rw [aggregate, size, List.length_cons, Nat.succ_mul]
      omega
  simpa [agg] using hl s.toList (by simpa)

def ax (R t : ℕ) := lit (R-2) ⊠ lit t
def bx (R s : ℕ) := lit R ⊠ lit s
def den (R s t : ℕ) := bx R s ⊠ bx R s ⊞ ax R t ⊠ ax R t
def arc (R s t : ℕ) (pos : Bool) :=
  if pos then lit 2 ⊠ ax R t ⊠ bx R s ⊠ lit R ⊞ bx R s ⊠ bx R s
  else lit 2 ⊠ ax R t ⊠ bx R s ⊞ ax R t ⊠ ax R t

def num (R s t : ℕ) (pos : Bool) :=
  arc R s t pos ⊠ den R s (t-1) ⊞ arc R s (t-1) (!pos) ⊠ den R s t
def denom (R s t : ℕ) := den R s t ⊠ den R s (t-1)

lemma den_val (R s t : ℕ) (x : ℕ → Bool) : (den R s t).val x = arcDenNat R s t := by
  simp [den, bx, ax, val, opVal, arcDenNat, sq]

lemma denom_val (R s t : ℕ) (x : ℕ → Bool) :
    (denom R s t).val x = rotStepDenNat R s t := by
  simp [denom, val, opVal, den_val, rotStepDenNat]

lemma arc_val (R s t : ℕ) (x : ℕ → Bool) :
    ((arc R s t true).val x : ℝ) - (arc R s t false).val x = (arcNum2Int R s t : ℝ) := by
  simp [arc, ax, bx, val, opVal, arcNum2Int]
  ring

lemma num_val (R s t : ℕ) (x : ℕ → Bool) :
    ((num R s t true).val x : ℝ) - (num R s t false).val x = (rotStepNum2Int R s t : ℝ) := by
  simp [num, val, opVal, den_val, rotStepNum2Int, ← arc_val R s t x, ← arc_val R s (t-1) x]
  ring


variable {d : Type} [Fintype d] [DecidableEq d] {r g M B : ℕ} {γ : ℝ}

def addr (M B j l q : ℕ) : ℕ := (j*B+l)*M+q

def tally (S : StateIndepFeedbackSpec d r g M B γ) (i : Fin M) (j : ℕ) (v : Bool) :=
  agg false Finset.univ fun l : Fin (S.B_nat j) =>
    agg false (Finset.univ.filter (fun q : Fin (S.S_shot j) => S.shotCoord j q = i))
      fun q => bit (addr M B j l.val q.val) v

def last (g s : ℕ) := Finset.univ.filter fun j : Fin (g*s+1) => (g-1)*s < j.val
def time (s j : ℕ) := (j-1)%s + 1
def radius (r g : ℕ) := rotRadiusNat r (g-1)
def digit (r g s j : ℕ) := denom (radius r g) s (time s j)

def partialNum (S : StateIndepFeedbackSpec d r g M B γ) (i : Fin M) (s j : ℕ) (v : Bool) :=
  num (radius r g) s (time s j) true ⊠ tally S i j v ⊞
  num (radius r g) s (time s j) false ⊠ tally S i j (!v)

def fullNum (S : StateIndepFeedbackSpec d r g M B γ) (i : Fin M) (v : Bool) :=
  let s := rotStep r γ
  agg false (last g s) fun j =>
    partialNum S i s j.val v ⊠
      agg true ((last g s).erase j) (fun k => digit r g s k.val)

def fullDen (r g s : ℕ) := agg true (last g s) fun j => digit r g s j.val

def flip (S : StateIndepFeedbackSpec d r g M B γ) (i : Fin M) (a : ℕ) :=
  let c := lit 4 ⊠ powTwo a
  let d := lit (4*r-2*g) ⊠ lit 2 ⊠ lit B ⊠ fullDen r g (rotStep r γ)
  bin .below (d ⊞ c ⊠ fullNum S i false) (c ⊠ fullNum S i true)

abbrev FullHistory (S : StateIndepFeedbackSpec d r g M B γ) :=
  DepPrefix S.StepOut (g * rotStep r γ + 1)

def Records (S : StateIndepFeedbackSpec d r g M B γ) (h : FullHistory S) (x : ℕ → Bool) :=
  ∀ j ∈ last g (rotStep r γ), ∀ (l : Fin (S.B_nat j.val)) (q : Fin (S.S_shot j.val)),
     x (addr M B j.val l.val q.val) = (depGet j.val j.isLt h l q).1

lemma tally_val (S : StateIndepFeedbackSpec d r g M B γ) (i : Fin M)
    (h : FullHistory S) (x : ℕ → Bool) (hx : Records S h x)
    (j : Fin (g*rotStep r γ+1)) (hj : j ∈ last g (rotStep r γ)) :
    ((tally S i j.val true).val x : ℝ) - (tally S i j.val false).val x =
      ∑ l : Fin (S.B_nat j.val),
        ∑ q ∈ Finset.univ.filter (fun q : Fin (S.S_shot j.val) => S.shotCoord j.val q = i),
          signVal (depGet j.val j.isLt h l q).1 := by
  simp only [tally, agg_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun q _ => ?_
  simp only [val, hx j hj l q]
  cases (depGet j.val j.isLt h l q).1 <;> norm_num [signVal]

lemma step_last (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (j : Fin (g*rotStep r γ+1)) (hj : j ∈ last g (rotStep r γ)) :
    rotp r g γ j ⟨g, Nat.lt_succ_self g⟩ =
      (rotStepNum2Int (radius r g) (rotStep r γ) (time (rotStep r γ) j.val) : ℝ) /
       (rotStepDenNat (radius r g) (rotStep r γ) (time (rotStep r γ) j.val) : ℝ) := by
  have hs := (rotStep_bounds (le_trans hg hgr) hγ0 hγ1).1
  have hl := (Finset.mem_filter.mp hj).2
  have hj0 : 0 < j.val := by omega
  have ht := (rotp_step_exact_rationals hg hgr hγ0 hγ1 j hj0).2.1
  have hu := (rotp_step_coords hg hgr hγ0 hγ1 j hj0).1
  have hd : g-1 ≤ (j.val-1) / (rotStep r γ) := (Nat.le_div_iff_mul_le hs).mpr (by omega)
  have he : (j.val-1) / (rotStep r γ) = g-1 := by omega
  have hf : (⟨(j.val-1) / (rotStep r γ) + 1, by omega⟩ : Fin (g+1)) =
      ⟨g, Nat.lt_succ_self g⟩ := Fin.ext (by dsimp; omega)
  rw [hf] at ht
  simpa only [he, radius, time] using ht


lemma digit_pos (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (x : ℕ → Bool) (j : ℕ) : 0 < ((digit r g (rotStep r γ) j).val x : ℝ) := by
  rw [digit, denom_val]
  exact Nat.cast_pos.mpr (rotStepDenNat_pos (by unfold radius rotRadiusNat; omega)
    (rotStep_bounds (le_trans hg hgr) hγ0 hγ1).1 _)

lemma cross_product (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (S : StateIndepFeedbackSpec d r g M B γ) (i : Fin M)
    (h : FullHistory S) (x : ℕ → Bool) (hx : Records S h x) :
    ((fullNum S i true).val x : ℝ) - (fullNum S i false).val x =
      ((fullDen r g (rotStep r γ)).val x : ℝ) *
      ∑ j ∈ last g (rotStep r γ), rotp r g γ j ⟨g, Nat.lt_succ_self g⟩ *
        ∑ l : Fin (S.B_nat j.val),
          ∑ q ∈ Finset.univ.filter (fun q : Fin (S.S_shot j.val) => S.shotCoord j.val q = i),
            signVal (depGet j.val j.isLt h l q).1 := by
  simp only [fullNum, fullDen, agg_sum, ← Finset.sum_sub_distrib]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← tally_val S i h x hx j hj, step_last hg hgr hγ0 hγ1 j hj]
  let s := rotStep r γ
  have hp := Finset.mul_prod_erase (last g s)
    (fun k => ((digit r g s k.val).val x : ℝ)) hj
  have hpos := digit_pos hg hgr hγ0 hγ1 x j.val
  dsimp only [s] at hp
  simp only [digit, denom_val] at hp hpos
  simp only [partialNum, val, opVal, Nat.cast_mul, Nat.cast_add, agg_prod, digit,
    denom_val, Bool.not_true, Bool.not_false, ← hp, ← num_val _ _ _ x]
  field_simp [hpos.ne']
  ring


theorem flip_spec (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hb : 1 ≤ B) (S : StateIndepFeedbackSpec d r g M B γ)
    (hN : ∀ j i, S.N_cnt j i = 1)
    (i : Fin M) (a : ℕ) (h : FullHistory S) (x : ℕ → Bool) (hx : Records S h x) :
    (flip S i a).val x =
      if 1 / 4 < S.hHat ((1 / 2 : ℝ)^a) h i then 1 else 0 := by
  have hp : (0 : ℝ) < (fullDen r g (rotStep r γ)).val x := by
    rw [fullDen, agg_prod]
    exact Finset.prod_pos fun j _ => digit_pos hg hgr hγ0 hγ1 x _
  have hr : (0 : ℝ) < ((4*r - 2*g : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB : (0 : ℝ) < B := Nat.cast_pos.mpr hb
  have hcross := cross_product hg hgr hγ0 hγ1 S i h x hx
  unfold last at hcross
  rw [hHat_eq_last_turn_sum hg hgr hγ0 hγ1 S _ h i]
  simp only [hN, Nat.cast_one, Real.sqrt_one, div_one, one_mul]
  rw [mul_comm ((fullDen r g (rotStep r γ)).val x : ℝ)] at hcross
  rw [← (div_eq_iff hp.ne').mpr hcross]
  simp only [flip, val, opVal]
  apply if_congr _ rfl rfl
  rw [← Nat.cast_lt (α := ℝ)]
  push_cast
  rw [div_pow, one_pow]
  field_simp
  constructor <;> intro he <;> linarith only [he]



def geoCost (r s : ℕ) := 256 * (r+s+1)
def timeCap (g s : ℕ) := g*s+1
def memCells (g s B M : ℕ) := timeCap g s * B * M
def tallyCost (g s B M : ℕ) := B * (M * (memCells g s B M + 1) + 3) + 2
def prodCost (r g s : ℕ) := timeCap g s * (geoCost r s + 1) + 2
def numCost (r g s B M : ℕ) :=
  timeCap g s * (2*geoCost r s + 2*tallyCost g s B M + prodCost r g s + 5) + 2
def flipCost (r g s B M a : ℕ) :=
  4*r + B + 2*a + 40 + prodCost r g s + 2 * numCost r g s B M

lemma rot_cost (r g s j : ℕ) (hs : 0 < s) (v : Bool) :
    (digit r g s j).size ≤ geoCost r s ∧
    (num (radius r g) s (time s j) v).size ≤ geoCost r s := by
  have ht : (j-1)%s < s := Nat.mod_lt _ hs
  cases v <;> simp only [digit, denom, num, arc, ax, bx, den, size, radius, time,
    rotRadiusNat, geoCost, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;> omega

lemma addr_lt {j l q s : ℕ} (hj : j < g*s+1) (hl : l < B) (hq : q < M) :
    addr M B j l q < memCells g s B M := by
  have h1 := Nat.mul_le_mul_right B (show j+1 ≤ g*s+1 from hj)
  rw [Nat.succ_mul] at h1
  have h2 := Nat.mul_le_mul_right M (show j*B+l+1 ≤ (g*s+1)*B by omega)
  rw [Nat.succ_mul] at h2
  unfold addr memCells timeCap
  omega

lemma tally_size (S : StateIndepFeedbackSpec d r g M B γ)
    (hN : ∀ j i, S.N_cnt j i = 1) (i : Fin M) (v : Bool)
    (j : Fin (g*rotStep r γ + 1)) (hj : j ∈ last g (rotStep r γ)) :
    (tally S i j.val v).size ≤ tallyCost g (rotStep r γ) B M := by
  have hj0 : j.val ≠ 0 := by have := (Finset.mem_filter.mp hj).2; omega
  have h1 : S.B_nat j.val = B := by simp [StateIndepFeedbackSpec.B_nat, hj0]
  have h2 : S.S_shot j.val = M := by simp [StateIndepFeedbackSpec.S_shot, hN]
  unfold tally tallyCost
  refine (agg_size _ _ _ (M * (memCells g (rotStep r γ) B M + 1) + 2) ?_).trans ?_
  · intro l _
    refine (agg_size _ _ _ (memCells g (rotStep r γ) B M) ?_).trans ?_
    · intro q _
      exact addr_lt j.isLt (l.isLt.trans_eq h1) (q.isLt.trans_eq h2)
    · have he := Finset.card_filter_le (Finset.univ : Finset (Fin (S.S_shot j.val)))
        (fun q => S.shotCoord j.val q = i)
      rw [Finset.card_univ, Fintype.card_fin] at he
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (he.trans h2.le)) _
  · rw [Finset.card_univ, Fintype.card_fin, h1]


lemma prod_size (r g s : ℕ) (hs : 0 < s) (A : Finset (Fin (g*s+1))) :
    (agg true A (fun j => digit r g s j.val)).size ≤ prodCost r g s := by
  refine (agg_size _ _ _ (geoCost r s) fun j _ => (rot_cost r g s j.val hs true).1).trans ?_
  have h := Finset.card_le_univ A
  rw [Fintype.card_fin] at h
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _

lemma num_size (S : StateIndepFeedbackSpec d r g M B γ)
    (hs : 0 < rotStep r γ) (hN : ∀ j i, S.N_cnt j i = 1) (i : Fin M) (v : Bool) :
    (fullNum S i v).size ≤ numCost r g (rotStep r γ) B M := by
  let s := rotStep r γ
  unfold fullNum numCost
  refine (agg_size _ _ _
    (2*geoCost r s + 2*tallyCost g s B M + prodCost r g s + 4) ?_).trans ?_
  · intro j hj
    simp only [partialNum, size]
    have ha := (rot_cost r g s j.val hs true).2
    have hb := (rot_cost r g s j.val hs false).2
    have hc := tally_size S hN i v j hj
    have hd := tally_size S hN i (!v) j hj
    have he := prod_size r g s hs ((last g s).erase j)
    dsimp only [s] at *
    omega
  · have h := Finset.card_le_univ (last g s)
    rw [Fintype.card_fin] at h
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _

theorem flip_size (S : StateIndepFeedbackSpec d r g M B γ)
    (hs : 0 < rotStep r γ) (hN : ∀ j i, S.N_cnt j i = 1) (i : Fin M) (a : ℕ) :
    (flip S i a).size ≤ flipCost r g (rotStep r γ) B M a := by
  have h1 := num_size S hs hN i true
  have h2 := num_size S hs hN i false
  have h3 := prod_size r g _ hs (last g (rotStep r γ))
  simp only [flip, size, fullDen, flipCost]
  omega



def report (S : StateIndepFeedbackSpec d r g M B γ) (i : Fin M) (a : ℕ) :=
  let j := memCells g (rotStep r γ) B M + i.val
  let f := flip S i a
  bit j false ⊠ f ⊞ bit j true ⊠ (bin .below f (lit 1))

def reportCost (r g s B M a : ℕ) :=
  2 * (memCells g s B M + M + flipCost r g s B M a) + 8

lemma report_size (S : StateIndepFeedbackSpec d r g M B γ)
    (hs : 0 < rotStep r γ) (hN : ∀ j i, S.N_cnt j i = 1) (i : Fin M) (a : ℕ) :
    (report S i a).size ≤ reportCost r g (rotStep r γ) B M a := by
  have he := flip_size S hs hN i a
  simp only [report, size, reportCost]
  omega

def frame (g s B M : ℕ) := memCells g s B M + M

def ReportsInput (S : StateIndepFeedbackSpec d r g M B γ)
    (h : FullHistory S) (σ : PeelingSigns M) {R m W : ℕ} (st : SRamState R m W) :=
  Records S h (fun j => decide ((st.readMemNat j).val ≠ 0)) ∧
    ∀ i : Fin M, decide ((st.readMemNat (memCells g (rotStep r γ) B M + i.val)).val ≠ 0) = σ i

lemma report_val (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hb : 1 ≤ B) (S : StateIndepFeedbackSpec d r g M B γ)
    (hN : ∀ j i, S.N_cnt j i = 1) (i : Fin M) (a : ℕ)
    (h : FullHistory S) (x : ℕ → Bool) (hx : Records S h x) (σ : PeelingSigns M)
    (hx' : x (memCells g (rotStep r γ) B M + i.val) = σ i) :
    (report S i a).val x =
      if nextPeelingSigns σ (S.hHat ((1 / 2 : ℝ)^a) h) i then 1 else 0 := by
  have hf := flip_spec hg hgr hγ0 hγ1 hb S hN i a h x hx
  simp only [report, val, opVal, hx', hf, nextPeelingSigns]
  rcases (show σ i = true ∨ σ i = false from by cases σ i <;> simp) with hσ | hσ
  · simp [hσ]
  · simp [hσ]

theorem report_exec (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hb : 1 ≤ B) (S : StateIndepFeedbackSpec d r g M B γ)
    (hN : ∀ j i, S.N_cnt j i = 1) (i : Fin M) (a : ℕ) :
    let L := reportCost r g (rotStep r γ) B M a
    let m := frame g (rotStep r γ) B M
    let p := (report S i a).compile L m L 0
    sramMaxCoins p = 0 ∧ sramWorstBitOps p ≤ L * unitCost m L ∧
    ∀ (h : FullHistory S) (σ : PeelingSigns M) (st : SRamState (L+1) m L),
      ReportsInput S h σ st → ∀ cs,
        ((execSRam p cs st).1.regs (slot L 0)).val =
          if nextPeelingSigns σ (S.hHat ((1 / 2 : ℝ)^a) h) i then 1 else 0 := by
  intro L m p
  have hs := (rotStep_bounds (le_trans hg hgr) hγ0 hγ1).1
  have hL : (report S i a).size ≤ L := report_size S hs hN i a
  have hc := compile_cost (report S i a) L m L 0
  refine ⟨hc.1, hc.2.trans (Nat.mul_le_mul_right _ hL), ?_⟩
  intro h σ st hin cs
  let x := fun j => decide ((st.readMemNat j).val ≠ 0)
  have hx : Inputs x st := fun j => ⟨decide_eq_true, of_decide_eq_true⟩
  have he := compile_spec (report S i a) x cs st hx 0 (by omega) hL
  have hx' : x (memCells g (rotStep r γ) B M + i.val) = σ i := hin.2 i
  exact he.2.1.trans (report_val hg hgr hγ0 hγ1 hb S hN i a h x hin.1 σ hx')



lemma addr_inj {j k l l' q q' : ℕ} (hl : l < B) (hl' : l' < B)
    (hq : q < M) (hq' : q' < M)
    (he : addr M B j l q = addr M B k l' q') : j = k ∧ l = l' ∧ q = q' := by
  have splitUnique : ∀ {a b d x y : ℕ}, x < d → y < d → a*d+x = b*d+y → a = b ∧ x = y := by
    intro a b d x y hx hy hxy
    rcases lt_trichotomy a b with hab | hab | hab
    · have h := Nat.mul_le_mul_right d hab
      rw [Nat.succ_mul] at h
      omega
    · subst b; omega
    · have h := Nat.mul_le_mul_right d hab
      rw [Nat.succ_mul] at h
      omega
  obtain ⟨h1,h2⟩ := splitUnique hq hq' he
  obtain ⟨h3,h4⟩ := splitUnique hl hl' h1
  exact ⟨h3,h4,h2⟩

def addressSet (S : StateIndepFeedbackSpec d r g M B γ) (h : FullHistory S)
    (σ : PeelingSigns M) (z : ℕ) : Prop :=
  (∃ j ∈ last g (rotStep r γ), ∃ (l : Fin (S.B_nat j.val)) (q : Fin (S.S_shot j.val)),
    z = addr M B j.val l.val q.val ∧ (depGet j.val j.isLt h l q).1 = true) ∨
  (∃ i, z = memCells g (rotStep r γ) B M + (i : Fin M).val ∧ σ i = true)

lemma loc_limits (S : StateIndepFeedbackSpec d r g M B γ)
    (hN : ∀ j i, S.N_cnt j i = 1) (j : Fin (g*rotStep r γ+1))
    (hj : j ∈ last g (rotStep r γ)) (l : Fin (S.B_nat j.val)) (q : Fin (S.S_shot j.val)) :
    l.val < B ∧ q.val < M ∧ addr M B j.val l.val q.val < memCells g (rotStep r γ) B M := by
  have hj0 : j.val ≠ 0 := by have := (Finset.mem_filter.mp hj).2; omega
  have hl : l.val < B := l.isLt.trans_eq (by simp [StateIndepFeedbackSpec.B_nat, hj0])
  have hq : q.val < M := q.isLt.trans_eq (by simp [StateIndepFeedbackSpec.S_shot, hN])
  exact ⟨hl,hq,addr_lt j.isLt hl hq⟩




open Classical in
def inputTape (S : StateIndepFeedbackSpec d r g M B γ)
    (h : FullHistory S) (σ : PeelingSigns M) (W : ℕ)
    (z : Fin (frame g (rotStep r γ) B M)) : Fin (2^W) :=
  sramWrap W (if addressSet S h σ z.val then 1 else 0)

theorem reportsInput_init (S : StateIndepFeedbackSpec d r g M B γ)
    (hN : ∀ j i, S.N_cnt j i = 1) (h : FullHistory S) (σ : PeelingSigns M)
    (R W : ℕ) (hw : 1 ≤ W) :
    ReportsInput S h σ (sramInitState R _ W (inputTape S h σ W)) := by
  classical
  let m := frame g (rotStep r γ) B M
  let st := sramInitState R m W fun z =>
    sramWrap W (if addressSet S h σ z.val then 1 else 0)
  have readZ : ∀ z < m, (st.readMemNat z).val ≠ 0 ↔ addressSet S h σ z := by
    intro z hz
    have hp : 0 < m := by omega
    have h1 : 1 < 2^W := Nat.one_lt_pow (by omega) (by decide)
    simp only [st, SRamState.readMemNat, dite_eq_left hp, sramInitState, Nat.mod_eq_of_lt hz]
    by_cases hset : addressSet S h σ z <;> simp [hset, sramWrap, Nat.mod_eq_of_lt h1]
  change ReportsInput S h σ st
  constructor
  · intro j hj l q
    obtain ⟨hl,hq,hz⟩ := loc_limits S hN j hj l q
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, readZ _ (by unfold m frame; omega)]
    refine ⟨?_, fun ht => Or.inl ⟨j,hj,l,q,rfl,ht⟩⟩
    rintro (⟨k,hk,l',q',he,ht⟩|⟨i,he,_⟩)
    · obtain ⟨hl',hq',_⟩ := loc_limits S hN k hk l' q'
      obtain ⟨he1,he2,he3⟩ := addr_inj hl hl' hq hq' he
      have hkj := Fin.ext he1
      subst k
      rw [Fin.ext he2, Fin.ext he3]
      exact ht
    · omega
  · intro i
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, readZ _ (by unfold m frame; omega)]
    refine ⟨?_, fun ht => Or.inr ⟨i,rfl,ht⟩⟩
    rintro (⟨j,hj,l,q,he,_⟩|⟨k,he,ht⟩)
    · have hz := (loc_limits S hN j hj l q).2.2
      omega
    · exact (Fin.ext (Nat.add_left_cancel he) : i = k).symm ▸ ht


/-- All output registers are distinct. Evaluations for later coordinates start
their temporary stack above all results already written. -/
def batch (R m L : ℕ) (f : Fin M → FreshExpr) (k : ℕ) : SRamProg (R+1) m L :=
  match k with
  | 0 => .nop
  | n+1 => if h : n < M then
    .seq (batch R m L f n) ((f ⟨n,h⟩).compile R m L n) else .nop

lemma batch_cost (R m L : ℕ) (f : Fin M → FreshExpr) (hf : ∀ i, (f i).size ≤ L)
    (k : ℕ) (hk : k ≤ M) : sramMaxCoins (batch R m L f k) = 0 ∧
    sramWorstBitOps (batch R m L f k) ≤ k * (L * unitCost m L) := by
  induction k with
  | zero => simp [batch, sramMaxCoins, sramWorstBitOps]
  | succ k ih =>
    have hl : k < M := hk
    obtain ⟨h1,h2⟩ := ih hl.le
    obtain ⟨h3,h4⟩ := compile_cost (f ⟨k,hl⟩) R m L k
    rw [batch, dite_eq_left hl, sramMaxCoins, sramWorstBitOps, Nat.succ_mul, h1,h3]
    exact ⟨rfl, Nat.add_le_add h2 (h4.trans (Nat.mul_le_mul_right _ (hf _)))⟩

lemma batch_exec (m L : ℕ) (f : Fin M → FreshExpr) (hf : ∀ i, (f i).size ≤ L)
    (x : ℕ → Bool) (st : SRamState (M+L+1) m L) (hx : Inputs x st)
    (cs : ℕ → Bool) (k : ℕ) (hk : k ≤ M) :
    let t := (execSRam (batch (M+L) m L f k) cs st).1
    Inputs x t ∧ ∀ i : Fin M, i.val < k → (t.regs (slot (M+L) i.val)).val = (f i).val x := by
  induction k with
  | zero => exact ⟨hx, fun i hi => by omega⟩
  | succ k ih =>
    have hl : k < M := hk
    obtain ⟨h1,h2⟩ := ih hl.le
    have ht := compile_spec (f ⟨k,hl⟩) x cs _ h1 k (Nat.add_le_add hl.le (hf _)) (hf _)
    rw [batch, dite_eq_left hl, execSRam]
    refine ⟨ht.1, ?_⟩
    intro i hi
    by_cases he : i.val = k
    · rw [show i = ⟨k,hl⟩ from Fin.ext he]
      exact ht.2.1
    · exact (congrArg Fin.val (ht.2.2 i.val (by omega))).trans (h2 i (by omega))



/-- The same straight-line controller works for every final history and incoming
sign vector. In particular a tie returns the incoming sign exactly. -/
theorem execute_signs (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hb : 1 ≤ B) (S : StateIndepFeedbackSpec d r g M B γ)
    (hN : ∀ j i, S.N_cnt j i = 1) (a : ℕ) :
    let L := reportCost r g (rotStep r γ) B M a
    let m := frame g (rotStep r γ) B M
    let p := batch (M+L) m L (fun i => report S i a) M
    sramMaxCoins p = 0 ∧ sramWorstBitOps p ≤ M * (L * unitCost m L) ∧
    ∀ (h : FullHistory S) (σ : PeelingSigns M),
      (∃ st : SRamState (M+L+1) m L, ReportsInput S h σ st) ∧
      ∀ (st : SRamState (M+L+1) m L), ReportsInput S h σ st → ∀ cs (i : Fin M),
        ((execSRam p cs st).1.regs (slot (M+L) i.val)).val =
          if nextPeelingSigns σ (S.hHat ((1 / 2 : ℝ)^a) h) i then 1 else 0 := by
  intro L m p
  have hs := (rotStep_bounds (le_trans hg hgr) hγ0 hγ1).1
  let f := fun i => report S i a
  have hf : ∀ i, (f i).size ≤ L := fun i => report_size S hs hN i a
  have hc := batch_cost (M+L) m L f hf M le_rfl
  refine ⟨hc.1,hc.2, ?_⟩
  intro h σ
  refine ⟨⟨_, reportsInput_init S hN h σ _ L (by unfold L reportCost; omega)⟩, ?_⟩
  intro st hin cs i
  let x := fun j => decide ((st.readMemNat j).val ≠ 0)
  have hx : Inputs x st := fun _ => ⟨decide_eq_true, of_decide_eq_true⟩
  have ht := (batch_exec m L f hf x st hx cs M le_rfl).2 i i.isLt
  exact ht.trans (report_val hg hgr hγ0 hγ1 hb S hN i a h x hin.1 σ (hin.2 i))

end WUP.GeneralTomography.FreshExpr




