import WUP.GeneralTomography.StructuralFreshH5Terminal
import WUP.GeneralTomography.CompiledSpaceCore

/-! Exact CountSketch terminal signs. All slots of the last turn have
equal normalization. After clearing denominators we test positivity and
compare squares, retaining the previous sign at equality. -/
noncomputable section
namespace WUP.GeneralTomography.SpaceSign
open WUP.Foundations WUP.InfoGain WUP.FeedbackInfo
open FreshExpr (agg agg_sum agg_prod agg_size FullHistory val opVal size slot lit bit bin
  addr addr_lt addr_inj last time radius digit num fullDen step_last digit_pos
  denom_val num_val memCells tallyCost prodCost numCost geoCost timeCap prod_size rot_cost
  Inputs batch batch_cost batch_exec unitCost bitPoly expense expense_le extract)

local infixl:65 " ⊞ " => FreshExpr.bin FreshOp.plus
local infixl:70 " ⊠ " => FreshExpr.bin FreshOp.times

variable {d : Type} [Fintype d] [DecidableEq d] {r g M B : ℕ} {γ : ℝ}

def stride (M : ℕ) := M * (2^56 * M)

def tally (S : StateIndepFeedbackSpec d r g M B γ) (i : Fin M) (j : ℕ) (v : Bool) :=
  agg false Finset.univ fun l : Fin (S.B_nat j) =>
    agg false (Finset.univ.filter (fun q : Fin (S.S_shot j) => S.shotCoord j q = i))
      fun q => bit (addr (stride M) B j l.val q.val) v

def partialNum (S : StateIndepFeedbackSpec d r g M B γ) (i : Fin M) (s j : ℕ) (v : Bool) :=
  num (radius r g) s (time s j) true ⊠ tally S i j v ⊞
  num (radius r g) s (time s j) false ⊠ tally S i j (!v)

def fullNum (S : StateIndepFeedbackSpec d r g M B γ) (i : Fin M) (v : Bool) :=
  let s := rotStep r γ
  agg false (last g s) fun j =>
    partialNum S i s j.val v ⊠
      agg true ((last g s).erase j) (fun k => digit r g s k.val)

def Records (S : StateIndepFeedbackSpec d r g M B γ) (h : FullHistory S) (x : ℕ → Bool) :=
  ∀ j ∈ last g (rotStep r γ), ∀ (l : Fin (S.B_nat j.val)) (q : Fin (S.S_shot j.val)),
     x (addr (stride M) B j.val l.val q.val) = (depGet j.val j.isLt h l q).1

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


lemma tally_size (S : StateIndepFeedbackSpec d r g M B γ)
    (hN : ∀ j, S.S_shot j ≤ stride M) (i : Fin M) (v : Bool)
    (j : Fin (g*rotStep r γ + 1)) (hj : j ∈ last g (rotStep r γ)) :
    (tally S i j.val v).size ≤ tallyCost g (rotStep r γ) B (stride M) := by
  have hj0 : j.val ≠ 0 := by have := (Finset.mem_filter.mp hj).2; omega
  have h1 : S.B_nat j.val = B := by simp [StateIndepFeedbackSpec.B_nat, hj0]
  have h2 := hN j.val
  unfold tally tallyCost
  refine (agg_size _ _ _ (stride M * (memCells g (rotStep r γ) B (stride M) + 1) + 2) ?_).trans ?_
  · intro l _
    refine (agg_size _ _ _ (memCells g (rotStep r γ) B (stride M)) ?_).trans ?_
    · intro q _
      exact addr_lt j.isLt (l.isLt.trans_eq h1) (q.isLt.trans_le h2)
    · have he := Finset.card_filter_le (Finset.univ : Finset (Fin (S.S_shot j.val)))
        (fun q => S.shotCoord j.val q = i)
      rw [Finset.card_univ, Fintype.card_fin] at he
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (he.trans h2)) _
  · rw [Finset.card_univ, Fintype.card_fin, h1]


lemma num_size (S : StateIndepFeedbackSpec d r g M B γ)
    (hs : 0 < rotStep r γ) (hN : ∀ j, S.S_shot j ≤ stride M) (i : Fin M) (v : Bool) :
    (fullNum S i v).size ≤ numCost r g (rotStep r γ) B (stride M) := by
  let s := rotStep r γ
  unfold fullNum numCost
  refine (agg_size _ _ _
    (2*geoCost r s + 2*tallyCost g s B (stride M) + prodCost r g s + 4) ?_).trans ?_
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



def test (P N D : FreshExpr) (r g B A : ℕ) :=
  let Z := lit (4*r-2*g) ⊠ lit B ⊠ D
  let Y := lit 4 ⊠ lit 32768 ⊠ lit r
  bin .below N P ⊠ bin .below
    (lit A ⊠ Z ⊠ Z ⊞ Y ⊠ lit 2 ⊠ P ⊠ N)
    (Y ⊠ (P ⊠ P ⊞ N ⊠ N))

lemma test_iff {R b D A y p n : ℝ} (hr : 0 < R) (hb : 0 < b) (hd : 0 < D)
    (ha : 0 < A) (hy : 0 < y) :
    1 / 4 < ((1 / Real.sqrt A) * ((p-n)/D)) / (R * (2 * (1 / Real.sqrt y) * b)) ↔
    n < p ∧ A * (R*b*D) * (R*b*D) + 4*y*2*p*n < 4*y*(p*p+n*n) := by
  have hp : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have hs : 0 < Real.sqrt A := Real.sqrt_pos.mpr ha
  have he : 1 / 4 < ((1 / Real.sqrt A) * ((p-n)/D)) / (R * (2 * (1 / Real.sqrt y) * b)) ↔
      Real.sqrt A * (R*b*D) < 2 * Real.sqrt y * (p-n) := by
    field_simp
    constructor <;> intro h <;> linarith only [h]
  rw [he]
  have hl : 0 < Real.sqrt A * (R*b*D) := by positivity
  have hsq : (Real.sqrt A * (R*b*D))^2 < (2 * Real.sqrt y * (p-n))^2 ↔
      A * (R*b*D) * (R*b*D) + 4*y*2*p*n < 4*y*(p*p+n*n) := by
    simp only [mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hy.le]
    constructor <;> intro h <;> linarith only [h]
  rw [← hsq]
  constructor
  · intro h
    have hn := lt_trans hl h
    exact ⟨sub_pos.mp (pos_of_mul_pos_right hn (by positivity)),
      pow_lt_pow_left₀ h hl.le (by decide)⟩
  · rintro ⟨h1,h2⟩
    exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (by positivity) (sub_nonneg.mpr h1.le)) h2

def flip (S : StateIndepFeedbackSpec d r g M B γ) (i : Fin M) (A : ℕ) :=
  test (fullNum S i true) (fullNum S i false) (fullDen r g (rotStep r γ)) r g B A

theorem flip_spec (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hb : 1 ≤ B) (S : StateIndepFeedbackSpec d r g M B γ)
    (A : ℕ) (hA : 0 < A)
    (hN : ∀ j ∈ last g (rotStep r γ), ∀ i, S.N_cnt j.val i = A)
    (i : Fin M) (h : FullHistory S) (x : ℕ → Bool) (hx : Records S h x) :
    (flip S i A).val x =
      if 1 / 4 < S.hHat (1 / Real.sqrt (32768 * r)) h i then 1 else 0 := by
  have hp : (0 : ℝ) < (fullDen r g (rotStep r γ)).val x := by
    rw [fullDen, agg_prod]
    exact Finset.prod_pos fun j _ => digit_pos hg hgr hγ0 hγ1 x _
  have hr : (0 : ℝ) < ((4*r - 2*g : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB : (0 : ℝ) < B := Nat.cast_pos.mpr hb
  have hcross := cross_product hg hgr hγ0 hγ1 S i h x hx
  rw [mul_comm ((fullDen r g (rotStep r γ)).val x : ℝ)] at hcross
  have he : S.hHat (1 / Real.sqrt (32768 * r)) h i =
      ((1 / Real.sqrt A) * ((((fullNum S i true).val x : ℝ) - (fullNum S i false).val x) /
        (fullDen r g (rotStep r γ)).val x)) /
      (((4*r - 2*g : ℕ) : ℝ) * (2 * (1 / Real.sqrt (32768 * r)) * B)) := by
    rw [hHat_eq_last_turn_sum hg hgr hγ0 hγ1 S _ h i, (div_eq_iff hp.ne').mpr hcross,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hN j hj i, ← Finset.mul_sum]
    ring
  have hrg : (0:ℝ) < r := Nat.cast_pos.mpr (le_trans hg hgr)
  rw [he]
  simp only [test_iff hr hB hp (Nat.cast_pos.mpr hA) (show (0 : ℝ) < 32768 * r by positivity)]
  simp only [flip, test, val, opVal]
  have ite_mul (p q : Prop) [Decidable p] [Decidable q] :
      (if p then 1 else 0 : ℕ) * (if q then 1 else 0) = if p ∧ q then 1 else 0 := by
    by_cases h : p <;> simp [h]
  erw [ite_mul]
  apply if_congr _ rfl rfl
  apply and_congr
  · exact (Nat.cast_lt (α := ℝ)).symm
  · rw [← Nat.cast_lt (α := ℝ)]
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    constructor <;> intro h' <;> linarith only [h']



def flipCost (r g s B M A : ℕ) :=
  24 * (r+B+prodCost r g s + numCost r g s B (stride M)+A+32768)

theorem flip_size (S : StateIndepFeedbackSpec d r g M B γ)
    (hs : 0 < rotStep r γ) (hN : ∀ j, S.S_shot j ≤ stride M) (i : Fin M) (a : ℕ) :
    (flip S i a).size ≤ flipCost r g (rotStep r γ) B M a := by
  have h1 := num_size S hs hN i true
  have h2 := num_size S hs hN i false
  have h3 := prod_size r g _ hs (last g (rotStep r γ))
  simp only [flip, test, size, fullDen, flipCost]
  omega

def report (S : StateIndepFeedbackSpec d r g M B γ) (i : Fin M) (a : ℕ) :=
  let j := memCells g (rotStep r γ) B (stride M) + i.val
  let f := flip S i a
  bit j false ⊠ f ⊞ bit j true ⊠ (bin .below f (lit 1))

def reportCost (r g s B M a : ℕ) :=
  2 * (memCells g s B (stride M) + M + flipCost r g s B M a) + 8

lemma report_size (S : StateIndepFeedbackSpec d r g M B γ)
    (hs : 0 < rotStep r γ) (hN : ∀ j, S.S_shot j ≤ stride M) (i : Fin M) (a : ℕ) :
    (report S i a).size ≤ reportCost r g (rotStep r γ) B M a := by
  have he := flip_size S hs hN i a
  simp only [report, size, reportCost]
  omega

def frame (g s B M : ℕ) := memCells g s B (stride M) + M

def ReportsInput (S : StateIndepFeedbackSpec d r g M B γ)
    (h : FullHistory S) (σ : PeelingSigns M) {R m W : ℕ} (st : SRamState R m W) :=
  Records S h (fun j => decide ((st.readMemNat j).val ≠ 0)) ∧
    ∀ i : Fin M, decide ((st.readMemNat (memCells g (rotStep r γ) B (stride M) + i.val)).val ≠ 0) = σ i

lemma report_val (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hb : 1 ≤ B) (S : StateIndepFeedbackSpec d r g M B γ)
    (a : ℕ) (ha : 0 < a) (hN : ∀ j ∈ last g (rotStep r γ), ∀ i, S.N_cnt j.val i = a)
    (i : Fin M) (h : FullHistory S) (x : ℕ → Bool) (hx : Records S h x) (σ : PeelingSigns M)
    (hx' : x (memCells g (rotStep r γ) B (stride M) + i.val) = σ i) :
    (report S i a).val x =
      if nextPeelingSigns σ (S.hHat (1 / Real.sqrt (32768 * r)) h) i then 1 else 0 := by
  have hf := flip_spec hg hgr hγ0 hγ1 hb S a ha hN i h x hx
  simp only [report, val, opVal, hx', hf, nextPeelingSigns]
  rcases (show σ i = true ∨ σ i = false from by cases σ i <;> simp) with hσ | hσ
  · simp [hσ]
  · simp [hσ]

def addressSet (S : StateIndepFeedbackSpec d r g M B γ) (h : FullHistory S)
    (σ : PeelingSigns M) (z : ℕ) : Prop :=
  (∃ j ∈ last g (rotStep r γ), ∃ (l : Fin (S.B_nat j.val)) (q : Fin (S.S_shot j.val)),
    z = addr (stride M) B j.val l.val q.val ∧ (depGet j.val j.isLt h l q).1 = true) ∨
  (∃ i, z = memCells g (rotStep r γ) B (stride M) + (i : Fin M).val ∧ σ i = true)

lemma loc_limits (S : StateIndepFeedbackSpec d r g M B γ)
    (hN : ∀ j, S.S_shot j ≤ stride M) (j : Fin (g*rotStep r γ+1))
    (hj : j ∈ last g (rotStep r γ)) (l : Fin (S.B_nat j.val)) (q : Fin (S.S_shot j.val)) :
    l.val < B ∧ q.val < stride M ∧ addr (stride M) B j.val l.val q.val < memCells g (rotStep r γ) B (stride M) := by
  have hj0 : j.val ≠ 0 := by have := (Finset.mem_filter.mp hj).2; omega
  have hl : l.val < B := l.isLt.trans_eq (by simp [StateIndepFeedbackSpec.B_nat, hj0])
  have hq : q.val < stride M := q.isLt.trans_le (hN _)
  exact ⟨hl,hq,addr_lt j.isLt hl hq⟩




open Classical in
def inputTape (S : StateIndepFeedbackSpec d r g M B γ)
    (h : FullHistory S) (σ : PeelingSigns M) (W : ℕ)
    (z : Fin (frame g (rotStep r γ) B M)) : Fin (2^W) :=
  sramWrap W (if addressSet S h σ z.val then 1 else 0)

theorem reportsInput_init (S : StateIndepFeedbackSpec d r g M B γ)
    (hN : ∀ j, S.S_shot j ≤ stride M) (h : FullHistory S) (σ : PeelingSigns M)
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




theorem execute_signs (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hb : 1 ≤ B) (S : StateIndepFeedbackSpec d r g M B γ)
    (hS : ∀ j, S.S_shot j ≤ stride M) (a : ℕ) (ha : 0 < a)
    (hN : ∀ j ∈ last g (rotStep r γ), ∀ i, S.N_cnt j.val i = a) :
    let L := reportCost r g (rotStep r γ) B M a
    let m := frame g (rotStep r γ) B M
    let p := batch (M+L) m L (fun i => report S i a) M
    sramMaxCoins p = 0 ∧ sramWorstBitOps p ≤ M * (L * unitCost m L) ∧
    ∀ (h : FullHistory S) (σ : PeelingSigns M),
      (∃ st : SRamState (M+L+1) m L, ReportsInput S h σ st) ∧
      ∀ (st : SRamState (M+L+1) m L), ReportsInput S h σ st → ∀ cs (i : Fin M),
        ((execSRam p cs st).1.regs (slot (M+L) i.val)).val =
          if nextPeelingSigns σ (S.hHat (1 / Real.sqrt (32768 * r)) h) i then 1 else 0 := by
  intro L m p
  have hs := (rotStep_bounds (le_trans hg hgr) hγ0 hγ1).1
  let f := fun i => report S i a
  have hf : ∀ i, (f i).size ≤ L := fun i => report_size S hs hS i a
  have hc := batch_cost (M+L) m L f hf M le_rfl
  refine ⟨hc.1,hc.2, ?_⟩
  intro h σ
  refine ⟨⟨_, reportsInput_init S hS h σ _ L (by unfold L reportCost; omega)⟩, ?_⟩
  intro st hin cs i
  let x := fun j => decide ((st.readMemNat j).val ≠ 0)
  have hx : Inputs x st := fun _ => ⟨decide_eq_true, of_decide_eq_true⟩
  have ht := (batch_exec m L f hf x st hx cs M le_rfl).2 i i.isLt
  exact ht.trans (report_val hg hgr hγ0 hγ1 hb S a ha hN i h x hin.1 σ (hin.2 i))



open FreshExpr (materialize materialize_cost materialize_spec)
def terminal (S : StateIndepFeedbackSpec d r g M B γ) (a : ℕ)
    (σ : PeelingSigns M) (h : FullHistory S) :=
  let L := reportCost r g (rotStep r γ) B M a
  let m := frame g (rotStep r γ) B M
  SRamProg.seq (materialize (inputTape S h σ L) m)
    (batch (M+L) m L (fun i => report S i a) M)

theorem terminal_spec (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hb : 1 ≤ B) (S : StateIndepFeedbackSpec d r g M B γ)
    (hS : ∀ j, S.S_shot j ≤ stride M) (a : ℕ) (ha : 0 < a)
    (hN : ∀ j ∈ last g (rotStep r γ), ∀ i, S.N_cnt j.val i = a) (σ : PeelingSigns M) (h : FullHistory S) :
    let L := reportCost r g (rotStep r γ) B M a
    let m := frame g (rotStep r γ) B M
    let p := terminal S a σ h
    sramMaxCoins p = 0 ∧ sramWorstBitOps p ≤ expense m L M ∧
    ∀ st cs, extract (M := M) (L := L) (execSRam p cs st).1 =
      nextPeelingSigns σ (S.hHat (1 / Real.sqrt (32768 * r)) h) := by
  intro L m p
  let tape := inputTape S h σ L
  have hr : 1 ≤ L := by unfold L reportCost; omega
  have hm : m ≤ 2^L := le_trans (by unfold m L frame reportCost; omega : m ≤ L) (Nat.lt_two_pow_self).le
  have ht := materialize_cost (R := M+L) tape m le_rfl
  have he := execute_signs hg hgr hγ0 hγ1 hb S hS a ha hN
  refine ⟨congrArg₂ Nat.add ht.1 he.1, Nat.add_le_add ht.2.le he.2.1, ?_⟩
  intro st cs
  let s := (execSRam (materialize tape m) cs st).1
  have hmem : s.mem = tape :=
    funext fun i => materialize_spec tape hm (by omega) st cs m le_rfl i i.isLt
  have hi := reportsInput_init S hS h σ (M+L+1) L hr
  have hread : ∀ j, s.readMemNat j = (sramInitState (M+L+1) m L tape).readMemNat j := by
    intro j
    simp only [SRamState.readMemNat, hmem, sramInitState]
    rfl
  have hs : ReportsInput S h σ s := by
    unfold ReportsInput
    simp only [hread]
    exact hi
  funext i
  have hx := (he.2.2 h σ).2 s hs cs i
  apply Bool.eq_iff_iff.mpr
  rw [extract, decide_eq_true_eq]
  exact (eq_iff_eq_cancel_right.mpr hx).trans (by simp)






variable {n K q X : ℕ} {W : ℝ}

def slots (n K M q X : ℕ) (W : ℝ) :=
  let p := mkHashedParams n K M q X W
  hashedStepSlots n K M q X W (p.g*p.s + 1)

lemma last_slots (p : HashedRunParams n K M q X W) (he : p = mkHashedParams n K M q X W)
    (hs : 0 < p.s) (j : Fin (p.g*p.s+1)) (hj : j ∈ last p.g p.s) :
    hashedStepSlots n K M q X W j.val = slots n K M q X W := by
  subst p
  let z := mkHashedParams n K M q X W
  have hl := (Finset.mem_filter.mp hj).2
  have hj0 : j.val ≠ 0 := by omega
  have hd : z.g-1 ≤ (j.val-1)/z.s := (Nat.le_div_iff_mul_le hs).mpr (by dsimp only [z]; omega)
  dsimp only [z] at hd
  have hu : hashedStepU_nat n K M q X W j.val = hashedUStar n K M q X W := by
    rw [hashedStepU_nat, dite_eq_left j.isLt]
    simp only [hashedStepU, ite_eq_right hj0, Nat.sub_eq_zero_of_le hd, Nat.cast_zero,
      neg_zero, zpow_zero, one_mul]
  have ht : hashedStepU_nat n K M q X W (z.g*z.s+1) = hashedUStar n K M q X W :=
    dite_eq_right (by exact Nat.lt_irrefl _)
  dsimp only [z] at ht
  unfold slots
  dsimp only
  simp only [hashedStepSlots, hashedStepPow4, hashedStepBins, hu, ht]

def run (S : StateIndepFeedbackSpec d r g M B γ) (a : ℕ)
    (σ : PeelingSigns M) (h : FullHistory S) : PeelingSigns M :=
  let L := reportCost r g (rotStep r γ) B M a
  let m := frame g (rotStep r γ) B M
  let st := sramInitState (M+L+1) m L (fun _ => sramZero L)
  extract (M := M) (L := L) (execSRam (terminal S a σ h) (fun _ => false) st).1

theorem hashed_exact (hM : 1 ≤ M) (hq : 2 ≤ q) (hX : 2 ^ 12 * M ^ 3 ≤ X)
    (hW0 : 0 ≤ W) (hWM : W ≤ M)
    (R' D' : Fin M → HermitianMat (Fin K → QubitVec n) ℂ)
    (hD : ∀ i, R' i ^ 2 ≤ D' i) (σ : PeelingSigns M) :
    let p := mkHashedParams n K M q X W
    let S := hashedFeedbackSpec (W:=W) hM hq hX R' D' hD
    let a := slots n K M q X W
    let L := reportCost p.r p.g p.s p.B M a
    let m := frame p.g p.s p.B M
    ∀ h : FullHistory S, sramMaxCoins (terminal S a σ h) = 0 ∧
      sramWorstBitOps (terminal S a σ h) ≤ bitPoly m L M ∧
      run S a σ h = nextPeelingSigns σ (S.hHat (hashedUStar n K M q X W) h) := by
  intro p S a L m h
  have hX2 : 2 ≤ X := by have : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M (by omega); omega
  have hg : 1 ≤ p.g := Nat.clog_pos one_lt_two (by nlinarith)
  have hgr : p.g ≤ p.r := by
    change p.g ≤ 18 * 2^20 * q * p.g
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hs : 0 < p.s := (rotStep_bounds (hg.trans hgr) (by norm_num : (0:ℝ) < 1/2) (by norm_num)).1
  have hb : 1 ≤ p.B := Nat.ceil_pos.mpr
    (mul_pos (lt_of_lt_of_le zero_lt_one hashedLambda_ge1) (Nat.cast_pos.mpr hs))
  have hS : ∀ j, S.S_shot j ≤ stride M := by
    intro j
    have hu : hashedStepSlots n K M q X W j ≤ 2^56*M := by
      exact_mod_cast hashedStepSlots_le (n:=n) (K:=K) hM hq hX hW0 hWM j
    change (∑ _ : Fin M, hashedStepSlots n K M q X W j) ≤ _
    simpa [stride] using Nat.mul_le_mul_left M hu
  have hN : ∀ j ∈ last p.g p.s, ∀ i, S.N_cnt j.val i = a :=
    fun j hj _ => last_slots p rfl hs j hj
  have hL : 1 ≤ L := by unfold L reportCost; omega
  have ht := terminal_spec hg hgr (by norm_num : (0:ℝ) < 1/2) (by norm_num)
    hb S hS a (hashedStepSlots_pos _ _ _ _ _ _ _) hN σ h
  exact ⟨ht.1, ht.2.1.trans (expense_le m L M hL), ht.2.2 _ _⟩

end WUP.GeneralTomography.SpaceSign


