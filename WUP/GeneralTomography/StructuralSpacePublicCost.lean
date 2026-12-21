import WUP.GeneralTomography.StructuralSpacePublic

/-! Finite arithmetic accounting for the coefficient generator. -/
namespace WUP.GeneralTomography.FeedbackWords
open WUP.BlockEncoding WUP.Foundations WUP.PauliTomography PathExpr
set_option maxHeartbeats 2000000

structure PublicExpr where
  a : PathExpr
  b : PathExpr
  negA : Bool
  negB : Bool
  n : ℕ

def PublicExpr.eval (e : PublicExpr) : Surd :=
  ⟨if e.negA then e.a.eval.neg else e.a.eval,
   if e.negB then e.b.eval.neg else e.b.eval, e.n⟩

def rowExpr (p r g s k j B N C : ℕ) (l : Fin 3) : PublicExpr :=
  let ek := publicExp g s k
  let ej := publicExp g s j
  let a := div (mul (nat (32*2^ej)) (pathExpr r g s k j)) (nat ((2^ek)^2 * B))
  let bias := div (nat 16) (nat (32768*r*(2^ek)^2*k))
  let f := sub (div (nat (B*N)) (nat C)) (nat (2*B*N))
  let z := ![mul a f, mul (nat 2) a, div (mul (nat 2) a) (nat C)] l
  ⟨mul z (nat (2^p)), if l = 0 then mul bias (nat (2^p)) else mul (nat 0) (nat (2^p)),
    false, decide (l = 0), 32768*r*N⟩

def lamExpr (p r e n : ℕ) : PublicExpr :=
  ⟨div (nat (2*2^p)) (nat (2^e)), nat 0, true, false, 32768*r*n⟩

lemma rowExpr_eval (p r g s k j B N C : ℕ) (l : Fin 3) :
    (rowExpr p r g s k j B N C l).eval =
      publicRow p r (publicExp g s k) (publicExp g s j) k B N C (publicPath r g s k j) l := by
  fin_cases l
  · simp [PublicExpr.eval, rowExpr, publicRow, PathExpr.eval, publicPath,
      RatPair.neg, RatPair.mul, neg_mul]
  · rfl
  · rfl

lemma lamExpr_eval (p r e n : ℕ) :
    (lamExpr p r e n).eval = publicLamSurd r e n p := rfl

def literalBits (v p : ℕ) := 20 + 6*v + 2*p
def rowNodes (v : ℕ) := 1500*(v+1)+32
def rowBits (v p : ℕ) := (literalBits v p+1)*rowNodes v

def PublicExpr.Small (e : PublicExpr) (v p : ℕ) :=
  e.a.nodes+e.b.nodes ≤ rowNodes v ∧ e.a.Bounded (literalBits v p) ∧
  e.b.Bounded (literalBits v p) ∧ e.n < 2^literalBits v p

private lemma auxMul {x y b c : ℕ} (hx : x ≤ 2^b) (hy : y ≤ 2^c) :
    x*y ≤ 2^(b+c) := by rw [pow_add]; gcongr

private lemma auxLit {x b v p : ℕ} (hx : x ≤ 2^b) (hb : b < literalBits v p) :
    x < 2^literalBits v p := hx.trans_lt (pow_lt_pow_right₀ (by norm_num) hb)

lemma publicExp_le (g s k : ℕ) : publicExp g s k ≤ g := by
  unfold publicExp; split
  · exact le_rfl
  · exact (Nat.sub_le _ _).trans (Nat.sub_le _ _)

lemma rowExpr_small {v r g s k j B N C : ℕ} (p : ℕ) (l : Fin 3)
    (hr : r ≤ v) (hg : g ≤ v) (hs : s ≤ v) (hk : k ≤ g*s) (hj : j ≤ g*s)
    (hb : B ≤ v) (hn : N ≤ v) (hc : C ≤ v) :
    (rowExpr p r g s k j B N C l).Small v p := by
  have h₀ : v ≤ 2^v := Nat.lt_two_pow_self.le
  have h₁ : (2:ℕ) ≤ 2^1 := by decide
  have h₂ : 32768 ≤ 2^15 := by decide
  have h₃ : 32 ≤ 2^5 := by decide
  have h₄ : 2^publicExp g s k ≤ 2^v := Nat.pow_le_pow_right (by decide) ((publicExp_le ..).trans hg)
  have h₅ : (2^publicExp g s k)^2 ≤ 2^(v+v) := by rw [sq]; exact auxMul h₄ h₄
  have h₆ : 2^publicExp g s j ≤ 2^v := Nat.pow_le_pow_right (by decide) ((publicExp_le ..).trans hg)
  have h₇ := hk.trans (auxMul (hg.trans h₀) (hs.trans h₀))
  have hl := pathExpr_nodes r g s k j
  have ht := (pathExpr_bounded hr hg hs hk hj).mono
    (show 2*v+5 ≤ literalBits v p by unfold literalBits; omega)
  have f0 := auxLit (v:=v) (p:=p) (auxMul h₃ h₆) (by unfold literalBits; omega)
  have f1 := auxLit (v:=v) (p:=p) (auxMul h₅ (hb.trans h₀)) (by unfold literalBits; omega)
  have f2 := auxLit (v:=v) (p:=p) (auxMul (auxMul (auxMul h₂ (hr.trans h₀)) h₅) h₇) (by unfold literalBits; omega)
  have f3 := auxLit (v:=v) (p:=p) (auxMul (hb.trans h₀) (hn.trans h₀)) (by unfold literalBits; omega)
  have f4 := auxLit (v:=v) (p:=p) (auxMul (auxMul h₁ (hb.trans h₀)) (hn.trans h₀)) (by unfold literalBits; omega)
  have f5 := auxLit (v:=v) (p:=p) (auxMul (auxMul h₂ (hr.trans h₀)) (hn.trans h₀)) (by unfold literalBits; omega)
  have f6 := auxLit (v:=v) (p:=p) (hc.trans h₀) (by unfold literalBits; omega)
  have f7 := auxLit (v:=v) (p:=p) (h₃) (by unfold literalBits; omega)
  have f8 := auxLit (v:=v) (p:=p) (le_refl (2^p)) (by unfold literalBits; omega)
  have h16 : 16 < 2^literalBits v p := by omega
  have h2 : 2 < 2^literalBits v p := by omega
  have h0 : 0 < 2^literalBits v p := by positivity
  fin_cases l
  · exact ⟨show _ ≤ rowNodes v by simp [rowExpr, nodes, rowNodes]; omega,
      ⟨⟨⟨⟨f0, ht⟩,f1⟩,⟨⟨f3,f6⟩,f4⟩⟩,f8⟩, ⟨⟨h16,f2⟩,f8⟩,f5⟩
  · exact ⟨show _ ≤ rowNodes v by simp [rowExpr, nodes, rowNodes]; omega,
      ⟨⟨h2,⟨⟨f0,ht⟩,f1⟩⟩,f8⟩, ⟨h0,f8⟩,f5⟩
  · exact ⟨show _ ≤ rowNodes v by simp [rowExpr, nodes, rowNodes]; omega,
      ⟨⟨⟨h2,⟨⟨f0,ht⟩,f1⟩⟩,f6⟩,f8⟩, ⟨h0,f8⟩,f5⟩

lemma lamExpr_small {v r e n : ℕ} (p : ℕ) (hr : r ≤ v) (he : e ≤ v) (hn : n ≤ v) :
    (lamExpr p r e n).Small v p := by
  have h₀ : v ≤ 2^v := Nat.lt_two_pow_self.le
  have h := auxLit (v:=v) (p:=p) (auxMul (auxMul (show 32768 ≤ 2^15 by decide)
    (hr.trans h₀)) (hn.trans h₀)) (by unfold literalBits; omega)
  have ht := auxLit (v:=v) (p:=p) (auxMul (show 2 ≤ 2^1 by decide)
    (le_refl (2^p))) (by unfold literalBits; omega)
  have he' := auxLit (v:=v) (p:=p) (le_refl (2^e)) (by unfold literalBits; omega)
  simp only [PublicExpr.Small, lamExpr, nodes, Bounded, rowNodes]
  exact ⟨by omega, ⟨ht,he'⟩, by positivity, h⟩

/-- Each search step forms a signed difference, two squares and one product.
All four comparisons use cross products of these same rational pairs. -/
def Surd.CheckFits (x : Surd) (z : ℤ) (b : ℕ) : Prop :=
  let d := (RatPair.ofInt z).sub x.b
  RatFits (RatPair.ofInt z) b ∧ RatFits d b ∧ RatFits d.sq b ∧
  RatFits (d.sq.mul (RatPair.ofNat x.n)) b ∧ RatFits x.a.sq b

def Surd.SearchFits (x : Surd) (b : ℕ) : ℕ → ℤ → Prop
  | 0, lo => lo.natAbs < 2^b
  | k+1, lo =>
    let m := lo + 2^k
    lo.natAbs < 2^b ∧ x.CheckFits m b ∧
    x.SearchFits b k (if x.test m then m else lo)

def compareBits (u w : ℕ) := 8*(u+w+2)

private lemma searchFits {x : Surd} {u w : ℕ}
    (ha : RatFits x.a u) (hb : RatFits x.b u) (hn : x.n < 2^u) (hu : 0 < u)
    (k : ℕ) (lo : ℤ) (hl : -(2^w) ≤ lo) (hh : lo + 2^k ≤ 2^w) :
    x.SearchFits (compareBits u w) k lo := by
  have hbound (z : ℤ) (h₁ : -(2^w) ≤ z) (h₂ : z ≤ 2^w) : z.natAbs < 2^(w+1) := by
    rw [pow_succ]
    have h₃ : 0 < (2:ℤ)^w := by positivity
    have h₄ : (2:ℤ)^w = ((2^w:ℕ):ℤ) := by norm_cast
    omega
  have hle : 2^(w+1) ≤ 2^compareBits u w :=
    Nat.pow_le_pow_right (by decide) (by unfold compareBits; omega)
  induction k generalizing lo with
  | zero => exact (hbound lo hl (by rw [pow_zero] at hh; omega)).trans_le hle
  | succ k ih =>
    rw [pow_succ] at hh
    have hp : 0 < (2:ℤ)^k := by positivity
    refine ⟨(hbound lo hl (by omega)).trans_le hle, ?_, ?_⟩
    · have hz : RatFits (RatPair.ofInt (lo+2^k)) (w+1) :=
        ⟨hbound (lo+2^k) (by omega) (by omega), one_lt_pow₀ (by norm_num) (by omega)⟩
      have hd := hz.sub hb
      exact ⟨hz.mono (by unfold compareBits; omega), hd.mono (by unfold compareBits; omega),
        hd.sq.mono (by unfold compareBits; omega),
        (hd.sq.mul (RatFits.ofNat hu hn)).mono (by unfold compareBits; omega),
        ha.sq.mono (by unfold compareBits; omega)⟩
    · split <;> apply ih <;> omega

/-- Arithmetic counts include integer literal preparation (multiply, shift, and
index arithmetic), expression evaluation, two sign changes and 40 elementary
operations for each bisection comparison, including midpoint and selection. -/
def PublicExpr.arith (e : PublicExpr) (w : ℕ) :=
  128*(e.a.nodes+e.b.nodes) + e.a.arith+e.b.arith+2+40*(w+1)

def publicOps (v w : ℕ) := 134*rowNodes v + 2+40*(w+1)

theorem PublicExpr.Small.cost {e : PublicExpr} {v p : ℕ} (h : e.Small v p) (w : ℕ) :
    e.arith w ≤ publicOps v w ∧
    e.a.AllFit (rowBits v p) ∧ e.b.AllFit (rowBits v p) ∧
    e.eval.SearchFits (compareBits (rowBits v p) w) (w+1) (-(2^w)) := by
  obtain ⟨hs,ha,hb,hn⟩ := h
  have hp : 0 < literalBits v p := by unfold literalBits; omega
  have hm : literalBits v p ≤ rowBits v p := by
    unfold rowBits
    exact le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ (by unfold rowNodes; omega))
  have ha' : (literalBits v p+1)*e.a.nodes ≤ rowBits v p :=
    Nat.mul_le_mul_left _ (by omega)
  have hb' : (literalBits v p+1)*e.b.nodes ≤ rowBits v p :=
    Nat.mul_le_mul_left _ (by omega)
  refine ⟨?_,e.a.allFit hp ha ha',e.b.allFit hp hb hb',?_⟩
  · unfold arith publicOps
    have := e.a.arith_le
    have := e.b.arith_le
    omega
  · have h₁ := (e.a.fits hp ha).mono ha'
    have h₂ := (e.b.fits hp hb).mono hb'
    refine searchFits (x:=e.eval) (u:=rowBits v p) (w:=w) ?_ ?_
      (hn.trans_le (Nat.pow_le_pow_right (by decide) hm)) (hp.trans_le hm) _ _ le_rfl ?_
    · simp only [eval]; split; exact h₁.neg; exact h₁
    · simp only [eval]; split; exact h₂.neg; exact h₂
    · rw [pow_succ]; omega






/-- Width and arithmetic certificates for the actual hashed public schedule. -/
theorem hashed_public_small {n K m q X : ℕ}
    (hm : 1 ≤ m) (hq : 2 ≤ q) (hX : 2^12*m^3 ≤ X) (jt : Fin X)
    (R D : Fin m → HermitianMat (Fin K → QubitVec n) ℂ) (hD : ∀ i, R i ^ 2 ≤ D i) :
    let W : ℝ := (m:ℝ) / ((jt.val+1:ℕ):ℝ)
    let hp := mkHashedParams n K m q X W
    let S := hashedFeedbackSpec (W:=W) hm hq hX R D hD
    let v := cap m q X
    ∀ (k : Fin (hp.g*hp.s+1)) (p : ℕ),
      (lamExpr p hp.r (publicExp hp.g hp.s k.val)
        (hashedStepSlots n K m q X W k.val)).Small v p ∧
      ∀ (j : Fin k.val) (i : Fin m) (l : Fin 3),
        (rowExpr p hp.r hp.g hp.s k.val j.val (S.B_nat j.val)
          (S.N_cnt j.val i) (S.M_cell j.val i) l).Small v p := by
  intro W hp S v k p
  have hv := hashed_fits hm hq hX jt R D hD
  have hX2 : 2 ≤ X := by have : 1 ≤ m^3 := Nat.one_le_pow 3 m hm; omega
  have hg : 1 ≤ hp.g := Nat.clog_pos one_lt_two (by nlinarith)
  have hgr : hp.g ≤ hp.r := by
    dsimp only [hp, mkHashedParams]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hs : hp.s ≤ v := (Nat.le_mul_of_pos_left _ hg).trans ((Nat.le_succ _).trans hv.steps)
  have hr : hp.r ≤ v := by
    have ht : hp.s = 256 * ⌈(hp.r:ℝ)/(1/2)⌉₊ := rfl
    rw [ht, show (hp.r:ℝ)/(1/2) = ((hp.r*2:ℕ):ℝ) by push_cast; ring, Nat.ceil_natCast] at hs
    omega
  have hgv := hgr.trans hr
  constructor
  · exact lamExpr_small p hr ((publicExp_le ..).trans hgv) (hv.slots k ⟨0,hm⟩)
  intro j i l
  let t : Fin (hp.g*hp.s+1) := ⟨j.val, j.isLt.trans k.isLt⟩
  exact rowExpr_small p l hr hgv hs (Nat.le_of_lt_succ k.isLt) (Nat.le_of_lt_succ t.isLt)
    (hv.batches t).2 (hv.slots t i) (hv.cells t i)





/-- Total layout generation cost, using the same quadratic charge per
elementary word operation as the finite arithmetic library. Cross-products
in comparisons need twice the width of the stored fractions. -/
def generationWork (t M v p : ℕ) :=
  let w := p + guard v
  let b := 2 * compareBits (rowBits v p) w + 2
  (1+t*M*3) * publicOps v w * (32*(b+16)^2)

theorem generationWork_le {t M v p : ℕ}
    {lam : PublicExpr} {a : Layout t M PublicExpr}
    (hl : lam.Small v p) (ha : ∀ j i l, (a j i l).Small v p) :
    let w := p + guard v
    let b := 2 * compareBits (rowBits v p) w + 2
    (lam.arith (p+2) + ∑ j, ∑ i, ∑ l, (a j i l).arith w) * (32*(b+16)^2)
      ≤ generationWork t M v p := by
  intro w b
  have h₁ : lam.arith (p+2) ≤ publicOps v w := by
    refine (hl.cost (p+2)).1.trans ?_
    unfold publicOps w guard
    omega
  apply Nat.mul_le_mul_right
  calc
    _ ≤ publicOps v w + ∑ _ : Fin t, ∑ _ : Fin M, ∑ _ : Fin 3, publicOps v w :=
      Nat.add_le_add h₁ (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun l _ => ((ha j i l).cost w).1)
    _ = _ := by simp [w]; ring



private lemma pubStepAdd {R a b : ℝ} {i j : ℕ} (hR : 2 ≤ R) (ha : a ≤ R^i) (hb : b ≤ R^j) :
    a + b ≤ R^(max i j + 1) := by
  have h1 : 1 ≤ R := by linarith
  rw [pow_succ]
  have hx := ha.trans (pow_le_pow_right₀ h1 (le_max_left i j))
  have hy := hb.trans (pow_le_pow_right₀ h1 (le_max_right i j))
  nlinarith [show 0 ≤ R ^ max i j by positivity]

private lemma pubStepMul {R a b : ℝ} {i j : ℕ} (hR : 2 ≤ R) (hb0 : 0 ≤ b)
    (ha : a ≤ R^i) (hb : b ≤ R^j) : a * b ≤ R^(i+j) := by
  rw [pow_add]
  exact mul_le_mul ha hb hb0 (by positivity)

private lemma pubStepBase {R a : ℝ} (ha : a ≤ R) : a ≤ R^(1:ℕ) := by simpa

private lemma pubStepFinish {R a : ℝ} {i j : ℕ} (hR : 2 ≤ R) (ha : a ≤ R^i) (hij : i ≤ j) :
    a ≤ R^j := ha.trans (pow_le_pow_right₀ (by linarith) hij)

local macro "publicpoly" h:ident hb:ident : tactic =>
  `(tactic| (apply pubStepFinish $h
             · repeat' first
               | assumption
               | apply pubStepBase; assumption
               | apply pubStepMul $h; positivity
               | apply pubStepAdd $h
               | apply pubStepBase; linarith only [$hb]
             · omega))



theorem generationWork_bound {t M q X : ℕ} {ξ R : ℝ}
    (hξ : 0 < ξ) (hR : 1024 ≤ R) (hMR : (M:ℝ) ≤ R) (hqR : (q:ℝ) ≤ R)
    (hXR : (X:ℝ) ≤ R) (hξR : 2/ξ ≤ R) (ht : t ≤ cap M q X) :
    let v := cap M q X
    (generationWork t M v (frac v (dynamicPrec v ξ)):ℝ) ≤ R^10000 := by
  intro v
  have h2 : 2 ≤ R := by linarith
  have hv : (v:ℝ) ≤ R^200 := (dynamic_size hξ hR hMR hqR hXR hξR).1
  have hp : (dynamicPrec v ξ:ℝ) ≤ R^603 := (dynamic_size hξ hR hMR hqR hXR hξR).2.1
  have ht' : (t:ℝ) ≤ R^200 := (Nat.cast_le.mpr ht).trans hv
  have hw : (width v:ℝ) ≤ R^601 := by
    have h3 : (v:ℝ)^3 ≤ R^600 := by
      calc
        _ ≤ (R^200)^3 := by gcongr
        _ = _ := by rw [← pow_mul]
    refine (Nat.cast_le.mpr (show width v ≤ v^3+1 from
      Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le)).trans ?_
    push_cast
    publicpoly h2 hR
  have hbig : (1500:ℝ) ≤ R^2 := by nlinarith
  have hbits : (rowBits v (frac v (dynamicPrec v ξ)):ℝ) ≤ R^1000 := by
    unfold rowBits literalBits rowNodes frac
    push_cast
    publicpoly h2 hR
  have hnodes : (rowNodes v:ℝ) ≤ R^210 := by
    unfold rowNodes
    push_cast
    publicpoly h2 hR
  have hw' : ((frac v (dynamicPrec v ξ) + guard v:ℕ):ℝ) ≤ R^620 := by
    unfold frac guard
    push_cast
    publicpoly h2 hR
  dsimp only [generationWork, publicOps, compareBits]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, sq] at hw' ⊢
  publicpoly h2 hR

end WUP.GeneralTomography.FeedbackWords

