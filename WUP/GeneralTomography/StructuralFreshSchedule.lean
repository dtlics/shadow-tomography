import WUP.FeedbackInfo

/-! Public integer schedule for the single-probe fresh engine. -/
namespace WUP.GeneralTomography
open WUP.FeedbackInfo WUP.InfoGain

structure FreshSchedule where
  kX : ℕ
  N : ℕ
  g : ℕ
  r : ℕ
  s : ℕ
  B : ℕ
  aStar : ℕ

/-- With η = 1/(64q) and γ = 1 the two ceilings in the radius and
rotation count are applied to integers. -/
def freshSchedule (X q : ℕ) : FreshSchedule :=
  let kX := Nat.clog 2 X
  let g := 2*kX + 2
  let r := max g (10*g*(64*q))
  let s := 256*r
  ⟨kX, 1, g, r, s, 2^59*s, Nat.clog 4 (9216*r)⟩

def FreshSchedule.stepExp (f : FreshSchedule) (k : ℕ) :=
  if k = 0 then f.aStar + f.g else f.aStar + (f.g - 1 - (k-1)/f.s)

def FreshSchedule.cellCount (f : FreshSchedule) (k : ℕ) :=
  2 ^ (f.kX + 1 + f.stepExp k)

def FreshSchedule.copies (f : FreshSchedule) :=
  (f.g + 1)*f.s*f.B

theorem freshSchedule_eq (X q : ℕ) (hq : 1 ≤ q) :
    let fp := freshParams X (1/(64*(q:ℝ))) 1 true
    let f := freshSchedule X q
    f.kX = fp.kX ∧ f.N = fp.N ∧ f.g = fp.g ∧ f.r = fp.r ∧
    f.s = fp.s ∧ f.B = fp.B ∧ f.aStar = fp.aStar := by
  intro fp f
  have hk : ⌈(X : ℝ)⌉₊ = X := Nat.ceil_natCast _
  have hr (g : ℕ) : ⌈10 * (g:ℝ) / (1/(64*(q:ℝ)))⌉₊ = 10*g*(64*q) := by
    have he : 10 * (g:ℝ) / (1/(64*(q:ℝ))) = ((10*g*(64*q) : ℕ):ℝ) := by
      push_cast
      field_simp
    rw [he, Nat.ceil_natCast]
  have hs (r : ℕ) : rotStep r 1 = 256*r := by
    simp [rotStep]
  have ha (r : ℕ) : ⌈9216 * (r:ℝ) / 1⌉₊ = 9216*r := by
    rw [div_one, show 9216 * (r:ℝ) = ((9216*r : ℕ):ℝ) by push_cast; rfl, Nat.ceil_natCast]
  have hb (s : ℕ) : ⌈freshEngineLambda * (s:ℝ)⌉₊ = 2^59*s := by
    rw [freshEngineLambda, show (2:ℝ)^59 * s = ((2^59*s : ℕ):ℝ) by norm_num, Nat.ceil_natCast]
  simp only [fp, f, freshParams, freshSchedule, hk, hr, hs, ha, hb, ite_true,
    and_self]

theorem freshSchedule_stepExp (X q k : ℕ) (hq : 1 ≤ q) :
    (freshSchedule X q).stepExp k = freshStepExp X (1/(64*(q:ℝ))) 1 true k := by
  obtain ⟨_,_,hg,_,hs,_,ha⟩ := freshSchedule_eq X q hq
  simp only [FreshSchedule.stepExp, freshStepExp, hg, hs, ha]

theorem freshSchedule_cellCount (X q k : ℕ) (hq : 1 ≤ q) :
    (freshSchedule X q).cellCount k = freshCellCount X (1/(64*(q:ℝ))) 1 true k := by
  simp only [FreshSchedule.cellCount, freshCellCount, ite_true,
    (freshSchedule_eq X q hq).1, freshSchedule_stepExp X q k hq]

theorem freshSchedule_copies (X q : ℕ) (hq : 1 ≤ q) :
    (freshSchedule X q).copies = freshEngineNumCopies X (1/(64*(q:ℝ))) 1 true := by
  obtain ⟨_,_,hg,_,hs,hB,_⟩ := freshSchedule_eq X q hq
  simp only [FreshSchedule.copies, freshEngineNumCopies, hg, hs, hB]

end WUP.GeneralTomography

