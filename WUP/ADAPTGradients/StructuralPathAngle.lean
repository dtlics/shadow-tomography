import WUP.ADAPTGradients.StructuralPathAngleTrig
import WUP.ADAPTGradients.StructuralPathFixed
import WUP.ADAPTGradients.StructuralPathCount

/-! Supply the path tables from finite programs approximating the *unscaled*
real angles and radii. No zero test on a real angle or trigonometric value
is used. Slot one in the original three-slot bundle is unused. -/
namespace WUP.ADAPTGradients.PathAngle
open WUP.Foundations L1Oracle PathSource
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {M w : ℕ} (t : Terms M) (a : GradApproxOracleInput 0 0 w) (R p : ℕ)

structure Represents (t : Terms M) (θ r : Fin M → ℝ) : Prop where
  theta : ∀ p, 1 ≤ p → ∀ i, |(t.word p i 0:ℝ)/2^p - θ i| ≤ 1/(2:ℝ)^p
  radius : ∀ p i, |(t.word p i 2:ℝ)/2^p - r i| ≤ 1/(2:ℝ)^p

def prec (w p : ℕ) := p + (w+1) + 3

def num (i : Fin M) := t.word (prec w p) i 0 * (wordToNat a.T_w.num : ℤ)
def den := max 1 (2^(prec w p) * wordToNat a.T_w.den * R)

def scale (w R : ℕ) := w + Nat.clog 2 R + 110
def limit (w R p : ℕ) := 8 * (scale w R * (p+1)) ^ t.degree

theorem bounds (i : Fin M) :
    let L := limit t w R p
    (num t a p i).natAbs ≤ 2^L ∧ den a R p ≤ 2^L ∧ p + 100 ≤ L := by
  intro L
  let u := scale w R * (p+1)
  have hu : prec w p + Nat.clog 2 R + 100 ≤ u := by
    unfold u scale prec
    nlinarith
  have hh : 1 ≤ u := by omega
  have hd : t.widthDegree + 1 ≤ t.degree := by unfold Terms.degree; omega
  have hpow : u ≤ u^t.degree := by
    simpa only [pow_one] using Nat.pow_le_pow_right hh
      (show 1 ≤ t.degree by omega)
  have hw : width t.widthDegree (prec w p) ≤ 2*u^t.degree :=
    Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega : prec w p + 2 ≤ u) _).trans
      (Nat.pow_le_pow_right hh hd))
  have hz : (t.word (prec w p) i 0).natAbs ≤ 2 ^ width t.widthDegree (prec w p) := by
    unfold Terms.word signed

    split <;> simp [magnitude]
  have hl : L = 8*u^t.degree := rfl
  unfold prec at hu
  refine ⟨?_,?_,by omega⟩
  · rw [num, Int.natAbs_mul, Int.natAbs_natCast]
    refine (Nat.mul_le_mul hz (wordToNat_lt a.T_w.num).le).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · refine max_le (Nat.two_pow_pos _) ?_
    refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ (wordToNat_lt a.T_w.den).le)
      (Nat.le_pow_clog one_lt_two R)).trans ?_
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold prec; omega)

/-- A straight-line prefix on sign-magnitude words. Charge reads of T,R and
the angle, the sign copy, the shift and products forming num,den, and the
size and shift calculations for the Taylor program. As for PathCount.Word,
each operation including binary ceiling log costs 128(W+2)^2. -/
def prefixCost (L : ℕ) := 64 * (128*(L+2)^2)

def rowCost (i : Fin M) := prefixCost (limit t w R p) +
  sramWorstBitOps (sramFixedCosSinProg (num t a p i) (den a R p) p)

theorem row_bound (i : Fin M) : rowCost t a R p i ≤ 51000000 * (limit t w R p)^3 := by
  let L := limit t w R p
  obtain ⟨hn,hd,hp⟩ := bounds t a R p i
  have hc := (trig_run _ _ p L (le_max_left _ _) hn hd hp).2.1
  have hs : prefixCost L ≤ 1000000*L^3 := by
    have h : 100 ≤ L := (Nat.le_add_left _ p).trans hp
    calc
      _ ≤ 64*(128*(2*L)^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by omega) _))
      _ = 32768*L^2 := by ring
      _ ≤ _ := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by omega) (by decide))
  exact (Nat.add_le_add hs hc).trans (le_of_eq (by unfold L; ring))


def word (i : Fin M) (j : Fin 3) :=
  let z := fixedCosSin (num t a p i) (den a R p) p
  if j = 0 then z.1 else if j = 1 then z.2 else t.word p i 2

def inputBits (w R : ℕ) := 2*t.inputBits + 4*scale w R
def degree := t.degree*3
def length (w R : ℕ) := (2*t.length + M*(51000000*8^3)) * scale w R ^ degree t
def cost := t.cost (prec w p) + t.cost p + 4*scale w R + ∑ i, rowCost t a R p i

theorem cost_bound : cost t a R p ≤ inputBits t w R + length t w R * (p+1)^degree t := by
  let u := scale w R * (p+1)
  have hu : prec w p + 1 ≤ u := by unfold u scale prec; nlinarith
  have hg : ∀ k : ℕ, k + 1 ≤ u →
      t.cost k ≤ t.inputBits + t.length*u^degree t := by
    intro k hk
    refine (t.cost_bound k).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left hk _).trans (Nat.pow_le_pow_right (by omega) ?_))) _)
    unfold degree
    omega
  have hrow : ∑ i, rowCost t a R p i ≤ M*(51000000*8^3)*u^degree t := by
    refine (Finset.sum_le_sum fun i _ => row_bound t a R p i).trans ?_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,limit,degree,
      pow_mul,mul_pow,u]
    exact le_of_eq (by ring)
  refine (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (hg _ hu)
    (hg p (by unfold prec at hu; omega))) _) hrow).trans ?_
  unfold inputBits length u
  rw [mul_assoc _ (scale w R ^ degree t), ← mul_pow]
  exact le_of_eq (by ring)

def terms : TermsCore M :=
  ⟨word t a R,inputBits t w R,cost t a R,length t w R,degree t,cost_bound t a R⟩


variable {a R} {θ r : Fin M → ℝ}

theorem scaled_error (hv : a.Valid) (hR : 0 < R) (ht : Represents t θ r)
    (p : ℕ) (i : Fin M) :
    |(num t a p i:ℝ)/(den a R p:ℝ) - a.T/(R:ℝ)*θ i| ≤ 1/8 * (1/(2:ℝ)^p) := by
  have hd : 0 < wordToNat a.T_w.den := hv.T_den_pos
  have ht0 : a.T ≤ (2:ℝ)^(w+1) := by
    unfold GradApproxOracleInput.T ratWordToReal
    rw [PathCount.num_eq hv.T_num_pos]
    exact (div_le_self (by positivity) (by exact_mod_cast
      (show 1 ≤ wordToNat a.T_w.den from hd))).trans
        (by exact_mod_cast (wordToNat_lt a.T_w.num).le)
  have hb : a.T/(R:ℝ) ≤ (2:ℝ)^(w+1) :=
    (div_le_self hv.T_pos.le (by exact_mod_cast (show 1 ≤ R from hR))).trans ht0
  have hp : 0 < a.T/(R:ℝ) := div_pos hv.T_pos (by positivity)
  have he : (num t a p i:ℝ)/(den a R p:ℝ) =
      a.T/(R:ℝ)*((t.word (prec w p) i 0:ℝ)/2^(prec w p)) := by
    unfold GradApproxOracleInput.T ratWordToReal num den
    rw [PathCount.num_eq hv.T_num_pos, max_eq_right
      (show 1 ≤ 2 ^ prec w p * wordToNat a.T_w.den * R from by
        exact Nat.succ_le_of_lt (by positivity))]
    push_cast
    field_simp
  rw [he, ← mul_sub, abs_mul, abs_of_pos hp]
  refine (mul_le_mul hb (ht.theta (prec w p) (by unfold prec; omega) i) (abs_nonneg _) (by positivity)).trans ?_
  unfold prec
  rw [pow_add,pow_add]
  exact le_of_eq (by field_simp; ring)

theorem represents (hv : a.Valid) (hR : 0 < R) (ht : Represents t θ r) :
    PathSource.Represents (terms t a R) θ r (a.T/(R:ℝ)) := by
  have he := fun p i => trig_error _ _ p (le_max_left _ _) _ (scaled_error t hv hR ht p i)
  exact ⟨fun p i => (he p i).1, fun p i => (he p i).2, ht.radius⟩




section Execution
open PathCount
variable (a : GradApproxOracleInput 0 0 w) (R p : ℕ)

def numWord (i : Fin M) :=
  (read (magnitude t.widthDegree t.clockDegree (prec w p) (t.code i 0))).times
    (read (wordToNat a.T_w.num))

def denWord := (((shift (prec w p)).times (read (wordToNat a.T_w.den))).times (read R)).pos

def signedNum (i : Fin M) : ℤ :=
  if ((run t.widthDegree t.clockDegree (prec w p) (t.code i 0)).regs 2).val = 0
    then (numWord t a p i).val else -((numWord t a p i).val : ℤ)

lemma signedNum_eq (i : Fin M) : signedNum t a p i = num t a p i := by
  unfold signedNum num Terms.word signed
  split <;> simp [numWord,Word.times,PathCount.read]

lemma prefix_cost (i : Fin M) :
    let L := limit t w R p
    (numWord t a p i).cost + (denWord a R p).cost + 128*(L+2)^2 ≤ prefixCost L := by
  intro L
  let u := scale w R * (p+1)
  have hu : prec w p + Nat.clog 2 R + 100 ≤ u := by
    unfold u scale prec
    nlinarith
  have hh : 1 ≤ u := by omega
  have hd : t.widthDegree + 1 ≤ t.degree := by unfold Terms.degree; omega
  have hpow : u ≤ u^t.degree := by
    simpa only [pow_one] using Nat.pow_le_pow_right hh (show 1 ≤ t.degree by omega)
  have hw : width t.widthDegree (prec w p) ≤ 2*u^t.degree :=
    Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega : prec w p + 2 ≤ u) _).trans
      (Nat.pow_le_pow_right hh hd))
  have hm : Nat.clog 2 (magnitude t.widthDegree t.clockDegree (prec w p) (t.code i 0)) ≤
      width t.widthDegree (prec w p) :=
    Nat.clog_le_of_le_pow ((run t.widthDegree t.clockDegree (prec w p) (t.code i 0)).regs 1).isLt.le
  have hn : Nat.clog 2 (wordToNat a.T_w.num) ≤ w+1 :=
    Nat.clog_le_of_le_pow (wordToNat_lt _).le
  have hd' : Nat.clog 2 (wordToNat a.T_w.den) ≤ w+1 :=
    Nat.clog_le_of_le_pow (wordToNat_lt _).le
  have hl : L = 8*u^t.degree := rfl
  have hp : w + 1 ≤ prec w p := by unfold prec; omega
  have h1 : (numWord t a p i).width ≤ L := by
    simp only [numWord, Word.times, PathCount.read]
    omega
  have h2 : (denWord a R p).width ≤ L := by
    simp only [denWord,Word.times, Word.pos, shift,PathCount.read]
    omega
  have hh' : ∀ x : Word, x.width ≤ L → x.cost ≤ x.size * (128*(L+2)^2) :=
    fun x hx => Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.add_le_add_right hx _) _))
  refine (Nat.add_le_add_right (Nat.add_le_add (hh' _ h1) (hh' _ h2)) _).trans ?_
  change 3 * (128*(L+2)^2) + 6 * (128*(L+2)^2) + 128*(L+2)^2 ≤ 64 * (128*(L+2)^2)
  omega

/-- The actual two output coordinates and the prefix-plus-Taylor tariff in
the path source, with a separate word operation for the sign. -/
theorem execute (i : Fin M) :
    let m := signedNum t a p i
    let d := (denWord a R p).val
    let B := cosSinWorkBits m d p
    let prog := sramFixedCosSinProg m d p
    let st := sramFinalState prog (fun _ => false) (blank B)
    sramMaxCoins prog = 0 ∧
    (numWord t a p i).cost + (denWord a R p).cost + 128*(limit t w R p+2)^2 +
      sramWorstBitOps prog ≤ rowCost t a R p i ∧
    ∃ env : Fin 8 → ℤ, SRamEncodesFPEnv (B := B) (S_fp := 8) st.mem env ∧
      (env 2,env 3) = ((terms t a R).word p i 0,(terms t a R).word p i 1) ∧ st.coinIdx = 0 := by
  rw [signedNum_eq]
  obtain ⟨hn,hd,hp⟩ := bounds t a R p i
  have h := trig_run _ _ p _ (le_max_left _ _) hn hd hp
  exact ⟨h.1,Nat.add_le_add_right (prefix_cost t a R p i) _,h.2.2⟩
end Execution

end WUP.ADAPTGradients.PathAngle


