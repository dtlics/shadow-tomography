import WUP.PauliTomography.UniformRatSum
import WUP.PauliTomography.UniformRatioMachine
import WUP.PauliTomography.StructuralE4Pulse

/-! Exact feedback terms for the one- and two-turn protocols. The common
word budget covers all intermediate results of the actual three-word code. -/
namespace WUP.PauliTomography
open WUP.Foundations

namespace RatExpr

structure Valid (mem : ℕ → ℕ) (M b K : ℕ) (e : RatExpr) (q : RatPair) : Prop where
  rep : e.Rep mem q
  span : e.span ≤ M
  lit : e.literal < 2^b
  size : e.size ≤ K

variable {mem : ℕ → ℕ} {M b K L : ℕ} {x y : RatExpr} {q r : RatPair}

lemma Valid.mono (h : Valid mem M b K x q) (hl : K ≤ L) : Valid mem M b L x q :=
  ⟨h.rep, h.span, h.lit, h.size.trans hl⟩

lemma Valid.mul (hx : Valid mem M b K x q) (hy : Valid mem M b L y r) :
    Valid mem M b (2*(K+L)+7) (x.mul y) (q.mul r) :=
  ⟨hx.rep.mul hy.rep, (span_mul_le x y).trans (max_le hx.span hy.span),
    (literal_mul_le x y).trans_lt (max_lt hx.lit hy.lit),
    (size_mul_le x y).trans (by have := hx.size; have := hy.size; omega)⟩

lemma Valid.add (hx : Valid mem M b K x q) (hy : Valid mem M b L y r) :
    Valid mem M b (3*(K+L)+7) (x.add y) (q.add r) :=
  ⟨hx.rep.add hy.rep, (span_add_le x y).trans (max_le hx.span hy.span),
    (literal_add_le x y).trans_lt (max_lt hx.lit hy.lit),
    (size_add_le x y).trans (by have := hx.size; have := hy.size; omega)⟩

lemma Valid.divSafe (hx : Valid mem M b K x q) (hy : Valid mem M b L y r) (hb : 0 < b) :
    Valid mem M b (10*(K+L)+40) (x.divSafe y) (q.divSafe r) :=
  ⟨hx.rep.divSafe hy.rep, (span_divSafe_le x y).trans (max_le hx.span hy.span),
    (literal_divSafe_le x y).trans_lt (max_lt (Nat.one_lt_pow hb.ne' (by decide)) (max_lt hx.lit hy.lit)),
    (size_divSafe_le x y).trans (by have := hx.size; have := hy.size; omega)⟩

lemma Valid.neg (hx : Valid mem M b K x q) : Valid mem M b K x.neg q.neg :=
  ⟨hx.rep.neg, (span_neg_le x).trans hx.span, (literal_neg_le x).trans_lt hx.lit,
    (size_neg_le x).trans hx.size⟩

lemma Valid.sq (hx : Valid mem M b K x q) : Valid mem M b (4*K+7) x.sq q.sq :=
  ⟨hx.rep.sq, (span_sq_le x).trans hx.span, (literal_sq_le x).trans_lt hx.lit,
    (size_sq_le x).trans (by have := hx.size; omega)⟩

lemma valid_nat (n : ℕ) (hb : 0 < b) (hn : n < 2^b) :
    Valid mem M b 3 (ofNat (.const n)) (RatPair.ofNat n) := by
  have h1 : 1 < 2^b := Nat.one_lt_pow hb.ne' (by decide)
  refine ⟨rep_ofNat mem (.const n), Nat.zero_le _, ?_, le_rfl⟩
  simp only [literal, ofNat, ofInt, IntExpr.ofNat, IntExpr.literal, NatExpr.literal]
  omega

def dyadic (u : ℕ) : RatExpr := ⟨.ofNat (.const 1), .const (2^u)⟩

lemma valid_dyadic (u : ℕ) (hu : u < b) :
    Valid mem M b 3 (dyadic u) (RatPair.ofPow2Neg u) := by
  have h2 : 2^u < (2:ℕ)^b := Nat.pow_lt_pow_right (by decide) hu
  have h1 : 0 < (2:ℕ)^u := by positivity
  refine ⟨⟨by simp [dyadic, RatPair.ofPow2Neg, NatExpr.eval], rfl⟩, Nat.zero_le _, ?_, le_rfl⟩
  simp only [literal, dyadic, IntExpr.ofNat, IntExpr.literal, NatExpr.literal]
  omega

lemma valid_sum {m : ℕ} {f : Fin m → RatExpr} {z : Fin m → RatPair}
    (hb : 0 < b) (h : ∀ i, Valid mem M b K (f i) (z i)) :
    Valid mem M b (sumSize m K) (sumFin f) (RatPair.sumFin z) := by
  refine ⟨rep_sumFin (fun i => (h i).rep), sumFin_span _ (fun i => (h i).span), ?_,
    (sumFin_size f (fun i => (h i).size)).1⟩
  have h1 : 1 < 2^b := Nat.one_lt_pow hb.ne' (by decide)
  have hle := sumFin_literal (L := 2^b-1) f (by omega) (fun i => by have := (h i).lit; omega)
  omega

def width (M b K : ℕ) := 1 + M + b*K

theorem Valid.exec (h : Valid mem M b K x q) (hb : 0 < b)
    (hm : ∀ i < M, mem i < 2^b) (cs : ℕ → Bool)
    (s : SRamState (K+1) M (width M b K)) (hs : ∀ i < M, (s.readMemNat i).val = mem i) :
    Holds q s (execSRam (x.compile K M (width M b K)) cs s).1 := by
  refine compile_bounded x mem cs s (fun i hi => hs i (hi.trans_le h.span))
    h.size (by unfold width; omega) ?_ ?_ h.rep
  · have hw : M ≤ width M b K := by unfold width; omega
    exact h.span.trans_lt (hw.trans_lt Nat.lt_two_pow_self)
  · refine (peak_lt x hb h.lit (fun i hi => hm i (hi.trans_le h.span))).trans_le ?_
    exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left b h.size).trans (Nat.le_add_left _ _))

theorem Valid.resources (h : Valid mem M b K x q) :
    let A := x.compile K M (width M b K)
    sramMaxCoins A = 0 ∧
    sramWorstBitOps A ≤ K * (40*(M+width M b K+2)^2) ∧
    NatExpr.syntaxNodes A ≤ 7*K+2 :=
  cost_poly x _ _ _ h.size

end RatExpr

def pathPredExpr {L : ℕ} (j : Fin L) (c y : Fin j.val → RatExpr) : RatExpr :=
  RatExpr.sumFin fun k => (c k).mul (y k)

def pathPredSize (L C S : ℕ) := RatExpr.sumSize L (2*(C+S)+7)

theorem pathPredExpr_valid {r g M b C S : ℕ} {mem : ℕ → ℕ}
    (j : Fin (g*(256*r)+1)) {c y : Fin j.val → RatExpr}
    {Y : Fin (g*(256*r)+1) → RatPair} (hb : 0 < b)
    (hc : ∀ k, RatExpr.Valid mem M b C (c k)
      (pathCoeffRat r g j ⟨k.val, k.isLt.trans j.isLt⟩))
    (hy : ∀ k, RatExpr.Valid mem M b S (y k) (Y ⟨k.val, k.isLt.trans j.isLt⟩)) :
    RatExpr.Valid mem M b (pathPredSize (g*(256*r)) C S)
      (pathPredExpr j c y) (pathPredRat r g Y j) := by
  unfold pathPredExpr pathPredRat
  refine (RatExpr.valid_sum hb (fun k => (hc k).mul (hy k))).mono ?_
  unfold pathPredSize RatExpr.sumSize
  have hj : j.val ≤ g*(256*r) := Nat.le_of_lt_succ j.isLt
  gcongr

def uniformFieldExpr (u : ℕ) (c : RatExpr) : RatExpr :=
  (RatExpr.ofNat (.const 16)).mul ((RatExpr.dyadic u).sq.mul c)

theorem uniformFieldExpr_valid {M b S u : ℕ} {mem : ℕ → ℕ} {c : RatExpr} {q : RatPair}
    (hb : 5 ≤ b) (hu : u < b) (hc : RatExpr.Valid mem M b S c q) :
    RatExpr.Valid mem M b (4*S+103) (uniformFieldExpr u c) (fieldCoeffRat u q) := by
  have h16 : 16 < (2 : ℕ)^b := lt_of_lt_of_le (by decide : 16 < (2:ℕ)^5)
    (Nat.pow_le_pow_right (by decide) hb)
  exact ((RatExpr.valid_nat 16 (by omega) h16).mul ((RatExpr.valid_dyadic u hu).sq.mul hc)).mono
    (by omega)

def empiricalSize (S : ℕ) := 100*S + 700

def empiricalExpr {m : ℕ} (uExp : ℕ) (cHat : Fin m → RatExpr) (idx : Fin (6*m)) : RatExpr :=
  let p := finProdFinEquiv.symm idx
  let u := RatExpr.dyadic uExp
  match p.1 with
  | ⟨0, _⟩ => (((RatExpr.ofNat (.const 2)).mul u.sq).add
      ((RatExpr.ofNat (.const 16)).mul (u.sq.mul (cHat p.2).sq))).neg
  | ⟨1, _⟩ => ((RatExpr.ofNat (.const 2)).mul u.sq).neg
  | ⟨2, _⟩ => (RatExpr.ofNat (.const 8)).mul (u.sq.mul (cHat p.2))
  | ⟨3, _⟩ => (RatExpr.ofNat (.const 8)).mul (u.sq.mul (cHat p.2))
  | ⟨4, _⟩ => u.divSafe (RatExpr.ofNat (.const 4))
  | ⟨5, _⟩ => u.divSafe (RatExpr.ofNat (.const 4))


theorem empiricalExpr_valid {m M b S u : ℕ} {mem : ℕ → ℕ}
    {c : Fin m → RatExpr} {q : Fin m → RatPair} (hb : 5 ≤ b) (hu : u < b)
    (hc : ∀ i, RatExpr.Valid mem M b S (c i) (q i)) (idx : Fin (6*m)) :
    RatExpr.Valid mem M b (empiricalSize S) (empiricalExpr u c idx) (detPairTrainCoeff u q idx) := by
  have h16 : 16 < (2 : ℕ)^b := lt_of_lt_of_le (by decide : 16 < (2:ℕ)^5)
    (Nat.pow_le_pow_right (by decide) hb)
  have hn := fun k (hk : k ≤ 16) => RatExpr.valid_nat (M := M) (mem := mem) k (by omega) (hk.trans_lt h16)
  have hd := RatExpr.valid_dyadic (M := M) (mem := mem) u hu
  have h2 := (hn 2 (by decide)).mul hd.sq
  have h4 := hd.divSafe (hn 4 (by decide)) (by omega)
  unfold empiricalExpr detPairTrainCoeff empiricalSize
  generalize finProdFinEquiv.symm idx = p
  rcases p with ⟨k,i⟩
  have hlin := (hn 8 (by decide)).mul (hd.sq.mul (hc i))
  have hzero := (h2.add ((hn 16 le_rfl).mul (hd.sq.mul (hc i).sq))).neg
  fin_cases k
  · exact hzero.mono (by omega)
  · exact h2.neg.mono (by omega)
  · exact hlin.mono (by omega)
  · exact hlin.mono (by omega)
  · exact h4.mono (by omega)
  · exact h4.mono (by omega)

def verifConstantExpr {m : ℕ} (uExp : ℕ) (c : Fin m → RatExpr) : RatExpr :=
  let sq := (RatExpr.dyadic uExp).sq
  (((RatExpr.ofNat (.const (4*m))).mul sq).add
    ((RatExpr.ofNat (.const 16)).mul (sq.mul (RatExpr.sumFin fun i => (c i).sq)))).neg

theorem verifConstantExpr_valid {m M b S u : ℕ} {mem : ℕ → ℕ}
    {c : Fin m → RatExpr} {q : Fin m → RatPair} (hb : 5 ≤ b) (hu : u < b) (hm : 4*m < 2^b)
    (hc : ∀ i, RatExpr.Valid mem M b S (c i) (q i)) :
    RatExpr.Valid mem M b (12*RatExpr.sumSize m (4*S+7) + 469)
      (verifConstantExpr u c) (pairVerifC0Rat u q) := by
  have h16 : 16 < (2 : ℕ)^b := lt_of_lt_of_le (by decide : 16 < (2:ℕ)^5)
    (Nat.pow_le_pow_right (by decide) hb)
  have hd := (RatExpr.valid_dyadic (M := M) (mem := mem) u hu).sq
  have h1 := (RatExpr.valid_nat _ (by omega) hm).mul hd
  have h2 := (RatExpr.valid_nat 16 (by omega) h16).mul
    (hd.mul (RatExpr.valid_sum (by omega) fun i => (hc i).sq))
  exact (h1.add h2).neg.mono (by omega)

end WUP.PauliTomography
