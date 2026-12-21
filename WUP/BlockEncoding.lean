import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import WUP.Foundations

/-!
# Block Encodings, Clean Simulation, Empirical Phase Tests & Interval Stage (`WUP.BlockEncoding`)

Independent Appendix H core of *What Uncertainty Protects*:

1. **Lemma H.6 (`lem:reusable-product`)**: Counter-guarded product of `m` zero blocks on `a`
   shared auxiliary qubits using a `⌈log_2(m+1)⌉`-bit non-wrapping failure counter, together with
   the coherent superposition-length (controlled-select) version and exact gate/auxiliary bounds
   `O(m(a + log(2m)))` and `O(a + log(2m))`.
2. **Oblivious Amplitude Amplification (`oblivious_aa_cubic_block`) & Lemma H.7 (`lem:clean-sim`)**:
   Exact cubic block identity `zeroBlock (-W R W† R W) = 3B - 4 B B† B` (block error `≤ 5 * 2^(-m) ≤ 8 * 2^(-m)`),
   exact truncated Taylor LCU block encoding via Lemma H.6 + Householder state preparation + zero
   padding, and clean-workspace Hamiltonian simulation of `e^{-i t A}` to vector error `≤ ξ`
   even with an arbitrary entangled reference system.
3. **Fejér-`c` Phase Tail (`convolution_window_phase_tail`), Grouped Commuting Powers
   (`grouped_commuting_powers`, `eq:grouped-powers`), and Lemma H.1 (`lem:projective-phase`)**:
   Sinha convolution-window phase estimation with off-peak tail `c * 16^(1 - c) ≤ 1/(2X)` via
   geometric sum + Parseval, exact coupling of dyadic output `z_i` to the spectral law of the
   `K`-copy average `bar O_i` within `1/(2√K)` except probability `1/X`, exact indexed block
   encoding of compiled effects `E_i, I - E_i` (unconditional), and compiled Clifford+T gate
   complexity `Õ(K n + √K M S)` parameterized by `SolovayKitaevSpec`.
4. **Lemma H.2 (`lem:interval-stage`)**:
   - Part (1): Commitment alarm `Φ_L ≥ 15/16` whenever a covered mean is lost.
   - Part (2): Moving-cutoff contraction `Φ_{k+1} ≤ Φ_k / (2q) + #{i : |hat h_i - b_i| ≥ 7/32} + 2M/X`
     (with explicit width hypothesis `0 < w ∧ w ≤ 2`), proved faithfully via coupling to the ideal
     `K`-copy average `Y`, prefix martingale `A_j = E[Y | x_1..x_j]` stopped at first `A_j ≥ Δ/2`,
     and conditional Hoeffding tail `β = q^(-11)`.
-/

noncomputable section

namespace WUP.BlockEncoding

open BigOperators Matrix Finset
open WUP.Foundations
open scoped ComplexOrder Kronecker RealInnerProductSpace

/-- Powers of two are always nonzero, providing `Fintype (ZMod (2 ^ k))` cleanly everywhere. -/
instance instNeZeroTwoPow (k : ℕ) : NeZero (2 ^ k) :=
  ⟨pow_ne_zero k (by norm_num)⟩

set_option synthInstance.maxSize 512

/-! ## Section 1: Lemma H.6 (`lem:reusable-product`) — Counter-Guarded Reusable Products -/

section ReusableProduct

/-- Number of counter bits `⌈log_2(m + 1)⌉` for a product of `m` zero blocks. -/
def counterBits (m : ℕ) : ℕ := Nat.clog 2 (m + 1)

lemma lt_two_pow_counterBits (m : ℕ) : m < 2 ^ counterBits m := by
  have h : m + 1 ≤ 2 ^ counterBits m := Nat.le_pow_clog one_lt_two (m + 1)
  omega

lemma clog_two_le_two_mul_paperLog (N : ℕ) :
    (Nat.clog 2 N : ℝ) ≤ 2 * paperLog (N : ℝ) := by
  cases hc : Nat.clog 2 N with
  | zero =>
      have hlog : 1 ≤ paperLog (N : ℝ) := paperLog_ge_one _
      simp only [Nat.cast_zero]
      linarith
  | succ k =>
      have hlt : 2 ^ k < N := by
        have h1 : k < Nat.clog 2 N := by omega
        exact (Nat.lt_clog_iff_pow_lt one_lt_two).mp h1
      have hreal : ((2 : ℝ) ^ k) ≤ (N : ℝ) := by exact_mod_cast hlt.le
      have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hlog_le : (k : ℝ) ≤ Real.logb 2 (N : ℝ) := by
        have hk_eq : (k : ℝ) = Real.logb 2 ((2 : ℝ) ^ k) := by
          rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
        rw [hk_eq]
        exact Real.logb_le_logb_of_le one_lt_two h2pow_pos hreal
      have hpl1 : Real.logb 2 (N : ℝ) ≤ paperLog (N : ℝ) := logb_two_le_paperLog _
      have hpl2 : 1 ≤ paperLog (N : ℝ) := paperLog_ge_one _
      push_cast
      linarith

lemma counterBits_le_two_mul_paperLog (m : ℕ) :
    (counterBits m : ℝ) ≤ 2 * paperLog (2 * (m : ℝ)) := by
  unfold counterBits
  by_cases hm : m = 0
  · subst hm
    have hlog : 1 ≤ paperLog 0 := paperLog_ge_one 0
    simp only [zero_add, Nat.clog_one_right, Nat.cast_zero, mul_zero]
    linarith
  · have hle : Nat.clog 2 (m + 1) ≤ Nat.clog 2 (2 * m) :=
      Nat.clog_mono_right 2 (by omega)
    calc (Nat.clog 2 (m + 1) : ℝ) ≤ (Nat.clog 2 (2 * m) : ℝ) := by exact_mod_cast hle
      _ ≤ 2 * paperLog ((2 * m : ℕ) : ℝ) := clog_two_le_two_mul_paperLog (2 * m)
      _ = 2 * paperLog (2 * (m : ℝ)) := by push_cast; rfl

/-- Ordered finite matrix product `M_{t-1} * ⋯ * M_1 * M_0` (identity for `t = 0`). -/
def matFinProd {d : Type} [Fintype d] [DecidableEq d] :
    (t : ℕ) → (Fin t → Matrix d d ℂ) → Matrix d d ℂ
  | 0, _ => 1
  | t + 1, M => M (Fin.last t) * matFinProd t (fun i => M i.castSucc)

lemma matFinProd_const {d : Type} [Fintype d] [DecidableEq d] (A : Matrix d d ℂ) :
    ∀ t : ℕ, matFinProd t (fun _ => A) = A ^ t
  | 0 => rfl
  | t + 1 => by
      simp only [matFinProd, matFinProd_const A t, pow_succ']

/-- Lift a unitary `U` on `A × d` to `(C × A) × d` acting as the identity on counter `C`. -/
def liftSharedU {C A d : Type} [DecidableEq C]
    (U : Matrix (A × d) (A × d) ℂ) : Matrix ((C × A) × d) ((C × A) × d) ℂ :=
  Matrix.of fun p q => if p.1.1 = q.1.1 then U (p.1.2, p.2) (q.1.2, q.2) else 0

lemma liftSharedU_unitary {C A d : Type} [Fintype C] [DecidableEq C]
    [Fintype A] [DecidableEq A] [Fintype d] [DecidableEq d]
    {U : Matrix (A × d) (A × d) ℂ} (hU : U ∈ Matrix.unitaryGroup (A × d) ℂ) :
    liftSharedU (C := C) U ∈ Matrix.unitaryGroup ((C × A) × d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change liftSharedU (C := C) U * (liftSharedU (C := C) U)ᴴ = 1
  have h1 : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hU
  ext ⟨⟨c₁, a₁⟩, x₁⟩ ⟨⟨c₂, a₂⟩, x₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, liftSharedU, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
  by_cases hc : c₁ = c₂
  · subst hc
    rw [Finset.sum_eq_single c₁]
    · simp only [↓reduceIte, true_and]
      have h1ij := congrFun₂ h1 (a₁, x₁) (a₂, x₂)
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
        Matrix.one_apply, Prod.mk.injEq] using h1ij
    · intro c _ hne
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun x _ => ?_
      simp [Ne.symm hne]
    · simp
  · simp only [hc, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun a _ =>
      Finset.sum_eq_zero fun x _ => ?_
    by_cases h1c : c₁ = c
    · have h2c : c₂ ≠ c := fun h => hc (h1c.trans h.symm)
      simp [h1c, h2c]
    · simp [h1c]

/-- Failure-counter increment unitary on `(ZMod (2^k) × A) × d`:
    maps `|c, a, x⟩ ↦ |c + (if a = 0 then 0 else 1), a, x⟩`. -/
def failCounterInc (k : ℕ) {A d : Type} [DecidableEq A] [Zero A] [DecidableEq d] :
    Matrix ((ZMod (2 ^ k) × A) × d) ((ZMod (2 ^ k) × A) × d) ℂ :=
  Matrix.of fun p q =>
    if p.1.2 = q.1.2 ∧ p.2 = q.2 ∧ p.1.1 = (if q.1.2 = 0 then q.1.1 else q.1.1 + 1) then 1 else 0

lemma failCounterInc_unitary (k : ℕ) {A d : Type} [Fintype A] [DecidableEq A] [Zero A]
    [Fintype d] [DecidableEq d] :
    failCounterInc k (A := A) (d := d) ∈ Matrix.unitaryGroup ((ZMod (2 ^ k) × A) × d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change failCounterInc k (A := A) (d := d) * (failCounterInc k (A := A) (d := d))ᴴ = 1
  ext ⟨⟨c₁, a₁⟩, x₁⟩ ⟨⟨c₂, a₂⟩, x₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, failCounterInc, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
  let c₀ : ZMod (2 ^ k) := if a₁ = 0 then c₁ else c₁ - 1
  have huniq : ∀ (c : ZMod (2 ^ k)),
      (c₁ = if a₁ = 0 then c else c + 1) ↔ c = c₀ := by
    intro c
    by_cases ha : a₁ = 0
    · simp [c₀, ha, eq_comm]
    · simp only [c₀, ha, ↓reduceIte]
      constructor
      · intro h; rw [h, add_sub_cancel_right]
      · intro h; rw [h, sub_add_cancel]
  rw [Finset.sum_eq_single c₀]
  · rw [Finset.sum_eq_single a₁]
    · rw [Finset.sum_eq_single x₁]
      · have hc1 : c₁ = if a₁ = 0 then c₀ else c₀ + 1 := (huniq c₀).mpr rfl
        simp only [true_and, hc1, ↓reduceIte, one_mul]
        rw [← hc1]
        by_cases hax : a₂ = a₁ ∧ x₂ = x₁
        · rcases hax with ⟨rfl, rfl⟩
          by_cases hcc : c₁ = c₂
          · subst hcc; simp
          · simp [hcc, Ne.symm hcc]
        · have h1 : ¬ (a₂ = a₁ ∧ x₂ = x₁ ∧ c₂ = c₁) := fun h => hax ⟨h.1, h.2.1⟩
          have h2 : ¬ ((c₁ = c₂ ∧ a₁ = a₂) ∧ x₁ = x₂) := fun h => hax ⟨h.1.2.symm, h.2.symm⟩
          simp [h1, h2]
      · intro x _ hx; simp [Ne.symm hx]
      · simp
    · intro a _ ha
      refine Finset.sum_eq_zero fun x _ => ?_
      simp [Ne.symm ha]
    · simp
  · intro c _ hc
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun x _ => ?_
    by_cases ha : a₁ = a
    · subst ha
      have hne : c₁ ≠ if a₁ = 0 then c else c + 1 := fun h => hc ((huniq c).mp h)
      simp [hne]
    · simp [ha]
  · simp

lemma failCounterInc_mul_apply (k : ℕ) {A d : Type} [Fintype A] [DecidableEq A] [Zero A]
    [Fintype d] [DecidableEq d]
    (M : Matrix ((ZMod (2 ^ k) × A) × d) ((ZMod (2 ^ k) × A) × d) ℂ)
    (c : ZMod (2 ^ k)) (a : A) (y : d) (q : (ZMod (2 ^ k) × A) × d) :
    (failCounterInc k (A := A) (d := d) * M) ((c, a), y) q =
      if a = 0 then M ((c, 0), y) q else M ((c - 1, a), y) q := by
  simp only [Matrix.mul_apply, failCounterInc, Matrix.of_apply, Fintype.sum_prod_type]
  let c₀ : ZMod (2 ^ k) := if a = 0 then c else c - 1
  have huniq : ∀ (c' : ZMod (2 ^ k)),
      (c = if a = 0 then c' else c' + 1) ↔ c' = c₀ := by
    intro c'
    by_cases ha : a = 0
    · simp [c₀, ha, eq_comm]
    · simp only [c₀, ha, ↓reduceIte]
      constructor
      · intro h; rw [h, add_sub_cancel_right]
      · intro h; rw [h, sub_add_cancel]
  rw [Finset.sum_eq_single c₀]
  · rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single y]
      · have hc0 : c = if a = 0 then c₀ else c₀ + 1 := (huniq c₀).mpr rfl
        simp only [true_and, hc0, ↓reduceIte, one_mul]
        by_cases ha : a = 0
        · subst ha; simp [c₀]
        · simp [c₀, ha]
      · intro z _ hz; simp [Ne.symm hz]
      · simp
    · intro a' _ ha'
      refine Finset.sum_eq_zero fun z _ => ?_
      simp [Ne.symm ha']
    · simp
  · intro c' _ hc'
    refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun z _ => ?_
    by_cases ha : a = a'
    · subst ha
      have hne : c ≠ if a = 0 then c' else c' + 1 := fun h => hc' ((huniq c').mp h)
      simp [hne]
    · simp [ha]
  · simp

/-- One counter-guarded step: apply `U` on shared ancilla `A` + data `d`, then increment
    the `k`-bit failure counter whenever `A ≠ 0`. -/
def reusableStep (k : ℕ) {A d : Type} [Fintype A] [DecidableEq A] [Zero A]
    [Fintype d] [DecidableEq d]
    (U : Matrix (A × d) (A × d) ℂ) :
    Matrix ((ZMod (2 ^ k) × A) × d) ((ZMod (2 ^ k) × A) × d) ℂ :=
  failCounterInc k (A := A) (d := d) * liftSharedU (C := ZMod (2 ^ k)) U

lemma reusableStep_unitary (k : ℕ) {A d : Type} [Fintype A] [DecidableEq A] [Zero A]
    [Fintype d] [DecidableEq d]
    {U : Matrix (A × d) (A × d) ℂ} (hU : U ∈ Matrix.unitaryGroup (A × d) ℂ) :
    reusableStep k U ∈ Matrix.unitaryGroup ((ZMod (2 ^ k) × A) × d) ℂ :=
  Submonoid.mul_mem _ (failCounterInc_unitary k) (liftSharedU_unitary hU)

/-- Prefix of `t` counter-guarded steps on a `k`-bit counter. -/
def reusableProdAux (k : ℕ) {A d : Type} [Fintype A] [DecidableEq A] [Zero A]
    [Fintype d] [DecidableEq d] :
    (t : ℕ) → (Fin t → Matrix (A × d) (A × d) ℂ) →
    Matrix ((ZMod (2 ^ k) × A) × d) ((ZMod (2 ^ k) × A) × d) ℂ
  | 0, _ => 1
  | t + 1, U => reusableStep k (U (Fin.last t)) * reusableProdAux k t (fun i => U i.castSucc)

lemma reusableProdAux_congr (k : ℕ) {A d : Type} [Fintype A] [DecidableEq A] [Zero A]
    [Fintype d] [DecidableEq d] {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    (f₁ : Fin n₁ → Matrix (A × d) (A × d) ℂ) (f₂ : Fin n₂ → Matrix (A × d) (A × d) ℂ)
    (hfg : ∀ (i : Fin n₁) (j : Fin n₂), i.val = j.val → f₁ i = f₂ j) :
    reusableProdAux k n₁ f₁ = reusableProdAux k n₂ f₂ := by
  subst hn
  congr 1
  funext i
  exact hfg i i rfl

lemma reusableProdAux_unitary (k : ℕ) {A d : Type} [Fintype A] [DecidableEq A] [Zero A]
    [Fintype d] [DecidableEq d] :
    ∀ (t : ℕ) (U : Fin t → Matrix (A × d) (A × d) ℂ),
      (∀ i, U i ∈ Matrix.unitaryGroup (A × d) ℂ) →
      reusableProdAux k t U ∈ Matrix.unitaryGroup ((ZMod (2 ^ k) × A) × d) ℂ
  | 0, _, _ => Submonoid.one_mem _
  | t + 1, U, hU =>
      Submonoid.mul_mem _
        (reusableStep_unitary k (hU (Fin.last t)))
        (reusableProdAux_unitary k t (fun i => U i.castSucc) (fun i => hU i.castSucc))

private lemma zmod_sub_one_val {N : ℕ} [NeZero N] (hN : 2 ≤ N) (c : ZMod N) :
    (c - 1).val = if c.val = 0 then N - 1 else c.val - 1 := by
  have h1 : (1 : ZMod N).val = 1 := ZMod.val_one'' (by omega)
  have h1ne : (1 : ZMod N) ≠ 0 := by
    intro h0
    have := congrArg ZMod.val h0
    rw [h1, ZMod.val_zero] at this
    omega
  by_cases hc : c.val = 0
  · have hc0 : c = 0 := (ZMod.val_eq_zero c).mp hc
    subst hc0
    simp only [zero_sub, ZMod.val_zero, ↓reduceIte]
    rw [ZMod.neg_val]
    simp [h1ne, h1]
  · have hc_pos : 1 ≤ c.val := by omega
    have hc_lt : c.val < N := c.val_lt
    simp only [hc, ↓reduceIte]
    have hcast : c - 1 = ((c.val - 1 : ℕ) : ZMod N) := by
      have hnat : ((c.val : ℕ) : ZMod N) = ((c.val - 1 : ℕ) : ZMod N) + (1 : ZMod N) := by
        have hadd : (c.val - 1) + 1 = c.val := Nat.sub_add_cancel hc_pos
        have := congrArg (fun n : ℕ => (n : ZMod N)) hadd
        simpa [Nat.cast_add, Nat.cast_one] using this.symm
      calc c - 1 = ((c.val : ℕ) : ZMod N) - 1 := by rw [ZMod.natCast_zmod_val]
        _ = ((c.val - 1 : ℕ) : ZMod N) + 1 - 1 := by rw [hnat]
        _ = ((c.val - 1 : ℕ) : ZMod N) := add_sub_cancel_right _ _
    rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

/-- Core three-part non-wrapping invariant for `reusableProdAux k t U` whenever `t < 2 ^ k`:
    (1) no amplitude reaches counter value `> t`;
    (2) counter `0` cannot coincide with a nonzero shared ancilla `a ≠ 0`;
    (3) the `(0, 0)` block is the exact product `matFinProd t (fun i => zeroBlock (U i))`. -/
lemma reusableProdAux_invariant (k : ℕ) {A d : Type} [Fintype A] [DecidableEq A] [Zero A]
    [Fintype d] [DecidableEq d] :
    ∀ (t : ℕ) (_ht : t < 2 ^ k) (U : Fin t → Matrix (A × d) (A × d) ℂ),
      (∀ (c : ZMod (2 ^ k)), t < c.val → ∀ (a : A) (y x : d),
        reusableProdAux k t U ((c, a), y) ((0, 0), x) = 0) ∧
      (∀ (a : A), a ≠ 0 → ∀ (y x : d),
        reusableProdAux k t U ((0, a), y) ((0, 0), x) = 0) ∧
      zeroBlock (reusableProdAux k t U) = matFinProd t (fun i => zeroBlock (U i))
  | 0, _, U => by
      refine ⟨?_, ?_, ?_⟩
      · intro c hc a y x
        have hne : c ≠ 0 := by intro h0; subst h0; simp at hc
        simp [reusableProdAux, hne]
      · intro a ha y x
        simp [reusableProdAux, ha]
      · simp [reusableProdAux, matFinProd]
  | t + 1, ht, U => by
      have hN2 : 2 ≤ 2 ^ k := by omega
      have ht' : t < 2 ^ k := by omega
      obtain ⟨ih_gt, ih_zero, ih_block⟩ :=
        reusableProdAux_invariant k t ht' (fun i => U i.castSucc)
      set Ulast := U (Fin.last t)
      set Wprev := reusableProdAux k t (fun i => U i.castSucc)
      have hM : ∀ (c' : ZMod (2 ^ k)) (a : A) (y x : d),
          (liftSharedU (C := ZMod (2 ^ k)) Ulast * Wprev) ((c', a), y) ((0, 0), x) =
            ∑ a'' : A, ∑ z : d, Ulast (a, y) (a'', z) * Wprev ((c', a''), z) ((0, 0), x) := by
        intro c' a y x
        simp only [Matrix.mul_apply, liftSharedU, Matrix.of_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single c']
        · simp
        · intro c'' _ hc''
          refine Finset.sum_eq_zero fun a'' _ => Finset.sum_eq_zero fun z _ => ?_
          simp [Ne.symm hc'']
        · simp
      have hstep_eq : reusableProdAux k (t + 1) U =
          failCounterInc k (A := A) (d := d) * (liftSharedU (C := ZMod (2 ^ k)) Ulast * Wprev) := by
        simp only [reusableProdAux, reusableStep, Ulast, Wprev, Matrix.mul_assoc]
      refine ⟨?_, ?_, ?_⟩
      · intro c hc a y x
        rw [hstep_eq, failCounterInc_mul_apply]
        by_cases ha : a = 0
        · subst ha
          simp only [↓reduceIte, hM]
          refine Finset.sum_eq_zero fun a'' _ => Finset.sum_eq_zero fun z _ => ?_
          rw [ih_gt c (by omega) a'' z x, mul_zero]
        · simp only [ha, ↓reduceIte, hM]
          have hc_pos : c.val ≠ 0 := by omega
          have hsub : t < (c - 1).val := by
            rw [zmod_sub_one_val hN2 c]
            simp only [hc_pos, ↓reduceIte]
            omega
          refine Finset.sum_eq_zero fun a'' _ => Finset.sum_eq_zero fun z _ => ?_
          rw [ih_gt (c - 1) hsub a'' z x, mul_zero]
      · intro a ha y x
        rw [hstep_eq, failCounterInc_mul_apply]
        simp only [ha, ↓reduceIte, hM]
        have hwrap : t < ((0 : ZMod (2 ^ k)) - 1).val := by
          rw [zmod_sub_one_val hN2 0]
          simp only [ZMod.val_zero, ↓reduceIte]
          omega
        refine Finset.sum_eq_zero fun a'' _ => Finset.sum_eq_zero fun z _ => ?_
        rw [ih_gt (0 - 1) hwrap a'' z x, mul_zero]
      · ext y x
        change reusableProdAux k (t + 1) U ((0, 0), y) ((0, 0), x) =
          (zeroBlock Ulast * matFinProd t (fun i => zeroBlock (U i.castSucc))) y x
        rw [hstep_eq, failCounterInc_mul_apply]
        simp only [↓reduceIte, hM]
        rw [Finset.sum_eq_single (0 : A)]
        · rw [← ih_block]
          simp [Matrix.mul_apply, zeroBlock_apply, Wprev]
          rfl
        · intro a'' _ ha''
          refine Finset.sum_eq_zero fun z _ => ?_
          rw [ih_zero a'' ha'' z x, mul_zero]
        · simp

/-- The counter-guarded reusable-product unitary encoding `matFinProd m (zeroBlock ∘ U)`
    using shared ancillas `A` and `counterBits m = ⌈log_2(m+1)⌉` counter bits. -/
def reusableProdUnitary {m : ℕ} {A d : Type} [Fintype A] [DecidableEq A] [Zero A]
    [Fintype d] [DecidableEq d]
    (U : Fin m → Matrix (A × d) (A × d) ℂ) :
    Matrix ((ZMod (2 ^ counterBits m) × A) × d) ((ZMod (2 ^ counterBits m) × A) × d) ℂ :=
  reusableProdAux (counterBits m) m U

theorem reusableProdUnitary_unitary {m : ℕ} {A d : Type} [Fintype A] [DecidableEq A] [Zero A]
    [Fintype d] [DecidableEq d]
    {U : Fin m → Matrix (A × d) (A × d) ℂ}
    (hU : ∀ i, U i ∈ Matrix.unitaryGroup (A × d) ℂ) :
    reusableProdUnitary U ∈ Matrix.unitaryGroup ((ZMod (2 ^ counterBits m) × A) × d) ℂ :=
  reusableProdAux_unitary (counterBits m) m U hU

theorem reusableProdUnitary_zeroBlock {m : ℕ} {A d : Type} [Fintype A] [DecidableEq A] [Zero A]
    [Fintype d] [DecidableEq d]
    (U : Fin m → Matrix (A × d) (A × d) ℂ) :
    zeroBlock (reusableProdUnitary U) = matFinProd m (fun i => zeroBlock (U i)) :=
  (reusableProdAux_invariant (counterBits m) m (lt_two_pow_counterBits m) U).2.2

/-- Controlled-length step `j` for superposition-length reusable products:
    on length branch `l : Fin (m + 1)`, applies `reusableStep k (U j)` iff `j < l`. -/
def ctrlReusableStep (k m : ℕ) {A d : Type} [Fintype A] [DecidableEq A] [Zero A]
    [Fintype d] [DecidableEq d]
    (j : ℕ) (U : Matrix (A × d) (A × d) ℂ) :
    Matrix ((Fin (m + 1) × (ZMod (2 ^ k) × A)) × d)
           ((Fin (m + 1) × (ZMod (2 ^ k) × A)) × d) ℂ :=
  Matrix.of fun p q =>
    if p.1.1 = q.1.1 then
      if j < p.1.1.val then reusableStep k U (p.1.2, p.2) (q.1.2, q.2)
      else if p.1.2 = q.1.2 ∧ p.2 = q.2 then 1 else 0
    else 0

/-- Coherent superposition-length reusable product unitary on
    `(Fin (m + 1) × (ZMod (2 ^ counterBits m) × A)) × d`:
    for each length `l : Fin (m + 1)`, block `l` equals the `l`-step counter-guarded product
    `reusableProdAux (counterBits m) l.val (U |_{< l})`. -/
def ctrlReusableProdUnitary {m : ℕ} {A d : Type} [Fintype A] [DecidableEq A] [Zero A]
    [Fintype d] [DecidableEq d]
    (U : Fin m → Matrix (A × d) (A × d) ℂ) :
    Matrix ((Fin (m + 1) × (ZMod (2 ^ counterBits m) × A)) × d)
           ((Fin (m + 1) × (ZMod (2 ^ counterBits m) × A)) × d) ℂ :=
  Matrix.of fun p q =>
    if p.1.1 = q.1.1 then
      reusableProdAux (counterBits m) p.1.1.val
        (fun i => U ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ p.1.1.isLt)⟩)
        (p.1.2, p.2) (q.1.2, q.2)
    else 0

/-- Product of `t` controlled steps on a `k`-bit counter. -/
def ctrlReusableProdPrefix (k m : ℕ) {A d : Type} [Fintype A] [DecidableEq A] [Zero A]
    [Fintype d] [DecidableEq d] :
    (t : ℕ) → (Fin t → Matrix (A × d) (A × d) ℂ) →
    Matrix ((Fin (m + 1) × (ZMod (2 ^ k) × A)) × d)
           ((Fin (m + 1) × (ZMod (2 ^ k) × A)) × d) ℂ
  | 0, _ => 1
  | t + 1, U =>
      ctrlReusableStep k m t (U (Fin.last t)) *
        ctrlReusableProdPrefix k m t (fun i => U i.castSucc)

lemma ctrlReusableProdPrefix_eq_blockDiag (k m : ℕ) {A d : Type} [Fintype A] [DecidableEq A]
    [Zero A] [Fintype d] [DecidableEq d] :
    ∀ (t : ℕ) (U : Fin t → Matrix (A × d) (A × d) ℂ)
      (p q : (Fin (m + 1) × (ZMod (2 ^ k) × A)) × d),
      ctrlReusableProdPrefix k m t U p q =
        if p.1.1 = q.1.1 then
          reusableProdAux k (min t p.1.1.val)
            (fun i => U ⟨i.val, lt_of_lt_of_le i.isLt (Nat.min_le_left t p.1.1.val)⟩)
            (p.1.2, p.2) (q.1.2, q.2)
        else 0
  | 0, U, ⟨⟨l₁, w₁⟩, x₁⟩, ⟨⟨l₂, w₂⟩, x₂⟩ => by
      by_cases hl : l₁ = l₂
      · subst hl
        have hzero :
            reusableProdAux k (min 0 l₁.val)
              (fun i => U ⟨i.val, lt_of_lt_of_le i.isLt (Nat.min_le_left 0 l₁.val)⟩) = 1 := by
          have := reusableProdAux_congr k (Nat.zero_min l₁.val)
            (fun i => U ⟨i.val, lt_of_lt_of_le i.isLt (Nat.min_le_left 0 l₁.val)⟩)
            U (fun i j _ => Fin.elim0 j)
          exact this
        simp [ctrlReusableProdPrefix, Matrix.one_apply, hzero]
      · simp [ctrlReusableProdPrefix, hl]
  | t + 1, U, ⟨⟨l₁, w₁⟩, x₁⟩, ⟨⟨l₂, w₂⟩, x₂⟩ => by
      have hih := ctrlReusableProdPrefix_eq_blockDiag k m t (fun i => U i.castSucc)
      change (ctrlReusableStep k m t (U (Fin.last t)) *
        ctrlReusableProdPrefix k m t (fun i => U i.castSucc))
          ((l₁, w₁), x₁) ((l₂, w₂), x₂) = _
      simp only [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single l₁]
      · by_cases hl : l₁ = l₂
        · subst hl
          simp only [↓reduceIte]
          by_cases htl : t < l₁.val
          · have hmin1 : min (t + 1) l₁.val = t + 1 := Nat.min_eq_left (by omega)
            have hmin0 : min t l₁.val = t := Nat.min_eq_left (by omega)
            have hrew :
                reusableProdAux k (min (t + 1) l₁.val)
                  (fun i => U ⟨i.val, lt_of_lt_of_le i.isLt (Nat.min_le_left (t + 1) l₁.val)⟩) =
                reusableStep k (U (Fin.last t)) *
                  reusableProdAux k t (fun i => U i.castSucc) :=
              reusableProdAux_congr k hmin1 _ U (fun i j hij => by congr 1; exact Fin.ext hij)
            rw [hrew, Matrix.mul_apply]
            simp only [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ =>
              Finset.sum_congr rfl fun z _ => ?_
            rw [hih]
            simp only [ctrlReusableStep, Matrix.of_apply, ↓reduceIte, htl]
            congr 1
            have hprev :
                reusableProdAux k (min t l₁.val)
                  (fun i => U (⟨i.val, lt_of_lt_of_le i.isLt (Nat.min_le_left t l₁.val)⟩ : Fin t).castSucc) =
                reusableProdAux k t (fun i => U i.castSucc) :=
              reusableProdAux_congr k hmin0 _ (fun i => U i.castSucc)
                (fun i j hij => by congr 1; exact Fin.ext hij)
            rw [hprev]
          · have hmin1 : min (t + 1) l₁.val = l₁.val := Nat.min_eq_right (by omega)
            have hmin0 : min t l₁.val = l₁.val := Nat.min_eq_right (by omega)
            rw [Finset.sum_eq_single w₁.1]
            · rw [Finset.sum_eq_single w₁.2]
              · rw [Finset.sum_eq_single x₁]
                · rw [hih]
                  have hsame :
                      reusableProdAux k (min t l₁.val)
                        (fun i => U (⟨i.val, lt_of_lt_of_le i.isLt (Nat.min_le_left t l₁.val)⟩ : Fin t).castSucc) =
                      reusableProdAux k (min (t + 1) l₁.val)
                        (fun i => U ⟨i.val, lt_of_lt_of_le i.isLt (Nat.min_le_left (t + 1) l₁.val)⟩) :=
                    reusableProdAux_congr k (by omega) _ _
                      (fun i j hij => by congr 1; exact Fin.ext hij)
                  rw [hsame]
                  simp [ctrlReusableStep, htl]
                · intro z _ hz
                  simp [ctrlReusableStep, htl, Ne.symm hz]
                · simp
              · intro a _ ha
                refine Finset.sum_eq_zero fun z _ => ?_
                simp [ctrlReusableStep, htl, Prod.ext_iff, Ne.symm ha]
              · simp
            · intro c _ hc
              refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun z _ => ?_
              simp [ctrlReusableStep, htl, Prod.ext_iff, Ne.symm hc]
            · simp
        · simp only [hl, ↓reduceIte]
          refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun a _ =>
            Finset.sum_eq_zero fun z _ => ?_
          rw [hih]
          simp [hl]
      · intro l _ hl
        refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun a _ =>
          Finset.sum_eq_zero fun z _ => ?_
        simp [ctrlReusableStep, Ne.symm hl]
      · simp

/-- `ctrlReusableProdUnitary` is implemented by exactly `m` controlled calls to `U`. -/
theorem ctrlReusableProdUnitary_eq_prefix {m : ℕ} {A d : Type} [Fintype A] [DecidableEq A]
    [Zero A] [Fintype d] [DecidableEq d]
    (U : Fin m → Matrix (A × d) (A × d) ℂ) :
    ctrlReusableProdUnitary U = ctrlReusableProdPrefix (counterBits m) m m U := by
  ext p q
  rw [ctrlReusableProdPrefix_eq_blockDiag]
  simp only [ctrlReusableProdUnitary, Matrix.of_apply]
  by_cases hl : p.1.1 = q.1.1
  · simp only [hl, ↓reduceIte]
    have hmin : min m p.1.1.val = p.1.1.val := Nat.min_eq_right (Nat.le_of_lt_succ p.1.1.isLt)
    exact congrFun₂ (reusableProdAux_congr (counterBits m) hmin.symm _ _
      (fun i j hij => by congr 1; exact Fin.ext hij)) _ _
  · simp [hl]

theorem ctrlReusableProdUnitary_unitary {m : ℕ} {A d : Type} [Fintype A] [DecidableEq A] [Zero A]
    [Fintype d] [DecidableEq d]
    {U : Fin m → Matrix (A × d) (A × d) ℂ}
    (hU : ∀ i, U i ∈ Matrix.unitaryGroup (A × d) ℂ) :
    ctrlReusableProdUnitary U ∈
      Matrix.unitaryGroup ((Fin (m + 1) × (ZMod (2 ^ counterBits m) × A)) × d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change ctrlReusableProdUnitary U * (ctrlReusableProdUnitary U)ᴴ = 1
  ext ⟨⟨l₁, w₁⟩, x₁⟩ ⟨⟨l₂, w₂⟩, x₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ctrlReusableProdUnitary,
    Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
  by_cases hl : l₁ = l₂
  · subst hl
    rw [Finset.sum_eq_single l₁]
    · simp only [↓reduceIte, true_and]
      have hbl := reusableProdAux_unitary (counterBits m) l₁.val
        (fun i => U ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ l₁.isLt)⟩)
        (fun i => hU _)
      have h1 : _ * _ = (1 : Matrix ((ZMod (2 ^ counterBits m) × A) × d) _ ℂ) :=
        (Matrix.mem_unitaryGroup_iff).mp hbl
      have hij := congrFun₂ h1 (w₁, x₁) (w₂, x₂)
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
        Matrix.one_apply, Prod.mk.injEq] using hij
    · intro l _ hne
      refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun a _ =>
        Finset.sum_eq_zero fun z _ => ?_
      simp [Ne.symm hne]
    · simp
  · simp only [hl, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun c _ =>
      Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun z _ => ?_
    by_cases h1l : l₁ = l
    · have h2l : l₂ ≠ l := fun h => hl (h1l.trans h.symm)
      simp [h1l, h2l]
    · simp [h1l]

theorem ctrlReusableProdUnitary_branch_zeroBlock {m : ℕ} {A d : Type} [Fintype A] [DecidableEq A]
    [Zero A] [Fintype d] [DecidableEq d]
    (U : Fin m → Matrix (A × d) (A × d) ℂ) (l : Fin (m + 1)) (y x : d) :
    ctrlReusableProdUnitary U ((l, (0, 0)), y) ((l, (0, 0)), x) =
      matFinProd l.val
        (fun i => zeroBlock (U ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ l.isLt)⟩)) y x := by
  simp only [ctrlReusableProdUnitary, Matrix.of_apply, ↓reduceIte]
  have hlt : l.val < 2 ^ counterBits m :=
    lt_of_le_of_lt (Nat.le_of_lt_succ l.isLt) (lt_two_pow_counterBits m)
  have hinv := (reusableProdAux_invariant (counterBits m) l.val hlt
    (fun i => U ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ l.isLt)⟩)).2.2
  exact congrFun₂ hinv y x

theorem ctrlReusableProdUnitary_const_branch_zeroBlock {m : ℕ} {A d : Type} [Fintype A]
    [DecidableEq A] [Zero A] [Fintype d] [DecidableEq d]
    (U : Matrix (A × d) (A × d) ℂ) (l : Fin (m + 1)) (y x : d) :
    ctrlReusableProdUnitary (m := m) (fun _ => U) ((l, (0, 0)), y) ((l, (0, 0)), x) =
      ((zeroBlock U) ^ l.val) y x := by
  rw [ctrlReusableProdUnitary_branch_zeroBlock, matFinProd_const]

/-- Explicit elementary reversible circuit gates (`X`, `CNOT`, `Toffoli`) on `N` qubits. -/
inductive RevGate (N : ℕ) : Type
  | not (t : Fin N) : RevGate N
  | cnot (c t : Fin N) (h : c ≠ t) : RevGate N
  | toffoli (c₁ c₂ t : Fin N) (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t) : RevGate N

/-- Action of a single `RevGate` on an `N`-qubit computational basis state `QubitVec N`. -/
def RevGate.apply {N : ℕ} : RevGate N → QubitVec N → QubitVec N
  | .not t, x => Function.update x t (1 - x t)
  | .cnot c t _, x => if x c = 1 then Function.update x t (1 - x t) else x
  | .toffoli c₁ c₂ t _ _, x => if x c₁ = 1 ∧ x c₂ = 1 then Function.update x t (1 - x t) else x

lemma RevGate.apply_involutive {N : ℕ} (g : RevGate N) : Function.Involutive g.apply := by
  intro x
  cases g with
  | not t =>
      funext i
      by_cases hi : i = t
      · subst hi; simp [RevGate.apply]
      · simp [RevGate.apply, hi]
  | cnot c t h =>
      by_cases hc : x c = 1
      · have hc' : Function.update x t (1 - x t) c = 1 := by
          simp [Function.update_of_ne h, hc]
        funext i
        by_cases hi : i = t
        · subst hi; simp [RevGate.apply, hc, hc']
        · simp [RevGate.apply, hc, hc', hi]
      · simp [RevGate.apply, hc]
  | toffoli c₁ c₂ t h₁ h₂ =>
      by_cases hc : x c₁ = 1 ∧ x c₂ = 1
      · have hc' : Function.update x t (1 - x t) c₁ = 1 ∧
            Function.update x t (1 - x t) c₂ = 1 := by
          simp [Function.update_of_ne h₁, Function.update_of_ne h₂, hc.1, hc.2]
        funext i
        by_cases hi : i = t
        · subst hi; simp [RevGate.apply, hc, hc']
        · simp [RevGate.apply, hc, hc', hi]
      · simp [RevGate.apply, hc]

/-- Action of a list of reversible gates (applied left-to-right). -/
def revCircuitApply {N : ℕ} : List (RevGate N) → QubitVec N → QubitVec N
  | [], x => x
  | g :: gs, x => revCircuitApply gs (g.apply x)

/-- Permutation induced by a reversible circuit on `QubitVec N`. -/
def revCircuitPerm {N : ℕ} : List (RevGate N) → Equiv.Perm (QubitVec N)
  | [] => Equiv.refl _
  | g :: gs =>
      (Equiv.ofBijective g.apply g.apply_involutive.bijective).trans (revCircuitPerm gs)

lemma revCircuitPerm_apply {N : ℕ} (gs : List (RevGate N)) (x : QubitVec N) :
    revCircuitPerm gs x = revCircuitApply gs x := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
      simp only [revCircuitPerm, revCircuitApply, Equiv.trans_apply]
      exact ih (g.apply x)

/-- Unitary permutation matrix realized by a list of reversible `X`/`CNOT`/`Toffoli` gates. -/
def revCircuitMat {N : ℕ} (gs : List (RevGate N)) : Matrix (QubitVec N) (QubitVec N) ℂ :=
  Matrix.of fun y x => if y = revCircuitPerm gs x then 1 else 0

lemma revCircuitMat_unitary {N : ℕ} (gs : List (RevGate N)) :
    revCircuitMat gs ∈ Matrix.unitaryGroup (QubitVec N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change revCircuitMat gs * (revCircuitMat gs)ᴴ = 1
  ext y₁ y₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, revCircuitMat, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single ((revCircuitPerm gs).symm y₁)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul]
    by_cases h : y₁ = y₂
    · subst h; simp
    · have h2 : y₂ ≠ y₁ := Ne.symm h
      simp [h, h2]
  · intro x _ hx
    have hne : y₁ ≠ revCircuitPerm gs x := fun h => hx ((Equiv.symm_apply_eq _).mpr h).symm
    simp [hne]
  · simp

/-- Explicit gate and auxiliary-qubit counts for the counter-guarded reusable product
    of `m` zero blocks on `a` shared auxiliaries (`lem:reusable-product`). -/
structure ReusableProdResources (a m : ℕ) where
  /-- Calls to each input unitary (1 per unitary, `m` total). -/
  callsTotal : ℕ
  /-- Elementary reversible gates (zero-tests on `a` qubits + `counterBits m`-bit increments). -/
  otherGates : ℕ
  /-- Total auxiliary qubits (`a` shared + `counterBits m` counter). -/
  auxQubits : ℕ

/-- Concrete resource tally of the counter-guarded reusable product construction. -/
def reusableProdResources (a m : ℕ) : ReusableProdResources a m :=
  { callsTotal := m
    otherGates := m * (4 * a + 6 * counterBits m + 2)
    auxQubits := a + counterBits m }

open scoped Matrix.Norms.L2Operator in
/-- **Lemma H.6 (`lem:reusable-product`):**
    A product of `m` zero blocks `zeroBlock (U i)` sharing `a` auxiliary qubits (`QubitVec a`)
    is exactly block-encoded by the counter-guarded unitary `reusableProdUnitary U` (with
    `counterBits m = ⌈log_2(m+1)⌉` counter bits) and admits the coherent superposition-length
    version `ctrlReusableProdUnitary U` (realized by `m` controlled steps via
    `ctrlReusableProdUnitary_eq_prefix`), using 1 call to each unitary (`m` total), at most
    `14 * m * (a + log(2m))` other gates, and at most `2 * (a + log(2m))` auxiliary qubits. -/
theorem lem_reusable_product {a m : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (U : Fin m → Matrix (QubitVec a × d) (QubitVec a × d) ℂ)
    (hU : ∀ i, U i ∈ Matrix.unitaryGroup (QubitVec a × d) ℂ) :
    IsBlockEncoding (reusableProdUnitary U) (matFinProd m (fun i => zeroBlock (U i))) 1 0 ∧
    (ctrlReusableProdUnitary U ∈
      Matrix.unitaryGroup ((Fin (m + 1) × (ZMod (2 ^ counterBits m) × QubitVec a)) × d) ℂ ∧
      ∀ (l : Fin (m + 1)) (y x : d),
        ctrlReusableProdUnitary U ((l, (0, 0)), y) ((l, (0, 0)), x) =
          matFinProd l.val
            (fun i => zeroBlock (U ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ l.isLt)⟩)) y x) ∧
    (let res := reusableProdResources a m;
      res.callsTotal = m ∧
      (res.otherGates : ℝ) ≤ 14 * (m : ℝ) * ((a : ℝ) + paperLog (2 * (m : ℝ))) ∧
      (res.auxQubits : ℝ) ≤ 2 * ((a : ℝ) + paperLog (2 * (m : ℝ)))) := by
  refine ⟨?_, ⟨ctrlReusableProdUnitary_unitary hU, ctrlReusableProdUnitary_branch_zeroBlock U⟩, ?_⟩
  · refine ⟨reusableProdUnitary_unitary hU, ?_⟩
    rw [reusableProdUnitary_zeroBlock, Complex.ofReal_one, one_smul, sub_self, norm_zero]
  · dsimp only [reusableProdResources]
    have hcb := counterBits_le_two_mul_paperLog m
    have hpl : 1 ≤ paperLog (2 * (m : ℝ)) := paperLog_ge_one _
    refine ⟨rfl, ?_, ?_⟩
    · push_cast
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hinner : 4 * (a : ℝ) + 6 * (counterBits m : ℝ) + 2 ≤
          14 * ((a : ℝ) + paperLog (2 * (m : ℝ))) := by
        linarith
      nlinarith
    · push_cast
      linarith

end ReusableProduct

/-! ## Section 2: Oblivious Amplitude Amplification & Lemma H.7 (`lem:clean-sim`) -/

section CleanSimulation

/-- Clean-workspace projector `Π_0 = |0_w⟩⟨0_w| ⊗ I_d` on `w × d`. -/
def zeroProj {w d : Type} [DecidableEq w] [Zero w] [DecidableEq d] :
    Matrix (w × d) (w × d) ℂ :=
  Matrix.of fun p q => if p = q ∧ p.1 = 0 then 1 else 0

/-- Clean-workspace reflection `R = I - 2 Π_0` flipping the phase on `|0_w⟩`. -/
def cleanReflect {w d : Type} [DecidableEq w] [Zero w] [DecidableEq d] :
    Matrix (w × d) (w × d) ℂ :=
  Matrix.of fun p q => if p = q then (if p.1 = 0 then -1 else 1) else 0

lemma cleanReflect_eq_sub_two_zeroProj {w d : Type} [DecidableEq w] [Zero w] [DecidableEq d] :
    (cleanReflect : Matrix (w × d) (w × d) ℂ) = 1 - (2 : ℂ) • zeroProj := by
  ext ⟨b₁, x₁⟩ ⟨b₂, x₂⟩
  simp only [cleanReflect, zeroProj, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul]
  by_cases hp : b₁ = b₂ ∧ x₁ = x₂
  · rcases hp with ⟨rfl, rfl⟩
    by_cases hb : b₁ = 0
    · simp [hb]; norm_num
    · simp [hb]
  · have hp' : (b₁, x₁) ≠ (b₂, x₂) := fun h => hp ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    simp [hp']

lemma cleanReflect_unitary {w d : Type} [Fintype w] [DecidableEq w] [Zero w]
    [Fintype d] [DecidableEq d] :
    (cleanReflect : Matrix (w × d) (w × d) ℂ) ∈ Matrix.unitaryGroup (w × d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change (cleanReflect : Matrix (w × d) (w × d) ℂ) * cleanReflectᴴ = 1
  ext p q
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, cleanReflect, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single p]
  · by_cases hpq : p = q
    · subst hpq
      by_cases hb : p.1 = 0 <;> simp [hb]
    · have hqp : q ≠ p := Ne.symm hpq
      simp [hpq, hqp]
  · intro r _ hr; simp [Ne.symm hr]
  · simp

lemma zeroBlock_add {w d : Type} [Zero w] (A B : Matrix (w × d) (w × d) ℂ) :
    zeroBlock (A + B) = zeroBlock A + zeroBlock B := by ext i j; rfl

lemma zeroBlock_sub {w d : Type} [Zero w] (A B : Matrix (w × d) (w × d) ℂ) :
    zeroBlock (A - B) = zeroBlock A - zeroBlock B := by ext i j; rfl

lemma zeroBlock_smul {w d : Type} [Zero w] (c : ℂ) (A : Matrix (w × d) (w × d) ℂ) :
    zeroBlock (c • A) = c • zeroBlock A := by ext i j; rfl

lemma zeroBlock_zeroProj_mul {w d : Type} [Fintype w] [DecidableEq w] [Zero w]
    [Fintype d] [DecidableEq d] (A : Matrix (w × d) (w × d) ℂ) :
    zeroBlock (zeroProj * A) = zeroBlock A := by
  ext i j
  simp only [zeroBlock_apply, Matrix.mul_apply, zeroProj, Matrix.of_apply]
  rw [Finset.sum_eq_single ((0 : w), i)]
  · simp
  · intro r _ hr; simp [Ne.symm hr]
  · simp

lemma zeroBlock_mul_zeroProj {w d : Type} [Fintype w] [DecidableEq w] [Zero w]
    [Fintype d] [DecidableEq d] (A : Matrix (w × d) (w × d) ℂ) :
    zeroBlock (A * zeroProj) = zeroBlock A := by
  ext i j
  simp only [zeroBlock_apply, Matrix.mul_apply, zeroProj, Matrix.of_apply]
  rw [Finset.sum_eq_single ((0 : w), j)]
  · simp
  · intro r _ hr; simp [hr]
  · simp

lemma zeroBlock_mul_zeroProj_mul {w d : Type} [Fintype w] [DecidableEq w] [Zero w]
    [Fintype d] [DecidableEq d] (A B : Matrix (w × d) (w × d) ℂ) :
    zeroBlock (A * zeroProj * B) = zeroBlock A * zeroBlock B := by
  ext i j
  simp only [zeroBlock_apply, Matrix.mul_apply, zeroProj, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (0 : w)]
  · refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [Finset.sum_eq_single (0 : w)]
    · rw [Finset.sum_eq_single k]
      · simp
      · intro k' _ hk'; simp [Prod.ext_iff, hk']
      · simp
    · intro b _ hb
      refine Finset.sum_eq_zero fun k' _ => ?_
      simp [Prod.ext_iff, hb]
    · simp
  · intro b _ hb
    refine Finset.sum_eq_zero fun k _ => ?_
    have h0 : ∑ b' : w, ∑ k' : d,
        A (0, i) (b', k') * (if (b', k') = (b, k) ∧ b' = 0 then (1 : ℂ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun k' _ => ?_
      by_cases hbb : b' = 0
      · have hne : (b', k') ≠ (b, k) := by intro h; exact hb ((congrArg Prod.fst h).symm.trans hbb)
        simp [hne]
      · simp [hbb]
    rw [h0, zero_mul]
  · simp

/-- Exact algebraic zero-block identity for 1-step oblivious amplitude amplification:
    `zeroBlock (-W * R * W† * R * W) = 3 B - 4 B B† B` where `B = zeroBlock W`. -/
theorem oblivious_aa_zeroBlock_eq {w d : Type} [Fintype w] [DecidableEq w] [Zero w]
    [Fintype d] [DecidableEq d]
    {W : Matrix (w × d) (w × d) ℂ} (hW : W ∈ Matrix.unitaryGroup (w × d) ℂ) :
    let R : Matrix (w × d) (w × d) ℂ := cleanReflect
    let B : Matrix d d ℂ := zeroBlock W
    zeroBlock (-W * R * Wᴴ * R * W) = (3 : ℂ) • B - (4 : ℂ) • (B * Bᴴ * B) := by
  intro R B
  have hWW : W * Wᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hW
  have hW'W : Wᴴ * W = 1 := (Matrix.mem_unitaryGroup_iff').mp hW
  have hR : R = 1 - (2 : ℂ) • zeroProj := cleanReflect_eq_sub_two_zeroProj
  have hexpand : -W * R * Wᴴ * R * W =
      -W + (2 : ℂ) • (zeroProj * W) + (2 : ℂ) • (W * zeroProj) -
        (4 : ℂ) • (W * zeroProj * (Wᴴ * zeroProj * W)) := by
    have hmid : W * R * Wᴴ = 1 - (2 : ℂ) • (W * zeroProj * Wᴴ) := by
      rw [hR, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hWW,
        Matrix.mul_smul, Matrix.smul_mul]
    have hprod : W * R * Wᴴ * R * W =
        W - (2 : ℂ) • (zeroProj * W) - (2 : ℂ) • (W * zeroProj) +
          (4 : ℂ) • (W * zeroProj * (Wᴴ * zeroProj * W)) := by
      rw [hmid, hR]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      have hWW' : W * (zeroProj * (Wᴴ * W)) = W * zeroProj := by
        rw [hW'W, Matrix.mul_one]
      rw [hWW']
      ext p q
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hneg : -W * R * Wᴴ * R * W = -(W * R * Wᴴ * R * W) := by
      simp only [Matrix.neg_mul]
    rw [hneg, hprod]
    abel
  rw [hexpand, zeroBlock_sub, zeroBlock_add, zeroBlock_add, zeroBlock_neg,
    zeroBlock_smul, zeroBlock_smul, zeroBlock_smul, zeroBlock_zeroProj_mul,
    zeroBlock_mul_zeroProj, zeroBlock_mul_zeroProj_mul, zeroBlock_mul_zeroProj_mul,
    zeroBlock_conjTranspose]
  change -B + (2 : ℂ) • B + (2 : ℂ) • B - (4 : ℂ) • (B * (Bᴴ * B)) =
    (3 : ℂ) • B - (4 : ℂ) • (B * Bᴴ * B)
  rw [Matrix.mul_assoc]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

open scoped Matrix.Norms.L2Operator in
/-- **Oblivious Amplitude Amplification cubic block theorem (`app_general_circuits.tex` L55–58):**
    For any unitary `W` with `B = zeroBlock W`, the reflection circuit `-W R W† R W` is unitary,
    has exact zero block `3 B - 4 B B† B`, obeys the contraction perturbation bound `≤ 10 * δ`
    whenever `‖B - U / 2‖ ≤ δ` (for unitary `U`), and in particular at `δ = 2^(-m-1)` achieves
    block error `≤ 5 * 2^(-m) ≤ 8 * 2^(-m)`. -/
theorem oblivious_aa_cubic_block {w d : Type} [Fintype w] [DecidableEq w] [Zero w]
    [Fintype d] [DecidableEq d]
    {W : Matrix (w × d) (w × d) ℂ} (hW : W ∈ Matrix.unitaryGroup (w × d) ℂ)
    {U : Matrix d d ℂ} (hU : U ∈ Matrix.unitaryGroup d ℂ) :
    let R : Matrix (w × d) (w × d) ℂ := cleanReflect
    let B : Matrix d d ℂ := zeroBlock W
    (-W * R * Wᴴ * R * W) ∈ Matrix.unitaryGroup (w × d) ℂ ∧
    zeroBlock (-W * R * Wᴴ * R * W) = (3 : ℂ) • B - (4 : ℂ) • (B * Bᴴ * B) ∧
    (∀ δ : ℝ, ‖B - (1 / 2 : ℂ) • U‖ ≤ δ →
      ‖zeroBlock (-W * R * Wᴴ * R * W) - U‖ ≤ 10 * δ) ∧
    (∀ m : ℕ, ‖B - (1 / 2 : ℂ) • U‖ ≤ (2 : ℝ) ^ (-(m : ℤ) - 1) →
      ‖zeroBlock (-W * R * Wᴴ * R * W) - U‖ ≤ 5 * (2 : ℝ) ^ (-(m : ℤ)) ∧
      5 * (2 : ℝ) ^ (-(m : ℤ)) ≤ 8 * (2 : ℝ) ^ (-(m : ℤ))) := by
  intro R B
  have hR_u : R ∈ Matrix.unitaryGroup (w × d) ℂ := cleanReflect_unitary
  have hW'_u : Wᴴ ∈ Matrix.unitaryGroup (w × d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change Wᴴ * (Wᴴ)ᴴ = 1
    rw [Matrix.conjTranspose_conjTranspose]
    exact (Matrix.mem_unitaryGroup_iff').mp hW
  have hnegW_u : -W ∈ Matrix.unitaryGroup (w × d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change (-W) * (-W)ᴴ = 1
    rw [Matrix.conjTranspose_neg, neg_mul_neg]
    exact (Matrix.mem_unitaryGroup_iff).mp hW
  have hOAA_u : -W * R * Wᴴ * R * W ∈ Matrix.unitaryGroup (w × d) ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _
      (Submonoid.mul_mem _ hnegW_u hR_u) hW'_u) hR_u) hW
  have hzb : zeroBlock (-W * R * Wᴴ * R * W) = (3 : ℂ) • B - (4 : ℂ) • (B * Bᴴ * B) :=
    oblivious_aa_zeroBlock_eq hW
  have h10 : ∀ δ : ℝ, ‖B - (1 / 2 : ℂ) • U‖ ≤ δ →
      ‖zeroBlock (-W * R * Wᴴ * R * W) - U‖ ≤ 10 * δ := by
    intro δ hδ
    rw [hzb]
    set V : Matrix d d ℂ := (1 / 2 : ℂ) • U
    have hUU : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hU
    have hU_eq : U = (3 : ℂ) • V - (4 : ℂ) • (V * Vᴴ * V) := by
      have hVVV : V * Vᴴ * V = (1 / 8 : ℂ) • U := by
        simp only [V, Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
          Matrix.mul_assoc]
        have h12 : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
        rw [h12, ← Matrix.mul_assoc U Uᴴ U, hUU, Matrix.one_mul]
        congr 1; norm_num
      rw [hVVV]
      simp only [V, smul_smul]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hdiff : (3 : ℂ) • B - (4 : ℂ) • (B * Bᴴ * B) - U =
        (3 : ℂ) • (B - V) - (4 : ℂ) • ((B - V) * Bᴴ * B) -
        (4 : ℂ) • (V * (B - V)ᴴ * B) - (4 : ℂ) • (V * Vᴴ * (B - V)) := by
      conv_lhs => rw [hU_eq]
      have hcub : B * Bᴴ * B - V * Vᴴ * V =
          (B - V) * Bᴴ * B + V * (B - V)ᴴ * B + V * Vᴴ * (B - V) := by
        simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
        abel
      have hrew : (3 : ℂ) • B - (4 : ℂ) • (B * Bᴴ * B) -
            ((3 : ℂ) • V - (4 : ℂ) • (V * Vᴴ * V)) =
          (3 : ℂ) • (B - V) - (4 : ℂ) • (B * Bᴴ * B - V * Vᴴ * V) := by
        simp only [smul_sub]
        abel
      rw [hrew, hcub]
      simp only [smul_add]
      abel
    have hB_norm : ‖B‖ ≤ 1 := zeroBlock_norm_le_one hW
    have hB'_norm : ‖Bᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hB_norm
    have hV_norm : ‖V‖ ≤ 1 / 2 := by
      have hUn : ‖U‖ ≤ 1 := unitary_l2_opNorm_le_one hU
      have hnorm : ‖V‖ = (1 / 2 : ℝ) * ‖U‖ := by
        simp only [V, norm_smul, norm_div, norm_one, Complex.norm_ofNat]
      rw [hnorm]; linarith
    have hV'_norm : ‖Vᴴ‖ ≤ 1 / 2 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hV_norm
    have hE' : ‖(B - V)ᴴ‖ ≤ δ := by rw [Matrix.l2_opNorm_conjTranspose]; exact hδ
    have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
    have ht1 : ‖(3 : ℂ) • (B - V)‖ ≤ 3 * δ := by
      rw [norm_smul, Complex.norm_ofNat]; linarith
    have ht2 : ‖(4 : ℂ) • ((B - V) * Bᴴ * B)‖ ≤ 4 * δ := by
      rw [norm_smul, Complex.norm_ofNat]
      have h1 : ‖(B - V) * Bᴴ * B‖ ≤ ‖B - V‖ * ‖Bᴴ‖ * ‖B‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      have h2 : ‖B - V‖ * ‖Bᴴ‖ * ‖B‖ ≤ δ * 1 * 1 := by gcongr
      linarith
    have ht3 : ‖(4 : ℂ) • (V * (B - V)ᴴ * B)‖ ≤ 2 * δ := by
      rw [norm_smul, Complex.norm_ofNat]
      have h1 : ‖V * (B - V)ᴴ * B‖ ≤ ‖V‖ * ‖(B - V)ᴴ‖ * ‖B‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      have h2 : ‖V‖ * ‖(B - V)ᴴ‖ * ‖B‖ ≤ (1 / 2) * δ * 1 := by gcongr
      linarith
    have ht4 : ‖(4 : ℂ) • (V * Vᴴ * (B - V))‖ ≤ δ := by
      rw [norm_smul, Complex.norm_ofNat]
      have h1 : ‖V * Vᴴ * (B - V)‖ ≤ ‖V‖ * ‖Vᴴ‖ * ‖B - V‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      have h2 : ‖V‖ * ‖Vᴴ‖ * ‖B - V‖ ≤ (1 / 2) * (1 / 2) * δ := by gcongr
      linarith
    rw [hdiff]
    have htri : ‖(3 : ℂ) • (B - V) - (4 : ℂ) • ((B - V) * Bᴴ * B) -
          (4 : ℂ) • (V * (B - V)ᴴ * B) - (4 : ℂ) • (V * Vᴴ * (B - V))‖ ≤
        ‖(3 : ℂ) • (B - V)‖ + ‖(4 : ℂ) • ((B - V) * Bᴴ * B)‖ +
        ‖(4 : ℂ) • (V * (B - V)ᴴ * B)‖ + ‖(4 : ℂ) • (V * Vᴴ * (B - V))‖ := by
      have h1 := norm_sub_le ((3 : ℂ) • (B - V) - (4 : ℂ) • ((B - V) * Bᴴ * B) -
        (4 : ℂ) • (V * (B - V)ᴴ * B)) ((4 : ℂ) • (V * Vᴴ * (B - V)))
      have h2 := norm_sub_le ((3 : ℂ) • (B - V) - (4 : ℂ) • ((B - V) * Bᴴ * B))
        ((4 : ℂ) • (V * (B - V)ᴴ * B))
      have h3 := norm_sub_le ((3 : ℂ) • (B - V)) ((4 : ℂ) • ((B - V) * Bᴴ * B))
      linarith
    linarith
  refine ⟨hOAA_u, hzb, h10, ?_⟩
  intro m hm
  have h1 := h10 ((2 : ℝ) ^ (-(m : ℤ) - 1)) hm
  have hpow : (2 : ℝ) ^ (-(m : ℤ) - 1) = (2 : ℝ) ^ (-(m : ℤ)) / 2 := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (-(m : ℤ)) := by positivity
  rw [hpow] at h1
  constructor <;> linarith

/-- Explicit Householder unitary `P` on `Fin (N + 1)` preparing any real unit vector `v`
    in its `0`-th column (`P k 0 = v k` and `Pᴴ 0 k = v k`). -/
def householderPrep {N : ℕ} (v : Fin (N + 1) → ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  if v 0 = 1 then 1
  else
    let u : Fin (N + 1) → ℝ := fun k => (if k = 0 then 1 else 0) - v k
    Matrix.of fun i j =>
      (if i = j then (1 : ℂ) else 0) - (((u i * u j) / (1 - v 0) : ℝ) : ℂ)

lemma householderPrep_unitary {N : ℕ} (v : Fin (N + 1) → ℝ)
    (hnorm : ∑ k : Fin (N + 1), (v k) ^ 2 = 1) :
    householderPrep v ∈ Matrix.unitaryGroup (Fin (N + 1)) ℂ := by
  unfold householderPrep
  split_ifs with hv0
  · exact Submonoid.one_mem _
  · have hv0_lt : v 0 < 1 := by
      have hsq : (v 0) ^ 2 ≤ 1 := by
        rw [← hnorm]
        exact Finset.single_le_sum (f := fun k : Fin (N + 1) => (v k) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ 0)
      have hle : v 0 ≤ 1 := by nlinarith
      exact lt_of_le_of_ne hle hv0
    have hden : 1 - v 0 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hv0_lt)
    let u : Fin (N + 1) → ℝ := fun k => (if k = 0 then 1 else 0) - v k
    have hu_sq : ∑ k : Fin (N + 1), (u k) ^ 2 = 2 * (1 - v 0) := by
      have h1 : ∀ k : Fin (N + 1),
          (u k) ^ 2 = (if k = 0 then (1 : ℝ) else 0) - 2 * (if k = 0 then v 0 else 0) + (v k) ^ 2 := by
        intro k
        by_cases hk : k = 0
        · subst hk; simp [u]; ring
        · simp [u, hk]
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, hnorm]
      have hs1 : ∑ k : Fin (N + 1), (if k = 0 then (1 : ℝ) else 0) = 1 := by simp
      have hs2 : ∑ k : Fin (N + 1), 2 * (if k = 0 then v 0 else 0) = 2 * v 0 := by
        rw [← Finset.mul_sum]; simp
      rw [hs1, hs2]; ring
    rw [Matrix.mem_unitaryGroup_iff]
    set P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
      Matrix.of fun i j => (if i = j then (1 : ℂ) else 0) - (((u i * u j) / (1 - v 0) : ℝ) : ℂ)
    change P * Pᴴ = 1
    have hPH : Pᴴ = P := by
      ext i j
      simp only [Matrix.conjTranspose_apply, P, Matrix.of_apply, star_sub, Complex.star_def,
        Complex.conj_ofReal]
      have hmul : u j * u i = u i * u j := mul_comm _ _
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij
        simp [hij, hji, hmul]
    rw [hPH]
    ext i j
    simp only [Matrix.mul_apply, P, Matrix.of_apply, Matrix.one_apply]
    have hterm : ∀ k : Fin (N + 1),
        ((if i = k then (1 : ℂ) else 0) - (((u i * u k) / (1 - v 0) : ℝ) : ℂ)) *
        ((if k = j then (1 : ℂ) else 0) - (((u k * u j) / (1 - v 0) : ℝ) : ℂ)) =
        (if i = k ∧ k = j then (1 : ℂ) else 0) -
        (if i = k then (((u k * u j) / (1 - v 0) : ℝ) : ℂ) else 0) -
        (if k = j then (((u i * u k) / (1 - v 0) : ℝ) : ℂ) else 0) +
        ((((u k) ^ 2 : ℝ) : ℂ) * (((u i * u j) / (1 - v 0) ^ 2 : ℝ) : ℂ)) := by
      intro k
      have hdenC : (1 - (v 0 : ℂ)) ≠ 0 := by exact_mod_cast hden
      by_cases hik : i = k <;> by_cases hkj : k = j
      · subst hik; subst hkj; simp only [↓reduceIte, and_self]; push_cast; field_simp [hdenC]; ring
      · subst hik; simp only [↓reduceIte, hkj, and_false]; push_cast; field_simp [hdenC]; ring
      · subst hkj; simp only [hik, ↓reduceIte, false_and]; push_cast; field_simp [hdenC]; ring
      · simp only [hik, hkj, ↓reduceIte, and_self]; push_cast; field_simp [hdenC]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hs1 : ∑ k : Fin (N + 1), (if i = k ∧ k = j then (1 : ℂ) else 0) =
        if i = j then 1 else 0 := by
      rw [Finset.sum_eq_single i]
      · by_cases hij : i = j <;> simp [hij]
      · intro k _ hk; simp [Ne.symm hk]
      · simp
    have hs2 : ∑ k : Fin (N + 1), (if i = k then (((u k * u j) / (1 - v 0) : ℝ) : ℂ) else 0) =
        (((u i * u j) / (1 - v 0) : ℝ) : ℂ) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · simp
    have hs3 : ∑ k : Fin (N + 1), (if k = j then (((u i * u k) / (1 - v 0) : ℝ) : ℂ) else 0) =
        (((u i * u j) / (1 - v 0) : ℝ) : ℂ) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [hk]
      · simp
    have hs4 : ∑ k : Fin (N + 1),
          ((((u k) ^ 2 : ℝ) : ℂ) * (((u i * u j) / (1 - v 0) ^ 2 : ℝ) : ℂ)) =
        (2 : ℂ) * (((u i * u j) / (1 - v 0) : ℝ) : ℂ) := by
      rw [← Finset.sum_mul, ← Complex.ofReal_sum, hu_sq]
      push_cast
      have hdenC : (1 - (v 0 : ℂ)) ≠ 0 := by exact_mod_cast hden
      field_simp [hdenC]
    rw [hs1, hs2, hs3, hs4]
    ring

lemma householderPrep_col0 {N : ℕ} (v : Fin (N + 1) → ℝ)
    (hnorm : ∑ k : Fin (N + 1), (v k) ^ 2 = 1) (k : Fin (N + 1)) :
    householderPrep v k 0 = (v k : ℂ) := by
  unfold householderPrep
  split_ifs with hv0
  · simp only [Matrix.one_apply]
    by_cases hk : k = 0
    · subst hk; simp [hv0]
    · simp only [hk, ↓reduceIte]
      have hsum_rest : ∑ j ∈ Finset.univ.erase (0 : Fin (N + 1)), (v j) ^ 2 = 0 := by
        have h := Finset.add_sum_erase Finset.univ (fun j : Fin (N + 1) => (v j) ^ 2)
          (Finset.mem_univ 0)
        rw [hnorm, hv0] at h
        linarith
      have hvk0 : (v k) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum_rest k
          (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
      have hvkeq : v k = 0 := sq_eq_zero_iff.mp hvk0
      simp [hvkeq]
  · simp only [Matrix.of_apply, ↓reduceIte]
    have hv0_lt : v 0 < 1 := by
      have hsq : (v 0) ^ 2 ≤ 1 := by
        rw [← hnorm]
        exact Finset.single_le_sum (f := fun j : Fin (N + 1) => (v j) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ 0)
      exact lt_of_le_of_ne (by nlinarith) hv0
    have hden : 1 - v 0 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hv0_lt)
    have hdiv : ((if k = 0 then (1 : ℝ) else 0) - v k) * (1 - v 0) / (1 - v 0) =
        (if k = 0 then (1 : ℝ) else 0) - v k := mul_div_cancel_right₀ _ hden
    rw [hdiv]
    by_cases hk : k = 0 <;> simp [hk]

lemma householderPrep_conjTranspose_row0 {N : ℕ} (v : Fin (N + 1) → ℝ)
    (hnorm : ∑ k : Fin (N + 1), (v k) ^ 2 = 1) (k : Fin (N + 1)) :
    (householderPrep v)ᴴ 0 k = (v k : ℂ) := by
  rw [Matrix.conjTranspose_apply, householderPrep_col0 v hnorm k]
  simp

private lemma exp_half_lt_two : Real.exp (1 / 2 : ℝ) < 2 := by
  have h1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]; norm_num
  have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  nlinarith

private lemma taylor_partial_sum_le_exp {y : ℝ} (hy : 0 ≤ y) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), y ^ j / (j.factorial : ℝ) ≤ Real.exp y :=
  Real.sum_le_exp_of_nonneg hy (m + 1)

/-- Real unit vector of Taylor LCU amplitudes on `Fin (m + 2)` for `|x| ≤ 1/2`, with
    the final coordinate `Fin.last (m + 1)` holding the zero-padding mass `1 - s`. -/
def taylorAmp (x : ℝ) (m : ℕ) (k : Fin (m + 2)) : ℝ :=
  if _hk : k.val ≤ m then
    Real.sqrt (|x| ^ k.val / (2 * (k.val.factorial : ℝ)))
  else
    Real.sqrt (1 - (1 / 2 : ℝ) * ∑ j ∈ Finset.range (m + 1), |x| ^ j / (j.factorial : ℝ))

lemma taylorAmp_norm_sq {x : ℝ} (hx : |x| ≤ 1 / 2) (m : ℕ) :
    ∑ k : Fin (m + 2), (taylorAmp x m k) ^ 2 = 1 := by
  have hs_le : (1 / 2 : ℝ) * ∑ j ∈ Finset.range (m + 1), |x| ^ j / (j.factorial : ℝ) ≤ 1 := by
    have h1 := taylor_partial_sum_le_exp (abs_nonneg x) m
    have h2 : Real.exp |x| ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr hx
    linarith [exp_half_lt_two]
  rw [Fin.sum_univ_castSucc]
  have hlast : (taylorAmp x m (Fin.last (m + 1))) ^ 2 =
      1 - (1 / 2 : ℝ) * ∑ j ∈ Finset.range (m + 1), |x| ^ j / (j.factorial : ℝ) := by
    have hnot : ¬ (Fin.last (m + 1)).val ≤ m := by simp
    simp only [taylorAmp, hnot, ↓reduceDIte]
    exact Real.sq_sqrt (sub_nonneg.mpr hs_le)
  have hmain : ∑ k : Fin (m + 1), (taylorAmp x m k.castSucc) ^ 2 =
      (1 / 2 : ℝ) * ∑ j ∈ Finset.range (m + 1), |x| ^ j / (j.factorial : ℝ) := by
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun j => (1 / 2 : ℝ) * (|x| ^ j / (j.factorial : ℝ)))]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : k.val ≤ m := Nat.le_of_lt_succ k.isLt
    simp only [taylorAmp, Fin.val_castSucc, hk, ↓reduceDIte]
    have hnn : 0 ≤ |x| ^ k.val / (2 * (k.val.factorial : ℝ)) := by positivity
    rw [Real.sq_sqrt hnn]
    ring
  rw [hmain, hlast]
  ring

/-- Ancilla type for Taylor LCU (`lem:clean-sim`):
    `PREP` register `Fin (m + 2)` × zero-padding bit `Qubit` × failure counter `ZMod (2^(counterBits m))`
    × shared ancilla `A`. -/
abbrev TaylorAnc (m : ℕ) (A : Type) :=
  Fin (m + 2) × Qubit × (ZMod (2 ^ counterBits m) × A)

/-- SELECT unitary for truncated Taylor LCU of `B = (1/2) ∑_{j=0}^m (-i x A)^j / j!`:
    on branch `k ≤ m`, applies phase `(-i * sgn x)^k` times the `k`-step reusable product of `U_A`
    from Lemma H.6; on zero-padding branch `k = m + 1`, flips the clean `Qubit` via `Qubit.X`. -/
def taylorSelect {m : ℕ} {A d : Type} [Fintype A] [DecidableEq A] [Zero A]
    [Fintype d] [DecidableEq d]
    (U_A : Matrix (A × d) (A × d) ℂ) (x : ℝ) :
    Matrix (TaylorAnc m A × d) (TaylorAnc m A × d) ℂ :=
  let sgn : ℂ := if 0 ≤ x then 1 else -1
  Matrix.of fun p q =>
    if p.1.1 = q.1.1 then
      if _hk : p.1.1.val ≤ m then
        if p.1.2.1 = q.1.2.1 then
          ((-Complex.I * sgn) ^ p.1.1.val) *
            reusableProdAux (counterBits m) p.1.1.val (fun _ => U_A) (p.1.2.2, p.2) (q.1.2.2, q.2)
        else 0
      else
        if p.1.2.2 = q.1.2.2 ∧ p.2 = q.2 then
          (Qubit.X : Matrix Qubit Qubit ℂ) p.1.2.1 q.1.2.1
        else 0
    else 0

/-- Lift `PREP` on `Fin (m + 2)` to `TaylorAnc m A × d`. -/
def liftTaylorPrep {m : ℕ} {A d : Type} [DecidableEq A] [DecidableEq d]
    (P : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) :
    Matrix (TaylorAnc m A × d) (TaylorAnc m A × d) ℂ :=
  Matrix.of fun p q => if p.1.2 = q.1.2 ∧ p.2 = q.2 then P p.1.1 q.1.1 else 0

/-- Truncated Taylor LCU unitary `W = (PREPᴴ ⊗ I) * SELECT * (PREP ⊗ I)` encoding
    `B = (1/2) ∑_{j=0}^m (-i x A)^j / j!` exactly (`app_general_circuits.tex` L52–54). -/
def taylorLCUUnitary {m : ℕ} {A d : Type} [Fintype A] [DecidableEq A] [Zero A]
    [Fintype d] [DecidableEq d]
    (U_A : Matrix (A × d) (A × d) ℂ) (x : ℝ) :
    Matrix (TaylorAnc m A × d) (TaylorAnc m A × d) ℂ :=
  let P := householderPrep (taylorAmp x m)
  liftTaylorPrep Pᴴ * taylorSelect U_A x * liftTaylorPrep P

lemma liftTaylorPrep_unitary {m : ℕ} {A d : Type} [Fintype A] [DecidableEq A]
    [Fintype d] [DecidableEq d]
    {P : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ}
    (hP : P ∈ Matrix.unitaryGroup (Fin (m + 2)) ℂ) :
    liftTaylorPrep (A := A) (d := d) P ∈ Matrix.unitaryGroup (TaylorAnc m A × d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change liftTaylorPrep (A := A) (d := d) P * (liftTaylorPrep (A := A) (d := d) P)ᴴ = 1
  have h1 : P * Pᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hP
  ext ⟨⟨k₁, r₁⟩, x₁⟩ ⟨⟨k₂, r₂⟩, x₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, liftTaylorPrep, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
  by_cases hrx : r₁ = r₂ ∧ x₁ = x₂
  · rcases hrx with ⟨rfl, rfl⟩
    simp only [and_true]
    have hinner : ∀ k : Fin (m + 2),
        ∑ q : Qubit, ∑ c : ZMod (2 ^ counterBits m), ∑ a : A, ∑ z : d,
          (if r₁ = (q, (c, a)) ∧ x₁ = z then P k₁ k else 0) *
          star (if r₁ = (q, (c, a)) ∧ x₁ = z then P k₂ k else 0) =
        P k₁ k * star (P k₂ k) := by
      intro k
      rw [Finset.sum_eq_single r₁.1]
      · rw [Finset.sum_eq_single r₁.2.1]
        · rw [Finset.sum_eq_single r₁.2.2]
          · rw [Finset.sum_eq_single x₁]
            · simp
            · intro z _ hz; simp [Ne.symm hz]
            · simp
          · intro a _ ha
            refine Finset.sum_eq_zero fun z _ => ?_
            simp [Prod.ext_iff, Ne.symm ha]
          · simp
        · intro c _ hc
          refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun z _ => ?_
          simp [Prod.ext_iff, Ne.symm hc]
        · simp
      · intro q _ hq
        refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun a _ =>
          Finset.sum_eq_zero fun z _ => ?_
        simp [Prod.ext_iff, Ne.symm hq]
      · simp
    simp_rw [hinner]
    have hk := congrFun₂ h1 k₁ k₂
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hk
  · have hnot : ¬ ((k₁ = k₂ ∧ r₁ = r₂) ∧ x₁ = x₂) := fun h => hrx ⟨h.1.2, h.2⟩
    simp only [hnot, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun q _ =>
      Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun a _ =>
      Finset.sum_eq_zero fun z _ => ?_
    by_cases h1r : r₁ = (q, (c, a)) ∧ x₁ = z
    · have h2r : ¬ (r₂ = (q, (c, a)) ∧ x₂ = z) := fun h =>
        hrx ⟨h1r.1.trans h.1.symm, h1r.2.trans h.2.symm⟩
      simp [h1r, h2r]
    · simp [h1r]

lemma taylorSelect_unitary {m : ℕ} {A d : Type} [Fintype A] [DecidableEq A] [Zero A]
    [Fintype d] [DecidableEq d]
    {U_A : Matrix (A × d) (A × d) ℂ} (hU : U_A ∈ Matrix.unitaryGroup (A × d) ℂ) (x : ℝ) :
    taylorSelect (m := m) U_A x ∈ Matrix.unitaryGroup (TaylorAnc m A × d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change taylorSelect (m := m) U_A x * (taylorSelect (m := m) U_A x)ᴴ = 1
  set sgn : ℂ := if 0 ≤ x then 1 else -1
  have hphase : ∀ n : ℕ, ((-Complex.I * sgn) ^ n) * star ((-Complex.I * sgn) ^ n) = 1 := by
    intro n
    rw [star_pow, ← mul_pow]
    have h1 : (-Complex.I * sgn) * star (-Complex.I * sgn) = 1 := by
      by_cases hx : 0 ≤ x <;> simp [sgn, hx]
    rw [h1, one_pow]
  ext ⟨⟨k₁, q₁, w₁⟩, x₁⟩ ⟨⟨k₂, q₂, w₂⟩, x₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, taylorSelect, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
  by_cases hk : k₁ = k₂
  · subst hk
    rw [Finset.sum_eq_single k₁]
    · simp only [↓reduceIte, true_and]
      by_cases hkm : k₁.val ≤ m
      · simp only [hkm, ↓reduceDIte]
        by_cases hq : q₁ = q₂
        · subst hq
          rw [Finset.sum_eq_single q₁]
          · simp only [↓reduceIte, true_and]
            have hW := reusableProdAux_unitary (counterBits m) k₁.val
              (fun _ => U_A) (fun _ => hU)
            have h1 : _ * _ = (1 : Matrix ((ZMod (2 ^ counterBits m) × A) × d) _ ℂ) :=
              (Matrix.mem_unitaryGroup_iff).mp hW
            have hij := congrFun₂ h1 (w₁, x₁) (w₂, x₂)
            have hfactor :
                ∑ c : ZMod (2 ^ counterBits m), ∑ a : A, ∑ z : d,
                  ((-Complex.I * sgn) ^ k₁.val *
                    reusableProdAux (counterBits m) k₁.val (fun _ => U_A) (w₁, x₁) ((c, a), z)) *
                  star ((-Complex.I * sgn) ^ k₁.val *
                    reusableProdAux (counterBits m) k₁.val (fun _ => U_A) (w₂, x₂) ((c, a), z)) =
                ∑ c : ZMod (2 ^ counterBits m), ∑ a : A, ∑ z : d,
                  reusableProdAux (counterBits m) k₁.val (fun _ => U_A) (w₁, x₁) ((c, a), z) *
                  star (reusableProdAux (counterBits m) k₁.val (fun _ => U_A) (w₂, x₂) ((c, a), z)) := by
              refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ =>
                Finset.sum_congr rfl fun z _ => ?_
              rw [star_mul']
              have hp := hphase k₁.val
              calc _ = (((-Complex.I * sgn) ^ k₁.val) * star ((-Complex.I * sgn) ^ k₁.val)) *
                    (reusableProdAux (counterBits m) k₁.val (fun _ => U_A) (w₁, x₁) ((c, a), z) *
                      star (reusableProdAux (counterBits m) k₁.val (fun _ => U_A) (w₂, x₂) ((c, a), z))) := by
                      ring
                _ = _ := by rw [hp, one_mul]
            rw [hfactor]
            simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
              Matrix.one_apply, Prod.mk.injEq] using hij
          · intro q _ hne
            refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun a _ =>
              Finset.sum_eq_zero fun z _ => ?_
            simp [Ne.symm hne]
          · simp
        · simp only [hq, false_and, ↓reduceIte]
          refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun c _ =>
            Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun z _ => ?_
          by_cases h1q : q₁ = q
          · have h2q : q₂ ≠ q := fun h => hq (h1q.trans h.symm)
            simp [h1q, h2q]
          · simp [h1q]
      · simp only [hkm, ↓reduceDIte]
        by_cases hwx : w₁ = w₂ ∧ x₁ = x₂
        · rcases hwx with ⟨rfl, rfl⟩
          simp only [and_true]
          have hX : (Qubit.X : Matrix Qubit Qubit ℂ) * (Qubit.X : Matrix Qubit Qubit ℂ)ᴴ = 1 :=
            (Matrix.mem_unitaryGroup_iff).mp Qubit.X.2
          have hinner : ∀ q : Qubit,
              ∑ c : ZMod (2 ^ counterBits m), ∑ a : A, ∑ z : d,
                (if w₁ = (c, a) ∧ x₁ = z then (Qubit.X : Matrix Qubit Qubit ℂ) q₁ q else 0) *
                star (if w₁ = (c, a) ∧ x₁ = z then (Qubit.X : Matrix Qubit Qubit ℂ) q₂ q else 0) =
              (Qubit.X : Matrix Qubit Qubit ℂ) q₁ q * star ((Qubit.X : Matrix Qubit Qubit ℂ) q₂ q) := by
            intro q
            rw [Finset.sum_eq_single w₁.1]
            · rw [Finset.sum_eq_single w₁.2]
              · rw [Finset.sum_eq_single x₁]
                · simp
                · intro z _ hz; simp [Ne.symm hz]
                · simp
              · intro a _ ha
                refine Finset.sum_eq_zero fun z _ => ?_
                simp [Prod.ext_iff, Ne.symm ha]
              · simp
            · intro c _ hc
              refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun z _ => ?_
              simp [Prod.ext_iff, Ne.symm hc]
            · simp
          simp_rw [hinner]
          have hq := congrFun₂ hX q₁ q₂
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hq
        · have hnot : ¬ ((q₁ = q₂ ∧ w₁ = w₂) ∧ x₁ = x₂) := fun h => hwx ⟨h.1.2, h.2⟩
          simp only [hnot, ↓reduceIte]
          refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun c _ =>
            Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun z _ => ?_
          by_cases h1w : w₁ = (c, a) ∧ x₁ = z
          · have h2w : ¬ (w₂ = (c, a) ∧ x₂ = z) := fun h =>
              hwx ⟨h1w.1.trans h.1.symm, h1w.2.trans h.2.symm⟩
            simp [h1w, h2w]
          · simp [h1w]
    · intro k _ hne
      refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun c _ =>
        Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun z _ => ?_
      simp [Ne.symm hne]
    · simp
  · simp only [hk, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun q _ =>
      Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun a _ =>
      Finset.sum_eq_zero fun z _ => ?_
    by_cases h1k : k₁ = k
    · have h2k : k₂ ≠ k := fun h => hk (h1k.trans h.symm)
      simp [h1k, h2k]
    · simp [h1k]

theorem taylorLCUUnitary_unitary {m : ℕ} {A d : Type} [Fintype A] [DecidableEq A] [Zero A]
    [Fintype d] [DecidableEq d]
    {U_A : Matrix (A × d) (A × d) ℂ} (hU : U_A ∈ Matrix.unitaryGroup (A × d) ℂ)
    {x : ℝ} (hx : |x| ≤ 1 / 2) :
    taylorLCUUnitary (m := m) U_A x ∈ Matrix.unitaryGroup (TaylorAnc m A × d) ℂ := by
  have hP := householderPrep_unitary (taylorAmp x m) (taylorAmp_norm_sq hx m)
  have hP' : (householderPrep (taylorAmp x m))ᴴ ∈ Matrix.unitaryGroup (Fin (m + 2)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change (householderPrep (taylorAmp x m))ᴴ * ((householderPrep (taylorAmp x m))ᴴ)ᴴ = 1
    rw [Matrix.conjTranspose_conjTranspose]
    exact (Matrix.mem_unitaryGroup_iff').mp hP
  exact Submonoid.mul_mem _
    (Submonoid.mul_mem _ (liftTaylorPrep_unitary hP') (taylorSelect_unitary hU x))
    (liftTaylorPrep_unitary hP)

/-- Exact zero-block theorem for truncated Taylor LCU:
    `zeroBlock (taylorLCUUnitary U_A x) = (1/2) ∑_{j=0}^m ((-i x)^j / j!) (zeroBlock U_A)^j`. -/
theorem taylorLCUUnitary_zeroBlock {m : ℕ} {A d : Type} [Fintype A] [DecidableEq A] [Zero A]
    [Fintype d] [DecidableEq d]
    (U_A : Matrix (A × d) (A × d) ℂ) {x : ℝ} (hx : |x| ≤ 1 / 2) :
    zeroBlock (taylorLCUUnitary (m := m) U_A x) =
      (1 / 2 : ℂ) • ∑ j ∈ Finset.range (m + 1),
        (((j.factorial : ℂ))⁻¹ * (-Complex.I * (x : ℂ)) ^ j) • (zeroBlock U_A) ^ j := by
  have hnorm := taylorAmp_norm_sq hx m
  set P := householderPrep (taylorAmp x m)
  set sgn : ℂ := if 0 ≤ x then 1 else -1
  have hsgn_abs : sgn * ((|x| : ℝ) : ℂ) = (x : ℂ) := by
    by_cases h0 : 0 ≤ x
    · simp [sgn, h0, abs_of_nonneg h0]
    · push Not at h0
      simp [sgn, not_le.mpr h0, abs_of_neg h0]
  ext i j
  change (liftTaylorPrep (A := A) (d := d) Pᴴ * taylorSelect (m := m) U_A x *
      liftTaylorPrep (A := A) (d := d) P)
      ((0, (0, (0, 0))), i) ((0, (0, (0, 0))), j) = _
  -- Simplify `(liftTaylorPrep Pᴴ * M * liftTaylorPrep P) ((0, 0), i) ((0, 0), j)`
  have hL : ∀ (M : Matrix (TaylorAnc m A × d) (TaylorAnc m A × d) ℂ),
      (liftTaylorPrep (A := A) (d := d) Pᴴ * M) ((0, (0, (0, 0))), i) ((0, (0, (0, 0))), j) =
        ∑ k : Fin (m + 2), Pᴴ 0 k * M ((k, (0, (0, 0))), i) ((0, (0, (0, 0))), j) := by
    intro M
    simp only [Matrix.mul_apply, liftTaylorPrep, Matrix.of_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single (0 : Qubit)]
    · rw [Finset.sum_eq_single (0 : ZMod (2 ^ counterBits m))]
      · rw [Finset.sum_eq_single (0 : A)]
        · rw [Finset.sum_eq_single i]
          · simp
          · intro z _ hz; simp [Ne.symm hz]
          · simp
        · intro a _ ha
          refine Finset.sum_eq_zero fun z _ => ?_
          simp [Prod.ext_iff, Ne.symm ha]
        · simp
      · intro c _ hc
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun z _ => ?_
        simp [Prod.ext_iff, Ne.symm hc]
      · simp
    · intro q _ hq
      refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun a _ =>
        Finset.sum_eq_zero fun z _ => ?_
      simp [Prod.ext_iff, Ne.symm hq]
    · simp
  rw [Matrix.mul_assoc, hL]
  have hR : ∀ k : Fin (m + 2),
      (taylorSelect (m := m) U_A x * liftTaylorPrep (A := A) (d := d) P)
          ((k, (0, (0, 0))), i) ((0, (0, (0, 0))), j) =
        taylorSelect (m := m) U_A x ((k, (0, (0, 0))), i) ((k, (0, (0, 0))), j) * P k 0 := by
    intro k
    simp only [Matrix.mul_apply, liftTaylorPrep, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single (0 : Qubit)]
      · rw [Finset.sum_eq_single (0 : ZMod (2 ^ counterBits m))]
        · rw [Finset.sum_eq_single (0 : A)]
          · rw [Finset.sum_eq_single j]
            · simp
            · intro z _ hz; simp [hz]
            · simp
          · intro a _ ha
            refine Finset.sum_eq_zero fun z _ => ?_
            simp [Prod.ext_iff, ha]
          · simp
        · intro c _ hc
          refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun z _ => ?_
          simp [Prod.ext_iff, hc]
        · simp
      · intro q _ hq
        refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun a _ =>
          Finset.sum_eq_zero fun z _ => ?_
        simp [Prod.ext_iff, hq]
      · simp
    · intro k' _ hk'
      refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun c _ =>
        Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun z _ => ?_
      simp [taylorSelect, Ne.symm hk']
    · simp
  simp_rw [hR]
  dsimp only [P]
  simp_rw [householderPrep_conjTranspose_row0 _ hnorm, householderPrep_col0 _ hnorm]
  rw [Fin.sum_univ_castSucc]
  have hpad : taylorSelect U_A x ((Fin.last (m + 1), (0, (0, 0))), i)
      ((Fin.last (m + 1), (0, (0, 0))), j) = 0 := by
    simp [taylorSelect, Qubit.X]
  rw [hpad, zero_mul, mul_zero, add_zero]
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Fin.sum_univ_eq_sum_range
    (fun r => (1 / 2 : ℂ) * ((((r.factorial : ℂ))⁻¹ * (-Complex.I * (x : ℂ)) ^ r) *
      ((zeroBlock U_A) ^ r) i j)) (m + 1)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : k.castSucc.val ≤ m := Nat.le_of_lt_succ k.isLt
  have hsel : taylorSelect U_A x ((k.castSucc, (0, (0, 0))), i) ((k.castSucc, (0, (0, 0))), j) =
      ((-Complex.I * sgn) ^ k.val) * ((zeroBlock U_A) ^ k.val) i j := by
    simp only [taylorSelect, Matrix.of_apply, ↓reduceIte, hk, ↓reduceDIte]
    have hlt : k.val < 2 ^ counterBits m := lt_of_le_of_lt hk (lt_two_pow_counterBits m)
    have hinv := (reusableProdAux_invariant (counterBits m) k.val hlt (fun _ => U_A)).2.2
    rw [matFinProd_const] at hinv
    have hij : reusableProdAux (counterBits m) k.val (fun _ => U_A) ((0, 0), i) ((0, 0), j) =
        ((zeroBlock U_A) ^ k.val) i j := congrFun₂ hinv i j
    dsimp only [sgn, Fin.val_castSucc]
    rw [hij]
  rw [hsel]
  have hamp : (taylorAmp x m k.castSucc : ℂ) * (taylorAmp x m k.castSucc : ℂ) =
      ((|x| ^ k.val / (2 * (k.val.factorial : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← sq]
    congr 1
    simp only [taylorAmp, hk, ↓reduceDIte]
    exact Real.sq_sqrt (by positivity)
  calc (taylorAmp x m k.castSucc : ℂ) *
        (((-Complex.I * sgn) ^ k.val * ((zeroBlock U_A) ^ k.val) i j) *
          (taylorAmp x m k.castSucc : ℂ))
      = ((taylorAmp x m k.castSucc : ℂ) * (taylorAmp x m k.castSucc : ℂ)) *
          ((-Complex.I * sgn) ^ k.val * ((zeroBlock U_A) ^ k.val) i j) := by ring
    _ = ((|x| ^ k.val / (2 * (k.val.factorial : ℝ)) : ℝ) : ℂ) *
          ((-Complex.I * sgn) ^ k.val * ((zeroBlock U_A) ^ k.val) i j) := by rw [hamp]
    _ = (1 / 2 : ℂ) * (((k.val.factorial : ℂ)⁻¹ * (-Complex.I * (x : ℂ)) ^ k.val) *
          ((zeroBlock U_A) ^ k.val) i j) := by
        have hpow : (-Complex.I * (x : ℂ)) ^ k.val =
            (-Complex.I * sgn) ^ k.val * ((|x| : ℝ) : ℂ) ^ k.val := by
          rw [← mul_pow, mul_assoc, hsgn_abs]
        rw [hpow]
        push_cast
        ring

open scoped Matrix.Norms.L2Operator in
/-- Truncated Taylor series error bound for `U = exp(-i x A)` when `‖A‖ ≤ 1` and `|x| ≤ 1/2`:
    `‖(1/2) ∑_{j=0}^m (-i x A)^j / j! - (1/2) U‖ ≤ 2^(-m-1)`. -/
theorem taylor_truncation_error {d : Type} [Fintype d] [DecidableEq d]
    (A : HermitianMat d ℂ) (hA : ‖A.mat‖ ≤ 1) {x : ℝ} (hx : |x| ≤ 1 / 2) (m : ℕ) :
    ‖(1 / 2 : ℂ) • (∑ j ∈ Finset.range (m + 1),
        (((j.factorial : ℂ))⁻¹ * (-Complex.I * (x : ℂ)) ^ j) • A.mat ^ j) -
      (1 / 2 : ℂ) • unitaryEvol A x‖ ≤ (2 : ℝ) ^ (-(m : ℤ) - 1) := by
  set z : Matrix d d ℂ := (-Complex.I * (x : ℂ)) • A.mat
  have hz : ‖z‖ ≤ 1 / 2 := by
    simp only [z, norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    calc |x| * ‖A.mat‖ ≤ (1 / 2) * 1 := mul_le_mul hx hA (norm_nonneg _) (by norm_num)
      _ = 1 / 2 := mul_one _
  have hsum_eq : ∑ j ∈ Finset.range (m + 1),
      (((j.factorial : ℂ))⁻¹ * (-Complex.I * (x : ℂ)) ^ j) • A.mat ^ j =
      ∑ j ∈ Finset.range (m + 1), ((j.factorial : ℂ)⁻¹) • z ^ j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [z, smul_pow, smul_smul]
  rw [← smul_sub, hsum_eq, norm_smul, norm_div, norm_one, Complex.norm_ofNat]
  -- Bound `‖∑_{j ≤ m} z^j/j! - exp z‖ ≤ 2^(-m)` via `NormedSpace.exp_eq_tsum`
  have hexp : unitaryEvol A x = ∑' j : ℕ, ((j.factorial : ℂ)⁻¹) • z ^ j := by
    unfold unitaryEvol
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  have hterm_le : ∀ j : ℕ, ‖((j.factorial : ℂ)⁻¹) • z ^ j‖ ≤ (1 / 2 : ℝ) ^ j := by
    intro j
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have hfac : (j.factorial : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos j)
    cases j with
    | zero =>
        simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, pow_zero]
        by_cases hne : Nonempty d
        · have h1 : ‖(1 : Matrix d d ℂ)‖ = 1 := by
            rw [show (1 : Matrix d d ℂ) = Matrix.diagonal (fun _ => (1 : ℂ)) from
              Matrix.diagonal_one.symm, Matrix.l2_opNorm_diagonal, Pi.norm_def]
            simp [Finset.sup_const Finset.univ_nonempty]
          rw [h1]
        · have : IsEmpty d := not_nonempty_iff.mp hne
          have h10 : (1 : Matrix d d ℂ) = 0 := by ext i; exact (IsEmpty.false i).elim
          simp [h10]
    | succ k =>
        calc ((k + 1).factorial : ℝ)⁻¹ * ‖z ^ (k + 1)‖
            ≤ 1 * ‖z‖ ^ (k + 1) :=
              mul_le_mul hfac (norm_pow_le' z (Nat.succ_pos k)) (norm_nonneg _) zero_le_one
          _ ≤ (1 / 2 : ℝ) ^ (k + 1) := by
              rw [one_mul]; exact pow_le_pow_left₀ (norm_nonneg _) hz _
  have hsumm : Summable (fun j : ℕ => ((j.factorial : ℂ)⁻¹) • z ^ j) :=
    Summable.of_norm_bounded (g := fun j => (1 / 2 : ℝ) ^ j) summable_geometric_two hterm_le
  have htail : unitaryEvol A x - ∑ j ∈ Finset.range (m + 1), ((j.factorial : ℂ)⁻¹) • z ^ j =
      ∑' k : ℕ, (((k + (m + 1)).factorial : ℂ)⁻¹) • z ^ (k + (m + 1)) := by
    rw [hexp, sub_eq_iff_eq_add, add_comm]
    exact (hsumm.sum_add_tsum_nat_add (m + 1)).symm
  have hnorm_tail : ‖∑ j ∈ Finset.range (m + 1), ((j.factorial : ℂ)⁻¹) • z ^ j - unitaryEvol A x‖ ≤
      (2 : ℝ) ^ (-(m : ℤ)) := by
    rw [norm_sub_rev, htail]
    have hshift_summ : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + (m + 1))) :=
      summable_geometric_two.comp_injective (add_left_injective (m + 1))
    have hnorm_le : ‖∑' k : ℕ, (((k + (m + 1)).factorial : ℂ)⁻¹) • z ^ (k + (m + 1))‖ ≤
        ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + (m + 1)) := by
      refine (norm_tsum_le_tsum_norm ?_).trans ?_
      · exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => hterm_le (k + (m + 1)))
          hshift_summ
      · exact Summable.tsum_le_tsum (fun k => hterm_le (k + (m + 1)))
          (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => hterm_le (k + (m + 1)))
            hshift_summ) hshift_summ
    have hgeom : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + (m + 1)) = (2 : ℝ) ^ (-(m : ℤ)) := by
      have hrew : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + (m + 1))) =
          (fun k : ℕ => (1 / 2 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ k) := by
        funext k; rw [pow_add, mul_comm]
      rw [hrew, tsum_mul_left, tsum_geometric_two]
      rw [one_div, inv_pow, _root_.zpow_neg, zpow_natCast, pow_succ]
      have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
      field_simp [h2m]
    exact hnorm_le.trans_eq hgeom
  have hpow : (2 : ℝ) ^ (-(m : ℤ) - 1) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring
  rw [hpow]
  linarith

/-- Embed `ψ : EuclideanSpace ℂ (d × ref)` into clean workspace `|0_w⟩ ⊗ ψ` on `w × (d × ref)`. -/
def embedClean {w d ref : Type} [Fintype w] [DecidableEq w] [Zero w]
    [Fintype d] [Fintype ref]
    (ψ : EuclideanSpace ℂ (d × ref)) : EuclideanSpace ℂ (w × (d × ref)) :=
  WithLp.toLp 2 (fun p : w × (d × ref) => if p.1 = 0 then ψ.ofLp p.2 else 0)

/-- Lift an operator `M` on `X` to `M ⊗ I_ref` on `X × ref`. -/
def liftRef {X ref : Type} [DecidableEq ref]
    (M : Matrix X X ℂ) : Matrix (X × ref) (X × ref) ℂ :=
  Matrix.of fun p q => if p.2 = q.2 then M p.1 q.1 else 0

/-- Reassociate `(w × d) × ref` to `w × (d × ref)` for clean-workspace evolution with reference. -/
def liftWorkRef {w d ref : Type} [DecidableEq ref]
    (V : Matrix (w × d) (w × d) ℂ) : Matrix (w × (d × ref)) (w × (d × ref)) ℂ :=
  Matrix.of fun p q => if p.2.2 = q.2.2 then V (p.1, p.2.1) (q.1, q.2.1) else 0

lemma liftWorkRef_mul {w d ref : Type} [Fintype w] [Fintype d] [Fintype ref] [DecidableEq ref]
    (V₁ V₂ : Matrix (w × d) (w × d) ℂ) :
    liftWorkRef (ref := ref) (V₁ * V₂) = liftWorkRef V₁ * liftWorkRef V₂ := by
  ext ⟨b₁, x₁, r₁⟩ ⟨b₂, x₂, r₂⟩
  simp only [liftWorkRef, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  by_cases hr : r₁ = r₂
  · subst hr
    simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single r₁]
    · simp
    · intro r _ hne; simp [Ne.symm hne]
    · simp
  · simp only [hr, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun x _ =>
      Finset.sum_eq_zero fun r _ => ?_
    by_cases h1r : r₁ = r
    · have h2r : r ≠ r₂ := fun h => hr (h1r.trans h)
      simp [h1r, h2r]
    · simp [h1r]

lemma liftWorkRef_pow {w d ref : Type} [Fintype w] [DecidableEq w] [Fintype d] [DecidableEq d]
    [Fintype ref] [DecidableEq ref] (V : Matrix (w × d) (w × d) ℂ) :
    ∀ k : ℕ, liftWorkRef (ref := ref) (V ^ k) = (liftWorkRef (ref := ref) V) ^ k
  | 0 => by
      ext ⟨b₁, x₁, r₁⟩ ⟨b₂, x₂, r₂⟩
      by_cases hr : r₁ = r₂ <;> simp [liftWorkRef, Matrix.one_apply, hr]
  | k + 1 => by
      rw [pow_succ, pow_succ, liftWorkRef_mul, liftWorkRef_pow V k]

lemma liftRef_mul {X ref : Type} [Fintype X] [Fintype ref] [DecidableEq ref]
    (M₁ M₂ : Matrix X X ℂ) :
    liftRef (ref := ref) (M₁ * M₂) = liftRef M₁ * liftRef M₂ := by
  ext ⟨x₁, r₁⟩ ⟨x₂, r₂⟩
  simp only [liftRef, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  by_cases hr : r₁ = r₂
  · subst hr
    simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single r₁]
    · simp
    · intro r _ hne; simp [Ne.symm hne]
    · simp
  · simp only [hr, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun r _ => ?_
    by_cases h1r : r₁ = r
    · have h2r : r ≠ r₂ := fun h => hr (h1r.trans h)
      simp [h1r, h2r]
    · simp [h1r]

lemma liftRef_pow {X ref : Type} [Fintype X] [DecidableEq X] [Fintype ref] [DecidableEq ref]
    (M : Matrix X X ℂ) :
    ∀ k : ℕ, liftRef (ref := ref) (M ^ k) = (liftRef (ref := ref) M) ^ k
  | 0 => by
      ext ⟨x₁, r₁⟩ ⟨x₂, r₂⟩
      by_cases hr : r₁ = r₂ <;> simp [liftRef, Matrix.one_apply, hr]
  | k + 1 => by
      rw [pow_succ, pow_succ, liftRef_mul, liftRef_pow M k]

lemma liftWorkRef_unitary {w d ref : Type} [Fintype w] [DecidableEq w] [Fintype d] [DecidableEq d]
    [Fintype ref] [DecidableEq ref]
    {V : Matrix (w × d) (w × d) ℂ} (hV : V ∈ Matrix.unitaryGroup (w × d) ℂ) :
    liftWorkRef (ref := ref) V ∈ Matrix.unitaryGroup (w × (d × ref)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have h1 : V * Vᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hV
  have hH : (liftWorkRef (ref := ref) V)ᴴ = liftWorkRef (ref := ref) Vᴴ := by
    ext ⟨b₁, x₁, r₁⟩ ⟨b₂, x₂, r₂⟩
    by_cases hr : r₁ = r₂
    · subst hr; simp [liftWorkRef, Matrix.conjTranspose_apply]
    · simp [liftWorkRef, Matrix.conjTranspose_apply, hr, Ne.symm hr]
  change liftWorkRef V * (liftWorkRef V)ᴴ = 1
  rw [hH, ← liftWorkRef_mul, h1]
  ext ⟨b₁, x₁, r₁⟩ ⟨b₂, x₂, r₂⟩
  by_cases hr : r₁ = r₂ <;> simp [liftWorkRef, Matrix.one_apply, hr]

lemma liftRef_unitary {X ref : Type} [Fintype X] [DecidableEq X] [Fintype ref] [DecidableEq ref]
    {U : Matrix X X ℂ} (hU : U ∈ Matrix.unitaryGroup X ℂ) :
    liftRef (ref := ref) U ∈ Matrix.unitaryGroup (X × ref) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have h1 : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hU
  have hH : (liftRef (ref := ref) U)ᴴ = liftRef (ref := ref) Uᴴ := by
    ext ⟨x₁, r₁⟩ ⟨x₂, r₂⟩
    by_cases hr : r₁ = r₂
    · subst hr; simp [liftRef, Matrix.conjTranspose_apply]
    · simp [liftRef, Matrix.conjTranspose_apply, hr, Ne.symm hr]
  change liftRef U * (liftRef U)ᴴ = 1
  rw [hH, ← liftRef_mul, h1]
  ext ⟨x₁, r₁⟩ ⟨x₂, r₂⟩
  by_cases hr : r₁ = r₂ <;> simp [liftRef, Matrix.one_apply, hr]

open scoped Matrix.Norms.L2Operator in
lemma unitary_mulVec_norm {X : Type} [Fintype X] [DecidableEq X]
    {U : Matrix X X ℂ} (hU : U ∈ Matrix.unitaryGroup X ℂ) (ψ : EuclideanSpace ℂ X) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U ψ‖ = ‖ψ‖ := by
  have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    have hinner : ∀ v : EuclideanSpace ℂ X,
        ((‖v‖ ^ 2 : ℝ) : ℂ) = ∑ i : X, star (v.ofLp i) * v.ofLp i := by
      intro v
      rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    apply Complex.ofReal_injective
    rw [hinner, hinner]
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, star_sum, star_mul]
    calc ∑ i : X, (∑ j : X, star (ψ.ofLp j) * star (U i j)) * (∑ k : X, U i k * ψ.ofLp k)
        = ∑ j : X, ∑ k : X, star (ψ.ofLp j) * (∑ i : X, star (U i j) * U i k) * ψ.ofLp k := by
          have h1 : ∀ i : X,
              (∑ j : X, star (ψ.ofLp j) * star (U i j)) * (∑ k : X, U i k * ψ.ofLp k) =
                ∑ j : X, ∑ k : X, (star (ψ.ofLp j) * star (U i j)) * (U i k * ψ.ofLp k) := by
            intro i; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ j : X, ∑ k : X, star (ψ.ofLp j) * (1 : Matrix X X ℂ) j k * ψ.ofLp k := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          have hjk := congrFun₂ hUU j k
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using
            congrArg (fun z => star (ψ.ofLp j) * z * ψ.ofLp k) hjk
      _ = ∑ j : X, star (ψ.ofLp j) * ψ.ofLp j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hk; simp [Ne.symm hk]
          · simp
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) U ψ), norm_nonneg ψ]

lemma embedClean_norm {w d ref : Type} [Fintype w] [DecidableEq w] [Zero w]
    [Fintype d] [Fintype ref] (ψ : EuclideanSpace ℂ (d × ref)) :
    ‖embedClean (w := w) ψ‖ = ‖ψ‖ := by
  have hsq : ‖embedClean (w := w) ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, embedClean, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (0 : w)]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  nlinarith [norm_nonneg (embedClean (w := w) ψ), norm_nonneg ψ]

open scoped Matrix.Norms.L2Operator in
lemma liftRef_opNorm_le {X ref : Type} [Fintype X] [DecidableEq X] [Fintype ref] [DecidableEq ref]
    (M : Matrix X X ℂ) :
    ‖liftRef (ref := ref) M‖ ≤ ‖M‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun ψ => ?_
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := ref) M) ψ‖ ^ 2 ≤
      (‖M‖ * ‖ψ‖) ^ 2 := by
    rw [mul_pow]
    simp only [EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanCLM, Fintype.sum_prod_type]
    have hswap1 : ∑ i : X, ∑ r : ref, ‖(liftRef M *ᵥ ψ.ofLp) (i, r)‖ ^ 2 =
        ∑ r : ref, ∑ i : X, ‖(liftRef M *ᵥ ψ.ofLp) (i, r)‖ ^ 2 := Finset.sum_comm
    have hswap2 : ∑ i : X, ∑ r : ref, ‖ψ.ofLp (i, r)‖ ^ 2 =
        ∑ r : ref, ∑ i : X, ‖ψ.ofLp (i, r)‖ ^ 2 := Finset.sum_comm
    rw [hswap1, hswap2, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    let v : EuclideanSpace ℂ X := WithLp.toLp 2 (fun i => ψ.ofLp (i, r))
    have hv_eq : ∀ i : X, (liftRef M *ᵥ ψ.ofLp) (i, r) = (M *ᵥ v.ofLp) i := by
      intro i
      simp only [Matrix.mulVec, dotProduct, liftRef, Matrix.of_apply, Fintype.sum_prod_type, v]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single r]
      · simp
      · intro r' _ hr'; simp [Ne.symm hr']
      · simp
    simp_rw [hv_eq]
    have hslice : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M v‖ ≤ ‖M‖ * ‖v‖ := by
      have h := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) M) v
      rwa [Matrix.l2_opNorm_toEuclideanCLM] at h
    have hslice_sq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M v‖ ^ 2 ≤ ‖M‖ ^ 2 * ‖v‖ ^ 2 := by
      nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) M v), norm_nonneg M, norm_nonneg v]
    simpa only [EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanCLM, v] using hslice_sq
  change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := ref) M) ψ‖ ≤ ‖M‖ * ‖ψ‖
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := ref) M) ψ),
    mul_nonneg (norm_nonneg M) (norm_nonneg ψ)]

open scoped Matrix.Norms.L2Operator in
/-- **Clean-workspace vector-error bound with arbitrary entangled reference (`app_general_circuits.tex` L58–60):**
    If `V` is unitary on `w × d` and `‖zeroBlock V - U‖ ≤ ε` for unitary `U`, then for EVERY
    finite reference system `ref` and unit vector `ψ : EuclideanSpace ℂ (d × ref)`,
    `‖(V ⊗ I_ref)(|0_w⟩ ⊗ ψ) - |0_w⟩ ⊗ ((U ⊗ I_ref) ψ)‖^2 ≤ 2 * ε`. -/
theorem clean_step_vec_error {w d ref : Type} [Fintype w] [DecidableEq w] [Zero w]
    [Fintype d] [DecidableEq d] [Fintype ref] [DecidableEq ref]
    {V : Matrix (w × d) (w × d) ℂ} (hV : V ∈ Matrix.unitaryGroup (w × d) ℂ)
    {U : Matrix d d ℂ} (hU : U ∈ Matrix.unitaryGroup d ℂ)
    {ε : ℝ} (hε : ‖zeroBlock V - U‖ ≤ ε)
    (ψ : EuclideanSpace ℂ (d × ref)) (hψ : ‖ψ‖ = 1) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := ref) V) (embedClean ψ) -
      embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := ref) U) ψ)‖ ^ 2 ≤ 2 * ε := by
  set φ_out := Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := ref) V) (embedClean ψ)
  set φ_id := embedClean (w := w) (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := ref) U) ψ)
  have hout_norm : ‖φ_out‖ = 1 := by
    rw [unitary_mulVec_norm (liftWorkRef_unitary hV), embedClean_norm, hψ]
  have hid_norm : ‖φ_id‖ = 1 := by
    rw [embedClean_norm, unitary_mulVec_norm (liftRef_unitary hU), hψ]
  -- Expand `‖φ_out - φ_id‖^2 = ‖φ_out‖^2 + ‖φ_id‖^2 - 2 Re⟨φ_id, φ_out⟩ = 2 - 2 Re⟨φ_id, φ_out⟩`
  have hsq : ‖φ_out - φ_id‖ ^ 2 = 2 - 2 * RCLike.re (@inner ℂ _ _ φ_id φ_out) := by
    have h := norm_sub_sq (𝕜 := ℂ) φ_out φ_id
    rw [hout_norm, hid_norm] at h
    have hre : RCLike.re (@inner ℂ _ _ φ_out φ_id) = RCLike.re (@inner ℂ _ _ φ_id φ_out) := by
      have hconj := inner_conj_symm (𝕜 := ℂ) φ_id φ_out
      rw [← hconj]
      exact (Complex.conj_re _).symm
    linarith [h, hre]
  -- Identify `⟨φ_id, φ_out⟩ = ⟨(U ⊗ I)ψ, (zeroBlock V ⊗ I)ψ⟩`
  set uψ := Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := ref) U) ψ
  set gψ := Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := ref) (zeroBlock V)) ψ
  have hinner_eq : @inner ℂ _ _ φ_id φ_out = @inner ℂ _ _ uψ gψ := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (0 : w)]
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
      have h1 : φ_id.ofLp (0, (i, r)) = uψ.ofLp (i, r) := by simp [φ_id, embedClean, uψ]
      have h2 : φ_out.ofLp (0, (i, r)) = gψ.ofLp (i, r) := by
        simp only [φ_out, gψ, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
          liftWorkRef, liftRef, Matrix.of_apply, embedClean, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single (0 : w)]
        · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r' _ => ?_
          by_cases hrr : r = r' <;> simp [hrr, zeroBlock_apply]
        · intro b _ hb
          refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun r' _ => ?_
          simp [hb]
        · simp
      rw [h1, h2]
    · intro b _ hb
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun r _ => ?_
      simp [φ_id, embedClean, hb]
    · simp
  -- `1 - Re⟨uψ, gψ⟩ = Re⟨uψ, uψ - gψ⟩ ≤ ‖uψ‖ * ‖(U - zeroBlock V) ⊗ I‖ * ‖ψ‖ ≤ ε`
  have h1_eq : (1 : ℝ) = RCLike.re (@inner ℂ _ _ uψ uψ) := by
    have hu : ‖uψ‖ = 1 := by rw [unitary_mulVec_norm (liftRef_unitary hU), hψ]
    have hi := inner_self_eq_norm_sq (𝕜 := ℂ) uψ
    rw [hu, one_pow] at hi
    exact hi.symm
  have hsub : 1 - RCLike.re (@inner ℂ _ _ φ_id φ_out) = RCLike.re (@inner ℂ _ _ uψ (uψ - gψ)) := by
    rw [hinner_eq, h1_eq, inner_sub_right, map_sub]
  have hcs : RCLike.re (@inner ℂ _ _ uψ (uψ - gψ)) ≤ ε := by
    have hu : ‖uψ‖ = 1 := by rw [unitary_mulVec_norm (liftRef_unitary hU), hψ]
    have hdiff_eq : uψ - gψ =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := ref) (U - zeroBlock V)) ψ := by
      ext ⟨i, r⟩
      simp only [uψ, gψ, PiLp.sub_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
        liftRef, Matrix.of_apply, Matrix.sub_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hrr : r = p.2 <;> simp [hrr, sub_mul]
    have hnorm_diff : ‖uψ - gψ‖ ≤ ε := by
      rw [hdiff_eq]
      calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := ref) (U - zeroBlock V)) ψ‖
          ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := ref) (U - zeroBlock V))‖ * ‖ψ‖ :=
            ContinuousLinearMap.le_opNorm _ ψ
        _ = ‖liftRef (ref := ref) (U - zeroBlock V)‖ * 1 := by
            rw [Matrix.l2_opNorm_toEuclideanCLM, hψ]
        _ ≤ ‖U - zeroBlock V‖ := by rw [mul_one]; exact liftRef_opNorm_le _
        _ = ‖zeroBlock V - U‖ := norm_sub_rev _ _
        _ ≤ ε := hε
    calc RCLike.re (@inner ℂ _ _ uψ (uψ - gψ))
        ≤ ‖@inner ℂ _ _ uψ (uψ - gψ)‖ := RCLike.re_le_norm _
      _ ≤ ‖uψ‖ * ‖uψ - gψ‖ := norm_inner_le_norm _ _
      _ = ‖uψ - gψ‖ := by rw [hu, one_mul]
      _ ≤ ε := hnorm_diff
  linarith

open scoped Matrix.Norms.L2Operator in
/-- Clean-workspace vector-error telescoping over `r` iterated applications reusing workspace `w`. -/
theorem clean_iter_vec_error {w d ref : Type} [Fintype w] [DecidableEq w] [Zero w]
    [Fintype d] [DecidableEq d] [Fintype ref] [DecidableEq ref]
    {V : Matrix (w × d) (w × d) ℂ} (hV : V ∈ Matrix.unitaryGroup (w × d) ℂ)
    {U : Matrix d d ℂ} (hU : U ∈ Matrix.unitaryGroup d ℂ)
    {η : ℝ} (hstep : ∀ φ : EuclideanSpace ℂ (d × ref), ‖φ‖ = 1 →
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := ref) V) (embedClean φ) -
        embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := ref) U) φ)‖ ≤ η) :
    ∀ (r : ℕ) (ψ : EuclideanSpace ℂ (d × ref)), ‖ψ‖ = 1 →
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := ref) (V ^ r)) (embedClean ψ) -
        embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := ref) (U ^ r)) ψ)‖ ≤
      (r : ℝ) * η
  | 0, ψ, _ => by
      have h1 : liftWorkRef (ref := ref) (1 : Matrix (w × d) (w × d) ℂ) = 1 := by
        ext ⟨b₁, x₁, r₁⟩ ⟨b₂, x₂, r₂⟩; by_cases hr : r₁ = r₂ <;> simp [liftWorkRef, Matrix.one_apply, hr]
      have h2 : liftRef (ref := ref) (1 : Matrix d d ℂ) = 1 := by
        ext ⟨x₁, r₁⟩ ⟨x₂, r₂⟩; by_cases hr : r₁ = r₂ <;> simp [liftRef, Matrix.one_apply, hr]
      simp [pow_zero, h1, h2]
  | r + 1, ψ, hψ => by
      have hih := clean_iter_vec_error hV hU hstep r ψ hψ
      set Urψ := Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := ref) (U ^ r)) ψ
      have hUr_u : U ^ r ∈ Matrix.unitaryGroup d ℂ := Submonoid.pow_mem _ hU r
      have hUrψ_norm : ‖Urψ‖ = 1 := by
        rw [unitary_mulVec_norm (liftRef_unitary hUr_u), hψ]
      have hlast := hstep Urψ hUrψ_norm
      have hmulV : Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := ref) (V ^ (r + 1))) (embedClean ψ) =
          Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := ref) V)
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := ref) (V ^ r)) (embedClean ψ)) := by
        rw [pow_succ', liftWorkRef_mul]
        ext p
        simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec]
      have hmulU : Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := ref) (U ^ (r + 1))) ψ =
          Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := ref) U) Urψ := by
        rw [pow_succ', liftRef_mul]
        ext p
        simp only [Urψ, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec]
      rw [hmulV, hmulU]
      set a := Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := ref) V)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := ref) (V ^ r)) (embedClean ψ))
      set b := Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := ref) V) (embedClean Urψ)
      set c := embedClean (w := w) (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := ref) U) Urψ)
      have hab : ‖a - b‖ ≤ (r : ℝ) * η := by
        have hlin : a - b = Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := ref) V)
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := ref) (V ^ r)) (embedClean ψ) -
              embedClean Urψ) := by
          rw [map_sub]
        rw [hlin, unitary_mulVec_norm (liftWorkRef_unitary hV)]
        exact hih
      have htri : ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := norm_sub_le_norm_sub_add_norm_sub a b c
      push_cast
      linarith

/-- Resource tally for clean Hamiltonian simulation (`lem:clean-sim`). -/
structure CleanSimResources (a r m : ℕ) where
  /-- Controlled calls and inverses to `U_A` (`3 * r * m`: 3 Taylor-LCU blocks per OAA step). -/
  controlledCalls : ℕ
  /-- Other elementary gates across `r` OAA steps. -/
  otherGates : ℕ
  /-- Clean workspace qubits (`a` shared + counter + PREP + zero-padding bit). -/
  cleanQubits : ℕ

/-- Concrete resource tally matching `lem:clean-sim`. -/
def cleanSimResources (a r m : ℕ) : CleanSimResources a r m :=
  { controlledCalls := 3 * r * m
    otherGates := 3 * r * (m * (4 * a + 6 * counterBits m + 2) + 8 * (m + 2)) + 2 * r * (a + counterBits m + Nat.clog 2 (m + 2) + 1)
    cleanQubits := a + counterBits m + Nat.clog 2 (m + 2) + 1 }

/-- One OAA-boosted Taylor simulation step unitary `-W R W† R W` for time step `x = t / r`. -/
def cleanSimStepUnitary {m : ℕ} {A d : Type} [Fintype A] [DecidableEq A] [Zero A]
    [Fintype d] [DecidableEq d]
    (U_A : Matrix (A × d) (A × d) ℂ) (x : ℝ) :
    Matrix (TaylorAnc m A × d) (TaylorAnc m A × d) ℂ :=
  let W := taylorLCUUnitary (m := m) U_A x
  let R : Matrix (TaylorAnc m A × d) (TaylorAnc m A × d) ℂ := cleanReflect
  (-W) * R * Wᴴ * R * W

/-- Full `r`-step clean-workspace simulation unitary `(cleanSimStepUnitary U_A (t / r)) ^ r`. -/
def cleanSimUnitary {A d : Type} [Fintype A] [DecidableEq A] [Zero A]
    [Fintype d] [DecidableEq d]
    (U_A : Matrix (A × d) (A × d) ℂ) (t : ℝ) (r m : ℕ) :
    Matrix (TaylorAnc m A × d) (TaylorAnc m A × d) ℂ :=
  (cleanSimStepUnitary (m := m) U_A (t / (r : ℝ))) ^ r

open scoped Matrix.Norms.L2Operator in
/-- **Lemma H.7 (`lem:clean-sim`):**
    Given a Hermitian zero block `A = zeroBlock U_A` on `a` auxiliaries, time `t : ℝ` (in
    particular any rational `t`), and accuracy `0 < ξ < 1`, put `r = max 1 ⌈2 |t|⌉₊` and
    `m = ⌈2 log_2(4 r / ξ)⌉₊`. Then `V = cleanSimUnitary U_A t r m` is unitary on
    `TaylorAnc m (QubitVec a) × d` and for EVERY finite reference system `ref` and EVERY unit
    vector `ψ : EuclideanSpace ℂ (d × ref)`,
    `‖(V ⊗ I_ref)(|0⟩ ⊗ ψ) - |0⟩ ⊗ ((e^{-i t A} ⊗ I_ref) ψ)‖ ≤ ξ`,
    using `3 * r * m = O(r * m)` controlled calls/inverses, `O(r * m * (a + log m))` other gates,
    and `O(a + log m)` clean workspace qubits. -/
theorem lem_clean_sim {a : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (U_A : Matrix (QubitVec a × d) (QubitVec a × d) ℂ)
    (hU : U_A ∈ Matrix.unitaryGroup (QubitVec a × d) ℂ)
    (A : HermitianMat d ℂ) (hA : zeroBlock U_A = A.mat)
    (t ξ : ℝ) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    let r : ℕ := max 1 ⌈2 * |t|⌉₊
    let m : ℕ := ⌈2 * Real.logb 2 (4 * (r : ℝ) / ξ)⌉₊
    let V := cleanSimUnitary U_A t r m
    V ∈ Matrix.unitaryGroup (TaylorAnc m (QubitVec a) × d) ℂ ∧
    (∀ (ref : Type) [Fintype ref] [DecidableEq ref]
      (ψ : EuclideanSpace ℂ (d × ref)), ‖ψ‖ = 1 →
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := ref) V) (embedClean ψ) -
        embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ)
          (liftRef (ref := ref) (unitaryEvol A t)) ψ)‖ ≤ ξ) ∧
    (let res := cleanSimResources a r m;
      res.controlledCalls = 3 * r * m ∧
      (res.otherGates : ℝ) ≤ 120 * (r : ℝ) * (m : ℝ) * ((a : ℝ) + paperLog (m : ℝ)) ∧
      (res.cleanQubits : ℝ) ≤ 10 * ((a : ℝ) + paperLog (m : ℝ))) := by
  intro r m V
  have hr1 : 1 ≤ r := le_max_left 1 _
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hx_le : |t / (r : ℝ)| ≤ 1 / 2 := by
    have hceil : 2 * |t| ≤ (⌈2 * |t|⌉₊ : ℝ) := Nat.le_ceil _
    have hrmax : (⌈2 * |t|⌉₊ : ℝ) ≤ (r : ℝ) := by exact_mod_cast le_max_right 1 ⌈2 * |t|⌉₊
    rw [abs_div, abs_of_pos hr_pos, div_le_iff₀ hr_pos]
    linarith
  have hAnorm : ‖A.mat‖ ≤ 1 := by
    rw [← hA]; exact zeroBlock_norm_le_one hU
  set x : ℝ := t / (r : ℝ)
  set W := taylorLCUUnitary (m := m) U_A x
  set Vstep := cleanSimStepUnitary (m := m) U_A x
  have hW_u : W ∈ Matrix.unitaryGroup (TaylorAnc m (QubitVec a) × d) ℂ :=
    taylorLCUUnitary_unitary hU hx_le
  have hUx_u : unitaryEvol A x ∈ Matrix.unitaryGroup d ℂ := unitaryEvol_unitary A x
  have hoaa := oblivious_aa_cubic_block hW_u hUx_u
  have hVstep_u : Vstep ∈ Matrix.unitaryGroup (TaylorAnc m (QubitVec a) × d) ℂ := hoaa.1
  have hV_u : V ∈ Matrix.unitaryGroup (TaylorAnc m (QubitVec a) × d) ℂ :=
    Submonoid.pow_mem _ hVstep_u r
  -- Truncation error `‖zeroBlock W - (1/2) U_x‖ ≤ 2^(-m-1)`
  have htrunc : ‖zeroBlock W - (1 / 2 : ℂ) • unitaryEvol A x‖ ≤ (2 : ℝ) ^ (-(m : ℤ) - 1) := by
    rw [taylorLCUUnitary_zeroBlock U_A hx_le, hA]
    exact taylor_truncation_error A hAnorm hx_le m
  -- OAA block error `‖zeroBlock Vstep - U_x‖ ≤ 5 * 2^(-m) ≤ 8 * 2^(-m)`
  have hblock : ‖zeroBlock Vstep - unitaryEvol A x‖ ≤ 8 * (2 : ℝ) ^ (-(m : ℤ)) :=
    (hoaa.2.2.2 m htrunc).1.trans (hoaa.2.2.2 m htrunc).2
  -- Show `16 * 2^(-m) ≤ (ξ / r)^2` and `4 ≤ m`
  have hratio_gt : 4 < 4 * (r : ℝ) / ξ := by
    have hr_ge1 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    rw [lt_div_iff₀ hξ0]
    nlinarith
  have hlog_gt : 2 < Real.logb 2 (4 * (r : ℝ) / ξ) := by
    have h4eq : (2 : ℝ) = Real.logb 2 (4 : ℝ) := by
      have h : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
      rw [h, Real.logb_pow, Real.logb_self_eq_one one_lt_two]; ring
    conv_lhs => rw [h4eq]
    exact Real.logb_lt_logb one_lt_two (by norm_num) hratio_gt
  have hm_ge4 : 4 ≤ m := by
    have h1 : (4 : ℝ) < 2 * Real.logb 2 (4 * (r : ℝ) / ξ) := by linarith
    have h2 : (4 : ℝ) < (m : ℝ) := lt_of_lt_of_le h1 (Nat.le_ceil _)
    exact_mod_cast h2.le
  have h16_le : 16 * (2 : ℝ) ^ (-(m : ℤ)) ≤ (ξ / (r : ℝ)) ^ 2 := by
    have hm_ge : 2 * Real.logb 2 (4 * (r : ℝ) / ξ) ≤ (m : ℝ) := Nat.le_ceil _
    have hpow_le : (4 * (r : ℝ) / ξ) ^ 2 ≤ (2 : ℝ) ^ (m : ℝ) := by
      have hpos : 0 < 4 * (r : ℝ) / ξ := by positivity
      have hbase : (4 * (r : ℝ) / ξ) ^ 2 = (2 : ℝ) ^ (2 * Real.logb 2 (4 * (r : ℝ) / ξ)) := by
        rw [mul_comm (2 : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_logb (by norm_num) (by norm_num) hpos, Real.rpow_two]
      rw [hbase]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hm_ge
    have hpow_z : (2 : ℝ) ^ (m : ℝ) = (2 : ℝ) ^ m := Real.rpow_natCast 2 m
    rw [hpow_z] at hpow_le
    rw [_root_.zpow_neg, zpow_natCast]
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    rw [mul_inv_le_iff₀ h2m_pos]
    have hsq : (ξ / (r : ℝ)) ^ 2 * (4 * (r : ℝ) / ξ) ^ 2 = 16 := by
      field_simp [hξ0.ne', hr_pos.ne']; ring
    calc (16 : ℝ) = (ξ / (r : ℝ)) ^ 2 * (4 * (r : ℝ) / ξ) ^ 2 := hsq.symm
      _ ≤ (ξ / (r : ℝ)) ^ 2 * (2 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_left hpow_le (sq_nonneg _)
  -- Iterated unitary power equals `unitaryEvol A t`
  have hUx_pow : (unitaryEvol A x) ^ r = unitaryEvol A t := by
    have hpow_gen : ∀ k : ℕ, (unitaryEvol A x) ^ k = unitaryEvol A ((k : ℝ) * x) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          rw [pow_succ, ih, ← unitaryEvol_add]
          congr 1; push_cast; ring
    rw [hpow_gen r]
    congr 1
    dsimp only [x]
    exact mul_div_cancel₀ t hr_pos.ne'
  refine ⟨hV_u, ?_, ?_⟩
  · intro ref _ _ ψ hψ
    have hstep : ∀ φ : EuclideanSpace ℂ (d × ref), ‖φ‖ = 1 →
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := ref) Vstep) (embedClean φ) -
          embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := ref) (unitaryEvol A x)) φ)‖ ≤
          ξ / (r : ℝ) := by
      intro φ hφ
      have hsq := clean_step_vec_error (ref := ref) hVstep_u hUx_u hblock φ hφ
      have hsq' : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := ref) Vstep) (embedClean φ) -
          embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := ref) (unitaryEvol A x)) φ)‖ ^ 2 ≤
          (ξ / (r : ℝ)) ^ 2 := by linarith
      have hnn : 0 ≤ ξ / (r : ℝ) := div_nonneg hξ0.le hr_pos.le
      nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := ref) Vstep)
        (embedClean φ) - embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ)
        (liftRef (ref := ref) (unitaryEvol A x)) φ))]
    have htot := clean_iter_vec_error hVstep_u hUx_u hstep r ψ hψ
    rw [hUx_pow, mul_div_cancel₀ ξ hr_pos.ne'] at htot
    exact htot
  · dsimp only [cleanSimResources]
    have hpl_ge1 : 1 ≤ paperLog (m : ℝ) := paperLog_ge_one _
    have hpl_2m : paperLog (2 * (m : ℝ)) ≤ 2 * paperLog (m : ℝ) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
      have hmul := paperLog_mul_le (show (1 : ℝ) ≤ 2 by norm_num) hm1
      have hlog2 : paperLog 2 = 1 := by
        rw [paperLog_eq_logb le_rfl, Real.logb_self_eq_one one_lt_two]
      linarith
    have hcb : (counterBits m : ℝ) ≤ 4 * paperLog (m : ℝ) := by
      have h1 := counterBits_le_two_mul_paperLog m
      linarith
    have hcl : (Nat.clog 2 (m + 2) : ℝ) ≤ 4 * paperLog (m : ℝ) := by
      have hle : Nat.clog 2 (m + 2) ≤ Nat.clog 2 (2 * m) := Nat.clog_mono_right 2 (by omega)
      have h1 : (Nat.clog 2 (m + 2) : ℝ) ≤ (Nat.clog 2 (2 * m) : ℝ) := by exact_mod_cast hle
      have h2 := clog_two_le_two_mul_paperLog (2 * m)
      have hcast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; rfl
      rw [hcast] at h2
      linarith
    refine ⟨rfl, ?_, ?_⟩
    · push_cast
      have hm_ge4R : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge4
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := hr_pos.le
      have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hinner1 : 3 * ((m : ℝ) * (4 * (a : ℝ) + 6 * (counterBits m : ℝ) + 2) + 8 * ((m : ℝ) + 2)) ≤
          115 * (m : ℝ) * ((a : ℝ) + paperLog (m : ℝ)) := by
        have hstep1 : 4 * (a : ℝ) + 6 * (counterBits m : ℝ) + 2 ≤
            26 * ((a : ℝ) + paperLog (m : ℝ)) := by linarith
        have hstep1m : (m : ℝ) * (4 * (a : ℝ) + 6 * (counterBits m : ℝ) + 2) ≤
            26 * (m : ℝ) * ((a : ℝ) + paperLog (m : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hstep1 hm0
          linarith
        have hstep2 : 8 * ((m : ℝ) + 2) ≤ 12 * (m : ℝ) := by linarith
        have hstep3 : 12 * (m : ℝ) ≤ 12 * (m : ℝ) * ((a : ℝ) + paperLog (m : ℝ)) := by nlinarith
        linarith
      have hinner2 : 2 * ((a : ℝ) + (counterBits m : ℝ) + (Nat.clog 2 (m + 2) : ℝ) + 1) ≤
          5 * (m : ℝ) * ((a : ℝ) + paperLog (m : ℝ)) := by
        have h1 : 2 * ((a : ℝ) + (counterBits m : ℝ) + (Nat.clog 2 (m + 2) : ℝ) + 1) ≤
            18 * ((a : ℝ) + paperLog (m : ℝ)) := by linarith
        have h2 : 18 * ((a : ℝ) + paperLog (m : ℝ)) ≤ 5 * (m : ℝ) * ((a : ℝ) + paperLog (m : ℝ)) := by
          nlinarith
        linarith
      nlinarith
    · push_cast
      linarith

end CleanSimulation

/-! ## Section 3: Fejér-`c` Phase Tail, Grouped Commuting Powers & Lemma H.1 (`lem:projective-phase`) -/

section ProjectivePhase

/-- Fejér-type window polynomial `f(z) = m⁻¹ ∑_{j=0}^{m-1} z^j` (`app_general_circuits.tex` L74). -/
def fejerF (m : ℕ) (z : ℂ) : ℂ :=
  (m : ℂ)⁻¹ * ∑ j ∈ Finset.range m, z ^ j

/-- Exact `c`-fold convolution coefficients `a_j` of `f(z)^c = ∑_j a_j z^j`. -/
def fejerConvCoeff (m : ℕ) : ℕ → ℕ → ℝ
  | 0, j => if j = 0 then 1 else 0
  | c + 1, j =>
      ∑ k ∈ Finset.range (j + 1),
        fejerConvCoeff m c k * (if j - k < m then (m : ℝ)⁻¹ else 0)

lemma fejerConvCoeff_nonneg (m : ℕ) : ∀ c j, 0 ≤ fejerConvCoeff m c j
  | 0, j => by unfold fejerConvCoeff; split_ifs <;> norm_num
  | c + 1, j => by
      unfold fejerConvCoeff
      refine Finset.sum_nonneg fun k _ => mul_nonneg (fejerConvCoeff_nonneg m c k) ?_
      split_ifs <;> positivity

lemma fejerConvCoeff_eq_zero_of_gt {m : ℕ} (hm : 0 < m) :
    ∀ c j, c * (m - 1) < j → fejerConvCoeff m c j = 0
  | 0, j, hj => by
      have hj0 : j ≠ 0 := by omega
      simp [fejerConvCoeff, hj0]
  | c + 1, j, hj => by
      unfold fejerConvCoeff
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_range] at hk
      by_cases hkc : c * (m - 1) < k
      · rw [fejerConvCoeff_eq_zero_of_gt hm c k hkc, zero_mul]
      · have hmul : (c + 1) * (m - 1) = c * (m - 1) + (m - 1) := by ring
        have hnot : ¬ j - k < m := by omega
        simp [hnot]

lemma fejerConvCoeff_genFun_tight {m : ℕ} (hm : 0 < m) :
    ∀ (c : ℕ) (z : ℂ),
      ∑ j ∈ Finset.range (c * (m - 1) + 1), (fejerConvCoeff m c j : ℂ) * z ^ j =
        (fejerF m z) ^ c
  | 0, z => by simp [fejerConvCoeff]
  | c + 1, z => by
      have hih := fejerConvCoeff_genFun_tight hm c z
      rw [pow_succ, ← hih]
      unfold fejerF
      -- Expand LHS convolution sum
      have hlhs :
          ∑ j ∈ Finset.range ((c + 1) * (m - 1) + 1),
              (fejerConvCoeff m (c + 1) j : ℂ) * z ^ j =
          ∑ k ∈ Finset.range (c * (m - 1) + 1),
            ∑ j ∈ Finset.range ((c + 1) * (m - 1) + 1),
              if k ≤ j ∧ j - k < m then
                (fejerConvCoeff m c k : ℂ) * (m : ℂ)⁻¹ * z ^ j
              else 0 := by
        have hstep1 :
            ∑ j ∈ Finset.range ((c + 1) * (m - 1) + 1),
                (fejerConvCoeff m (c + 1) j : ℂ) * z ^ j =
            ∑ j ∈ Finset.range ((c + 1) * (m - 1) + 1),
              ∑ k ∈ Finset.range (c * (m - 1) + 1),
                if k ≤ j ∧ j - k < m then
                  (fejerConvCoeff m c k : ℂ) * (m : ℂ)⁻¹ * z ^ j
                else 0 := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_range] at hj
          simp only [fejerConvCoeff, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
          have heq1 :
              ∑ k ∈ Finset.range (j + 1),
                  (fejerConvCoeff m c k : ℂ) *
                    (((if j - k < m then (m : ℝ)⁻¹ else 0 : ℝ) : ℂ)) * z ^ j =
              ∑ k ∈ Finset.range (j + 1),
                  if k ≤ j ∧ j - k < m then
                    (fejerConvCoeff m c k : ℂ) * (m : ℂ)⁻¹ * z ^ j
                  else 0 := by
            refine Finset.sum_congr rfl fun k hk => ?_
            rw [Finset.mem_range] at hk
            have hkj : k ≤ j := by omega
            by_cases hjk : j - k < m
            · simp [hkj, hjk]
            · simp [hkj, hjk]
          rw [heq1]
          let N := max (j + 1) (c * (m - 1) + 1)
          have hs1 : ∑ k ∈ Finset.range (j + 1),
                (if k ≤ j ∧ j - k < m then
                  (fejerConvCoeff m c k : ℂ) * (m : ℂ)⁻¹ * z ^ j
                else 0) =
              ∑ k ∈ Finset.range N,
                (if k ≤ j ∧ j - k < m then
                  (fejerConvCoeff m c k : ℂ) * (m : ℂ)⁻¹ * z ^ j
                else 0) := by
            refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun k _ hk => ?_
            rw [Finset.mem_range] at hk
            have hnot : ¬ k ≤ j := by omega
            simp [hnot]
          have hs2 : ∑ k ∈ Finset.range (c * (m - 1) + 1),
                (if k ≤ j ∧ j - k < m then
                  (fejerConvCoeff m c k : ℂ) * (m : ℂ)⁻¹ * z ^ j
                else 0) =
              ∑ k ∈ Finset.range N,
                (if k ≤ j ∧ j - k < m then
                  (fejerConvCoeff m c k : ℂ) * (m : ℂ)⁻¹ * z ^ j
                else 0) := by
            refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun k _ hk => ?_
            rw [Finset.mem_range] at hk
            have hgt : c * (m - 1) < k := by omega
            simp [fejerConvCoeff_eq_zero_of_gt hm c k hgt]
          rw [hs1, ← hs2]
        rw [hstep1, Finset.sum_comm]
      rw [hlhs]
      -- Match each `k`-slice with `r ∈ range m` via `j = k + r`
      have hcomm :
          (∑ k ∈ Finset.range (c * (m - 1) + 1), (fejerConvCoeff m c k : ℂ) * z ^ k) *
            ((m : ℂ)⁻¹ * ∑ r ∈ Finset.range m, z ^ r) =
          ∑ k ∈ Finset.range (c * (m - 1) + 1),
            ∑ r ∈ Finset.range m, (fejerConvCoeff m c k : ℂ) * (m : ℂ)⁻¹ * z ^ (k + r) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [pow_add]; ring
      rw [hcomm]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun r _ => k + r) ?_ ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_range] at hr
        rw [Finset.mem_filter, Finset.mem_range]
        have hmul : (c + 1) * (m - 1) = c * (m - 1) + (m - 1) := by ring
        refine ⟨by omega, by omega, by omega⟩
      · intro r₁ _ r₂ _ h; omega
      · intro j hj
        rw [Finset.mem_filter, Finset.mem_range] at hj
        exact ⟨j - k, Finset.mem_range.mpr hj.2.2, by omega⟩
      · intro r _; rfl

lemma fejerConvCoeff_genFun {m : ℕ} (hm : 0 < m) (c D : ℕ) (hD : c * (m - 1) < D) (z : ℂ) :
    ∑ j ∈ Finset.range D, (fejerConvCoeff m c j : ℂ) * z ^ j = (fejerF m z) ^ c := by
  rw [← fejerConvCoeff_genFun_tight hm c z]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
  rw [Finset.mem_range] at hj
  rw [fejerConvCoeff_eq_zero_of_gt hm c j (by omega)]
  simp

lemma fejerConvCoeff_sum_one {m c D : ℕ} (hm : 0 < m) (hD : c * (m - 1) < D) :
    ∑ j ∈ Finset.range D, fejerConvCoeff m c j = 1 := by
  have hC := fejerConvCoeff_genFun hm c D hD 1
  have hf1 : fejerF m 1 = 1 := by
    unfold fejerF
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact inv_mul_cancel₀ hmC
  rw [hf1, one_pow] at hC
  have hre : ((∑ j ∈ Finset.range D, fejerConvCoeff m c j : ℝ) : ℂ) = 1 := by
    simpa [Complex.ofReal_sum] using hC
  exact Complex.ofReal_injective hre

/-- Cauchy-Schwarz lower bound on squared convolution amplitudes (`app_general_circuits.tex` L84):
    `1 / (c * m) ≤ ∑_{j < D} a_j^2` whenever `0 < c`, `0 < m`, `c * m ≤ D`. -/
lemma fejerConvCoeff_sq_sum_ge {m c D : ℕ} (hm : 0 < m) (hc : 0 < c) (hD : c * m ≤ D) :
    (1 : ℝ) / ((c : ℝ) * (m : ℝ)) ≤ ∑ j ∈ Finset.range D, (fejerConvCoeff m c j) ^ 2 := by
  have hlt : c * (m - 1) < c * m := by
    have : m - 1 < m := by omega
    exact Nat.mul_lt_mul_of_pos_left this hc
  have hsum1 : ∑ j ∈ Finset.range (c * m), fejerConvCoeff m c j = 1 :=
    fejerConvCoeff_sum_one hm hlt
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.range (c * m))
    (f := fun _ => (1 : ℝ)) (g := fun j => fejerConvCoeff m c j)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    hsum1, Nat.cast_mul] at hcs
  have hmono : ∑ j ∈ Finset.range (c * m), (fejerConvCoeff m c j) ^ 2 ≤
      ∑ j ∈ Finset.range D, (fejerConvCoeff m c j) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hD) (fun _ _ _ => sq_nonneg _)
  have hcm_pos : (0 : ℝ) < (c : ℝ) * (m : ℝ) := by positivity
  rw [div_le_iff₀' hcm_pos]
  linarith [mul_le_mul_of_nonneg_left hmono hcm_pos.le]

/-- Root-of-unity orthogonality on `Fin D`. -/
lemma dft_root_orthog {D : ℕ} (hD : 0 < D) (j l : Fin D) :
    ∑ y : Fin D, Complex.exp (2 * Real.pi * Complex.I * ((l.val : ℂ) - (j.val : ℂ)) *
        (y.val : ℂ) / (D : ℂ)) = if j = l then (D : ℂ) else 0 := by
  by_cases hjl : j = l
  · subst hjl
    simp only [sub_self, mul_zero, zero_mul, zero_div, Complex.exp_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ↓reduceIte]
  · simp only [hjl, ↓reduceIte]
    set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((l.val : ℂ) - (j.val : ℂ)) / (D : ℂ))
    have hpow : ∀ y : ℕ, ω ^ y =
        Complex.exp (2 * Real.pi * Complex.I * ((l.val : ℂ) - (j.val : ℂ)) * (y : ℂ) / (D : ℂ)) := by
      intro y
      rw [← Complex.exp_nat_mul]
      congr 1; ring
    have hsum_eq : ∑ y : Fin D, Complex.exp (2 * Real.pi * Complex.I *
        ((l.val : ℂ) - (j.val : ℂ)) * (y.val : ℂ) / (D : ℂ)) =
        ∑ y ∈ Finset.range D, ω ^ y := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun y _ => (hpow y.val).symm
    rw [hsum_eq]
    have hω_ne : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨n, hn⟩
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
        exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hDC : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
      have heqC : ((l.val : ℂ) - (j.val : ℂ)) = (n : ℂ) * (D : ℂ) := by
        have hmul := congrArg (fun z => z * (D : ℂ)) hn
        have hsimp : 2 * ↑Real.pi * Complex.I * (↑l.val - ↑j.val) / ↑D * ↑D =
            (2 * ↑Real.pi * Complex.I) * (↑l.val - ↑j.val) := by
          field_simp [hDC]
        rw [hsimp] at hmul
        have hrhs : ↑n * (2 * ↑Real.pi * Complex.I) * ↑D =
            (2 * ↑Real.pi * Complex.I) * (↑n * ↑D) := by ring
        rw [hrhs] at hmul
        exact mul_left_cancel₀ h2piI hmul
      have heqZ : (l.val : ℤ) - (j.val : ℤ) = n * (D : ℤ) := by
        have hcast : (((l.val : ℤ) - (j.val : ℤ) : ℤ) : ℂ) = (((n * (D : ℤ) : ℤ) : ℂ)) := by
          simpa using heqC
        exact Int.cast_injective hcast
      have hneZ : (l.val : ℤ) - (j.val : ℤ) ≠ 0 := by
        intro h0; exact hjl (Fin.ext (by omega))
      have hn0 : n ≠ 0 := by
        intro h0; rw [h0, zero_mul] at heqZ; exact hneZ heqZ
      have habs_lt : |(l.val : ℤ) - (j.val : ℤ)| < (D : ℤ) := by
        rw [abs_lt]; constructor <;> omega
      have habs_ge : (D : ℤ) ≤ |n * (D : ℤ)| := by
        rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < D)]
        have hn1 : 1 ≤ |n| := Int.one_le_abs hn0
        nlinarith
      rw [heqZ] at habs_lt
      omega
    have hωD : ω ^ D = 1 := by
      rw [hpow D]
      have hDC : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
      have hexp : 2 * ↑Real.pi * Complex.I * (↑l.val - ↑j.val) * ↑D / ↑D =
          (((l.val : ℤ) - (j.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hDC]; push_cast; ring
      rw [hexp]
      exact Complex.exp_int_mul_two_pi_mul_I ((l.val : ℤ) - (j.val : ℤ))
    have hgeom := geom_sum_mul ω D
    rw [hωD, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hω_ne)

/-- Discrete Parseval identity on `Fin D` (`app_general_circuits.tex` L85). -/
theorem dft_parseval {D : ℕ} (hD : 0 < D) (b : Fin D → ℂ) :
    (D : ℝ)⁻¹ * ∑ y : Fin D,
        ‖∑ j : Fin D, b j * Complex.exp (-2 * Real.pi * Complex.I * (j.val : ℂ) * (y.val : ℂ) / (D : ℂ))‖ ^ 2 =
      ∑ j : Fin D, ‖b j‖ ^ 2 := by
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hDC : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum,
    Complex.ofReal_sum]
  have hnorm_sq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hnorm_sq]
  have hsum :
      ∑ y : Fin D,
          (∑ j : Fin D, b j * Complex.exp (-2 * ↑Real.pi * Complex.I * ↑j.val * ↑y.val / ↑D)) *
          star (∑ l : Fin D, b l * Complex.exp (-2 * ↑Real.pi * Complex.I * ↑l.val * ↑y.val / ↑D)) =
      (D : ℂ) * ∑ j : Fin D, b j * star (b j) := by
    have hexp_star : ∀ (l y : Fin D),
        star (Complex.exp (-2 * ↑Real.pi * Complex.I * ↑l.val * ↑y.val / ↑D)) =
          Complex.exp (2 * ↑Real.pi * Complex.I * ↑l.val * ↑y.val / ↑D) := by
      intro l y
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        map_natCast]
      ring
    have hexpand : ∀ y : Fin D,
        (∑ j : Fin D, b j * Complex.exp (-2 * ↑Real.pi * Complex.I * ↑j.val * ↑y.val / ↑D)) *
        star (∑ l : Fin D, b l * Complex.exp (-2 * ↑Real.pi * Complex.I * ↑l.val * ↑y.val / ↑D)) =
        ∑ j : Fin D, ∑ l : Fin D, (b j * star (b l)) *
          Complex.exp (2 * ↑Real.pi * Complex.I * (↑l.val - ↑j.val) * ↑y.val / ↑D) := by
      intro y
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [star_mul', hexp_star l y]
      have hadd : Complex.exp (-2 * ↑Real.pi * Complex.I * ↑j.val * ↑y.val / ↑D) *
          Complex.exp (2 * ↑Real.pi * Complex.I * ↑l.val * ↑y.val / ↑D) =
          Complex.exp (2 * ↑Real.pi * Complex.I * (↑l.val - ↑j.val) * ↑y.val / ↑D) := by
        rw [← Complex.exp_add]
        congr 1; ring
      calc _ = (b j * star (b l)) *
            (Complex.exp (-2 * ↑Real.pi * Complex.I * ↑j.val * ↑y.val / ↑D) *
              Complex.exp (2 * ↑Real.pi * Complex.I * ↑l.val * ↑y.val / ↑D)) := by ring
        _ = _ := by rw [hadd]
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    have hswap2 : ∀ j : Fin D,
        ∑ y : Fin D, ∑ l : Fin D, (b j * star (b l)) *
          Complex.exp (2 * ↑Real.pi * Complex.I * (↑l.val - ↑j.val) * ↑y.val / ↑D) =
        ∑ l : Fin D, (b j * star (b l)) *
          ∑ y : Fin D, Complex.exp (2 * ↑Real.pi * Complex.I * (↑l.val - ↑j.val) * ↑y.val / ↑D) := by
      intro j
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => (Finset.mul_sum _ _ _).symm
    simp_rw [hswap2, dft_root_orthog hD]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · simp [mul_comm]
    · intro l _ hl; simp [Ne.symm hl]
    · simp
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ hDC, one_mul]

/-- Principal angle reduction `wrapAngle θ ∈ [-π, π)` congruent to `θ` modulo `2π`. -/
def wrapAngle (θ : ℝ) : ℝ :=
  θ - 2 * Real.pi * (⌊(θ + Real.pi) / (2 * Real.pi)⌋ : ℝ)

lemma wrapAngle_mem (θ : ℝ) : -Real.pi ≤ wrapAngle θ ∧ wrapAngle θ < Real.pi := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  set k : ℤ := ⌊(θ + Real.pi) / (2 * Real.pi)⌋
  have h1 : (k : ℝ) ≤ (θ + Real.pi) / (2 * Real.pi) := Int.floor_le _
  have h2 : (θ + Real.pi) / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have h1' : (k : ℝ) * (2 * Real.pi) ≤ θ + Real.pi := (le_div_iff₀ h2pi).mp h1
  have h2' : θ + Real.pi < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp h2
  unfold wrapAngle
  constructor <;> linarith

lemma exp_I_wrapAngle (θ : ℝ) :
    Complex.exp (Complex.I * (wrapAngle θ : ℂ)) = Complex.exp (Complex.I * (θ : ℂ)) := by
  unfold wrapAngle
  set k : ℤ := ⌊(θ + Real.pi) / (2 * Real.pi)⌋
  have harg : Complex.I * ((θ - 2 * Real.pi * (k : ℝ) : ℝ) : ℂ) =
      Complex.I * (θ : ℂ) + ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I (-k), mul_one]

lemma wrapAngle_eq_self {θ : ℝ} (h1 : -Real.pi ≤ θ) (h2 : θ < Real.pi) :
    wrapAngle θ = θ := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have h0 : 0 ≤ (θ + Real.pi) / (2 * Real.pi) := div_nonneg (by linarith) h2pi.le
  have hlt1 : (θ + Real.pi) / (2 * Real.pi) < 1 := (div_lt_one h2pi).mpr (by linarith)
  have hfl : ⌊(θ + Real.pi) / (2 * Real.pi)⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨h0, hlt1⟩
  simp [wrapAngle, hfl]

lemma wrapAngle_sub_eq_of_small {lam θ : ℝ} (hlam : |lam| ≤ 1)
    (hx : |wrapAngle (lam - θ)| < 1 / 4) :
    |wrapAngle θ - lam| = |wrapAngle (lam - θ)| := by
  set x := wrapAngle (lam - θ)
  have hdiff_mem : -Real.pi ≤ lam - x ∧ lam - x < Real.pi := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hlam' := abs_le.mp hlam
    have hx' := abs_lt.mp hx
    constructor <;> linarith
  -- `lam - x ≡ θ (mod 2π)`, so `wrapAngle θ = wrapAngle (lam - x) = lam - x`
  have hcong : ∃ k : ℤ, θ = (lam - x) + 2 * Real.pi * (k : ℝ) := by
    refine ⟨-⌊(lam - θ + Real.pi) / (2 * Real.pi)⌋, ?_⟩
    simp only [x, wrapAngle, Int.cast_neg]
    ring
  rcases hcong with ⟨k, hk⟩
  have hwrap_shift : wrapAngle θ = wrapAngle (lam - x) := by
    rw [hk]
    unfold wrapAngle
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have harg : (lam - x + 2 * Real.pi * (k : ℝ) + Real.pi) / (2 * Real.pi) =
        (lam - x + Real.pi) / (2 * Real.pi) + (k : ℝ) := by
      field_simp [h2pi]; ring
    rw [harg, Int.floor_add_intCast]
    push_cast; ring
  rw [hwrap_shift, wrapAngle_eq_self hdiff_mem.1 hdiff_mem.2]
  have : lam - x - lam = -x := by ring
  rw [this, abs_neg]

/-- Geometric-sum off-peak bound on the Fejér window (`app_general_circuits.tex` L82–83):
    for `x ∈ [-π, π]`, `x ≠ 0`, `‖f(e^{ix})‖ ≤ π / (m |x|)`. -/
lemma fejerF_norm_le {m : ℕ} (hm : 0 < m) {x : ℝ}
    (hx1 : -Real.pi ≤ x) (hx2 : x ≤ Real.pi) (hx0 : x ≠ 0) :
    ‖fejerF m (Complex.exp (Complex.I * (x : ℂ)))‖ ≤ Real.pi / ((m : ℝ) * |x|) := by
  set z : ℂ := Complex.exp (Complex.I * (x : ℂ))
  have hz_ne : z ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨n, hn⟩
    have hre : (x : ℝ) = (n : ℝ) * (2 * Real.pi) := by
      have him := congrArg Complex.im hn
      simp at him
      linarith
    have hn0 : n ≠ 0 := by intro h0; rw [h0] at hre; simp at hre; exact hx0 hre
    have hpi : 0 < Real.pi := Real.pi_pos
    have habs_ge : 2 * Real.pi ≤ |x| := by
      rw [hre, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      nlinarith
    have habs_le : |x| ≤ Real.pi := abs_le.mpr ⟨hx1, hx2⟩
    linarith
  have hgeom : (∑ j ∈ Finset.range m, z ^ j) * (z - 1) = z ^ m - 1 := geom_sum_mul z m
  have hnum : ‖z ^ m - 1‖ ≤ 2 := by
    have hzm : ‖z ^ m‖ = 1 := by
      rw [norm_pow, Complex.norm_exp_I_mul_ofReal, one_pow]
    calc ‖z ^ m - 1‖ ≤ ‖z ^ m‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [hzm, norm_one]; norm_num
  have hden : ‖z - 1‖ = 2 * |Real.sin (x / 2)| := by
    have hfac : z - 1 = Complex.exp (Complex.I * ((x / 2 : ℝ) : ℂ)) *
        (2 * Complex.I * (Real.sin (x / 2) : ℂ)) := by
      have hsub : Complex.exp (Complex.I * ((x / 2 : ℝ) : ℂ)) -
          Complex.exp (-(Complex.I * ((x / 2 : ℝ) : ℂ))) =
          2 * Complex.I * (Real.sin (x / 2) : ℂ) := by
        have h1 : Complex.exp (Complex.I * ((x / 2 : ℝ) : ℂ)) =
            (Real.cos (x / 2) : ℂ) + (Real.sin (x / 2) : ℂ) * Complex.I := by
          rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        have h2 : Complex.exp (-(Complex.I * ((x / 2 : ℝ) : ℂ))) =
            (Real.cos (x / 2) : ℂ) - (Real.sin (x / 2) : ℂ) * Complex.I := by
          have : -(Complex.I * ((x / 2 : ℝ) : ℂ)) = ((-(x / 2) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          simp [Real.cos_neg, Real.sin_neg, sub_eq_add_neg]
        rw [h1, h2]; ring
      rw [← hsub, mul_sub, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      dsimp only [z]
      congr 2; push_cast; ring
    rw [hfac, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, norm_mul, norm_mul,
      Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hjordan : 2 * |x| / Real.pi ≤ ‖z - 1‖ := by
    rw [hden]
    have habs_half : 0 ≤ |x| / 2 ∧ |x| / 2 ≤ Real.pi / 2 := by
      have := abs_le.mpr ⟨hx1, hx2⟩
      constructor <;> linarith [abs_nonneg x]
    have hsin_abs : |Real.sin (x / 2)| = Real.sin (|x| / 2) := by
      rcases le_total 0 x with hxge | hxle
      · rw [abs_of_nonneg hxge, abs_of_nonneg]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      · have hneg : 0 ≤ Real.sin (-x / 2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        rw [abs_of_nonpos hxle, show x / 2 = -(-x / 2) by ring, Real.sin_neg, abs_neg,
          abs_of_nonneg hneg]
    rw [hsin_abs]
    have hmul := Real.mul_le_sin habs_half.1 habs_half.2
    have hmul' : 2 * |x| / Real.pi = 2 * (2 / Real.pi * (|x| / 2)) := by ring
    linarith
  have hden_pos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hx_pos : 0 < |x| := abs_pos.mpr hx0
  have hsum_norm : ‖∑ j ∈ Finset.range m, z ^ j‖ ≤ 2 / ‖z - 1‖ := by
    rw [le_div_iff₀ hden_pos, ← norm_mul, hgeom]
    exact hnum
  have hfejer : ‖fejerF m z‖ = (m : ℝ)⁻¹ * ‖∑ j ∈ Finset.range m, z ^ j‖ := by
    unfold fejerF
    rw [norm_mul, norm_inv, Complex.norm_natCast]
  rw [hfejer]
  have hinv_le : 2 / ‖z - 1‖ ≤ Real.pi / |x| := by
    rw [div_le_div_iff₀ hden_pos hx_pos]
    have hpi : 0 < Real.pi := Real.pi_pos
    have h1 := mul_le_mul_of_nonneg_left hjordan hpi.le
    have h2 : Real.pi * (2 * |x| / Real.pi) = 2 * |x| := by field_simp [hpi.ne']
    linarith
  calc (m : ℝ)⁻¹ * ‖∑ j ∈ Finset.range m, z ^ j‖
      ≤ (m : ℝ)⁻¹ * (2 / ‖z - 1‖) := mul_le_mul_of_nonneg_left hsum_norm (by positivity)
    _ ≤ (m : ℝ)⁻¹ * (Real.pi / |x|) := mul_le_mul_of_nonneg_left hinv_le (by positivity)
    _ = Real.pi / ((m : ℝ) * |x|) := by field_simp [hm_pos.ne', hx_pos.ne']

/-- Ideal Fejér-`c` convolution-window phase-estimation outcome distribution on `Fin D`
    for eigenvalue `λ : ℝ` (`app_general_circuits.tex` L79–81). -/
def fejerPhaseDist (m c D : ℕ) (hm : 0 < m) (hc : 0 < c) (hD : c * m ≤ D) (lam : ℝ) :
    ProbDistribution (Fin D) :=
  let Z : ℝ := ∑ j ∈ Finset.range D, (fejerConvCoeff m c j) ^ 2
  have hZ_pos : 0 < Z := lt_of_lt_of_le (by positivity) (fejerConvCoeff_sq_sum_ge hm hc hD)
  have hD_pos : 0 < D := lt_of_lt_of_le (Nat.mul_pos hc hm) hD
  ProbDistribution.mk'
    (fun y : Fin D =>
      ‖fejerF m (Complex.exp (Complex.I * ((lam - 2 * Real.pi * (y.val : ℝ) / (D : ℝ) : ℝ) : ℂ)))‖ ^ (2 * c) /
        ((D : ℝ) * Z))
    (fun y => by positivity)
    (by
      have hlt : c * (m - 1) < D := by
        have : m - 1 < m := by omega
        exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left this hc) hD
      let b : Fin D → ℂ := fun j =>
        (fejerConvCoeff m c j.val : ℂ) * Complex.exp (Complex.I * (j.val : ℂ) * (lam : ℂ))
      have hparseval := dft_parseval hD_pos b
      have hnorm_b : ∑ j : Fin D, ‖b j‖ ^ 2 = Z := by
        simp only [b, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have heq : ∀ j : Fin D,
            (|fejerConvCoeff m c j.val| * ‖Complex.exp (Complex.I * (j.val : ℂ) * (lam : ℂ))‖) ^ 2 =
              (fejerConvCoeff m c j.val) ^ 2 := by
          intro j
          have h1 : Complex.I * (j.val : ℂ) * (lam : ℂ) = Complex.I * (((j.val : ℝ) * lam : ℝ) : ℂ) := by
            push_cast; ring
          rw [h1, Complex.norm_exp_I_mul_ofReal, mul_one, sq_abs]
        simp_rw [heq]
        exact Fin.sum_univ_eq_sum_range (fun j => (fejerConvCoeff m c j) ^ 2) D
      have hterm : ∀ y : Fin D,
          ‖∑ j : Fin D, b j * Complex.exp (-2 * Real.pi * Complex.I * (j.val : ℂ) * (y.val : ℂ) / (D : ℂ))‖ ^ 2 =
          ‖fejerF m (Complex.exp (Complex.I * ((lam - 2 * Real.pi * (y.val : ℝ) / (D : ℝ) : ℝ) : ℂ)))‖ ^ (2 * c) := by
        intro y
        set z : ℂ := Complex.exp (Complex.I * ((lam - 2 * Real.pi * (y.val : ℝ) / (D : ℝ) : ℝ) : ℂ))
        have hsum_z :
            ∑ j : Fin D, b j * Complex.exp (-2 * Real.pi * Complex.I * (j.val : ℂ) * (y.val : ℂ) / (D : ℂ)) =
              ∑ j ∈ Finset.range D, (fejerConvCoeff m c j : ℂ) * z ^ j := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [b, mul_assoc]
          congr 1
          rw [← Complex.exp_add, ← Complex.exp_nat_mul]
          congr 1
          push_cast; ring
        rw [hsum_z, fejerConvCoeff_genFun hm c D hlt z, norm_pow, ← pow_mul, mul_comm]
      simp_rw [hterm] at hparseval
      rw [hnorm_b] at hparseval
      rw [← Finset.sum_div]
      have hDZ : (D : ℝ) * Z ≠ 0 := by positivity
      have hDR : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
      have hsum_eq : ∑ y : Fin D,
          ‖fejerF m (Complex.exp (Complex.I * ((lam - 2 * Real.pi * (y.val : ℝ) / (D : ℝ) : ℝ) : ℂ)))‖ ^ (2 * c) =
          (D : ℝ) * Z := by
        have h := congrArg (fun t => (D : ℝ) * t) hparseval
        rwa [← mul_assoc, mul_inv_cancel₀ hDR, one_mul] at h
      rw [hsum_eq, div_self hDZ])

/-- Dyadic rounding of principal phase `wrapAngle (2π y / D)` to resolution `2^(-s)`. -/
def dyadicPhase (s D : ℕ) (y : Fin D) : ℝ :=
  (⌊wrapAngle (2 * Real.pi * (y.val : ℝ) / (D : ℝ)) * (2 : ℝ) ^ s⌋ : ℝ) / (2 : ℝ) ^ s

lemma dyadicPhase_approx (s D : ℕ) (y : Fin D) :
    |dyadicPhase s D y - wrapAngle (2 * Real.pi * (y.val : ℝ) / (D : ℝ))| ≤ (2 : ℝ) ^ (-(s : ℤ)) := by
  set θ := wrapAngle (2 * Real.pi * (y.val : ℝ) / (D : ℝ))
  have h2s : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  have h1 : (⌊θ * (2 : ℝ) ^ s⌋ : ℝ) ≤ θ * (2 : ℝ) ^ s := Int.floor_le _
  have h2 : θ * (2 : ℝ) ^ s < (⌊θ * (2 : ℝ) ^ s⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  rw [dyadicPhase, _root_.zpow_neg, zpow_natCast, abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add]
    have : θ - (⌊θ * (2 : ℝ) ^ s⌋ : ℝ) / (2 : ℝ) ^ s ≤ ((2 : ℝ) ^ s)⁻¹ := by
      rw [← one_div, sub_le_iff_le_add, ← add_div, le_div_iff₀ h2s]
      linarith
    linarith
  · have : (⌊θ * (2 : ℝ) ^ s⌋ : ℝ) / (2 : ℝ) ^ s ≤ θ := (div_le_iff₀ h2s).mpr h1
    linarith [inv_nonneg.mpr h2s.le]

/-- **Convolution-window Fejér-`c` off-peak tail theorem (`app_general_circuits.tex` L79–88):**
    With `X = 2 ^ xExp` (`xExp ≥ 1`), `c = 1 + xExp`, `m ≥ 64 √K`, `D ≥ c * m`:
    (1) the off-peak phase error `|x_y| ≥ 1 / (4 √K)` has probability `≤ c * 16^(1 - c)`;
    (2) `c * 16^(1 - c) ≤ 1 / (2 X)`;
    (3) for every `|lam| ≤ 1` and dyadic precision `2^s ≥ 4 √K`, the dyadic reading `z_y`
        approximates `lam` within `1 / (2 √K)` except with probability `≤ 1 / (2 X)`. -/
theorem convolution_window_phase_tail {K : ℝ} (hK : 1 ≤ K) {xExp m D s : ℕ}
    (hxExp : 1 ≤ xExp)
    (hm : 64 * Real.sqrt K ≤ (m : ℝ))
    (hD : (1 + xExp) * m ≤ D)
    (hs : 4 * Real.sqrt K ≤ (2 : ℝ) ^ s)
    (lam : ℝ) :
    let X : ℕ := 2 ^ xExp
    let c : ℕ := 1 + xExp
    have hm_pos : 0 < m := by
      have h1 : (1 : ℝ) ≤ Real.sqrt K := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hK
      have : (0 : ℝ) < (m : ℝ) := by linarith
      exact Nat.cast_pos.mp this
    have hc_pos : 0 < c := by omega
    let dist := fejerPhaseDist m c D hm_pos hc_pos hD lam
    probEvent dist (fun y => 1 / (4 * Real.sqrt K) ≤
        |wrapAngle (lam - 2 * Real.pi * (y.val : ℝ) / (D : ℝ))|) ≤
      (c : ℝ) * (16 : ℝ) ^ (1 - (c : ℤ)) ∧
    (c : ℝ) * (16 : ℝ) ^ (1 - (c : ℤ)) ≤ 1 / (2 * (X : ℝ)) ∧
    (|lam| ≤ 1 →
      probEvent dist (fun y => 1 / (2 * Real.sqrt K) < |dyadicPhase s D y - lam|) ≤
        1 / (2 * (X : ℝ))) := by
  intro X c hm_pos hc_pos dist
  have hD_pos : 0 < D := lt_of_lt_of_le (Nat.mul_pos hc_pos hm_pos) hD
  have hsqrtK_pos : 0 < Real.sqrt K := Real.sqrt_pos.mpr (by linarith)
  have hm_le_D : m ≤ D := le_trans (Nat.le_mul_of_pos_left m hc_pos) hD
  -- Parseval for `f(e^{i x_y})`: `D⁻¹ ∑_y |f(e^{i x_y})|^2 = 1/m`
  have hparseval_f :
      (D : ℝ)⁻¹ * ∑ y : Fin D,
        ‖fejerF m (Complex.exp (Complex.I * ((lam - 2 * Real.pi * (y.val : ℝ) / (D : ℝ) : ℝ) : ℂ)))‖ ^ 2 =
        (m : ℝ)⁻¹ := by
    let b : Fin D → ℂ := fun j =>
      if j.val < m then (m : ℂ)⁻¹ * Complex.exp (Complex.I * (j.val : ℂ) * (lam : ℂ)) else 0
    have hp := dft_parseval hD_pos b
    have hnorm_b : ∑ j : Fin D, ‖b j‖ ^ 2 = (m : ℝ)⁻¹ := by
      have h1 : ∀ j : Fin D, ‖b j‖ ^ 2 = if j.val < m then ((m : ℝ)⁻¹) ^ 2 else 0 := by
        intro j
        by_cases hj : j.val < m
        · simp only [b, hj, ↓reduceIte, norm_mul, norm_inv, Complex.norm_natCast]
          have he : Complex.I * (j.val : ℂ) * (lam : ℂ) = Complex.I * (((j.val : ℝ) * lam : ℝ) : ℂ) := by
            push_cast; ring
          rw [he, Complex.norm_exp_I_mul_ofReal, mul_one]
        · simp [b, hj]
      simp_rw [h1]
      rw [Fin.sum_univ_eq_sum_range (fun j => if j < m then ((m : ℝ)⁻¹) ^ 2 else 0) D]
      have hsub : ∑ j ∈ Finset.range D, (if j < m then ((m : ℝ)⁻¹) ^ 2 else 0) =
          ∑ j ∈ Finset.range m, ((m : ℝ)⁻¹) ^ 2 := by
        rw [← Finset.sum_subset (Finset.range_mono hm_le_D)]
        · refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_range] at hj; simp [hj]
        · intro j _ hj; rw [Finset.mem_range] at hj; simp [hj]
      rw [hsub, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      field_simp [hmR]
    have hterm : ∀ y : Fin D,
        ‖∑ j : Fin D, b j * Complex.exp (-2 * Real.pi * Complex.I * (j.val : ℂ) * (y.val : ℂ) / (D : ℂ))‖ ^ 2 =
        ‖fejerF m (Complex.exp (Complex.I * ((lam - 2 * Real.pi * (y.val : ℝ) / (D : ℝ) : ℝ) : ℂ)))‖ ^ 2 := by
      intro y
      congr 2
      unfold fejerF
      dsimp only [b]
      rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j =>
        (if j < m then (m : ℂ)⁻¹ * Complex.exp (Complex.I * (j : ℂ) * (lam : ℂ)) else 0) *
          Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (y.val : ℂ) / (D : ℂ))) D]
      have hsub : ∑ j ∈ Finset.range D,
            (if j < m then (m : ℂ)⁻¹ * Complex.exp (Complex.I * (j : ℂ) * (lam : ℂ)) else 0) *
              Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (y.val : ℂ) / (D : ℂ)) =
          ∑ j ∈ Finset.range m,
            (m : ℂ)⁻¹ * Complex.exp (Complex.I * ((lam - 2 * Real.pi * (y.val : ℝ) / (D : ℝ) : ℝ) : ℂ)) ^ j := by
        rw [← Finset.sum_subset (Finset.range_mono hm_le_D)]
        · refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_range] at hj
          simp only [hj, ↓reduceIte, mul_assoc]
          congr 1
          rw [← Complex.exp_add, ← Complex.exp_nat_mul]
          congr 1; push_cast; ring
        · intro j _ hj; rw [Finset.mem_range] at hj; simp [hj]
      exact hsub
    rw [hnorm_b] at hp
    simp_rw [hterm] at hp
    exact hp
  -- Step 1: off-peak tail `≤ c * 16^(1 - c)`
  have hpart1 :
      probEvent dist (fun y => 1 / (4 * Real.sqrt K) ≤
          |wrapAngle (lam - 2 * Real.pi * (y.val : ℝ) / (D : ℝ))|) ≤
        (c : ℝ) * (16 : ℝ) ^ (1 - (c : ℤ)) := by
    set Z : ℝ := ∑ j ∈ Finset.range D, (fejerConvCoeff m c j) ^ 2
    have hZ_ge : (1 : ℝ) / ((c : ℝ) * (m : ℝ)) ≤ Z := fejerConvCoeff_sq_sum_ge hm_pos hc_pos hD
    have hZ_pos : 0 < Z := lt_of_lt_of_le (by positivity) hZ_ge
    have hD_posR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
    have h16pow : ((1 / 4 : ℝ) ^ 2) ^ (c - 1) = (16 : ℝ) ^ (1 - (c : ℤ)) := by
      have h1 : (1 / 4 : ℝ) ^ 2 = (16 : ℝ)⁻¹ := by norm_num
      rw [h1, inv_pow, ← zpow_natCast, ← _root_.zpow_neg]
      congr 1; omega
    have hpt : ∀ y ∈ Finset.univ.filter (fun y : Fin D =>
          1 / (4 * Real.sqrt K) ≤ |wrapAngle (lam - 2 * Real.pi * (y.val : ℝ) / (D : ℝ))|),
        (dist y : ℝ) ≤
          (16 : ℝ) ^ (1 - (c : ℤ)) *
          (‖fejerF m (Complex.exp (Complex.I * ((lam - 2 * Real.pi * (y.val : ℝ) / (D : ℝ) : ℝ) : ℂ)))‖ ^ 2 /
            ((D : ℝ) * Z)) := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      set x := wrapAngle (lam - 2 * Real.pi * (y.val : ℝ) / (D : ℝ))
      have hx_mem := wrapAngle_mem (lam - 2 * Real.pi * (y.val : ℝ) / (D : ℝ))
      have hx_ne : x ≠ 0 := by
        intro h0; rw [h0, abs_zero] at hy
        have : (0 : ℝ) < 1 / (4 * Real.sqrt K) := by positivity
        linarith
      have hf_eq : fejerF m (Complex.exp (Complex.I * ((lam - 2 * Real.pi * (y.val : ℝ) / (D : ℝ) : ℝ) : ℂ))) =
          fejerF m (Complex.exp (Complex.I * (x : ℂ))) := by
        rw [exp_I_wrapAngle]
      have hf_le : ‖fejerF m (Complex.exp (Complex.I * (x : ℂ)))‖ ≤ 1 / 4 := by
        have h1 := fejerF_norm_le hm_pos hx_mem.1 hx_mem.2.le hx_ne
        have hmx : 16 ≤ (m : ℝ) * |x| := by
          have h2 : 64 * Real.sqrt K * (1 / (4 * Real.sqrt K)) = 16 := by
            field_simp [hsqrtK_pos.ne']; ring
          have h3 := mul_le_mul hm hy (by positivity) (by positivity)
          linarith
        have hpi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
        have h4 : Real.pi / ((m : ℝ) * |x|) ≤ 4 / 16 :=
          div_le_div₀ (by norm_num) hpi4 (by norm_num) hmx
        linarith
      change ‖fejerF m (Complex.exp (Complex.I * ((lam - 2 * Real.pi * (y.val : ℝ) / (D : ℝ) : ℝ) : ℂ)))‖ ^ (2 * c) /
          ((D : ℝ) * Z) ≤ _
      rw [hf_eq]
      have hpow_split : ‖fejerF m (Complex.exp (Complex.I * (x : ℂ)))‖ ^ (2 * c) =
          (‖fejerF m (Complex.exp (Complex.I * (x : ℂ)))‖ ^ 2) ^ (c - 1) *
          ‖fejerF m (Complex.exp (Complex.I * (x : ℂ)))‖ ^ 2 := by
        rw [← pow_mul, ← pow_add]
        congr 1; omega
      rw [hpow_split, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [← h16pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hf_le 2) (c - 1)
    calc probEvent dist (fun y => 1 / (4 * Real.sqrt K) ≤
            |wrapAngle (lam - 2 * Real.pi * (y.val : ℝ) / (D : ℝ))|)
        ≤ ∑ y ∈ Finset.univ.filter (fun y : Fin D =>
              1 / (4 * Real.sqrt K) ≤ |wrapAngle (lam - 2 * Real.pi * (y.val : ℝ) / (D : ℝ))|),
            (16 : ℝ) ^ (1 - (c : ℤ)) *
            (‖fejerF m (Complex.exp (Complex.I * ((lam - 2 * Real.pi * (y.val : ℝ) / (D : ℝ) : ℝ) : ℂ)))‖ ^ 2 /
              ((D : ℝ) * Z)) := Finset.sum_le_sum hpt
      _ ≤ ∑ y : Fin D, (16 : ℝ) ^ (1 - (c : ℤ)) *
            (‖fejerF m (Complex.exp (Complex.I * ((lam - 2 * Real.pi * (y.val : ℝ) / (D : ℝ) : ℝ) : ℂ)))‖ ^ 2 /
              ((D : ℝ) * Z)) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
      _ = (16 : ℝ) ^ (1 - (c : ℤ)) * Z⁻¹ *
            ((D : ℝ)⁻¹ * ∑ y : Fin D,
              ‖fejerF m (Complex.exp (Complex.I * ((lam - 2 * Real.pi * (y.val : ℝ) / (D : ℝ) : ℝ) : ℂ)))‖ ^ 2) := by
          rw [← Finset.mul_sum, ← Finset.sum_div]
          field_simp [hD_posR.ne', hZ_pos.ne']
      _ = (16 : ℝ) ^ (1 - (c : ℤ)) * Z⁻¹ * (m : ℝ)⁻¹ := by rw [hparseval_f]
      _ ≤ (16 : ℝ) ^ (1 - (c : ℤ)) * ((c : ℝ) * (m : ℝ)) * (m : ℝ)⁻¹ := by
          have hZ_inv : Z⁻¹ ≤ (c : ℝ) * (m : ℝ) := by
            rw [inv_le_comm₀ hZ_pos (by positivity)]
            simpa [one_div] using hZ_ge
          gcongr
      _ = (c : ℝ) * (16 : ℝ) ^ (1 - (c : ℤ)) := by
          have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
          field_simp [hmR]
  -- Step 2: `c * 16^(1 - c) ≤ 1 / (2 * X)` for `c = 1 + xExp`, `X = 2 ^ xExp`, `xExp ≥ 1`
  have hpart2 : (c : ℝ) * (16 : ℝ) ^ (1 - (c : ℤ)) ≤ 1 / (2 * (X : ℝ)) := by
    have hnat : ∀ k : ℕ, 1 ≤ k → (k + 1) * 2 ^ (k + 1) ≤ 16 ^ k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
          have h1 : (n + 2) * 2 ^ (n + 2) = (n + 2) * 2 * 2 ^ (n + 1) := by ring
          have h2 : (n + 2) * 2 ≤ 16 * (n + 1) := by omega
          calc (n + 2) * 2 ^ (n + 2) = ((n + 2) * 2) * 2 ^ (n + 1) := h1
            _ ≤ (16 * (n + 1)) * 2 ^ (n + 1) := Nat.mul_le_mul_right _ h2
            _ = 16 * ((n + 1) * 2 ^ (n + 1)) := by ring
            _ ≤ 16 * 16 ^ n := Nat.mul_le_mul_left 16 ih
            _ = 16 ^ (n + 1) := by rw [pow_succ']
    have hpow : (16 : ℝ) ^ (1 - (c : ℤ)) = ((16 : ℝ) ^ xExp)⁻¹ := by
      have heq : (1 - (c : ℤ)) = -(xExp : ℤ) := by dsimp only [c]; omega
      rw [heq, _root_.zpow_neg, zpow_natCast]
    rw [hpow, one_div]
    have h16pos : (0 : ℝ) < (16 : ℝ) ^ xExp := by positivity
    have h2Xpos : (0 : ℝ) < 2 * (X : ℝ) := by positivity
    rw [← div_eq_mul_inv, div_le_iff₀ h16pos, inv_mul_eq_div, le_div_iff₀ h2Xpos]
    have hcast : ((xExp + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (xExp + 1) ≤ (16 : ℝ) ^ xExp := by
      exact_mod_cast hnat xExp hxExp
    have hLHS : (c : ℝ) * (2 * (X : ℝ)) = ((xExp + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (xExp + 1) := by
      dsimp only [c, X]
      push_cast
      rw [pow_succ]; ring
    linarith
  refine ⟨hpart1, hpart2, ?_⟩
  intro hlam
  refine (probEvent_mono dist fun y hy => ?_).trans (hpart1.trans hpart2)
  by_contra hlt
  push Not at hlt
  have h14 : |wrapAngle (lam - 2 * Real.pi * (y.val : ℝ) / (D : ℝ))| < 1 / 4 := by
    have h1 : (1 : ℝ) ≤ Real.sqrt K := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hK
    have hle : 1 / (4 * Real.sqrt K) ≤ 1 / 4 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    linarith
  have hnowarp := wrapAngle_sub_eq_of_small hlam h14
  have hround := dyadicPhase_approx s D y
  have h2s : (2 : ℝ) ^ (-(s : ℤ)) ≤ 1 / (4 * Real.sqrt K) := by
    rw [_root_.zpow_neg, zpow_natCast, one_div]
    exact inv_anti₀ (by positivity) hs
  have htri : |dyadicPhase s D y - lam| ≤
      |dyadicPhase s D y - wrapAngle (2 * Real.pi * (y.val : ℝ) / (D : ℝ))| +
      |wrapAngle (2 * Real.pi * (y.val : ℝ) / (D : ℝ)) - lam| := abs_sub_le _ _ _
  have hhalf : 1 / (4 * Real.sqrt K) + 1 / (4 * Real.sqrt K) = 1 / (2 * Real.sqrt K) := by ring
  linarith

/-! ### Grouped Commuting Powers (`eq:grouped-powers`) & Spectral Law of `bar O_i` -/

/-- Lift a single-copy matrix `A` on `d` to copy `t : Fin K` of `Fin K → d`. -/
def liftCopyMat {d : Type} [DecidableEq d] (K : ℕ) (t : Fin K) (A : Matrix d d ℂ) :
    Matrix (Fin K → d) (Fin K → d) ℂ :=
  Matrix.of fun x y => if ∀ s : Fin K, s ≠ t → x s = y s then A (x t) (y t) else 0

lemma liftCopyMat_hermitian {d : Type} [DecidableEq d] (K : ℕ) (t : Fin K)
    {A : Matrix d d ℂ} (hA : A.IsHermitian) :
    (liftCopyMat K t A).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, liftCopyMat, Matrix.of_apply]
  have hiff : (∀ s : Fin K, s ≠ t → y s = x s) ↔ (∀ s : Fin K, s ≠ t → x s = y s) :=
    ⟨fun h s hs => (h s hs).symm, fun h s hs => (h s hs).symm⟩
  by_cases h : ∀ s : Fin K, s ≠ t → x s = y s
  · have h' := hiff.mpr h
    rw [ite_eq_left_iff.mpr (fun hn => (hn h').elim), ite_eq_left_iff.mpr (fun hn => (hn h).elim)]
    have hij := congrFun₂ hA (x t) (y t)
    simpa [Matrix.conjTranspose_apply] using hij
  · have h' : ¬ ∀ s : Fin K, s ≠ t → y s = x s := fun hc => h (hiff.mp hc)
    rw [ite_eq_right_iff.mpr (fun hc => (h' hc).elim), ite_eq_right_iff.mpr (fun hc => (h hc).elim),
      star_zero]

/-- Single-copy Hermitian observable `O` lifted to copy `t : Fin K`. -/
def liftCopyHerm {d : Type} [Fintype d] [DecidableEq d] (K : ℕ) (t : Fin K)
    (O : HermitianMat d ℂ) : HermitianMat (Fin K → d) ℂ :=
  ⟨liftCopyMat K t O.mat, liftCopyMat_hermitian K t O.H⟩

lemma liftCopyMat_comm_of_ne {d : Type} [Fintype d] [DecidableEq d] (K : ℕ)
    {t₁ t₂ : Fin K} (hne : t₁ ≠ t₂) (A B : Matrix d d ℂ) :
    liftCopyMat K t₁ A * liftCopyMat K t₂ B = liftCopyMat K t₂ B * liftCopyMat K t₁ A := by
  ext x y
  simp only [Matrix.mul_apply, liftCopyMat, Matrix.of_apply]
  by_cases hother : ∀ s : Fin K, s ≠ t₁ → s ≠ t₂ → x s = y s
  · let z₁ : Fin K → d := Function.update x t₁ (y t₁)
    let z₂ : Fin K → d := Function.update x t₂ (y t₂)
    have hL : ∑ z : Fin K → d,
        (if ∀ s, s ≠ t₁ → x s = z s then A (x t₁) (z t₁) else 0) *
        (if ∀ s, s ≠ t₂ → z s = y s then B (z t₂) (y t₂) else 0) =
        A (x t₁) (y t₁) * B (x t₂) (y t₂) := by
      rw [Finset.sum_eq_single z₁]
      · have h1 : ∀ s, s ≠ t₁ → x s = z₁ s := fun s hs => by simp [z₁, hs]
        have h2 : ∀ s, s ≠ t₂ → z₁ s = y s := fun s hs => by
          by_cases hst : s = t₁
          · subst hst; simp [z₁]
          · simp [z₁, hst, hother s hst hs]
        have hz₁t₁ : z₁ t₁ = y t₁ := by simp [z₁]
        have hz₁t₂ : z₁ t₂ = x t₂ := by simp [z₁, Ne.symm hne]
        rw [ite_eq_left_iff.mpr (fun hn => (hn h1).elim),
          ite_eq_left_iff.mpr (fun hn => (hn h2).elim), hz₁t₁, hz₁t₂]
      · intro z _ hz
        by_cases h1 : ∀ s, s ≠ t₁ → x s = z s
        · have h2 : ¬ ∀ s, s ≠ t₂ → z s = y s := by
            intro h2; apply hz; funext s
            by_cases hst : s = t₁
            · subst hst; simp [z₁, h2 s hne]
            · simp [z₁, hst, (h1 s hst).symm]
          rw [ite_eq_right_iff.mpr (fun hc => (h2 hc).elim), mul_zero]
        · rw [ite_eq_right_iff.mpr (fun hc => (h1 hc).elim), zero_mul]
      · simp
    have hR : ∑ z : Fin K → d,
        (if ∀ s, s ≠ t₂ → x s = z s then B (x t₂) (z t₂) else 0) *
        (if ∀ s, s ≠ t₁ → z s = y s then A (z t₁) (y t₁) else 0) =
        B (x t₂) (y t₂) * A (x t₁) (y t₁) := by
      rw [Finset.sum_eq_single z₂]
      · have h1 : ∀ s, s ≠ t₂ → x s = z₂ s := fun s hs => by simp [z₂, hs]
        have h2 : ∀ s, s ≠ t₁ → z₂ s = y s := fun s hs => by
          by_cases hst : s = t₂
          · subst hst; simp [z₂]
          · simp [z₂, hst, hother s hs hst]
        have hz₂t₂ : z₂ t₂ = y t₂ := by simp [z₂]
        have hz₂t₁ : z₂ t₁ = x t₁ := by simp [z₂, hne]
        rw [ite_eq_left_iff.mpr (fun hn => (hn h1).elim),
          ite_eq_left_iff.mpr (fun hn => (hn h2).elim), hz₂t₂, hz₂t₁]
      · intro z _ hz
        by_cases h1 : ∀ s, s ≠ t₂ → x s = z s
        · have h2 : ¬ ∀ s, s ≠ t₁ → z s = y s := by
            intro h2; apply hz; funext s
            by_cases hst : s = t₂
            · subst hst; simp [z₂, h2 s (Ne.symm hne)]
            · simp [z₂, hst, (h1 s hst).symm]
          rw [ite_eq_right_iff.mpr (fun hc => (h2 hc).elim), mul_zero]
        · rw [ite_eq_right_iff.mpr (fun hc => (h1 hc).elim), zero_mul]
      · simp
    rw [hL, hR, mul_comm]
  · push Not at hother
    rcases hother with ⟨s₀, hs₁, hs₂, hxy⟩
    have hL : ∑ z : Fin K → d,
        (if ∀ s, s ≠ t₁ → x s = z s then A (x t₁) (z t₁) else 0) *
        (if ∀ s, s ≠ t₂ → z s = y s then B (z t₂) (y t₂) else 0) = 0 := by
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases h1 : ∀ s, s ≠ t₁ → x s = z s
      · have h2 : ¬ ∀ s, s ≠ t₂ → z s = y s := fun h2 => hxy ((h1 s₀ hs₁).trans (h2 s₀ hs₂))
        rw [ite_eq_right_iff.mpr (fun hc => (h2 hc).elim), mul_zero]
      · rw [ite_eq_right_iff.mpr (fun hc => (h1 hc).elim), zero_mul]
    have hR : ∑ z : Fin K → d,
        (if ∀ s, s ≠ t₂ → x s = z s then B (x t₂) (z t₂) else 0) *
        (if ∀ s, s ≠ t₁ → z s = y s then A (z t₁) (y t₁) else 0) = 0 := by
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases h1 : ∀ s, s ≠ t₂ → x s = z s
      · have h2 : ¬ ∀ s, s ≠ t₁ → z s = y s := fun h2 => hxy ((h1 s₀ hs₂).trans (h2 s₀ hs₁))
        rw [ite_eq_right_iff.mpr (fun hc => (h2 hc).elim), mul_zero]
      · rw [ite_eq_right_iff.mpr (fun hc => (h1 hc).elim), zero_mul]
    rw [hL, hR]

/-- `K`-copy empirical average observable `bar O = K⁻¹ ∑_{t=1}^K O^{(t)}` on `Fin K → d`. -/
def copyAvgHerm {d : Type} [Fintype d] [DecidableEq d] (K : ℕ)
    (O : HermitianMat d ℂ) : HermitianMat (Fin K → d) ℂ :=
  ((K : ℝ)⁻¹) • ∑ t : Fin K, liftCopyHerm K t O

/-- Group average observable `B_g = b⁻¹ ∑_{r=0}^{b-1} O^{(g b + r)}` on `Fin (J * b) → d`. -/
def groupAvgHerm {d : Type} [Fintype d] [DecidableEq d] (J b : ℕ)
    (g : Fin J) (O : HermitianMat d ℂ) : HermitianMat (Fin (J * b) → d) ℂ :=
  ((b : ℝ)⁻¹) • ∑ r : Fin b,
    liftCopyHerm (J * b) ⟨g.val * b + r.val, by
      have hg : g.val + 1 ≤ J := g.isLt
      have hr : r.val < b := r.isLt
      nlinarith⟩ O

/-- **Grouped commuting powers (`eq:grouped-powers`, `app_general_circuits.tex` L91–97):**
    Dividing `K = J * b` copies into `J` disjoint groups of size `b`, the group averages `B_g`
    satisfy `bar O = J⁻¹ ∑_g B_g`, pairwise commute, and for every integer `j` and `D ≠ 0`:
    `e^{i j bar O} = ∏_{g=1}^J e^{i (D / J) (j / D) B_g}`. -/
theorem grouped_commuting_powers {d : Type} [Fintype d] [DecidableEq d]
    (J b : ℕ) (hJ : 0 < J) (hb : 0 < b) (O : HermitianMat d ℂ) :
    copyAvgHerm (J * b) O = ((J : ℝ)⁻¹) • ∑ g : Fin J, groupAvgHerm J b g O ∧
    (∀ g₁ g₂ : Fin J,
      (groupAvgHerm J b g₁ O).mat * (groupAvgHerm J b g₂ O).mat =
        (groupAvgHerm J b g₂ O).mat * (groupAvgHerm J b g₁ O).mat) ∧
    (∀ (j : ℕ) (D : ℝ), D ≠ 0 →
      unitaryEvol (copyAvgHerm (J * b) O) (-(j : ℝ)) =
        matFinProd J (fun g =>
          unitaryEvol (groupAvgHerm J b g O) (-(((D / (J : ℝ)) * ((j : ℝ) / D)))))) := by
  have hdecomp : copyAvgHerm (J * b) O = ((J : ℝ)⁻¹) • ∑ g : Fin J, groupAvgHerm J b g O := by
    unfold copyAvgHerm groupAvgHerm
    rw [← Finset.smul_sum, smul_smul]
    have hcoeff : ((J : ℝ)⁻¹ * (b : ℝ)⁻¹) = (((J * b : ℕ) : ℝ)⁻¹) := by
      push_cast; rw [mul_inv]
    rw [hcoeff]
    congr 1
    symm
    trans ∑ p : Fin J × Fin b,
        liftCopyHerm (J * b) ⟨p.1.val * b + p.2.val, by
          have hg : p.1.val + 1 ≤ J := p.1.isLt
          have hr : p.2.val < b := p.2.isLt
          nlinarith⟩ O
    · exact (Fintype.sum_prod_type (f := fun p : Fin J × Fin b =>
        liftCopyHerm (J * b) ⟨p.1.val * b + p.2.val, by
          have hg : p.1.val + 1 ≤ J := p.1.isLt
          have hr : p.2.val < b := p.2.isLt
          nlinarith⟩ O)).symm
    refine Finset.sum_bij (fun p _ => ⟨p.1.val * b + p.2.val, by
      have hg : p.1.val + 1 ≤ J := p.1.isLt
      have hr : p.2.val < b := p.2.isLt
      nlinarith⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro ⟨g₁, r₁⟩ _ ⟨g₂, r₂⟩ _ h
      have hv := congrArg Fin.val h
      dsimp at hv
      have hr1 := r₁.isLt; have hr2 := r₂.isLt
      have hg : g₁.val = g₂.val := by
        have hq1 : (g₁.val * b + r₁.val) / b = g₁.val := by
          rw [mul_comm g₁.val b, Nat.mul_add_div hb, Nat.div_eq_of_lt hr1, add_zero]
        have hq2 : (g₂.val * b + r₂.val) / b = g₂.val := by
          rw [mul_comm g₂.val b, Nat.mul_add_div hb, Nat.div_eq_of_lt hr2, add_zero]
        rw [← hq1, hv, hq2]
      have hr : r₁.val = r₂.val := by nlinarith
      exact Prod.ext (Fin.ext hg) (Fin.ext hr)
    · intro t _
      have htlt : t.val < b * J := by have := t.isLt; nlinarith
      refine ⟨(⟨t.val / b, Nat.div_lt_of_lt_mul htlt⟩,
        ⟨t.val % b, Nat.mod_lt t.val hb⟩), Finset.mem_univ _, ?_⟩
      apply Fin.ext
      dsimp
      have := Nat.div_add_mod t.val b
      linarith
    · intro _ _; rfl
  have hcomm : ∀ g₁ g₂ : Fin J,
      (groupAvgHerm J b g₁ O).mat * (groupAvgHerm J b g₂ O).mat =
        (groupAvgHerm J b g₂ O).mat * (groupAvgHerm J b g₁ O).mat := by
    intro g₁ g₂
    by_cases hgg : g₁ = g₂
    · subst hgg; rfl
    · simp only [groupAvgHerm, HermitianMat.mat_smul, HermitianMat.mat_finset_sum,
        Matrix.smul_mul, Matrix.mul_smul]
      congr 2
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
      refine liftCopyMat_comm_of_ne (J * b) ?_ O.mat O.mat
      intro heq
      have hv := congrArg Fin.val heq
      dsimp at hv
      have hq1 : (g₁.val * b + r₁.val) / b = g₁.val := by
        rw [mul_comm g₁.val b, Nat.mul_add_div hb, Nat.div_eq_of_lt r₁.isLt, add_zero]
      have hq2 : (g₂.val * b + r₂.val) / b = g₂.val := by
        rw [mul_comm g₂.val b, Nat.mul_add_div hb, Nat.div_eq_of_lt r₂.isLt, add_zero]
      exact hgg (Fin.ext (by rw [← hq1, hv, hq2]))
  refine ⟨hdecomp, hcomm, ?_⟩
  intro j D hD
  have hstep_time : (D / (J : ℝ)) * ((j : ℝ) / D) = (j : ℝ) / (J : ℝ) := by
    field_simp [hD]
  simp_rw [hstep_time]
  let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := Fin (J * b) → d)
  let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := Fin (J * b) → d)
  let _ : NormedAlgebra ℚ (Matrix (Fin (J * b) → d) (Fin (J * b) → d) ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  -- Induction on prefix size `t ≤ J`
  have hprefix : ∀ (t : ℕ) (ht : t ≤ J),
      NormedSpace.exp (∑ g : Fin t,
        (-Complex.I * ((-(j : ℝ) / (J : ℝ) : ℝ) : ℂ)) •
          (groupAvgHerm J b ⟨g.val, lt_of_lt_of_le g.isLt ht⟩ O).mat) =
      matFinProd t (fun g =>
        unitaryEvol (groupAvgHerm J b ⟨g.val, lt_of_lt_of_le g.isLt ht⟩ O) (-((j : ℝ) / (J : ℝ)))) := by
    intro t
    induction t with
    | zero =>
        intro _; simp [matFinProd]
    | succ t ih =>
        intro ht
        rw [Fin.sum_univ_castSucc, matFinProd]
        have hsum_cast :
            (∑ x : Fin t, (-Complex.I * ((-(j : ℝ) / (J : ℝ) : ℝ) : ℂ)) •
              (groupAvgHerm J b ⟨x.castSucc.val, lt_of_lt_of_le x.castSucc.isLt ht⟩ O).mat) =
            (∑ g : Fin t, (-Complex.I * ((-(j : ℝ) / (J : ℝ) : ℝ) : ℂ)) •
              (groupAvgHerm J b ⟨g.val, lt_of_lt_of_le g.isLt (Nat.le_of_succ_le ht)⟩ O).mat) :=
          Finset.sum_congr rfl fun _ _ => rfl
        have hprod_cast :
            matFinProd t (fun g : Fin t =>
              unitaryEvol (groupAvgHerm J b ⟨g.castSucc.val, lt_of_lt_of_le g.castSucc.isLt ht⟩ O)
                (-((j : ℝ) / (J : ℝ)))) =
            matFinProd t (fun g : Fin t =>
              unitaryEvol (groupAvgHerm J b ⟨g.val, lt_of_lt_of_le g.isLt (Nat.le_of_succ_le ht)⟩ O)
                (-((j : ℝ) / (J : ℝ)))) := by
          congr 1
        rw [hsum_cast, hprod_cast, ← ih (Nat.le_of_succ_le ht)]
        have hcomm_sum : Commute
            ((-Complex.I * ((-(j : ℝ) / (J : ℝ) : ℝ) : ℂ)) •
              (groupAvgHerm J b ⟨t, ht⟩ O).mat)
            (∑ g : Fin t, (-Complex.I * ((-(j : ℝ) / (J : ℝ) : ℝ) : ℂ)) •
              (groupAvgHerm J b ⟨g.val, lt_of_lt_of_le g.isLt (Nat.le_of_succ_le ht)⟩ O).mat) := by
          refine Commute.sum_right _ _ _ fun g _ => ?_
          have hc : Commute (groupAvgHerm J b ⟨t, ht⟩ O).mat
              (groupAvgHerm J b ⟨g.val, lt_of_lt_of_le g.isLt (Nat.le_of_succ_le ht)⟩ O).mat :=
            hcomm ⟨t, ht⟩ ⟨g.val, lt_of_lt_of_le g.isLt (Nat.le_of_succ_le ht)⟩
          exact (hc.smul_left _).smul_right _
        have hlast :
            (-Complex.I * ((-(j : ℝ) / (J : ℝ) : ℝ) : ℂ)) •
              (groupAvgHerm J b ⟨(Fin.last t).val, lt_of_lt_of_le (Fin.last t).isLt ht⟩ O).mat =
            (-Complex.I * ((-(j : ℝ) / (J : ℝ) : ℝ) : ℂ)) •
              (groupAvgHerm J b ⟨t, ht⟩ O).mat := rfl
        rw [hlast, add_comm, NormedSpace.exp_add_of_commute hcomm_sum]
        congr 1
        unfold unitaryEvol
        congr 2
        push_cast; ring
  have hfull := hprefix J le_rfl
  rw [← hfull]
  unfold unitaryEvol
  congr 1
  rw [hdecomp, HermitianMat.mat_smul, HermitianMat.mat_finset_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  ext a c
  simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  push_cast; ring

/-- Spectral probability distribution of a Hermitian observable `O` on mixed state `ρ`:
    `p(e) = ⟨v_e | ρ | v_e⟩` for the `e`-th eigenvector `v_e = O.H.eigenvectorBasis e`. -/
def spectralLaw {d : Type} [Fintype d] [DecidableEq d]
    (O : HermitianMat d ℂ) (ρ : MState d) : ProbDistribution d :=
  let U : Matrix d d ℂ := (O.H.eigenvectorUnitary : Matrix d d ℂ)
  ProbDistribution.mk'
    (fun e : d => RCLike.re ((Uᴴ * ρ.m * U) e e))
    (fun e => by
      have hpsd : (Uᴴ * ρ.m * U).PosSemidef :=
        (HermitianMat.zero_le_iff.mp ρ.nonneg).conjTranspose_mul_mul_same U
      have hdiag := hpsd.diag_nonneg (i := e)
      exact Complex.le_def.mp hdiag |>.1)
    (by
      have hU : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp O.H.eigenvectorUnitary.2
      have htr : (Uᴴ * ρ.m * U).trace = ρ.m.trace := by
        rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul]
      have hre : RCLike.re (ρ.m.trace) = 1 := by
        rw [← MState.mat_M]
        exact ρ.tr
      calc ∑ e : d, RCLike.re ((Uᴴ * ρ.m * U) e e)
          = RCLike.re (∑ e : d, (Uᴴ * ρ.m * U) e e) := (map_sum RCLike.re _ _).symm
        _ = RCLike.re ((Uᴴ * ρ.m * U).trace) := rfl
        _ = RCLike.re (ρ.m.trace) := by rw [htr]
        _ = 1 := hre)

/-- Expectation of `O.H.eigenvalues` under `spectralLaw O ρ` equals `ρ.exp_val O`. -/
theorem spectralLaw_expect {d : Type} [Fintype d] [DecidableEq d]
    (O : HermitianMat d ℂ) (ρ : MState d) :
    probExpect (spectralLaw O ρ) O.H.eigenvalues = ρ.exp_val O := by
  let U : Matrix d d ℂ := (O.H.eigenvectorUnitary : Matrix d d ℂ)
  have hO : O.mat = U * Matrix.diagonal (fun e => (O.H.eigenvalues e : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
      O.H.spectral_theorem
  have htr : (ρ.m * O.mat).trace =
      ∑ e : d, (Uᴴ * ρ.m * U) e e * (O.H.eigenvalues e : ℂ) := by
    conv_lhs => rw [hO]
    have hcyc : (ρ.m * (U * Matrix.diagonal (fun e => (O.H.eigenvalues e : ℂ)) * Uᴴ)).trace =
        ((Uᴴ * ρ.m * U) * Matrix.diagonal (fun e => (O.H.eigenvalues e : ℂ))).trace := by
      have hassoc : ρ.m * (U * Matrix.diagonal (fun e => (O.H.eigenvalues e : ℂ)) * Uᴴ) =
          (ρ.m * U * Matrix.diagonal (fun e => (O.H.eigenvalues e : ℂ))) * Uᴴ := by
        simp only [Matrix.mul_assoc]
      rw [hassoc, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [hcyc]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
  change ∑ e : d, RCLike.re ((Uᴴ * ρ.m * U) e e) * O.H.eigenvalues e =
    RCLike.re ((ρ.M.mat * O.mat).trace)
  rw [MState.mat_M, htr, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp

open scoped Matrix.Norms.L2Operator in
/-- Every eigenvalue of a Hermitian contraction `‖O.mat‖ ≤ 1` lies in `[-1, 1]`. -/
theorem eigenvalues_abs_le_one_of_opNorm_le_one {d : Type} [Fintype d] [DecidableEq d]
    (O : HermitianMat d ℂ) (hO : ‖O.mat‖ ≤ 1) (e : d) :
    -1 ≤ O.H.eigenvalues e ∧ O.H.eigenvalues e ≤ 1 := by
  rw [← abs_le]
  let v := O.H.eigenvectorBasis e
  have hv_norm : ‖v‖ = 1 := O.H.eigenvectorBasis.orthonormal.1 e
  have hv_eig : Matrix.toEuclideanCLM (𝕜 := ℂ) O.mat v = (O.H.eigenvalues e : ℂ) • v := by
    ext i
    simpa [v, Matrix.ofLp_toEuclideanCLM] using congrFun (O.H.mulVec_eigenvectorBasis e) i
  have hle : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) O.mat v‖ ≤ ‖O.mat‖ * ‖v‖ := by
    have h := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) O.mat) v
    rwa [Matrix.l2_opNorm_toEuclideanCLM] at h
  rw [hv_eig, norm_smul, hv_norm, mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs] at hle
  exact hle.trans hO

/-! ### Maximal-Coupling Gluing & Exact Indexed Block Encoding of Compiled Effects -/

/-- Maximal-coupling gluing on finite `ProbDistribution`s:
    given `p, q` on `α` and a coupling `π` of `(q, μ)` on `α × β`, there exists a genuine
    coupling `ν` of `(p, μ)` such that for every event `E`, `Pr_ν(E) ≤ Pr_π(E) + TV(p, q)`. -/
theorem coupling_glue_tv {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (p q : ProbDistribution α) (μ : ProbDistribution β) (π : ProbDistribution (α × β))
    (hπ1 : probMap Prod.fst π = q) (hπ2 : probMap Prod.snd π = μ) :
    ∃ ν : ProbDistribution (α × β),
      probMap Prod.fst ν = p ∧
      probMap Prod.snd ν = μ ∧
      ∀ (E : α × β → Prop) [DecidablePred E],
        probEvent ν E ≤ probEvent π E + tvDist p q := by
  by_cases hδ0 : tvDist p q = 0
  · -- `p = q`: use `π` itself!
    have hpq : p = q := by
      ext x
      have hsum0 : ∑ y : α, |(p y : ℝ) - (q y : ℝ)| = 0 := by
        unfold tvDist at hδ0; linarith
      have hx0 : |(p x : ℝ) - (q x : ℝ)| = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp hsum0 x (Finset.mem_univ x)
      exact sub_eq_zero.mp (abs_eq_zero.mp hx0)
    refine ⟨π, hπ1.trans hpq.symm, hπ2, fun E _ => by linarith⟩
  · have hδ_pos : 0 < tvDist p q := lt_of_le_of_ne (tvDist_nonneg p q) (Ne.symm hδ0)
    set δ := tvDist p q
    let m : α → ℝ := fun x => min (p x : ℝ) (q x : ℝ)
    let p_plus : α → ℝ := fun x => max ((p x : ℝ) - (q x : ℝ)) 0
    let q_plus : α → ℝ := fun x => max ((q x : ℝ) - (p x : ℝ)) 0
    have hm_nn : ∀ x, 0 ≤ m x := fun x => le_min (prob_nonneg p x) (prob_nonneg q x)
    have hpp_nn : ∀ x, 0 ≤ p_plus x := fun _ => le_max_right _ _
    have hqp_nn : ∀ x, 0 ≤ q_plus x := fun _ => le_max_right _ _
    have hmp : ∀ x, m x + p_plus x = (p x : ℝ) := fun x => by
      dsimp only [m, p_plus]
      rcases le_total (p x : ℝ) (q x : ℝ) with h | h
      · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), add_zero]
      · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]; ring
    have hmq : ∀ x, m x + q_plus x = (q x : ℝ) := fun x => by
      dsimp only [m, q_plus]
      rcases le_total (p x : ℝ) (q x : ℝ) with h | h
      · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]; ring
      · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h), add_zero]
    have hsum_pp : ∑ x : α, p_plus x = δ := by
      have h := tvDist_eq_pos_part p q
      dsimp only [δ]; rw [h]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : α => (q x : ℝ) ≤ (p x : ℝ))]
      have h1 : ∑ x ∈ Finset.univ.filter (fun x : α => (q x : ℝ) ≤ (p x : ℝ)), p_plus x =
          ∑ x ∈ Finset.univ.filter (fun x : α => (q x : ℝ) ≤ (p x : ℝ)), ((p x : ℝ) - (q x : ℝ)) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact max_eq_left (sub_nonneg.mpr hx)
      have h2 : ∑ x ∈ Finset.univ.filter (fun x : α => ¬ (q x : ℝ) ≤ (p x : ℝ)), p_plus x = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hx
        exact max_eq_right (sub_nonpos.mpr hx.le)
      rw [h1, h2, add_zero]
    have hsum_qp : ∑ x : α, q_plus x = δ := by
      have hsub : ∑ x : α, (p_plus x - q_plus x) = 0 := by
        have hpt : ∀ x, p_plus x - q_plus x = (p x : ℝ) - (q x : ℝ) := fun x => by
          linarith [hmp x, hmq x]
        simp_rw [hpt, Finset.sum_sub_distrib, p.normalized, q.normalized, sub_self]
      rw [Finset.sum_sub_distrib, hsum_pp] at hsub
      linarith
    -- Maximal coupling `γ` of `(p, q)`
    let γ : α → α → ℝ := fun x y => (if x = y then m x else 0) + p_plus x * q_plus y / δ
    have hγ_nn : ∀ x y, 0 ≤ γ x y := fun x y =>
      add_nonneg (by split_ifs; exact hm_nn x; exact le_rfl)
        (div_nonneg (mul_nonneg (hpp_nn x) (hqp_nn y)) hδ_pos.le)
    have hγ_fst : ∀ x, ∑ y : α, γ x y = (p x : ℝ) := by
      intro x
      simp only [γ, Finset.sum_add_distrib]
      have h1 : ∑ y : α, (if x = y then m x else 0) = m x := by
        rw [Finset.sum_eq_single x]
        · simp
        · intro y _ hy; simp [Ne.symm hy]
        · simp
      have h2 : ∑ y : α, p_plus x * q_plus y / δ = p_plus x := by
        rw [← Finset.sum_div, ← Finset.mul_sum, hsum_qp, mul_div_cancel_right₀ _ hδ_pos.ne']
      rw [h1, h2, hmp x]
    have hγ_snd : ∀ y, ∑ x : α, γ x y = (q y : ℝ) := by
      intro y
      simp only [γ, Finset.sum_add_distrib]
      have h1 : ∑ x : α, (if x = y then m x else 0) = m y := by
        rw [Finset.sum_eq_single y]
        · simp
        · intro x _ hx; simp [hx]
        · simp
      have h2 : ∑ x : α, p_plus x * q_plus y / δ = q_plus y := by
        rw [← Finset.sum_div, ← Finset.sum_mul, hsum_pp, mul_div_cancel_left₀ _ hδ_pos.ne']
      rw [h1, h2, hmq y]
    -- Conditional kernel `K y w = π(y, w) / q(y)` (with fallback `μ w` when `q y = 0`)
    have hπ_fst : ∀ y : α, ∑ w : β, (π (y, w) : ℝ) = (q y : ℝ) := by
      intro y
      have h := congrArg (fun r : ProbDistribution α => (r y : ℝ)) hπ1
      rw [probMap_apply] at h
      rw [← h]
      symm
      refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        exact Prod.ext (h₁.trans h₂.symm) hb
      · intro w _; exact ⟨(y, w), by simp, rfl⟩
      · intro ⟨a, b⟩ h₁
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁
        subst h₁; rfl
    have hπ_snd : ∀ w : β, ∑ y : α, (π (y, w) : ℝ) = (μ w : ℝ) := by
      intro w
      have h := congrArg (fun r : ProbDistribution β => (r w : ℝ)) hπ2
      rw [probMap_apply] at h
      rw [← h]
      symm
      refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        exact Prod.ext ha (h₁.trans h₂.symm)
      · intro y _; exact ⟨(y, w), by simp, rfl⟩
      · intro ⟨a, b⟩ h₁
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁
        subst h₁; rfl
    let K : α → β → ℝ := fun y w => if (q y : ℝ) = 0 then (μ w : ℝ) else (π (y, w) : ℝ) / (q y : ℝ)
    have hK_nn : ∀ y w, 0 ≤ K y w := fun y w => by
      dsimp only [K]; split_ifs
      · exact prob_nonneg μ w
      · exact div_nonneg (prob_nonneg π (y, w)) (prob_nonneg q y)
    have hK_sum : ∀ y, ∑ w : β, K y w = 1 := by
      intro y
      dsimp only [K]
      by_cases hqy : (q y : ℝ) = 0
      · simp [hqy, μ.normalized]
      · simp only [hqy, ↓reduceIte]
        rw [← Finset.sum_div, hπ_fst y, div_self hqy]
    have hqK : ∀ y w, (q y : ℝ) * K y w = (π (y, w) : ℝ) := by
      intro y w
      dsimp only [K]
      by_cases hqy : (q y : ℝ) = 0
      · simp only [hqy, ↓reduceIte, zero_mul]
        have hsum0 : ∑ w' : β, (π (y, w') : ℝ) = 0 := (hπ_fst y).trans hqy
        exact ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => prob_nonneg π _)).mp hsum0 w
          (Finset.mem_univ w)).symm
      · simp only [hqy, ↓reduceIte]
        exact mul_div_cancel₀ _ hqy
    let ν : ProbDistribution (α × β) :=
      ProbDistribution.mk'
        (fun xw => ∑ y : α, γ xw.1 y * K y xw.2)
        (fun xw => Finset.sum_nonneg fun y _ => mul_nonneg (hγ_nn xw.1 y) (hK_nn y xw.2))
        (by
          rw [Fintype.sum_prod_type]
          have h1 : ∀ x : α, ∑ w : β, ∑ y : α, γ x y * K y w = (p x : ℝ) := by
            intro x
            rw [Finset.sum_comm]
            simp_rw [← Finset.mul_sum, hK_sum, mul_one]
            exact hγ_fst x
          simp_rw [h1]
          exact p.normalized)
    refine ⟨ν, ?_, ?_, ?_⟩
    · ext x
      rw [probMap_apply]
      have hfib : ∑ xw ∈ Finset.univ.filter (fun z : α × β => z.1 = x), (ν xw : ℝ) =
          ∑ w : β, (ν (x, w) : ℝ) := by
        refine Finset.sum_bij (fun z _ => z.2) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
          exact Prod.ext (h₁.trans h₂.symm) hb
        · intro w _; exact ⟨(x, w), by simp, rfl⟩
        · intro ⟨a, b⟩ h₁
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁
          subst h₁; rfl
      rw [hfib]
      change ∑ w : β, ∑ y : α, γ x y * K y w = (p x : ℝ)
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hK_sum, mul_one]
      exact hγ_fst x
    · ext w
      rw [probMap_apply]
      have hfib : ∑ xw ∈ Finset.univ.filter (fun z : α × β => z.2 = w), (ν xw : ℝ) =
          ∑ x : α, (ν (x, w) : ℝ) := by
        refine Finset.sum_bij (fun z _ => z.1) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
          exact Prod.ext ha (h₁.trans h₂.symm)
        · intro x _; exact ⟨(x, w), by simp, rfl⟩
        · intro ⟨a, b⟩ h₁
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁
          subst h₁; rfl
      rw [hfib]
      change ∑ x : α, ∑ y : α, γ x y * K y w = (μ w : ℝ)
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, hγ_snd, hqK]
      exact hπ_snd w
    · intro E _
      rw [probEvent_eq_expect, probEvent_eq_expect]
      change ∑ xw : α × β, (∑ y : α, γ xw.1 y * K y xw.2) * (if E xw then 1 else 0) ≤
        (∑ xw : α × β, (π xw : ℝ) * (if E xw then 1 else 0)) + δ
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hsplit : ∀ (x : α) (w : β),
          (∑ y : α, γ x y * K y w) * (if E (x, w) then (1 : ℝ) else 0) ≤
          (π (x, w) : ℝ) * (if E (x, w) then (1 : ℝ) else 0) +
          ∑ y : α, (p_plus x * q_plus y / δ) * K y w := by
        intro x w
        have hdiag : (if x = x then m x else 0) * K x w ≤ (π (x, w) : ℝ) := by
          simp only [↓reduceIte]
          have hm_le : m x ≤ (q x : ℝ) := min_le_right _ _
          calc m x * K x w ≤ (q x : ℝ) * K x w := mul_le_mul_of_nonneg_right hm_le (hK_nn x w)
            _ = (π (x, w) : ℝ) := hqK x w
        have hsum_eq : ∑ y : α, γ x y * K y w =
            m x * K x w + ∑ y : α, (p_plus x * q_plus y / δ) * K y w := by
          simp only [γ, add_mul, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single x]
          · simp
          · intro y _ hy; simp [Ne.symm hy]
          · simp
        rw [hsum_eq]
        split_ifs with hE
        · simp only [mul_one]
          linarith [show m x * K x w ≤ (π (x, w) : ℝ) by simpa using hdiag]
        · simp only [mul_zero, zero_add]
          exact Finset.sum_nonneg fun y _ =>
            mul_nonneg (div_nonneg (mul_nonneg (hpp_nn x) (hqp_nn y)) hδ_pos.le) (hK_nn y w)
      calc ∑ x : α, ∑ w : β, (∑ y : α, γ x y * K y w) * (if E (x, w) then 1 else 0)
          ≤ ∑ x : α, ∑ w : β, ((π (x, w) : ℝ) * (if E (x, w) then 1 else 0) +
              ∑ y : α, (p_plus x * q_plus y / δ) * K y w) :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun w _ => hsplit x w
        _ = (∑ x : α, ∑ w : β, (π (x, w) : ℝ) * (if E (x, w) then 1 else 0)) +
            ∑ x : α, ∑ w : β, ∑ y : α, (p_plus x * q_plus y / δ) * K y w := by
            simp_rw [Finset.sum_add_distrib]
        _ = (∑ x : α, ∑ w : β, (π (x, w) : ℝ) * (if E (x, w) then 1 else 0)) + δ := by
            congr 1
            have hrem : ∀ x : α, ∑ w : β, ∑ y : α, (p_plus x * q_plus y / δ) * K y w = p_plus x := by
              intro x
              rw [Finset.sum_comm]
              simp_rw [← Finset.mul_sum, hK_sum, mul_one, ← Finset.sum_div, ← Finset.mul_sum,
                hsum_qp, mul_div_cancel_right₀ _ hδ_pos.ne']
            simp_rw [hrem]
            exact hsum_pp

/-- Kraus block `K_{w, y} = ⟨w, y| V |0, 0⟩` of a sampler unitary `V` on `(W × Y) × d`. -/
def samplerKraus {W Y d : Type} [Zero W] [Zero Y]
    (V : Matrix ((W × Y) × d) ((W × Y) × d) ℂ) (w : W) (y : Y) : Matrix d d ℂ :=
  Matrix.of fun z x => V ((w, y), z) ((0, 0), x)

/-- Born-rule POVM element `M_y = ∑_w K_{w, y}† K_{w, y}` of running unitary `V` on `|0_W, 0_Y⟩`
    and measuring `Y` (tracing out `W`). -/
def samplerPOVMMat {W Y d : Type} [Fintype W] [Zero W] [Zero Y] [Fintype d]
    (V : Matrix ((W × Y) × d) ((W × Y) × d) ℂ) (y : Y) : Matrix d d ℂ :=
  ∑ w : W, (samplerKraus V w y)ᴴ * samplerKraus V w y

lemma samplerPOVMMat_psd {W Y d : Type} [Fintype W] [Zero W] [Zero Y] [Fintype d]
    (V : Matrix ((W × Y) × d) ((W × Y) × d) ℂ) (y : Y) :
    (samplerPOVMMat V y).PosSemidef :=
  Finset.sum_induction _ (fun M : Matrix d d ℂ => M.PosSemidef)
    (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero
    (fun w _ => Matrix.posSemidef_conjTranspose_mul_self (samplerKraus V w y))

lemma samplerPOVMMat_sum_one {W Y d : Type} [Fintype W] [DecidableEq W] [Zero W]
    [Fintype Y] [DecidableEq Y] [Zero Y] [Fintype d] [DecidableEq d]
    {V : Matrix ((W × Y) × d) ((W × Y) × d) ℂ}
    (hV : V ∈ Matrix.unitaryGroup ((W × Y) × d) ℂ) :
    ∑ y : Y, samplerPOVMMat V y = 1 := by
  have hVV : Vᴴ * V = 1 := (Matrix.mem_unitaryGroup_iff').mp hV
  ext x₁ x₂
  have h12 := congrFun₂ hVV ((0, 0), x₁) ((0, 0), x₂)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    Matrix.one_apply, Prod.mk.injEq, true_and] at h12
  simp only [samplerPOVMMat, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    samplerKraus, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_comm]
  exact h12

/-- Genuine `POVM Y d` induced by a compiled quantum sampler unitary `V` on `(W × Y) × d`. -/
def samplerPOVM {W Y d : Type} [Fintype W] [DecidableEq W] [Zero W]
    [Fintype Y] [DecidableEq Y] [Zero Y] [Fintype d] [DecidableEq d]
    (V : Matrix ((W × Y) × d) ((W × Y) × d) ℂ)
    (hV : V ∈ Matrix.unitaryGroup ((W × Y) × d) ℂ) : POVM Y d where
  mats y := ⟨samplerPOVMMat V y, (samplerPOVMMat_psd V y).isHermitian⟩
  nonneg y := HermitianMat.zero_le_iff.mpr (samplerPOVMMat_psd V y)
  normalized := by
    let f : Y → HermitianMat d ℂ := fun y => ⟨samplerPOVMMat V y, (samplerPOVMMat_psd V y).isHermitian⟩
    have hsum : HermitianMat.mat (∑ y : Y, f y) = (1 : HermitianMat d ℂ).mat := by
      rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
      exact samplerPOVMMat_sum_one hV
    exact Subtype.ext hsum

/-- Compiled binary effect `E_i = ∑_y (acc(i, y) / 2^b) M_{i, y}` for a dyadic acceptance table
    `acc : Fin M → Y → ℕ` with `acc i y ≤ 2^b` (`app_general_circuits.tex` L109–115). -/
def compiledEffect {M b : ℕ} {W Y d : Type} [Fintype W] [DecidableEq W] [Zero W]
    [Fintype Y] [DecidableEq Y] [Zero Y] [Fintype d] [DecidableEq d]
    (V : Fin M → Matrix ((W × Y) × d) ((W × Y) × d) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup ((W × Y) × d) ℂ)
    (acc : Fin M → Y → ℕ) (i : Fin M) : HermitianMat d ℂ :=
  ∑ y : Y, (((acc i y : ℝ) / ((2 ^ b : ℕ) : ℝ))) • (samplerPOVM (V i) (hV i)).mats y

lemma compiledEffect_bounds {M b : ℕ} {W Y d : Type} [Fintype W] [DecidableEq W] [Zero W]
    [Fintype Y] [DecidableEq Y] [Zero Y] [Fintype d] [DecidableEq d]
    (V : Fin M → Matrix ((W × Y) × d) ((W × Y) × d) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup ((W × Y) × d) ℂ)
    (acc : Fin M → Y → ℕ) (hacc : ∀ i y, acc i y ≤ 2 ^ b) (i : Fin M) :
    0 ≤ compiledEffect (b := b) V hV acc i ∧
    compiledEffect (b := b) V hV acc i ≤ 1 := by
  have h2b_pos : (0 : ℝ) < ((2 ^ b : ℕ) : ℝ) := by positivity
  constructor
  · refine Finset.sum_nonneg fun y _ => ?_
    have hcoeff : 0 ≤ (acc i y : ℝ) / ((2 ^ b : ℕ) : ℝ) := by positivity
    rw [HermitianMat.zero_le_iff, HermitianMat.mat_smul]
    exact (HermitianMat.zero_le_iff.mp ((samplerPOVM (V i) (hV i)).nonneg y)).smul hcoeff
  · rw [← (samplerPOVM (V i) (hV i)).normalized]
    refine Finset.sum_le_sum fun y _ => ?_
    have hcoeff : (acc i y : ℝ) / ((2 ^ b : ℕ) : ℝ) ≤ 1 :=
      (div_le_one h2b_pos).mpr (by exact_mod_cast hacc i y)
    rw [HermitianMat.le_iff, HermitianMat.mat_sub, HermitianMat.mat_smul]
    have hrew : ((samplerPOVM (V i) (hV i)).mats y).mat -
        ((acc i y : ℝ) / ((2 ^ b : ℕ) : ℝ)) • ((samplerPOVM (V i) (hV i)).mats y).mat =
        (1 - (acc i y : ℝ) / ((2 ^ b : ℕ) : ℝ)) • ((samplerPOVM (V i) (hV i)).mats y).mat := by
      rw [sub_smul, one_smul]
    rw [hrew]
    exact (HermitianMat.zero_le_iff.mp ((samplerPOVM (V i) (hV i)).nonneg y)).smul (by linarith)

/-- Ancilla space for exact indexed block encoding of compiled effects `E_i, I - E_i`:
    sampler workspace `W × Y`, `b`-bit uniform comparison register `Fin (2^b)`, and clean flag `Qubit`. -/
abbrev EffectAnc (W Y : Type) (b : ℕ) := (W × Y) × Fin (2 ^ b) × Qubit

/-- Uniform amplitude vector `(1 / √(2^b), …, 1 / √(2^b))` on `Fin (2^b)`. -/
def unifAmp (b : ℕ) : Fin (2 ^ b) → ℝ := fun _ => (Real.sqrt ((2 ^ b : ℕ) : ℝ))⁻¹

lemma unifAmp_norm_sq (b : ℕ) : ∑ u : Fin (2 ^ b), (unifAmp b u) ^ 2 = 1 := by
  simp only [unifAmp, inv_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpos : (0 : ℝ) < ((2 ^ b : ℕ) : ℝ) := by positivity
  rw [Real.sq_sqrt hpos.le, mul_inv_cancel₀ hpos.ne']

/-- Uniform superposition preparation unitary on `Fin (2^b)` via Householder reflection. -/
def unifPrepMat (b : ℕ) : Matrix (Fin (2 ^ b)) (Fin (2 ^ b)) ℂ :=
  have hpos : 2 ^ b = (2 ^ b - 1) + 1 := (Nat.sub_add_cancel (Nat.one_le_pow b 2 (by norm_num))).symm
  let e : Fin (2 ^ b) ≃ Fin ((2 ^ b - 1) + 1) := finCongr hpos
  let P := householderPrep (fun k => unifAmp b (e.symm k))
  Matrix.of fun u v => P (e u) (e v)

lemma unifPrepMat_unitary (b : ℕ) : unifPrepMat b ∈ Matrix.unitaryGroup (Fin (2 ^ b)) ℂ := by
  have hpos : 2 ^ b = (2 ^ b - 1) + 1 := (Nat.sub_add_cancel (Nat.one_le_pow b 2 (by norm_num))).symm
  let e : Fin (2 ^ b) ≃ Fin ((2 ^ b - 1) + 1) := finCongr hpos
  have hnorm : ∑ k : Fin ((2 ^ b - 1) + 1), (unifAmp b (e.symm k)) ^ 2 = 1 := by
    rw [Equiv.sum_comp e.symm (fun u => (unifAmp b u) ^ 2)]
    exact unifAmp_norm_sq b
  have hP := householderPrep_unitary _ hnorm
  have hPP : householderPrep (fun k => unifAmp b (e.symm k)) *
      (householderPrep (fun k => unifAmp b (e.symm k)))ᴴ = 1 :=
    (Matrix.mem_unitaryGroup_iff).mp hP
  rw [Matrix.mem_unitaryGroup_iff]
  change unifPrepMat b * (unifPrepMat b)ᴴ = 1
  ext u₁ u₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, unifPrepMat, Matrix.of_apply,
    Matrix.one_apply]
  have hbij := Equiv.sum_comp e (fun k =>
    householderPrep (fun j => unifAmp b (e.symm j)) (e u₁) k *
    star (householderPrep (fun j => unifAmp b (e.symm j)) (e u₂) k))
  rw [hbij]
  have hij := congrFun₂ hPP (e u₁) (e u₂)
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, e.injective.eq_iff] using hij

lemma unifPrepMat_col0 (b : ℕ) (u : Fin (2 ^ b)) :
    unifPrepMat b u 0 = ((Real.sqrt ((2 ^ b : ℕ) : ℝ))⁻¹ : ℂ) := by
  have hpos : 2 ^ b = (2 ^ b - 1) + 1 := (Nat.sub_add_cancel (Nat.one_le_pow b 2 (by norm_num))).symm
  let e : Fin (2 ^ b) ≃ Fin ((2 ^ b - 1) + 1) := finCongr hpos
  have hnorm : ∑ k : Fin ((2 ^ b - 1) + 1), (unifAmp b (e.symm k)) ^ 2 = 1 := by
    rw [Equiv.sum_comp e.symm (fun u => (unifAmp b u) ^ 2)]
    exact unifAmp_norm_sq b
  have he0 : e 0 = 0 := Fin.ext rfl
  change householderPrep (fun k => unifAmp b (e.symm k)) (e u) (e 0) = _
  rw [he0, householderPrep_col0 _ hnorm]
  simp [unifAmp]

/-- Exact indexed block-encoding unitary for compiled effects `E_i` (`flipOnReject = true`)
    or `I - E_i` (`flipOnReject = false`) (`app_general_circuits.tex` L109–114):
    runs `unifPrep ⊗ V_i`, flips clean `Qubit` on rejection/acceptance comparing `u : Fin (2^b)`
    against `acc i y`, and uncomputes `V_iᴴ` and `unifPrepᴴ`. -/
def indexedEffectUnitary {M b : ℕ} {W Y d : Type} [Fintype W] [DecidableEq W] [Zero W]
    [Fintype Y] [DecidableEq Y] [Zero Y] [Fintype d] [DecidableEq d]
    (V : Fin M → Matrix ((W × Y) × d) ((W × Y) × d) ℂ)
    (acc : Fin M → Y → ℕ) (flipOnReject : Bool) :
    Matrix (EffectAnc W Y b × (Fin M × d)) (EffectAnc W Y b × (Fin M × d)) ℂ :=
  let F : Matrix (EffectAnc W Y b × (Fin M × d)) (EffectAnc W Y b × (Fin M × d)) ℂ :=
    Matrix.of fun p q =>
      if p.2.1 = q.2.1 ∧ p.1.2.2 = q.1.2.2 then
        V p.2.1 (p.1.1, p.2.2) (q.1.1, q.2.2) * unifPrepMat b p.1.2.1 q.1.2.1
      else 0
  let Flip : Matrix (EffectAnc W Y b × (Fin M × d)) (EffectAnc W Y b × (Fin M × d)) ℂ :=
    Matrix.of fun p q =>
      if p.1.1 = q.1.1 ∧ p.1.2.1 = q.1.2.1 ∧ p.2 = q.2 then
        let cond : Prop :=
          if flipOnReject then acc p.2.1 p.1.1.2 ≤ p.1.2.1.val
          else p.1.2.1.val < acc p.2.1 p.1.1.2
        if cond then (Qubit.X : Matrix Qubit Qubit ℂ) p.1.2.2 q.1.2.2
        else if p.1.2.2 = q.1.2.2 then 1 else 0
      else 0
  Fᴴ * Flip * F

/-- Indexed block-diagonal matrix `diag_i (A i)` on `Fin M × d`. -/
def indexedBlockDiag {M : ℕ} {d : Type} (A : Fin M → Matrix d d ℂ) :
    Matrix (Fin M × d) (Fin M × d) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then A p.1 p.2 q.2 else 0

lemma indexedEffectUnitary_unitary {M b : ℕ} {W Y d : Type} [Fintype W] [DecidableEq W] [Zero W]
    [Fintype Y] [DecidableEq Y] [Zero Y] [Fintype d] [DecidableEq d]
    (V : Fin M → Matrix ((W × Y) × d) ((W × Y) × d) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup ((W × Y) × d) ℂ)
    (acc : Fin M → Y → ℕ) (flipOnReject : Bool) :
    indexedEffectUnitary (b := b) V acc flipOnReject ∈
      Matrix.unitaryGroup (EffectAnc W Y b × (Fin M × d)) ℂ := by
  set F : Matrix (EffectAnc W Y b × (Fin M × d)) (EffectAnc W Y b × (Fin M × d)) ℂ :=
    Matrix.of fun p q =>
      if p.2.1 = q.2.1 ∧ p.1.2.2 = q.1.2.2 then
        V p.2.1 (p.1.1, p.2.2) (q.1.1, q.2.2) * unifPrepMat b p.1.2.1 q.1.2.1
      else 0
  set Flip : Matrix (EffectAnc W Y b × (Fin M × d)) (EffectAnc W Y b × (Fin M × d)) ℂ :=
    Matrix.of fun p q =>
      if p.1.1 = q.1.1 ∧ p.1.2.1 = q.1.2.1 ∧ p.2 = q.2 then
        let cond : Prop :=
          if flipOnReject then acc p.2.1 p.1.1.2 ≤ p.1.2.1.val
          else p.1.2.1.val < acc p.2.1 p.1.1.2
        if cond then (Qubit.X : Matrix Qubit Qubit ℂ) p.1.2.2 q.1.2.2
        else if p.1.2.2 = q.1.2.2 then 1 else 0
      else 0
  have hF_u : F ∈ Matrix.unitaryGroup (EffectAnc W Y b × (Fin M × d)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change F * Fᴴ = 1
    have hU := (Matrix.mem_unitaryGroup_iff).mp (unifPrepMat_unitary b)
    ext ⟨⟨wy₁, u₁, q₁⟩, i₁, x₁⟩ ⟨⟨wy₂, u₂, q₂⟩, i₂, x₂⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, F, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
    by_cases hiq : i₁ = i₂ ∧ q₁ = q₂
    · rcases hiq with ⟨rfl, rfl⟩
      have hV1 : V i₁ * (V i₁)ᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp (hV i₁)
      have hVij := congrFun₂ hV1 (wy₁, x₁) (wy₂, x₂)
      have hUij := congrFun₂ hU u₁ u₂
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose,
        Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq] at hVij hUij
      have hpull :
          ∑ w : W, ∑ y : Y, ∑ u : Fin (2 ^ b), ∑ q : Qubit, ∑ i : Fin M, ∑ z : d,
            (if i₁ = i ∧ q₁ = q then V i₁ (wy₁, x₁) ((w, y), z) * unifPrepMat b u₁ u else 0) *
            star (if i₁ = i ∧ q₁ = q then V i₁ (wy₂, x₂) ((w, y), z) * unifPrepMat b u₂ u else 0) =
          ∑ w : W, ∑ y : Y, ∑ u : Fin (2 ^ b), ∑ z : d,
            (V i₁ (wy₁, x₁) ((w, y), z) * unifPrepMat b u₁ u) *
            star (V i₁ (wy₂, x₂) ((w, y), z) * unifPrepMat b u₂ u) := by
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun y _ =>
          Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_eq_single q₁]
        · rw [Finset.sum_eq_single i₁]
          · simp
          · intro i _ hi; refine Finset.sum_eq_zero fun z _ => ?_; simp [Ne.symm hi]
          · simp
        · intro q _ hq
          refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun z _ => ?_
          simp [Ne.symm hq]
        · simp
      have hfactor :
          ∑ w : W, ∑ y : Y, ∑ u : Fin (2 ^ b), ∑ z : d,
            (V i₁ (wy₁, x₁) ((w, y), z) * unifPrepMat b u₁ u) *
            star (V i₁ (wy₂, x₂) ((w, y), z) * unifPrepMat b u₂ u) =
          (∑ w : W, ∑ y : Y, ∑ z : d,
            V i₁ (wy₁, x₁) ((w, y), z) * star (V i₁ (wy₂, x₂) ((w, y), z))) *
          (∑ u : Fin (2 ^ b), unifPrepMat b u₁ u * star (unifPrepMat b u₂ u)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun z _ => ?_
        rw [star_mul']; ring
      rw [hpull, hfactor, hVij, hUij]
      by_cases hwy : wy₁ = wy₂ <;> by_cases hx : x₁ = x₂ <;> by_cases hu : u₁ = u₂ <;>
        simp [hwy, hx, hu]
    · have hnot : ¬ ((wy₁ = wy₂ ∧ u₁ = u₂ ∧ q₁ = q₂) ∧ i₁ = i₂ ∧ x₁ = x₂) :=
        fun h => hiq ⟨h.2.1, h.1.2.2⟩
      simp only [hnot, ↓reduceIte]
      refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun y _ =>
        Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun q _ =>
        Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun z _ => ?_
      by_cases h1 : i₁ = i ∧ q₁ = q
      · have h2 : ¬ (i₂ = i ∧ q₂ = q) := fun h =>
          hiq ⟨h1.1.trans h.1.symm, h1.2.trans h.2.symm⟩
        simp [h1, h2]
      · simp [h1]
  have hF'_u : Fᴴ ∈ Matrix.unitaryGroup (EffectAnc W Y b × (Fin M × d)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change Fᴴ * (Fᴴ)ᴴ = 1
    rw [Matrix.conjTranspose_conjTranspose]
    exact (Matrix.mem_unitaryGroup_iff').mp hF_u
  have hFlip_u : Flip ∈ Matrix.unitaryGroup (EffectAnc W Y b × (Fin M × d)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change Flip * Flipᴴ = 1
    have hX : (Qubit.X : Matrix Qubit Qubit ℂ) * (Qubit.X : Matrix Qubit Qubit ℂ)ᴴ = 1 :=
      (Matrix.mem_unitaryGroup_iff).mp Qubit.X.2
    ext ⟨⟨wy₁, u₁, q₁⟩, p₁⟩ ⟨⟨wy₂, u₂, q₂⟩, p₂⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Flip, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
    by_cases hsame : wy₁ = wy₂ ∧ u₁ = u₂ ∧ p₁ = p₂
    · rcases hsame with ⟨rfl, rfl, rfl⟩
      rw [Finset.sum_eq_single wy₁.1]
      · rw [Finset.sum_eq_single wy₁.2]
        · rw [Finset.sum_eq_single u₁]
          · simp only [true_and, and_true]
            have hinner : ∀ q : Qubit,
                ∑ i : Fin M, ∑ z : d,
                  (if p₁ = (i, z) then
                    if (if flipOnReject then acc p₁.1 wy₁.2 ≤ u₁.val else u₁.val < acc p₁.1 wy₁.2)
                    then (Qubit.X : Matrix Qubit Qubit ℂ) q₁ q else if q₁ = q then 1 else 0
                  else 0) *
                  star (if p₁ = (i, z) then
                    if (if flipOnReject then acc p₁.1 wy₁.2 ≤ u₁.val else u₁.val < acc p₁.1 wy₁.2)
                    then (Qubit.X : Matrix Qubit Qubit ℂ) q₂ q else if q₂ = q then 1 else 0
                  else 0) =
                (if (if flipOnReject then acc p₁.1 wy₁.2 ≤ u₁.val else u₁.val < acc p₁.1 wy₁.2)
                  then (Qubit.X : Matrix Qubit Qubit ℂ) q₁ q else if q₁ = q then 1 else 0) *
                star (if (if flipOnReject then acc p₁.1 wy₁.2 ≤ u₁.val else u₁.val < acc p₁.1 wy₁.2)
                  then (Qubit.X : Matrix Qubit Qubit ℂ) q₂ q else if q₂ = q then 1 else 0) := by
              intro q
              rw [Finset.sum_eq_single p₁.1]
              · rw [Finset.sum_eq_single p₁.2]
                · simp
                · intro z _ hz; simp [Prod.ext_iff, Ne.symm hz]
                · simp
              · intro i _ hi
                refine Finset.sum_eq_zero fun z _ => ?_
                simp [Prod.ext_iff, Ne.symm hi]
              · simp
            simp_rw [hinner]
            by_cases hc : (if flipOnReject then acc p₁.1 wy₁.2 ≤ u₁.val else u₁.val < acc p₁.1 wy₁.2)
            · simp only [hc, ↓reduceIte]
              have hq := congrFun₂ hX q₁ q₂
              simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose,
                Matrix.one_apply] using hq
            · simp only [hc, ↓reduceIte]
              rw [Finset.sum_eq_single q₁]
              · by_cases hqq : q₁ = q₂
                · subst hqq; simp
                · simp [hqq, Ne.symm hqq]
              · intro q _ hq; simp [Ne.symm hq]
              · simp
          · intro u _ hu
            refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun i _ =>
              Finset.sum_eq_zero fun z _ => ?_
            simp [Ne.symm hu]
          · simp
        · intro y _ hy
          refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun q _ =>
            Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun z _ => ?_
          simp [Prod.ext_iff, Ne.symm hy]
        · simp
      · intro w _ hw
        refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun u _ =>
          Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun i _ =>
          Finset.sum_eq_zero fun z _ => ?_
        simp [Prod.ext_iff, Ne.symm hw]
      · simp
    · have hnot : ¬ ((wy₁ = wy₂ ∧ u₁ = u₂ ∧ q₁ = q₂) ∧ p₁ = p₂) :=
        fun h => hsame ⟨h.1.1, h.1.2.1, h.2⟩
      simp only [hnot, ↓reduceIte]
      refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun y _ =>
        Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun q _ =>
        Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun z _ => ?_
      by_cases h1 : wy₁ = (w, y) ∧ u₁ = u ∧ p₁ = (i, z)
      · have h2 : ¬ (wy₂ = (w, y) ∧ u₂ = u ∧ p₂ = (i, z)) := fun h =>
          hsame ⟨h1.1.trans h.1.symm, h1.2.1.trans h.2.1.symm, h1.2.2.trans h.2.2.symm⟩
        simp [h1, h2]
      · simp [h1]
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hF'_u hFlip_u) hF_u

open scoped Matrix.Norms.L2Operator in
/-- **Exact indexed block encoding of compiled effects `E_i` (`app_general_circuits.tex` L109–114):**
    For ANY compiled sampler `V_i` and ANY `b`-bit dyadic acceptance table `acc i y ≤ 2^b`,
    `indexedEffectUnitary V acc true` is a unitary with EXACT zero block `diag_i (E_i)` (error `0`). -/
theorem compiledEffect_blockEncoding {M b : ℕ} {W Y d : Type} [Fintype W] [DecidableEq W] [Zero W]
    [Fintype Y] [DecidableEq Y] [Zero Y] [Fintype d] [DecidableEq d]
    (V : Fin M → Matrix ((W × Y) × d) ((W × Y) × d) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup ((W × Y) × d) ℂ)
    (acc : Fin M → Y → ℕ) (hacc : ∀ i y, acc i y ≤ 2 ^ b) :
    IsBlockEncoding (indexedEffectUnitary (b := b) V acc true)
      (indexedBlockDiag fun i => (compiledEffect (b := b) V hV acc i).mat) 1 0 := by
  refine ⟨indexedEffectUnitary_unitary V hV acc true, ?_⟩
  suffices hzb : zeroBlock (indexedEffectUnitary (b := b) V acc true) =
      indexedBlockDiag fun i => (compiledEffect (b := b) V hV acc i).mat by
    rw [hzb, Complex.ofReal_one, one_smul, sub_self, norm_zero]
  set F : Matrix (EffectAnc W Y b × (Fin M × d)) (EffectAnc W Y b × (Fin M × d)) ℂ :=
    Matrix.of fun p q =>
      if p.2.1 = q.2.1 ∧ p.1.2.2 = q.1.2.2 then
        V p.2.1 (p.1.1, p.2.2) (q.1.1, q.2.2) * unifPrepMat b p.1.2.1 q.1.2.1
      else 0
  set Flip : Matrix (EffectAnc W Y b × (Fin M × d)) (EffectAnc W Y b × (Fin M × d)) ℂ :=
    Matrix.of fun p q =>
      if p.1.1 = q.1.1 ∧ p.1.2.1 = q.1.2.1 ∧ p.2 = q.2 then
        if acc p.2.1 p.1.1.2 ≤ p.1.2.1.val then (Qubit.X : Matrix Qubit Qubit ℂ) p.1.2.2 q.1.2.2
        else if p.1.2.2 = q.1.2.2 then 1 else 0
      else 0
  have hQ0 : (Qubit.X : Matrix Qubit Qubit ℂ) 0 0 = 0 := by simp [Qubit.X]
  ext ⟨i₁, x₁⟩ ⟨i₂, x₂⟩
  change (Fᴴ * Flip * F) (((0, 0), 0, 0), (i₁, x₁)) (((0, 0), 0, 0), (i₂, x₂)) = _
  rw [Matrix.mul_assoc]
  -- Evaluate `(Flip * F) ((wy, u, 0), (i, z)) (((0, 0), 0, 0), (i₂, x₂))`
  have hFlipF : ∀ (wy : W × Y) (u : Fin (2 ^ b)) (i : Fin M) (z : d),
      (Flip * F) ((wy, u, 0), (i, z)) (((0, 0), 0, 0), (i₂, x₂)) =
        if u.val < acc i wy.2 ∧ i = i₂ then
          V i (wy, z) ((0, 0), x₂) * unifPrepMat b u 0
        else 0 := by
    intro wy u i z
    simp only [Matrix.mul_apply, Flip, F, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single wy.1]
    · rw [Finset.sum_eq_single wy.2]
      · rw [Finset.sum_eq_single u]
        · rw [Finset.sum_eq_single (0 : Qubit)]
          · rw [Finset.sum_eq_single i]
            · rw [Finset.sum_eq_single z]
              · simp only [and_true, ↓reduceIte]
                by_cases hlt : u.val < acc i wy.2
                · have hnot : ¬ acc i wy.2 ≤ u.val := by omega
                  simp [hlt, hnot]
                · have hge : acc i wy.2 ≤ u.val := by omega
                  simp [hlt, hge, hQ0]
              · intro z' _ hz'; simp [Prod.ext_iff, Ne.symm hz']
              · simp
            · intro i' _ hi'
              refine Finset.sum_eq_zero fun z' _ => ?_
              simp [Prod.ext_iff, Ne.symm hi']
            · simp
          · intro q _ hq
            refine Finset.sum_eq_zero fun i' _ => Finset.sum_eq_zero fun z' _ => ?_
            simp [hq]
          · simp
        · intro u' _ hu'
          refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun i' _ =>
            Finset.sum_eq_zero fun z' _ => ?_
          simp [Ne.symm hu']
        · simp
      · intro y' _ hy'
        refine Finset.sum_eq_zero fun u' _ => Finset.sum_eq_zero fun q _ =>
          Finset.sum_eq_zero fun i' _ => Finset.sum_eq_zero fun z' _ => ?_
        simp [Prod.ext_iff, Ne.symm hy']
      · simp
    · intro w' _ hw'
      refine Finset.sum_eq_zero fun y' _ => Finset.sum_eq_zero fun u' _ =>
        Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun i' _ =>
        Finset.sum_eq_zero fun z' _ => ?_
      simp [Prod.ext_iff, Ne.symm hw']
    · simp
  conv_lhs =>
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  -- Collapse `q = 0` and `i = i₁` from `Fᴴ`
  have hL :
      ∑ w : W, ∑ y : Y, ∑ u : Fin (2 ^ b), ∑ q : Qubit, ∑ i : Fin M, ∑ z : d,
        star (F (((w, y), (u, q)), (i, z)) (((0, 0), (0, 0)), (i₁, x₁))) *
          (Flip * F) (((w, y), (u, q)), (i, z)) (((0, 0), (0, 0)), (i₂, x₂)) =
      ∑ w : W, ∑ y : Y, ∑ u : Fin (2 ^ b), ∑ z : d,
        star (V i₁ ((w, y), z) ((0, 0), x₁) * unifPrepMat b u 0) *
          (if u.val < acc i₁ y ∧ i₁ = i₂ then
            V i₁ ((w, y), z) ((0, 0), x₂) * unifPrepMat b u 0
          else 0) := by
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single (0 : Qubit)]
    · rw [Finset.sum_eq_single i₁]
      · refine Finset.sum_congr rfl fun z _ => ?_
        rw [hFlipF (w, y) u i₁ z]
        simp [F]
      · intro i _ hi
        refine Finset.sum_eq_zero fun z _ => ?_
        simp [F, hi]
      · simp
    · intro q _ hq
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun z _ => ?_
      simp [F, hq]
    · simp
  rw [hL]
  simp only [indexedBlockDiag, Matrix.of_apply]
  by_cases hi : i₁ = i₂
  · subst hi
    simp only [and_true, ↓reduceIte, compiledEffect, HermitianMat.mat_finset_sum, Matrix.sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hcount : ∑ u : Fin (2 ^ b),
        (if u.val < acc i₁ y then ((2 ^ b : ℕ) : ℂ)⁻¹ else 0) =
        (((acc i₁ y : ℝ) / ((2 ^ b : ℕ) : ℝ)) : ℂ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun u : Fin (2 ^ b) => u.val < acc i₁ y)).card = acc i₁ y := by
        have hbij : (Finset.univ.filter (fun u : Fin (2 ^ b) => u.val < acc i₁ y)).card =
            (Finset.range (acc i₁ y)).card := by
          refine Finset.card_bij (fun u _ => u.val) ?_ ?_ ?_
          · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
            exact Finset.mem_range.mpr hu
          · intro u₁ _ u₂ _ h; exact Fin.ext h
          · intro k hk
            rw [Finset.mem_range] at hk
            exact ⟨⟨k, lt_of_lt_of_le hk (hacc i₁ y)⟩, by simp [hk], rfl⟩
        rw [hbij, Finset.card_range]
      rw [hcard]; push_cast; ring
    have hunif_sq : ∀ u : Fin (2 ^ b),
        star (unifPrepMat b u 0) * unifPrepMat b u 0 = (((2 ^ b : ℕ) : ℂ))⁻¹ := by
      intro u
      rw [unifPrepMat_col0 b u]
      have hpos : (0 : ℝ) < ((2 ^ b : ℕ) : ℝ) := by positivity
      rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        ← mul_inv, Real.mul_self_sqrt hpos.le, Complex.ofReal_inv]
      push_cast; rfl
    have hpull_u :
        ∑ w : W, ∑ u : Fin (2 ^ b), ∑ z : d,
          star (V i₁ ((w, y), z) ((0, 0), x₁) * unifPrepMat b u 0) *
            (if u.val < acc i₁ y then V i₁ ((w, y), z) ((0, 0), x₂) * unifPrepMat b u 0 else 0) =
        (∑ u : Fin (2 ^ b), (if u.val < acc i₁ y then ((2 ^ b : ℕ) : ℂ)⁻¹ else 0)) *
        (∑ w : W, ∑ z : d, star (V i₁ ((w, y), z) ((0, 0), x₁)) * V i₁ ((w, y), z) ((0, 0), x₂)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hlt : u.val < acc i₁ y
      · simp only [hlt, ↓reduceIte, star_mul']
        calc _ = (star (unifPrepMat b u 0) * unifPrepMat b u 0) *
              (star (V i₁ ((w, y), z) ((0, 0), x₁)) * V i₁ ((w, y), z) ((0, 0), x₂)) := by ring
          _ = (((2 ^ b : ℕ) : ℂ))⁻¹ *
              (star (V i₁ ((w, y), z) ((0, 0), x₁)) * V i₁ ((w, y), z) ((0, 0), x₂)) := by
              rw [hunif_sq u]
      · simp [hlt]
    rw [hpull_u, hcount, HermitianMat.mat_smul]
    simp [samplerPOVM, samplerPOVMMat, samplerKraus, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.real_smul]
  · simp [hi]

open scoped Matrix.Norms.L2Operator in
/-- **Exact indexed block encoding of complementary compiled effects `I - E_i` (`app_general_circuits.tex` L114):**
    Flipping the clean bit on acceptance (`flipOnReject = false`) yields a unitary with EXACT
    zero block `diag_i (I - E_i)` (error `0`). -/
theorem compiledComplEffect_blockEncoding {M b : ℕ} {W Y d : Type} [Fintype W] [DecidableEq W]
    [Zero W] [Fintype Y] [DecidableEq Y] [Zero Y] [Fintype d] [DecidableEq d]
    (V : Fin M → Matrix ((W × Y) × d) ((W × Y) × d) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup ((W × Y) × d) ℂ)
    (acc : Fin M → Y → ℕ) (hacc : ∀ i y, acc i y ≤ 2 ^ b) :
    IsBlockEncoding (indexedEffectUnitary (b := b) V acc false)
      (indexedBlockDiag fun i => (1 - compiledEffect (b := b) V hV acc i).mat) 1 0 := by
  refine ⟨indexedEffectUnitary_unitary V hV acc false, ?_⟩
  suffices hzb : zeroBlock (indexedEffectUnitary (b := b) V acc false) =
      indexedBlockDiag fun i => (1 - compiledEffect (b := b) V hV acc i).mat by
    rw [hzb, Complex.ofReal_one, one_smul, sub_self, norm_zero]
  set F : Matrix (EffectAnc W Y b × (Fin M × d)) (EffectAnc W Y b × (Fin M × d)) ℂ :=
    Matrix.of fun p q =>
      if p.2.1 = q.2.1 ∧ p.1.2.2 = q.1.2.2 then
        V p.2.1 (p.1.1, p.2.2) (q.1.1, q.2.2) * unifPrepMat b p.1.2.1 q.1.2.1
      else 0
  set Flip : Matrix (EffectAnc W Y b × (Fin M × d)) (EffectAnc W Y b × (Fin M × d)) ℂ :=
    Matrix.of fun p q =>
      if p.1.1 = q.1.1 ∧ p.1.2.1 = q.1.2.1 ∧ p.2 = q.2 then
        if p.1.2.1.val < acc p.2.1 p.1.1.2 then (Qubit.X : Matrix Qubit Qubit ℂ) p.1.2.2 q.1.2.2
        else if p.1.2.2 = q.1.2.2 then 1 else 0
      else 0
  have hQ0 : (Qubit.X : Matrix Qubit Qubit ℂ) 0 0 = 0 := by simp [Qubit.X]
  ext ⟨i₁, x₁⟩ ⟨i₂, x₂⟩
  change (Fᴴ * Flip * F) (((0, 0), 0, 0), (i₁, x₁)) (((0, 0), 0, 0), (i₂, x₂)) = _
  rw [Matrix.mul_assoc]
  have hFlipF : ∀ (wy : W × Y) (u : Fin (2 ^ b)) (i : Fin M) (z : d),
      (Flip * F) ((wy, u, 0), (i, z)) (((0, 0), 0, 0), (i₂, x₂)) =
        if acc i wy.2 ≤ u.val ∧ i = i₂ then
          V i (wy, z) ((0, 0), x₂) * unifPrepMat b u 0
        else 0 := by
    intro wy u i z
    simp only [Matrix.mul_apply, Flip, F, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single wy.1]
    · rw [Finset.sum_eq_single wy.2]
      · rw [Finset.sum_eq_single u]
        · rw [Finset.sum_eq_single (0 : Qubit)]
          · rw [Finset.sum_eq_single i]
            · rw [Finset.sum_eq_single z]
              · simp only [and_true, ↓reduceIte]
                by_cases hge : acc i wy.2 ≤ u.val
                · have hnot : ¬ u.val < acc i wy.2 := by omega
                  simp [hge, hnot]
                · have hlt : u.val < acc i wy.2 := by omega
                  simp [hge, hlt, hQ0]
              · intro z' _ hz'; simp [Prod.ext_iff, Ne.symm hz']
              · simp
            · intro i' _ hi'
              refine Finset.sum_eq_zero fun z' _ => ?_
              simp [Prod.ext_iff, Ne.symm hi']
            · simp
          · intro q _ hq
            refine Finset.sum_eq_zero fun i' _ => Finset.sum_eq_zero fun z' _ => ?_
            simp [hq]
          · simp
        · intro u' _ hu'
          refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun i' _ =>
            Finset.sum_eq_zero fun z' _ => ?_
          simp [Ne.symm hu']
        · simp
      · intro y' _ hy'
        refine Finset.sum_eq_zero fun u' _ => Finset.sum_eq_zero fun q _ =>
          Finset.sum_eq_zero fun i' _ => Finset.sum_eq_zero fun z' _ => ?_
        simp [Prod.ext_iff, Ne.symm hy']
      · simp
    · intro w' _ hw'
      refine Finset.sum_eq_zero fun y' _ => Finset.sum_eq_zero fun u' _ =>
        Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun i' _ =>
        Finset.sum_eq_zero fun z' _ => ?_
      simp [Prod.ext_iff, Ne.symm hw']
    · simp
  conv_lhs =>
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  have hL :
      ∑ w : W, ∑ y : Y, ∑ u : Fin (2 ^ b), ∑ q : Qubit, ∑ i : Fin M, ∑ z : d,
        star (F (((w, y), (u, q)), (i, z)) (((0, 0), (0, 0)), (i₁, x₁))) *
          (Flip * F) (((w, y), (u, q)), (i, z)) (((0, 0), (0, 0)), (i₂, x₂)) =
      ∑ w : W, ∑ y : Y, ∑ u : Fin (2 ^ b), ∑ z : d,
        star (V i₁ ((w, y), z) ((0, 0), x₁) * unifPrepMat b u 0) *
          (if acc i₁ y ≤ u.val ∧ i₁ = i₂ then
            V i₁ ((w, y), z) ((0, 0), x₂) * unifPrepMat b u 0
          else 0) := by
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single (0 : Qubit)]
    · rw [Finset.sum_eq_single i₁]
      · refine Finset.sum_congr rfl fun z _ => ?_
        rw [hFlipF (w, y) u i₁ z]
        simp [F]
      · intro i _ hi
        refine Finset.sum_eq_zero fun z _ => ?_
        simp [F, hi]
      · simp
    · intro q _ hq
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun z _ => ?_
      simp [F, hq]
    · simp
  rw [hL]
  simp only [indexedBlockDiag, Matrix.of_apply]
  by_cases hi : i₁ = i₂
  · subst hi
    have hcompl_eq : (1 - compiledEffect (b := b) V hV acc i₁).mat =
        ∑ y : Y, (((1 - (acc i₁ y : ℝ) / ((2 ^ b : ℕ) : ℝ)) : ℝ) : ℂ) •
          ((samplerPOVM (V i₁) (hV i₁)).mats y).mat := by
      rw [← (samplerPOVM (V i₁) (hV i₁)).normalized, compiledEffect, HermitianMat.mat_sub,
        HermitianMat.mat_finset_sum, HermitianMat.mat_finset_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [HermitianMat.mat_smul]
      ext a c; simp [Complex.real_smul]; ring
    simp only [and_true, ↓reduceIte, hcompl_eq, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hcount : ∑ u : Fin (2 ^ b),
        (if acc i₁ y ≤ u.val then ((2 ^ b : ℕ) : ℂ)⁻¹ else 0) =
        (((1 - (acc i₁ y : ℝ) / ((2 ^ b : ℕ) : ℝ)) : ℝ) : ℂ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun u : Fin (2 ^ b) => acc i₁ y ≤ u.val)).card =
          2 ^ b - acc i₁ y := by
        have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 ^ b))))
          (p := fun u : Fin (2 ^ b) => u.val < acc i₁ y)
        have hlt_card : (Finset.univ.filter (fun u : Fin (2 ^ b) => u.val < acc i₁ y)).card = acc i₁ y := by
          have hbij : (Finset.univ.filter (fun u : Fin (2 ^ b) => u.val < acc i₁ y)).card =
              (Finset.range (acc i₁ y)).card := by
            refine Finset.card_bij (fun u _ => u.val) ?_ ?_ ?_
            · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
              exact Finset.mem_range.mpr hu
            · intro u₁ _ u₂ _ h; exact Fin.ext h
            · intro k hk
              rw [Finset.mem_range] at hk
              exact ⟨⟨k, lt_of_lt_of_le hk (hacc i₁ y)⟩, by simp [hk], rfl⟩
          rw [hbij, Finset.card_range]
        have heq_pred : Finset.univ.filter (fun u : Fin (2 ^ b) => ¬ u.val < acc i₁ y) =
            Finset.univ.filter (fun u : Fin (2 ^ b) => acc i₁ y ≤ u.val) := by
          ext u; simp [not_lt]
        rw [hlt_card, heq_pred, Finset.card_univ, Fintype.card_fin] at hpart
        omega
      rw [hcard, Nat.cast_sub (hacc i₁ y)]
      have h2bC : ((2 ^ b : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero b (by norm_num))
      push_cast
      field_simp [h2bC]
    have hunif_sq : ∀ u : Fin (2 ^ b),
        star (unifPrepMat b u 0) * unifPrepMat b u 0 = (((2 ^ b : ℕ) : ℂ))⁻¹ := by
      intro u
      rw [unifPrepMat_col0 b u]
      have hpos : (0 : ℝ) < ((2 ^ b : ℕ) : ℝ) := by positivity
      rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        ← mul_inv, Real.mul_self_sqrt hpos.le, Complex.ofReal_inv]
      push_cast; rfl
    have hpull_u :
        ∑ w : W, ∑ u : Fin (2 ^ b), ∑ z : d,
          star (V i₁ ((w, y), z) ((0, 0), x₁) * unifPrepMat b u 0) *
            (if acc i₁ y ≤ u.val then V i₁ ((w, y), z) ((0, 0), x₂) * unifPrepMat b u 0 else 0) =
        (∑ u : Fin (2 ^ b), (if acc i₁ y ≤ u.val then ((2 ^ b : ℕ) : ℂ)⁻¹ else 0)) *
        (∑ w : W, ∑ z : d, star (V i₁ ((w, y), z) ((0, 0), x₁)) * V i₁ ((w, y), z) ((0, 0), x₂)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hge : acc i₁ y ≤ u.val
      · simp only [hge, ↓reduceIte, star_mul']
        calc _ = (star (unifPrepMat b u 0) * unifPrepMat b u 0) *
              (star (V i₁ ((w, y), z) ((0, 0), x₁)) * V i₁ ((w, y), z) ((0, 0), x₂)) := by ring
          _ = (((2 ^ b : ℕ) : ℂ))⁻¹ *
              (star (V i₁ ((w, y), z) ((0, 0), x₁)) * V i₁ ((w, y), z) ((0, 0), x₂)) := by
              rw [hunif_sq u]
      · simp [hge]
    rw [hpull_u, hcount]
    change _ = _ * samplerPOVMMat (V i₁) y x₁ x₂
    simp [samplerPOVMMat, samplerKraus, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  · simp [hi]

/-- Discrete QFT unitary on `Fin D` (`D > 0`): `(QFT_D)_{y, j} = D^{-1/2} exp(2πi y j / D)`. -/
def qftMat (D : ℕ) : Matrix (Fin D) (Fin D) ℂ :=
  Matrix.of fun y j =>
    (((Real.sqrt (D : ℝ))⁻¹ : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (y.val : ℂ) * (j.val : ℂ) / (D : ℂ))

lemma qftMat_unitary {D : ℕ} (hD : 0 < D) : qftMat D ∈ Matrix.unitaryGroup (Fin D) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change qftMat D * (qftMat D)ᴴ = 1
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hDC : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  ext y₁ y₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, qftMat, Matrix.of_apply,
    Matrix.one_apply]
  have hterm : ∀ j : Fin D,
      ((((Real.sqrt (D : ℝ))⁻¹ : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (y₁.val : ℂ) * (j.val : ℂ) / (D : ℂ))) *
      star ((((Real.sqrt (D : ℝ))⁻¹ : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (y₂.val : ℂ) * (j.val : ℂ) / (D : ℂ))) =
      ((D : ℂ))⁻¹ * Complex.exp (2 * Real.pi * Complex.I * ((y₁.val : ℂ) - (y₂.val : ℂ)) *
        (j.val : ℂ) / (D : ℂ)) := by
    intro j
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
    have hconj : (starRingEnd ℂ) (2 * ↑Real.pi * Complex.I * ↑y₂.val * ↑j.val / ↑D) =
        -2 * ↑Real.pi * Complex.I * ↑y₂.val * ↑j.val / ↑D := by
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
      ring
    rw [hconj]
    have hsq : (((Real.sqrt (D : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (D : ℝ))⁻¹ : ℝ) : ℂ) = ((D : ℂ))⁻¹ := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hDpos.le, Complex.ofReal_inv,
        Complex.ofReal_natCast]
    calc _ = ((((Real.sqrt (D : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (D : ℝ))⁻¹ : ℝ) : ℂ)) *
          (Complex.exp (2 * ↑Real.pi * Complex.I * ↑y₁.val * ↑j.val / ↑D) *
            Complex.exp (-2 * ↑Real.pi * Complex.I * ↑y₂.val * ↑j.val / ↑D)) := by ring
      _ = ((D : ℂ))⁻¹ * Complex.exp (2 * ↑Real.pi * Complex.I * (↑y₁.val - ↑y₂.val) * ↑j.val / ↑D) := by
          rw [hsq, ← Complex.exp_add]; congr 2; ring
  simp_rw [hterm, ← Finset.mul_sum, dft_root_orthog hD y₂ y₁]
  by_cases hy : y₁ = y₂
  · subst hy; simp [inv_mul_cancel₀ hDC]
  · simp [hy, Ne.symm hy]

/-- Ideal Fejér-`c` phase-estimation unitary on `(Unit × Fin D) × (Fin K → d)` for observable `O`:
    prepares `|a⟩ ∝ ∑_{j<D} a_j |j⟩`, applies `∑_j |j⟩⟨j| ⊗ e^{i j bar O}`, and applies `QFT_Dᴴ`. -/
def idealPhaseUnitary {K : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (O : HermitianMat d ℂ) (m c D : ℕ) (hD : 0 < D) :
    Matrix ((Unit × Fin D) × (Fin K → d)) ((Unit × Fin D) × (Fin K → d)) ℂ :=
  let Z : ℝ := ∑ j ∈ Finset.range D, (fejerConvCoeff m c j) ^ 2
  let e : Fin D ≃ Fin ((D - 1) + 1) := finCongr (Nat.sub_add_cancel hD).symm
  let v : Fin ((D - 1) + 1) → ℝ := fun k => fejerConvCoeff m c (e.symm k).val / Real.sqrt Z
  let P_raw := householderPrep v
  let P : Matrix (Fin D) (Fin D) ℂ := Matrix.of fun j l => P_raw (e j) (e l)
  let liftP : Matrix ((Unit × Fin D) × (Fin K → d)) ((Unit × Fin D) × (Fin K → d)) ℂ :=
    Matrix.of fun p q => if p.2 = q.2 then P p.1.2 q.1.2 else 0
  let liftQFT' : Matrix ((Unit × Fin D) × (Fin K → d)) ((Unit × Fin D) × (Fin K → d)) ℂ :=
    Matrix.of fun p q => if p.2 = q.2 then (qftMat D)ᴴ p.1.2 q.1.2 else 0
  let ctrlE : Matrix ((Unit × Fin D) × (Fin K → d)) ((Unit × Fin D) × (Fin K → d)) ℂ :=
    Matrix.of fun p q =>
      if p.1.2 = q.1.2 then unitaryEvol (copyAvgHerm K O) (-(p.1.2.val : ℝ)) p.2 q.2 else 0
  liftQFT' * ctrlE * liftP

lemma idealPhaseUnitary_unitary {K : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (O : HermitianMat d ℂ) {m c D : ℕ} (hm : 0 < m) (hc : 0 < c) (hD : c * m ≤ D) :
    have hD_pos : 0 < D := lt_of_lt_of_le (Nat.mul_pos hc hm) hD
    idealPhaseUnitary (K := K) O m c D hD_pos ∈
      Matrix.unitaryGroup ((Unit × Fin D) × (Fin K → d)) ℂ := by
  intro hD_pos
  set Z : ℝ := ∑ j ∈ Finset.range D, (fejerConvCoeff m c j) ^ 2
  have hZ_pos : 0 < Z := lt_of_lt_of_le (by positivity) (fejerConvCoeff_sq_sum_ge hm hc hD)
  let e : Fin D ≃ Fin ((D - 1) + 1) := finCongr (Nat.sub_add_cancel hD_pos).symm
  let v : Fin ((D - 1) + 1) → ℝ := fun k => fejerConvCoeff m c (e.symm k).val / Real.sqrt Z
  have hv_norm : ∑ k : Fin ((D - 1) + 1), (v k) ^ 2 = 1 := by
    rw [Equiv.sum_comp e.symm (fun j : Fin D => (fejerConvCoeff m c j.val / Real.sqrt Z) ^ 2)]
    simp_rw [div_pow, Real.sq_sqrt hZ_pos.le]
    rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun j => (fejerConvCoeff m c j) ^ 2)]
    exact div_self hZ_pos.ne'
  have hP_raw := householderPrep_unitary v hv_norm
  set P : Matrix (Fin D) (Fin D) ℂ := Matrix.of fun j l => householderPrep v (e j) (e l)
  have hP_u : P ∈ Matrix.unitaryGroup (Fin D) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change P * Pᴴ = 1
    have h1 := (Matrix.mem_unitaryGroup_iff).mp hP_raw
    ext j₁ j₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, P, Matrix.of_apply, Matrix.one_apply]
    rw [Equiv.sum_comp e (fun k => householderPrep v (e j₁) k * star (householderPrep v (e j₂) k))]
    have hij := congrFun₂ h1 (e j₁) (e j₂)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, e.injective.eq_iff] using hij
  have hQFT'_u : (qftMat D)ᴴ ∈ Matrix.unitaryGroup (Fin D) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change (qftMat D)ᴴ * ((qftMat D)ᴴ)ᴴ = 1
    rw [Matrix.conjTranspose_conjTranspose]
    exact (Matrix.mem_unitaryGroup_iff').mp (qftMat_unitary hD_pos)
  have hlift_u : ∀ {M : Matrix (Fin D) (Fin D) ℂ}, M ∈ Matrix.unitaryGroup (Fin D) ℂ →
      (Matrix.of fun (p q : (Unit × Fin D) × (Fin K → d)) =>
        if p.2 = q.2 then M p.1.2 q.1.2 else 0) ∈
        Matrix.unitaryGroup ((Unit × Fin D) × (Fin K → d)) ℂ := by
    intro M hM
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    have h1 : M * Mᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hM
    ext ⟨⟨u₁, y₁⟩, x₁⟩ ⟨⟨u₂, y₂⟩, x₂⟩
    cases u₁; cases u₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type,
      Matrix.one_apply, Prod.mk.injEq, true_and]
    by_cases hx : x₁ = x₂
    · subst hx
      have hinner : ∀ y : Fin D, ∑ z : Fin K → d,
          (if x₁ = z then M y₁ y else 0) * star (if x₁ = z then M y₂ y else 0) =
          M y₁ y * star (M y₂ y) := by
        intro y
        rw [Finset.sum_eq_single x₁]
        · simp
        · intro z _ hz; simp [Ne.symm hz]
        · simp
      simp_rw [hinner]
      have hy := congrFun₂ h1 y₁ y₂
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose,
        Matrix.one_apply] using hy
    · simp only [hx, and_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun z _ => ?_
      by_cases h1x : x₁ = z
      · have h2x : x₂ ≠ z := fun h => hx (h1x.trans h.symm)
        simp [h1x, h2x]
      · simp [h1x]
  have hctrl_u :
      (Matrix.of fun (p q : (Unit × Fin D) × (Fin K → d)) =>
        if p.1.2 = q.1.2 then unitaryEvol (copyAvgHerm K O) (-(p.1.2.val : ℝ)) p.2 q.2 else 0) ∈
        Matrix.unitaryGroup ((Unit × Fin D) × (Fin K → d)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext ⟨⟨u₁, y₁⟩, x₁⟩ ⟨⟨u₂, y₂⟩, x₂⟩
    cases u₁; cases u₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type,
      Matrix.one_apply, Prod.mk.injEq, true_and]
    by_cases hy : y₁ = y₂
    · subst hy
      rw [Finset.sum_eq_single ()]
      · rw [Finset.sum_eq_single y₁]
        · simp only [↓reduceIte, true_and]
          have hE := (Matrix.mem_unitaryGroup_iff).mp (unitaryEvol_unitary (copyAvgHerm K O) (-(y₁.val : ℝ)))
          have hx := congrFun₂ hE x₁ x₂
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose,
            Matrix.one_apply] using hx
        · intro y _ hne; refine Finset.sum_eq_zero fun z _ => ?_; simp [Ne.symm hne]
        · simp
      · intro u _ hu; cases u; exact (hu rfl).elim
      · simp
    · simp only [hy, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ => ?_
      by_cases h1y : y₁ = y
      · have h2y : y₂ ≠ y := fun h => hy (h1y.trans h.symm)
        simp [h1y, h2y]
      · simp [h1y]
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (hlift_u hQFT'_u) hctrl_u) (hlift_u hP_u)

/-- `K`-copy product eigenbasis unitary `U_K (x) (e) = ∏_t U_O (x t) (e t)` on `Fin K → d`. -/
def copyEigenUnitary {d : Type} [Fintype d] [DecidableEq d] (K : ℕ)
    (O : HermitianMat d ℂ) : Matrix (Fin K → d) (Fin K → d) ℂ :=
  let U : Matrix d d ℂ := (O.H.eigenvectorUnitary : Matrix d d ℂ)
  Matrix.of fun x e => ∏ t : Fin K, U (x t) (e t)

/-- `K`-copy average eigenvalue `avgEig K O e = K⁻¹ ∑_t λ(e t)`. -/
def copyAvgEig {d : Type} [Fintype d] [DecidableEq d] (K : ℕ)
    (O : HermitianMat d ℂ) (e : Fin K → d) : ℝ :=
  (K : ℝ)⁻¹ * ∑ t : Fin K, O.H.eigenvalues (e t)

lemma copyEigenUnitary_unitary {d : Type} [Fintype d] [DecidableEq d] (K : ℕ)
    (O : HermitianMat d ℂ) :
    copyEigenUnitary K O ∈ Matrix.unitaryGroup (Fin K → d) ℂ := by
  let U : Matrix d d ℂ := (O.H.eigenvectorUnitary : Matrix d d ℂ)
  have hU : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp O.H.eigenvectorUnitary.2
  rw [Matrix.mem_unitaryGroup_iff]
  change copyEigenUnitary K O * (copyEigenUnitary K O)ᴴ = 1
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, copyEigenUnitary, Matrix.of_apply,
    star_prod, Matrix.one_apply]
  have hprod :
      (∏ t : Fin K, ∑ e : d, U (x t) e * star (U (y t) e)) =
        ∑ e : Fin K → d, (∏ t : Fin K, U (x t) (e t)) * (∏ t : Fin K, star (U (y t) (e t))) := by
    rw [Fintype.prod_sum (fun (t : Fin K) (e : d) => U (x t) e * star (U (y t) e))]
    refine Finset.sum_congr rfl fun e _ => Finset.prod_mul_distrib
  rw [← hprod]
  have hsite : ∀ t : Fin K, ∑ e : d, U (x t) e * star (U (y t) e) = if x t = y t then 1 else 0 := by
    intro t
    have ht := congrFun₂ hU (x t) (y t)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using ht
  simp_rw [hsite]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ t : Fin K, x t ≠ y t := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    rcases hex with ⟨t, ht⟩
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])

lemma copyAvgHerm_spectral {d : Type} [Fintype d] [DecidableEq d] (K : ℕ)
    (O : HermitianMat d ℂ) :
    (copyAvgHerm K O).mat =
      copyEigenUnitary K O * Matrix.diagonal (fun e => (copyAvgEig K O e : ℂ)) *
        (copyEigenUnitary K O)ᴴ := by
  let U : Matrix d d ℂ := (O.H.eigenvectorUnitary : Matrix d d ℂ)
  have hU : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp O.H.eigenvectorUnitary.2
  have hO : O.mat = U * Matrix.diagonal (fun e => (O.H.eigenvalues e : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
      O.H.spectral_theorem
  have hcopy : ∀ t : Fin K,
      liftCopyMat K t O.mat =
        copyEigenUnitary K O * Matrix.diagonal (fun e => (O.H.eigenvalues (e t) : ℂ)) *
          (copyEigenUnitary K O)ᴴ := by
    intro t
    ext x y
    simp only [liftCopyMat, Matrix.of_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.conjTranspose_apply, copyEigenUnitary, star_prod, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hfactor :
        ∑ e : Fin K → d,
          (∏ s : Fin K, U (x s) (e s)) * (O.H.eigenvalues (e t) : ℂ) *
            (∏ s : Fin K, star (U (y s) (e s))) =
        ∏ s : Fin K, ∑ a : d,
          (if s = t then (O.H.eigenvalues a : ℂ) else 1) * (U (x s) a * star (U (y s) a)) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      have hsingle : ∏ s : Fin K, (if s = t then (O.H.eigenvalues (e s) : ℂ) else 1) =
          (O.H.eigenvalues (e t) : ℂ) := by
        rw [Finset.prod_eq_single t]
        · simp
        · intro s _ hs; simp [hs]
        · simp
      rw [hsingle]; ring
    rw [hfactor]
    have hsite : ∀ s : Fin K,
        ∑ a : d, (if s = t then (O.H.eigenvalues a : ℂ) else 1) * (U (x s) a * star (U (y s) a)) =
          if s = t then O.mat (x t) (y t) else if x s = y s then 1 else 0 := by
      intro s
      by_cases hst : s = t
      · subst hst
        simp only [↓reduceIte]
        have hOt := congrFun₂ hO (x s) (y s)
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
          mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hOt
        rw [hOt]
        refine Finset.sum_congr rfl fun a _ => by ring
      · simp only [hst, ↓reduceIte, one_mul]
        have hUs := congrFun₂ hU (x s) (y s)
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hUs
    simp_rw [hsite]
    by_cases hother : ∀ s : Fin K, s ≠ t → x s = y s
    · rw [ite_eq_left_iff.mpr (fun hn => (hn hother).elim)]
      rw [Finset.prod_eq_single t]
      · simp
      · intro s _ hs; simp [hs, hother s hs]
      · simp
    · rw [ite_eq_right_iff.mpr (fun hc => (hother hc).elim)]
      push Not at hother
      rcases hother with ⟨s, hst, hne⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hst, hne])
  simp only [copyAvgHerm, HermitianMat.mat_smul, HermitianMat.mat_finset_sum]
  have hsum : ∑ t : Fin K, (liftCopyHerm K t O).mat =
      copyEigenUnitary K O * Matrix.diagonal (fun e => ∑ t : Fin K, (O.H.eigenvalues (e t) : ℂ)) *
        (copyEigenUnitary K O)ᴴ := by
    simp_rw [show ∀ t, (liftCopyHerm K t O).mat = liftCopyMat K t O.mat from fun _ => rfl, hcopy,
      ← Finset.sum_mul, ← Finset.mul_sum]
    congr 2
    ext e₁ e₂
    by_cases h : e₁ = e₂
    · subst h; simp [Matrix.sum_apply]
    · simp [Matrix.sum_apply, h]
  rw [hsum, ← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2
  ext e₁ e₂
  by_cases h : e₁ = e₂
  · subst h
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, ↓reduceIte, copyAvgEig,
      Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_natCast, Complex.ofReal_sum]
  · simp [Matrix.smul_apply, h]

open scoped Matrix.Norms.L2Operator in
lemma unitaryEvol_copyAvg_spectral {d : Type} [Fintype d] [DecidableEq d] (K : ℕ)
    (O : HermitianMat d ℂ) (t : ℝ) :
    unitaryEvol (copyAvgHerm K O) t =
      copyEigenUnitary K O *
        Matrix.diagonal (fun e => Complex.exp (-Complex.I * (t : ℂ) * (copyAvgEig K O e : ℂ))) *
        (copyEigenUnitary K O)ᴴ := by
  let U := copyEigenUnitary K O
  have hU_u := copyEigenUnitary_unitary K O
  have hUU : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hU_u
  have hU'U : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU_u
  set D : Matrix (Fin K → d) (Fin K → d) ℂ :=
    Matrix.diagonal (fun e => (-Complex.I * (t : ℂ)) * (copyAvgEig K O e : ℂ))
  have harg : (-Complex.I * (t : ℂ)) • (copyAvgHerm K O).mat = U * D * Uᴴ := by
    rw [copyAvgHerm_spectral K O, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext e₁ e₂
    by_cases h : e₁ = e₂ <;> simp [D, h]
  have hD_pow : ∀ n : ℕ, D ^ n =
      Matrix.diagonal (fun e => ((-Complex.I * (t : ℂ)) * (copyAvgEig K O e : ℂ)) ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ, ih, Matrix.diagonal_mul_diagonal]
        congr 1
  unfold unitaryEvol
  rw [harg]
  let _ : NormedAlgebra ℚ (Matrix (Fin K → d) (Fin K → d) ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  have hconj : NormedSpace.exp (U * D * Uᴴ) = U * NormedSpace.exp D * Uᴴ := by
    let u : Units (Matrix (Fin K → d) (Fin K → d) ℂ) :=
      { val := U, inv := Uᴴ, val_inv := hUU, inv_val := hU'U }
    exact NormedSpace.exp_units_conj u D
  rw [hconj]
  congr 2
  -- Show `NormedSpace.exp D = Matrix.diagonal (fun e => Complex.exp ...)` via `diagCLM`
  have hexp_D : NormedSpace.exp D =
      Matrix.diagonal (fun e => Complex.exp (-Complex.I * (t : ℂ) * (copyAvgEig K O e : ℂ))) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    let diagLM : ((Fin K → d) → ℂ) →ₗ[ℂ] Matrix (Fin K → d) (Fin K → d) ℂ :=
      { toFun := Matrix.diagonal
        map_add' := fun u v => (Matrix.diagonal_add u v).symm
        map_smul' := fun c v => Matrix.diagonal_smul c v }
    let diagCLM : ((Fin K → d) → ℂ) →L[ℂ] Matrix (Fin K → d) (Fin K → d) ℂ :=
      diagLM.mkContinuous 1 (fun v => by
        change ‖Matrix.diagonal v‖ ≤ 1 * ‖v‖
        rw [one_mul, Matrix.l2_opNorm_diagonal])
    have hsum_pi : HasSum
        (fun n : ℕ => fun e : Fin K → d =>
          ((n.factorial : ℂ)⁻¹) * ((-Complex.I * (t : ℂ) * (copyAvgEig K O e : ℂ)) ^ n))
        (fun e : Fin K → d => Complex.exp (-Complex.I * (t : ℂ) * (copyAvgEig K O e : ℂ))) := by
      rw [HasSum, tendsto_pi_nhds]
      intro e
      have he := NormedSpace.expSeries_div_hasSum_exp
        (-Complex.I * (t : ℂ) * (copyAvgEig K O e : ℂ))
      rw [← Complex.exp_eq_exp_ℂ, HasSum] at he
      simpa only [Finset.sum_apply, div_eq_inv_mul] using he
    have hsum_mat : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • D ^ n)
        (Matrix.diagonal (fun e => Complex.exp (-Complex.I * (t : ℂ) * (copyAvgEig K O e : ℂ)))) := by
      have hmap := hsum_pi.map diagCLM.toAddMonoidHom diagCLM.continuous
      refine hmap.congr_fun fun n => ?_
      rw [hD_pow n, ← Matrix.diagonal_smul]
      rfl
    exact hsum_mat.tsum_eq
  rw [hexp_D]

/-- Diagonalized POVM matrix of `idealPhaseUnitary O m c D` in the product eigenbasis `U_K`. -/
private lemma idealPhaseUnitary_povm_diag {K m c D : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (O : HermitianMat d ℂ) (hm : 0 < m) (hc : 0 < c) (hD : c * m ≤ D) [NeZero D] (y : Fin D) :
    have hD_pos : 0 < D := lt_of_lt_of_le (Nat.mul_pos hc hm) hD
    samplerPOVMMat (idealPhaseUnitary (K := K) O m c D hD_pos) y =
      copyEigenUnitary K O *
        Matrix.diagonal (fun e : Fin K → d =>
          ((fejerPhaseDist m c D hm hc hD (copyAvgEig K O e) y : ℝ) : ℂ)) *
        (copyEigenUnitary K O)ᴴ := by
  intro hD_pos
  set Z : ℝ := ∑ j ∈ Finset.range D, (fejerConvCoeff m c j) ^ 2
  have hZ_pos : 0 < Z := lt_of_lt_of_le (by positivity) (fejerConvCoeff_sq_sum_ge hm hc hD)
  have hD_posR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
  have hlt : c * (m - 1) < D := by
    have : m - 1 < m := by omega
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left this hc) hD
  let U_K := copyEigenUnitary K O
  have hU_K'U : U_Kᴴ * U_K = 1 := (Matrix.mem_unitaryGroup_iff').mp (copyEigenUnitary_unitary K O)
  let V_id := idealPhaseUnitary (K := K) O m c D hD_pos
  let eD : Fin D ≃ Fin ((D - 1) + 1) := finCongr (Nat.sub_add_cancel hD_pos).symm
  let v : Fin ((D - 1) + 1) → ℝ := fun k => fejerConvCoeff m c (eD.symm k).val / Real.sqrt Z
  have hv_norm : ∑ k : Fin ((D - 1) + 1), (v k) ^ 2 = 1 := by
    rw [Equiv.sum_comp eD.symm (fun j : Fin D => (fejerConvCoeff m c j.val / Real.sqrt Z) ^ 2)]
    simp_rw [div_pow, Real.sq_sqrt hZ_pos.le]
    rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun j => (fejerConvCoeff m c j) ^ 2) D]
    exact div_self hZ_pos.ne'
  set α : (Fin K → d) → ℂ := fun e =>
    (((Real.sqrt ((D : ℝ) * Z))⁻¹ : ℝ) : ℂ) *
      (fejerF m (Complex.exp (Complex.I *
        ((copyAvgEig K O e - 2 * Real.pi * (y.val : ℝ) / (D : ℝ) : ℝ) : ℂ)))) ^ c
  have hK_sum : ∀ x₁ x₂ : Fin K → d,
      samplerKraus V_id () y x₁ x₂ =
        ∑ j : Fin D, (qftMat D)ᴴ y j *
          unitaryEvol (copyAvgHerm K O) (-(j.val : ℝ)) x₁ x₂ *
          ((fejerConvCoeff m c j.val / Real.sqrt Z : ℝ) : ℂ) := by
    intro x₁ x₂
    change V_id (((), y), x₁) (((), 0), x₂) = _
    unfold V_id idealPhaseUnitary
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single ()]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single x₁]
      · simp only [↓reduceIte]
        rw [Finset.sum_eq_single ()]
        · rw [Finset.sum_eq_single j]
          · simp only [↓reduceIte]
            rw [Finset.sum_eq_single x₂]
            · simp only [↓reduceIte]
              have hcol := householderPrep_col0 v hv_norm (eD j)
              have he0 : (finCongr (Nat.sub_add_cancel hD_pos).symm) 0 = 0 := Fin.ext rfl
              change (qftMat D)ᴴ y j *
                (unitaryEvol (copyAvgHerm K O) (-(j.val : ℝ)) x₁ x₂ *
                  householderPrep v (eD j) (eD 0)) = _
              rw [show eD 0 = 0 from he0, hcol]
              simp [v, mul_assoc]
            · intro z _ hz; simp [hz]
            · simp
          · intro j' _ hj'; refine Finset.sum_eq_zero fun z _ => ?_; simp [Ne.symm hj']
          · simp
        · intro u _ hu; cases u; exact (hu rfl).elim
        · simp
      · intro z _ hz; simp [Ne.symm hz]
      · simp
    · intro u _ hu; cases u; exact (hu rfl).elim
    · simp
  have hKraus : samplerKraus V_id () y = U_K * Matrix.diagonal α * U_Kᴴ := by
    ext x₁ x₂
    rw [hK_sum x₁ x₂]
    simp_rw [unitaryEvol_copyAvg_spectral K O]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, qftMat, Matrix.of_apply, α]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← fejerConvCoeff_genFun hm c D hlt, ← Fin.sum_univ_eq_sum_range _ D, Finset.mul_sum,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
    have hconj : (starRingEnd ℂ) (2 * ↑Real.pi * Complex.I * ↑j.val * ↑y.val / ↑D) =
        -2 * ↑Real.pi * Complex.I * ↑j.val * ↑y.val / ↑D := by
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
      ring
    rw [hconj, Real.sqrt_mul hD_posR.le]
    have hexp_eq :
        Complex.exp (-2 * ↑Real.pi * Complex.I * ↑j.val * ↑y.val / ↑D) *
          Complex.exp (-Complex.I * ↑(-(j.val : ℝ)) * ↑(copyAvgEig K O e)) =
        Complex.exp (Complex.I * ↑(copyAvgEig K O e - 2 * Real.pi * ↑y.val / ↑D)) ^ j.val := by
      rw [← Complex.exp_add, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    have hsc : (((Real.sqrt (D : ℝ))⁻¹ : ℝ) : ℂ) * ((fejerConvCoeff m c j.val / Real.sqrt Z : ℝ) : ℂ) =
        ((((Real.sqrt (D : ℝ) * Real.sqrt Z)⁻¹ : ℝ) : ℂ)) * (fejerConvCoeff m c j.val : ℂ) := by
      push_cast; ring
    dsimp only [U_K]
    calc _ = (copyEigenUnitary K O x₁ e * (starRingEnd ℂ) (copyEigenUnitary K O x₂ e)) *
          ((((Real.sqrt (D : ℝ))⁻¹ : ℝ) : ℂ) * ((fejerConvCoeff m c j.val / Real.sqrt Z : ℝ) : ℂ)) *
          (Complex.exp (-2 * ↑Real.pi * Complex.I * ↑j.val * ↑y.val / ↑D) *
            Complex.exp (-Complex.I * ↑(-(j.val : ℝ)) * ↑(copyAvgEig K O e))) := by ring
      _ = (copyEigenUnitary K O x₁ e * (starRingEnd ℂ) (copyEigenUnitary K O x₂ e)) *
          (((((Real.sqrt (D : ℝ) * Real.sqrt Z)⁻¹ : ℝ) : ℂ)) * (fejerConvCoeff m c j.val : ℂ)) *
          Complex.exp (Complex.I * ↑(copyAvgEig K O e - 2 * Real.pi * ↑y.val / ↑D)) ^ j.val := by
          rw [hsc, hexp_eq]
      _ = _ := by ring
  set M_diag : Matrix (Fin K → d) (Fin K → d) ℂ := Matrix.diagonal α
  change ∑ w : Unit, (samplerKraus V_id w y)ᴴ * samplerKraus V_id w y = _
  rw [Finset.univ_unique, Finset.sum_singleton, hKraus]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc U_K * (M_diagᴴ * U_Kᴴ) * (U_K * M_diag * U_Kᴴ)
      = U_K * (M_diagᴴ * (U_Kᴴ * U_K) * M_diag) * U_Kᴴ := by simp only [Matrix.mul_assoc]
    _ = U_K * (M_diagᴴ * M_diag) * U_Kᴴ := by rw [hU_K'U, Matrix.mul_one]
    _ = _ := by
        congr 2
        dsimp only [M_diag]
        rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
        congr 1; funext e
        simp only [α, Pi.star_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
        have hDZ_pos : 0 < (D : ℝ) * Z := mul_pos hD_posR hZ_pos
        have hsq1 : (((Real.sqrt ((D : ℝ) * Z))⁻¹ : ℝ) : ℂ) *
            (((Real.sqrt ((D : ℝ) * Z))⁻¹ : ℝ) : ℂ) = (((D : ℝ) * Z : ℝ) : ℂ)⁻¹ := by
          rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hDZ_pos.le, Complex.ofReal_inv]
        set w := fejerF m (Complex.exp (Complex.I * ((copyAvgEig K O e - 2 * Real.pi * (y.val : ℝ) / (D : ℝ) : ℝ) : ℂ)))
        have hsq2 : (starRingEnd ℂ) (w ^ c) * w ^ c = ((‖w‖ ^ (2 * c) : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, ← pow_mul,
            mul_comm c 2]
        have hrhs : ((fejerPhaseDist m c D hm hc hD (copyAvgEig K O e) y : ℝ) : ℂ) =
            ((‖w‖ ^ (2 * c) : ℝ) : ℂ) * (((D : ℝ) * Z : ℝ) : ℂ)⁻¹ := by
          change (((‖w‖ ^ (2 * c) / ((D : ℝ) * Z) : ℝ) : ℂ)) = _
          rw [div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv]
        rw [hrhs]
        calc _ = ((starRingEnd ℂ) (w ^ c) * w ^ c) *
              ((((Real.sqrt ((D : ℝ) * Z))⁻¹ : ℝ) : ℂ) * (((Real.sqrt ((D : ℝ) * Z))⁻¹ : ℝ) : ℂ)) := by ring
          _ = ((‖w‖ ^ (2 * c) : ℝ) : ℂ) * (((D : ℝ) * Z : ℝ) : ℂ)⁻¹ := by rw [hsq1, hsq2]

/-- Diagonal of `(ρ ⊗ᴹ^ K)` in the product eigenbasis `copyEigenUnitary K O` equals the i.i.d. spectral law. -/
private lemma copyEigenUnitary_diag_npow {K : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (O : HermitianMat d ℂ) (ρ : MState d) (e : Fin K → d) :
    RCLike.re (((copyEigenUnitary K O)ᴴ * (ρ ⊗ᴹ^ K).m * copyEigenUnitary K O) e e) =
      (probProdPi (fun _ : Fin K => spectralLaw O ρ) e : ℝ) := by
  let U : Matrix d d ℂ := (O.H.eigenvectorUnitary : Matrix d d ℂ)
  have hρ_prod : ∀ x y : Fin K → d, (ρ ⊗ᴹ^ K).m x y = ∏ t : Fin K, ρ.m (x t) (y t) :=
    fun _ _ => rfl
  have hentry : ((copyEigenUnitary K O)ᴴ * (ρ ⊗ᴹ^ K).m * copyEigenUnitary K O) e e =
      ∏ t : Fin K, (Uᴴ * ρ.m * U) (e t) (e t) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, copyEigenUnitary,
      Matrix.of_apply, star_prod, hρ_prod]
    have hstep1 :
        ∑ x : Fin K → d, (∑ y : Fin K → d, (∏ t, star (U (y t) (e t))) * (∏ t, ρ.m (y t) (x t))) *
          (∏ t, U (x t) (e t)) =
        ∑ x : Fin K → d, ∑ y : Fin K → d,
          ∏ t : Fin K, star (U (y t) (e t)) * ρ.m (y t) (x t) * U (x t) (e t) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    rw [hstep1]
    have hprod_sum :
        ∏ t : Fin K, ∑ a : d, (∑ b : d, star (U b (e t)) * ρ.m b a) * U a (e t) =
        ∑ x : Fin K → d, ∑ y : Fin K → d,
          ∏ t : Fin K, star (U (y t) (e t)) * ρ.m (y t) (x t) * U (x t) (e t) := by
      have h1 : ∀ t : Fin K,
          ∑ a : d, (∑ b : d, star (U b (e t)) * ρ.m b a) * U a (e t) =
          ∑ p : d × d, star (U p.2 (e t)) * ρ.m p.2 p.1 * U p.1 (e t) := by
        intro t; rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_mul _ _ _
      simp_rw [h1]
      rw [Fintype.prod_sum (fun (t : Fin K) (p : d × d) =>
        star (U p.2 (e t)) * ρ.m p.2 p.1 * U p.1 (e t))]
      let ePair : (Fin K → d) × (Fin K → d) ≃ (Fin K → d × d) :=
        { toFun := fun p t => (p.1 t, p.2 t)
          invFun := fun f => (fun t => (f t).1, fun t => (f t).2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      symm
      trans ∑ p : (Fin K → d) × (Fin K → d),
          ∏ t : Fin K, star (U (p.2 t) (e t)) * ρ.m (p.2 t) (p.1 t) * U (p.1 t) (e t)
      · exact (Fintype.sum_prod_type (f := fun p : (Fin K → d) × (Fin K → d) =>
          ∏ t : Fin K, star (U (p.2 t) (e t)) * ρ.m (p.2 t) (p.1 t) * U (p.1 t) (e t))).symm
      · exact Equiv.sum_comp ePair (fun f => ∏ t : Fin K,
          star (U (f t).2 (e t)) * ρ.m (f t).2 (f t).1 * U (f t).1 (e t))
    exact hprod_sum.symm
  have hreal_site : ∀ t : Fin K,
      (Uᴴ * ρ.m * U) (e t) (e t) = (RCLike.re ((Uᴴ * ρ.m * U) (e t) (e t)) : ℂ) := by
    intro t
    have hH : (Uᴴ * ρ.m * U).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, show ρ.mᴴ = ρ.m from ρ.M.H, Matrix.mul_assoc]
    have hdiag_real : star ((Uᴴ * ρ.m * U) (e t) (e t)) = (Uᴴ * ρ.m * U) (e t) (e t) :=
      congrFun₂ hH (e t) (e t)
    exact (Complex.conj_eq_iff_re.mp hdiag_real).symm
  rw [hentry]
  have hprod_real : ∏ t : Fin K, (Uᴴ * ρ.m * U) (e t) (e t) =
      ((∏ t : Fin K, RCLike.re ((Uᴴ * ρ.m * U) (e t) (e t)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun t _ => hreal_site t
  rw [hprod_real, RCLike.re_eq_complex_re, Complex.ofReal_re]
  rfl

/-- **Ideal empirical phase-estimation coupling (unconditional part of Lemma H.1, `lem:projective-phase`):**
    On `ρ ⊗ᴹ^ K`, the ideal convolution-window phase-estimation circuit `idealPhaseUnitary O m c D`
    produces a reading `y : Fin D` whose Born-rule measurement law is the exact first marginal of
    a joint coupling `π` with the i.i.d. `K`-copy spectral law of `bar O`, satisfying
    `Pr_π[|dyadicPhase s D y - copyAvgEig K O e| > 1 / (2 √K)] ≤ 1 / (2 X)`.
    Moreover, ANY compiled sampler unitary `V` whose output distribution is within TV distance
    `≤ 1 / (2 X)` of the ideal sampler has a genuine coupling `ν` to the spectral law of `bar O`
    within `1 / (2 √K)` except probability `≤ 1 / X`. -/
theorem lem_projective_phase_ideal {K xExp m D s : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (hK : 1 ≤ K) (hxExp : 1 ≤ xExp)
    (hm : 64 * Real.sqrt (K : ℝ) ≤ (m : ℝ))
    (hD : (1 + xExp) * m ≤ D)
    (hs : 4 * Real.sqrt (K : ℝ) ≤ (2 : ℝ) ^ s)
    (O : HermitianMat d ℂ)
    (hO : open scoped Matrix.Norms.L2Operator in ‖O.mat‖ ≤ 1)
    (ρ : MState d) :
    let X : ℕ := 2 ^ xExp
    let c : ℕ := 1 + xExp
    have hm_pos : 0 < m := by
      have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      have h1 : (1 : ℝ) ≤ Real.sqrt (K : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hK1
      have h0 : (0 : ℝ) < (m : ℝ) := by linarith
      exact_mod_cast h0
    have hc_pos : 0 < c := by omega
    have hD_pos : 0 < D := lt_of_lt_of_le (Nat.mul_pos hc_pos hm_pos) hD
    have : NeZero D := ⟨hD_pos.ne'⟩
    let V_id := idealPhaseUnitary (K := K) O m c D hD_pos
    have hV_id : V_id ∈ Matrix.unitaryGroup ((Unit × Fin D) × (Fin K → d)) ℂ :=
      idealPhaseUnitary_unitary O hm_pos hc_pos hD
    let μ_spec : ProbDistribution (Fin K → d) := probProdPi (fun _ : Fin K => spectralLaw O ρ)
    let p_ideal : ProbDistribution (Fin D) := (samplerPOVM V_id hV_id).measure (ρ ⊗ᴹ^ K)
    (∃ π : ProbDistribution (Fin D × (Fin K → d)),
      probMap Prod.fst π = p_ideal ∧
      probMap Prod.snd π = μ_spec ∧
      probEvent π (fun p => 1 / (2 * Real.sqrt (K : ℝ)) < |dyadicPhase s D p.1 - copyAvgEig K O p.2|) ≤
        1 / (2 * (X : ℝ))) ∧
    (∀ (p_comp : ProbDistribution (Fin D)),
      tvDist p_comp p_ideal ≤ 1 / (2 * (X : ℝ)) →
      ∃ ν : ProbDistribution (Fin D × (Fin K → d)),
        probMap Prod.fst ν = p_comp ∧
        probMap Prod.snd ν = μ_spec ∧
        probEvent ν (fun p => 1 / (2 * Real.sqrt (K : ℝ)) < |dyadicPhase s D p.1 - copyAvgEig K O p.2|) ≤
          1 / (X : ℝ)) := by
  intro X c hm_pos hc_pos hD_pos _ V_id hV_id μ_spec p_ideal
  let K_ker : (Fin K → d) → ProbDistribution (Fin D) :=
    fun e => fejerPhaseDist m c D hm_pos hc_pos hD (copyAvgEig K O e)
  let eSwap : (Fin K → d) × Fin D ≃ Fin D × (Fin K → d) := Equiv.prodComm _ _
  let π : ProbDistribution (Fin D × (Fin K → d)) := ProbDistribution.congr eSwap (probBind μ_spec K_ker)
  have hπ_snd : probMap Prod.snd π = μ_spec := by
    ext e
    rw [probMap_apply]
    have hfib : ∑ p ∈ Finset.univ.filter (fun p : Fin D × (Fin K → d) => p.2 = e), (π p : ℝ) =
        ∑ y : Fin D, (π (y, e) : ℝ) := by
      refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro ⟨y₁, e₁⟩ h₁ ⟨y₂, e₂⟩ h₂ hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        exact Prod.ext hy (h₁.trans h₂.symm)
      · intro y _; exact ⟨(y, e), by simp, rfl⟩
      · intro ⟨y, e'⟩ h₁
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁; subst h₁; rfl
    rw [hfib]
    have hval : ∀ y : Fin D, (π (y, e) : ℝ) = (μ_spec e : ℝ) * (K_ker e y : ℝ) := fun y => rfl
    simp_rw [hval, ← Finset.mul_sum, (K_ker e).normalized, mul_one]
  have hπ_fst : probMap Prod.fst π = p_ideal := by
    let U_K := copyEigenUnitary K O
    ext y
    rw [probMap_apply]
    have hfib : ∑ p ∈ Finset.univ.filter (fun p : Fin D × (Fin K → d) => p.1 = y), (π p : ℝ) =
        ∑ e : Fin K → d, (μ_spec e : ℝ) * (K_ker e y : ℝ) := by
      refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro ⟨y₁, e₁⟩ h₁ ⟨y₂, e₂⟩ h₂ he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        exact Prod.ext (h₁.trans h₂.symm) he
      · intro e _; exact ⟨(y, e), by simp, rfl⟩
      · intro ⟨y', e⟩ h₁
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁; subst h₁; rfl
    rw [hfib]
    change _ = RCLike.re (((samplerPOVM V_id hV_id).mats y).mat * (ρ ⊗ᴹ^ K).m).trace
    have htr : (((samplerPOVM V_id hV_id).mats y).mat * (ρ ⊗ᴹ^ K).m).trace =
        ∑ e : Fin K → d, ((K_ker e y : ℝ) : ℂ) * (U_Kᴴ * (ρ ⊗ᴹ^ K).m * U_K) e e := by
      change (samplerPOVMMat V_id y * (ρ ⊗ᴹ^ K).m).trace = _
      rw [idealPhaseUnitary_povm_diag O hm_pos hc_pos hD y]
      have hcyc : (U_K * Matrix.diagonal (fun e => ((K_ker e y : ℝ) : ℂ)) * U_Kᴴ * (ρ ⊗ᴹ^ K).m).trace =
          (Matrix.diagonal (fun e => ((K_ker e y : ℝ) : ℂ)) * (U_Kᴴ * (ρ ⊗ᴹ^ K).m * U_K)).trace := by
        have h1 : U_K * Matrix.diagonal (fun e => ((K_ker e y : ℝ) : ℂ)) * U_Kᴴ * (ρ ⊗ᴹ^ K).m =
            U_K * (Matrix.diagonal (fun e => ((K_ker e y : ℝ) : ℂ)) * (U_Kᴴ * (ρ ⊗ᴹ^ K).m)) := by
          simp only [Matrix.mul_assoc]
        rw [h1, Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
      rw [hcyc]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
    rw [htr, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    dsimp only [U_K]
    rw [← copyEigenUnitary_diag_npow O ρ e]
    simp [mul_comm]
  have hπ_tail :
      probEvent π (fun p => 1 / (2 * Real.sqrt (K : ℝ)) < |dyadicPhase s D p.1 - copyAvgEig K O p.2|) ≤
        1 / (2 * (X : ℝ)) := by
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hswap_exp : probEvent π (fun p =>
        1 / (2 * Real.sqrt (K : ℝ)) < |dyadicPhase s D p.1 - copyAvgEig K O p.2|) =
      probExpect μ_spec (fun e =>
        probEvent (K_ker e) (fun y => 1 / (2 * Real.sqrt (K : ℝ)) < |dyadicPhase s D y - copyAvgEig K O e|)) := by
      rw [probEvent_eq_expect]
      simp only [probExpect, probEvent_eq_expect]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by
        change ((μ_spec e : ℝ) * (K_ker e y : ℝ)) * _ = _; ring
    rw [hswap_exp]
    calc probExpect μ_spec (fun e =>
            probEvent (K_ker e) (fun y => 1 / (2 * Real.sqrt (K : ℝ)) < |dyadicPhase s D y - copyAvgEig K O e|))
        ≤ probExpect μ_spec (fun _ => 1 / (2 * (X : ℝ))) := by
          refine probExpect_mono μ_spec fun e => ?_
          have heig_le : |copyAvgEig K O e| ≤ 1 := by
            unfold copyAvgEig
            have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
            rw [abs_mul, abs_of_pos (inv_pos.mpr hKpos), inv_mul_le_iff₀ hKpos, mul_one]
            calc |∑ t : Fin K, O.H.eigenvalues (e t)|
                ≤ ∑ t : Fin K, |O.H.eigenvalues (e t)| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _t : Fin K, (1 : ℝ) :=
                  Finset.sum_le_sum fun t _ => abs_le.mpr (eigenvalues_abs_le_one_of_opNorm_le_one O hO (e t))
              _ = (K : ℝ) := by simp
          exact (convolution_window_phase_tail hK1 hxExp hm hD hs (copyAvgEig K O e)).2.2 heig_le
      _ = 1 / (2 * (X : ℝ)) := probExpect_const _ _
  refine ⟨⟨π, hπ_fst, hπ_snd, hπ_tail⟩, ?_⟩
  intro p_comp htv
  obtain ⟨ν, hν1, hν2, hν_ev⟩ := coupling_glue_tv p_comp p_ideal μ_spec π hπ_fst hπ_snd
  refine ⟨ν, hν1, hν2, ?_⟩
  have hle := hν_ev (fun p => 1 / (2 * Real.sqrt (K : ℝ)) < |dyadicPhase s D p.1 - copyAvgEig K O p.2|)
  have hsum : 1 / (2 * (X : ℝ)) + 1 / (2 * (X : ℝ)) = 1 / (X : ℝ) := by ring
  linarith

/-! ### Compiled Empirical Phase Sampler & Full Lemma H.1 (`lem:projective-phase`) -/

/-- Born-rule `y`-slice squared norm of a sampler unitary applied to `|0_W, 0_Y⟩ ⊗ ψ` equals the
    quadratic form `⟨ψ | M_y | ψ⟩` of `samplerPOVMMat V y`. -/
private lemma sampler_slice_norm_sq {W Y d : Type} [Fintype W] [DecidableEq W] [Zero W]
    [Fintype Y] [DecidableEq Y] [Zero Y] [Fintype d] [DecidableEq d]
    (V : Matrix ((W × Y) × d) ((W × Y) × d) ℂ) (ψ : EuclideanSpace ℂ d) (y : Y) :
    let φ_in : EuclideanSpace ℂ ((W × Y) × d) :=
      WithLp.toLp 2 (fun p => if p.1 = (0, 0) then ψ.ofLp p.2 else 0)
    let φ := Matrix.toEuclideanCLM (𝕜 := ℂ) V φ_in
    ∑ w : W, ∑ x : d, ‖φ.ofLp ((w, y), x)‖ ^ 2 =
      RCLike.re (∑ x₁ : d, ∑ x₂ : d, star (ψ.ofLp x₁) * samplerPOVMMat V y x₁ x₂ * ψ.ofLp x₂) := by
  intro φ_in φ
  have hφ_apply : ∀ (w : W) (x : d),
      φ.ofLp ((w, y), x) = ∑ x₂ : d, V ((w, y), x) ((0, 0), x₂) * ψ.ofLp x₂ := by
    intro w x
    simp only [φ, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, φ_in,
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (0 : W)]
    · rw [Finset.sum_eq_single (0 : Y)]
      · simp
      · intro y' _ hy'; refine Finset.sum_eq_zero fun z _ => ?_; simp [Prod.ext_iff, hy']
      · simp
    · intro w' _ hw'
      refine Finset.sum_eq_zero fun y' _ => Finset.sum_eq_zero fun z _ => ?_
      simp [Prod.ext_iff, hw']
    · simp
  have hC : ((∑ w : W, ∑ x : d, ‖φ.ofLp ((w, y), x)‖ ^ 2 : ℝ) : ℂ) =
      ∑ x₁ : d, ∑ x₂ : d, star (ψ.ofLp x₁) * samplerPOVMMat V y x₁ x₂ * ψ.ofLp x₂ := by
    rw [Complex.ofReal_sum]
    have hnorm_sq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := fun z => by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [Complex.ofReal_sum, hnorm_sq, hφ_apply, star_sum]
    have hexpand : ∀ (w : W) (x : d),
        (∑ x₁ : d, star (V ((w, y), x) ((0, 0), x₁) * ψ.ofLp x₁)) *
        (∑ x₂ : d, V ((w, y), x) ((0, 0), x₂) * ψ.ofLp x₂) =
        ∑ x₁ : d, ∑ x₂ : d,
          star (ψ.ofLp x₁) * (star (V ((w, y), x) ((0, 0), x₁)) * V ((w, y), x) ((0, 0), x₂)) *
            ψ.ofLp x₂ := by
      intro w x
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      rw [star_mul']; ring
    simp_rw [hexpand]
    trans ∑ x₁ : d, ∑ x₂ : d, ∑ w : W, ∑ x : d,
        star (ψ.ofLp x₁) * (star (V ((w, y), x) ((0, 0), x₁)) * V ((w, y), x) ((0, 0), x₂)) *
          ψ.ofLp x₂
    · rw [Finset.sum_comm]
      have h1 : ∀ x : d,
          ∑ w : W, ∑ x₁ : d, ∑ x₂ : d,
            star (ψ.ofLp x₁) * (star (V ((w, y), x) ((0, 0), x₁)) * V ((w, y), x) ((0, 0), x₂)) *
              ψ.ofLp x₂ =
          ∑ x₁ : d, ∑ x₂ : d, ∑ w : W,
            star (ψ.ofLp x₁) * (star (V ((w, y), x) ((0, 0), x₁)) * V ((w, y), x) ((0, 0), x₂)) *
              ψ.ofLp x₂ := by
        intro x
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_comm
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₂ _ => Finset.sum_comm
    · refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
      simp only [samplerPOVMMat, samplerKraus, Matrix.sum_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  have hre := congrArg Complex.re hC
  simpa only [Complex.ofReal_re, RCLike.re_eq_complex_re] using hre

/-- Clean-workspace vector error `≤ δ` between a compiled sampler unitary `V_comp` on `(W × Y) × d`
    and an ideal sampler unitary `V_id` on `(Unit × Y) × d` implies total variation distance `≤ δ`
    between their Born-rule outcome distributions on EVERY mixed state `ρ : MState d`
    (`app_general_circuits.tex` L107). -/
theorem samplerPOVM_tvDist_le_vec_err {W Y d : Type} [Fintype W] [DecidableEq W] [Zero W]
    [Fintype Y] [DecidableEq Y] [Zero Y] [Fintype d] [DecidableEq d]
    {V_comp : Matrix ((W × Y) × d) ((W × Y) × d) ℂ}
    (hVc : V_comp ∈ Matrix.unitaryGroup ((W × Y) × d) ℂ)
    {V_id : Matrix ((Unit × Y) × d) ((Unit × Y) × d) ℂ}
    (hVid : V_id ∈ Matrix.unitaryGroup ((Unit × Y) × d) ℂ)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (herr : ∀ ψ : EuclideanSpace ℂ d, ‖ψ‖ = 1 →
      let φ_in_c : EuclideanSpace ℂ ((W × Y) × d) :=
        WithLp.toLp 2 (fun p => if p.1 = (0, 0) then ψ.ofLp p.2 else 0)
      let φ_in_i : EuclideanSpace ℂ ((Unit × Y) × d) :=
        WithLp.toLp 2 (fun p => if p.1 = ((), 0) then ψ.ofLp p.2 else 0)
      let φ_c := Matrix.toEuclideanCLM (𝕜 := ℂ) V_comp φ_in_c
      let φ_i := Matrix.toEuclideanCLM (𝕜 := ℂ) V_id φ_in_i
      let φ_i_lift : EuclideanSpace ℂ ((W × Y) × d) :=
        WithLp.toLp 2 (fun p => if p.1.1 = 0 then φ_i.ofLp (((), p.1.2), p.2) else 0)
      ‖φ_c - φ_i_lift‖ ≤ δ)
    (ρ : MState d) :
    tvDist ((samplerPOVM V_comp hVc).measure ρ) ((samplerPOVM V_id hVid).measure ρ) ≤ δ := by
  -- Pure-state L1 bound `∑_y |⟨ψ|M_y^c|ψ⟩ - ⟨ψ|M_y^i|ψ⟩| ≤ 2 δ`
  have hpure : ∀ ψ : EuclideanSpace ℂ d, ‖ψ‖ = 1 →
      ∑ y : Y,
        |RCLike.re (∑ x₁ : d, ∑ x₂ : d, star (ψ.ofLp x₁) * samplerPOVMMat V_comp y x₁ x₂ * ψ.ofLp x₂) -
          RCLike.re (∑ x₁ : d, ∑ x₂ : d, star (ψ.ofLp x₁) * samplerPOVMMat V_id y x₁ x₂ * ψ.ofLp x₂)| ≤
        2 * δ := by
    intro ψ hψ
    let φ_in_c : EuclideanSpace ℂ ((W × Y) × d) :=
      WithLp.toLp 2 (fun p => if p.1 = (0, 0) then ψ.ofLp p.2 else 0)
    let φ_in_i : EuclideanSpace ℂ ((Unit × Y) × d) :=
      WithLp.toLp 2 (fun p => if p.1 = ((), 0) then ψ.ofLp p.2 else 0)
    let φ_c := Matrix.toEuclideanCLM (𝕜 := ℂ) V_comp φ_in_c
    let φ_i := Matrix.toEuclideanCLM (𝕜 := ℂ) V_id φ_in_i
    let φ_i_lift : EuclideanSpace ℂ ((W × Y) × d) :=
      WithLp.toLp 2 (fun p => if p.1.1 = 0 then φ_i.ofLp (((), p.1.2), p.2) else 0)
    have hdiff_le : ‖φ_c - φ_i_lift‖ ≤ δ := herr ψ hψ
    have hin_c_norm : ‖φ_in_c‖ = 1 := by
      have hsq : ‖φ_in_c‖ ^ 2 = ‖ψ‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, φ_in_c, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single (0 : W)]
        · rw [Finset.sum_eq_single (0 : Y)]
          · simp
          · intro y _ hy; refine Finset.sum_eq_zero fun _ _ => ?_; simp [Prod.ext_iff, hy]
          · simp
        · intro w _ hw
          refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
          simp [Prod.ext_iff, hw]
        · simp
      rw [hψ] at hsq; nlinarith [norm_nonneg φ_in_c]
    have hin_i_norm : ‖φ_in_i‖ = 1 := by
      have hsq : ‖φ_in_i‖ ^ 2 = ‖ψ‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, φ_in_i, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single ()]
        · rw [Finset.sum_eq_single (0 : Y)]
          · simp
          · intro y _ hy; refine Finset.sum_eq_zero fun _ _ => ?_; simp [Prod.ext_iff, hy]
          · simp
        · intro u _ hu; cases u; exact (hu rfl).elim
        · simp
      rw [hψ] at hsq; nlinarith [norm_nonneg φ_in_i]
    have hφ_c_norm : ‖φ_c‖ = 1 := by rw [unitary_mulVec_norm hVc, hin_c_norm]
    have hφ_i_norm : ‖φ_i‖ = 1 := by rw [unitary_mulVec_norm hVid, hin_i_norm]
    have hφ_lift_norm : ‖φ_i_lift‖ = 1 := by
      have hsq : ‖φ_i_lift‖ ^ 2 = ‖φ_i‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, φ_i_lift, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single (0 : W)]
        · simp
        · intro w _ hw
          refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
          simp [hw]
        · simp
      rw [hφ_i_norm] at hsq; nlinarith [norm_nonneg φ_i_lift]
    let slice : EuclideanSpace ℂ ((W × Y) × d) → Y → EuclideanSpace ℂ (W × d) :=
      fun φ y => WithLp.toLp 2 (fun p => φ.ofLp ((p.1, y), p.2))
    have hslice_sq : ∀ (φ : EuclideanSpace ℂ ((W × Y) × d)) (y : Y),
        ‖slice φ y‖ ^ 2 = ∑ w : W, ∑ x : d, ‖φ.ofLp ((w, y), x)‖ ^ 2 := by
      intro φ y
      simp only [EuclideanSpace.norm_sq_eq, slice, Fintype.sum_prod_type]
    have hsum_slice : ∀ (φ : EuclideanSpace ℂ ((W × Y) × d)),
        ∑ y : Y, ‖slice φ y‖ ^ 2 = ‖φ‖ ^ 2 := by
      intro φ
      simp_rw [hslice_sq]
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
    have hslice_lift : ∀ y : Y,
        ‖slice φ_i_lift y‖ ^ 2 = ∑ u : Unit, ∑ x : d, ‖φ_i.ofLp ((u, y), x)‖ ^ 2 := by
      intro y
      rw [hslice_sq, Finset.sum_eq_single (0 : W)]
      · simp [φ_i_lift]
      · intro w _ hw; refine Finset.sum_eq_zero fun _ _ => ?_; simp [φ_i_lift, hw]
      · simp
    have hpt : ∀ y : Y,
        |RCLike.re (∑ x₁ : d, ∑ x₂ : d, star (ψ.ofLp x₁) * samplerPOVMMat V_comp y x₁ x₂ * ψ.ofLp x₂) -
          RCLike.re (∑ x₁ : d, ∑ x₂ : d, star (ψ.ofLp x₁) * samplerPOVMMat V_id y x₁ x₂ * ψ.ofLp x₂)| ≤
        ‖slice (φ_c - φ_i_lift) y‖ * (‖slice φ_c y‖ + ‖slice φ_i_lift y‖) := by
      intro y
      rw [← sampler_slice_norm_sq V_comp ψ y, ← sampler_slice_norm_sq V_id ψ y,
        ← hslice_sq φ_c y, ← hslice_lift y]
      have hfactor : ‖slice φ_c y‖ ^ 2 - ‖slice φ_i_lift y‖ ^ 2 =
          (‖slice φ_c y‖ - ‖slice φ_i_lift y‖) * (‖slice φ_c y‖ + ‖slice φ_i_lift y‖) := by ring
      rw [hfactor, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      refine mul_le_mul_of_nonneg_right ?_ (add_nonneg (norm_nonneg _) (norm_nonneg _))
      have hsub : slice (φ_c - φ_i_lift) y = slice φ_c y - slice φ_i_lift y := rfl
      rw [hsub]
      exact abs_norm_sub_norm_le _ _
    have hsum_le :
        ∑ y : Y,
          |RCLike.re (∑ x₁ : d, ∑ x₂ : d, star (ψ.ofLp x₁) * samplerPOVMMat V_comp y x₁ x₂ * ψ.ofLp x₂) -
            RCLike.re (∑ x₁ : d, ∑ x₂ : d, star (ψ.ofLp x₁) * samplerPOVMMat V_id y x₁ x₂ * ψ.ofLp x₂)| ≤
        ∑ y : Y, ‖slice (φ_c - φ_i_lift) y‖ * (‖slice φ_c y‖ + ‖slice φ_i_lift y‖) :=
      Finset.sum_le_sum fun y _ => hpt y
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset Y))
      (f := fun y => ‖slice (φ_c - φ_i_lift) y‖)
      (g := fun y => ‖slice φ_c y‖ + ‖slice φ_i_lift y‖)
    have hsum_g : ∑ y : Y, (‖slice φ_c y‖ + ‖slice φ_i_lift y‖) ^ 2 ≤ 4 := by
      have hle2 : ∀ y : Y, (‖slice φ_c y‖ + ‖slice φ_i_lift y‖) ^ 2 ≤
          2 * ‖slice φ_c y‖ ^ 2 + 2 * ‖slice φ_i_lift y‖ ^ 2 := fun y => by
        nlinarith [sq_nonneg (‖slice φ_c y‖ - ‖slice φ_i_lift y‖)]
      calc ∑ y : Y, (‖slice φ_c y‖ + ‖slice φ_i_lift y‖) ^ 2
          ≤ ∑ y : Y, (2 * ‖slice φ_c y‖ ^ 2 + 2 * ‖slice φ_i_lift y‖ ^ 2) :=
            Finset.sum_le_sum fun y _ => hle2 y
        _ = 2 * ∑ y : Y, ‖slice φ_c y‖ ^ 2 + 2 * ∑ y : Y, ‖slice φ_i_lift y‖ ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = 4 := by rw [hsum_slice, hsum_slice, hφ_c_norm, hφ_lift_norm]; norm_num
    rw [hsum_slice] at hcs
    have hsq_le : (∑ y : Y, ‖slice (φ_c - φ_i_lift) y‖ * (‖slice φ_c y‖ + ‖slice φ_i_lift y‖)) ^ 2 ≤
        (2 * δ) ^ 2 := by
      have h1 : ‖φ_c - φ_i_lift‖ ^ 2 * ∑ y : Y, (‖slice φ_c y‖ + ‖slice φ_i_lift y‖) ^ 2 ≤
          δ ^ 2 * 4 :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hdiff_le 2) hsum_g
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
      linarith
    have hnn : 0 ≤ ∑ y : Y, ‖slice (φ_c - φ_i_lift) y‖ * (‖slice φ_c y‖ + ‖slice φ_i_lift y‖) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))
    have h2 : ∑ y : Y, ‖slice (φ_c - φ_i_lift) y‖ * (‖slice φ_c y‖ + ‖slice φ_i_lift y‖) ≤ 2 * δ := by
      nlinarith
    exact hsum_le.trans h2
  -- Extend to arbitrary mixed state `ρ` via spectral decomposition `ρ.m = Uρ * diag(lam) * Uρᴴ`
  let Uρ : Matrix d d ℂ := (ρ.M.H.eigenvectorUnitary : Matrix d d ℂ)
  let lam : d → ℝ := ρ.M.H.eigenvalues
  have hUρ_u : Uρᴴ * Uρ = 1 := (Matrix.mem_unitaryGroup_iff').mp ρ.M.H.eigenvectorUnitary.2
  have hUρ_u' : Uρ * Uρᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp ρ.M.H.eigenvectorUnitary.2
  have hρ_spec : ρ.m = Uρ * Matrix.diagonal (fun e => (lam e : ℂ)) * Uρᴴ := by
    simpa [Uρ, lam, MState.mat_M, Unitary.conjStarAlgAut_apply, Function.comp_def,
      Matrix.star_eq_conjTranspose] using ρ.M.H.spectral_theorem
  have hlam_nn : ∀ e : d, 0 ≤ lam e := by
    intro e
    have hpsd : (Uρᴴ * ρ.m * Uρ).PosSemidef :=
      (HermitianMat.zero_le_iff.mp ρ.nonneg).conjTranspose_mul_mul_same Uρ
    have hdiag : (Uρᴴ * ρ.m * Uρ) e e = (lam e : ℂ) := by
      rw [hρ_spec]
      have hassoc : Uρᴴ * (Uρ * Matrix.diagonal (fun e => (lam e : ℂ)) * Uρᴴ) * Uρ =
          (Uρᴴ * Uρ) * Matrix.diagonal (fun e => (lam e : ℂ)) * (Uρᴴ * Uρ) := by
        simp only [Matrix.mul_assoc]
      rw [hassoc, hUρ_u, Matrix.one_mul, Matrix.mul_one, Matrix.diagonal_apply_eq]
    have hnn := Complex.le_def.mp (hpsd.diag_nonneg (i := e)) |>.1
    rw [hdiag, Complex.ofReal_re] at hnn
    exact hnn
  have hlam_sum : ∑ e : d, lam e = 1 := by
    have htr : ρ.m.trace = ∑ e : d, (lam e : ℂ) := by
      rw [hρ_spec]
      have h1 : (Uρ * Matrix.diagonal (fun e => (lam e : ℂ)) * Uρᴴ).trace =
          (Matrix.diagonal (fun e => (lam e : ℂ)) * (Uρᴴ * Uρ)).trace := by
        have hassoc : Uρ * Matrix.diagonal (fun e => (lam e : ℂ)) * Uρᴴ =
            Uρ * (Matrix.diagonal (fun e => (lam e : ℂ)) * Uρᴴ) := by simp only [Matrix.mul_assoc]
        rw [hassoc, Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
      rw [h1, hUρ_u, Matrix.mul_one, Matrix.trace_diagonal]
    have hre : RCLike.re ρ.m.trace = 1 := by rw [← MState.mat_M]; exact ρ.tr
    rw [htr, map_sum] at hre
    simpa only [RCLike.re_eq_complex_re, Complex.ofReal_re] using hre
  let col : d → EuclideanSpace ℂ d := fun e => WithLp.toLp 2 (fun x => Uρ x e)
  have hcol_norm : ∀ e : d, ‖col e‖ = 1 := by
    intro e
    have hsq : ‖col e‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hC : ((∑ x : d, ‖Uρ x e‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [Complex.ofReal_sum]
        have hns : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := fun z => by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp_rw [hns]
        have he := congrFun₂ hUρ_u e e
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using he
      have hre := congrArg Complex.re hC
      simpa only [Complex.ofReal_re, Complex.one_re] using hre
    nlinarith [norm_nonneg (col e)]
  have htr_mix : ∀ (M : Matrix d d ℂ),
      RCLike.re (M * ρ.m).trace =
        ∑ e : d, lam e * RCLike.re (∑ x₁ : d, ∑ x₂ : d, star ((col e).ofLp x₁) * M x₁ x₂ * (col e).ofLp x₂) := by
    intro M
    have hC : (M * ρ.m).trace =
        ∑ e : d, (lam e : ℂ) * (∑ x₁ : d, ∑ x₂ : d, star ((col e).ofLp x₁) * M x₁ x₂ * (col e).ofLp x₂) := by
      rw [hρ_spec]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.conjTranspose_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, col]
      simp_rw [Finset.mul_sum]
      trans ∑ x₁ : d, ∑ e : d, ∑ x₂ : d, (lam e : ℂ) * (star (Uρ x₁ e) * M x₁ x₂ * Uρ x₂ e)
      · refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun x₂ _ => by ring
      · rw [Finset.sum_comm]
    rw [hC, map_sum]
    refine Finset.sum_congr rfl fun e _ => by simp
  unfold tvDist
  have hdiff_y : ∀ y : Y,
      (((samplerPOVM V_comp hVc).measure ρ y : ℝ) - ((samplerPOVM V_id hVid).measure ρ y : ℝ)) =
      ∑ e : d, lam e *
        (RCLike.re (∑ x₁ : d, ∑ x₂ : d, star ((col e).ofLp x₁) * samplerPOVMMat V_comp y x₁ x₂ * (col e).ofLp x₂) -
          RCLike.re (∑ x₁ : d, ∑ x₂ : d, star ((col e).ofLp x₁) * samplerPOVMMat V_id y x₁ x₂ * (col e).ofLp x₂)) := by
    intro y
    change RCLike.re (samplerPOVMMat V_comp y * ρ.m).trace -
      RCLike.re (samplerPOVMMat V_id y * ρ.m).trace = _
    rw [htr_mix, htr_mix, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => by ring
  simp_rw [hdiff_y]
  calc (1 / 2 : ℝ) * ∑ y : Y, |∑ e : d, lam e *
          (RCLike.re (∑ x₁ : d, ∑ x₂ : d, star ((col e).ofLp x₁) * samplerPOVMMat V_comp y x₁ x₂ * (col e).ofLp x₂) -
            RCLike.re (∑ x₁ : d, ∑ x₂ : d, star ((col e).ofLp x₁) * samplerPOVMMat V_id y x₁ x₂ * (col e).ofLp x₂))|
      ≤ (1 / 2 : ℝ) * ∑ y : Y, ∑ e : d, lam e *
          |RCLike.re (∑ x₁ : d, ∑ x₂ : d, star ((col e).ofLp x₁) * samplerPOVMMat V_comp y x₁ x₂ * (col e).ofLp x₂) -
            RCLike.re (∑ x₁ : d, ∑ x₂ : d, star ((col e).ofLp x₁) * samplerPOVMMat V_id y x₁ x₂ * (col e).ofLp x₂)| := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (by norm_num)
        calc |∑ e : d, lam e * _| ≤ ∑ e : d, |lam e * _| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ e : d, lam e * |_| :=
              Finset.sum_congr rfl fun e _ => by rw [abs_mul, abs_of_nonneg (hlam_nn e)]
    _ = (1 / 2 : ℝ) * ∑ e : d, lam e * ∑ y : Y,
          |RCLike.re (∑ x₁ : d, ∑ x₂ : d, star ((col e).ofLp x₁) * samplerPOVMMat V_comp y x₁ x₂ * (col e).ofLp x₂) -
            RCLike.re (∑ x₁ : d, ∑ x₂ : d, star ((col e).ofLp x₁) * samplerPOVMMat V_id y x₁ x₂ * (col e).ofLp x₂)| := by
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => (Finset.mul_sum _ _ _).symm
    _ ≤ (1 / 2 : ℝ) * ∑ e : d, lam e * (2 * δ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => ?_) (by norm_num)
        exact mul_le_mul_of_nonneg_left (hpure (col e) (hcol_norm e)) (hlam_nn e)
    _ = δ := by rw [← Finset.sum_mul, hlam_sum]; ring

/-- Uniform superposition preparation unitary on `Fin b` (`b > 0`) via Householder reflection. -/
def unifPrepFin (b : ℕ) (hb : 0 < b) : Matrix (Fin b) (Fin b) ℂ :=
  let e : Fin b ≃ Fin ((b - 1) + 1) := finCongr (Nat.sub_add_cancel hb).symm
  let P := householderPrep (fun _ : Fin ((b - 1) + 1) => (Real.sqrt (b : ℝ))⁻¹)
  Matrix.of fun u v => P (e u) (e v)

lemma unifPrepFin_unitary {b : ℕ} (hb : 0 < b) :
    unifPrepFin b hb ∈ Matrix.unitaryGroup (Fin b) ℂ := by
  let e : Fin b ≃ Fin ((b - 1) + 1) := finCongr (Nat.sub_add_cancel hb).symm
  have hpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hnorm : ∑ _k : Fin ((b - 1) + 1), ((Real.sqrt (b : ℝ))⁻¹) ^ 2 = 1 := by
    simp only [inv_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.sub_add_cancel hb, Real.sq_sqrt hpos.le, mul_inv_cancel₀ hpos.ne']
  have hPP := (Matrix.mem_unitaryGroup_iff).mp (householderPrep_unitary _ hnorm)
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext u₁ u₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, unifPrepFin, Matrix.of_apply,
    Matrix.one_apply]
  rw [Equiv.sum_comp e (fun k =>
    householderPrep (fun _ : Fin ((b - 1) + 1) => (Real.sqrt (b : ℝ))⁻¹) (e u₁) k *
    star (householderPrep (fun _ : Fin ((b - 1) + 1) => (Real.sqrt (b : ℝ))⁻¹) (e u₂) k))]
  have hij := congrFun₂ hPP (e u₁) (e u₂)
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose,
    Matrix.one_apply, e.injective.eq_iff] using hij

lemma unifPrepFin_col0 {b : ℕ} (hb : 0 < b) [NeZero b] (u : Fin b) :
    unifPrepFin b hb u 0 = ((Real.sqrt (b : ℝ))⁻¹ : ℂ) := by
  let e : Fin b ≃ Fin ((b - 1) + 1) := finCongr (Nat.sub_add_cancel hb).symm
  have hpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hnorm : ∑ _k : Fin ((b - 1) + 1), ((Real.sqrt (b : ℝ))⁻¹) ^ 2 = 1 := by
    simp only [inv_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.sub_add_cancel hb, Real.sq_sqrt hpos.le, mul_inv_cancel₀ hpos.ne']
  have he0 : e 0 = 0 := Fin.ext rfl
  change householderPrep (fun _ : Fin ((b - 1) + 1) => (Real.sqrt (b : ℝ))⁻¹) (e u) (e 0) = _
  rw [he0, householderPrep_col0 _ hnorm]
  simp

/-- Select unitary routing group member `r : Fin b` of group `g : Fin J` into a block encoding
    `U_O` on `A × d` (`app_general_circuits.tex` L98–99). -/
def groupSelectUnitary {A d : Type} [DecidableEq d] (J b : ℕ) (g : Fin J)
    (U_O : Matrix (A × d) (A × d) ℂ) :
    Matrix ((Fin b × A) × (Fin (J * b) → d)) ((Fin b × A) × (Fin (J * b) → d)) ℂ :=
  Matrix.of fun p q =>
    if p.1.1 = q.1.1 then
      let idx : Fin (J * b) := ⟨g.val * b + p.1.1.val, by
        have hg : g.val + 1 ≤ J := g.isLt
        have hr : p.1.1.val < b := p.1.1.isLt
        nlinarith⟩
      if ∀ s : Fin (J * b), s ≠ idx → p.2 s = q.2 s then
        U_O (p.1.2, p.2 idx) (q.1.2, q.2 idx)
      else 0
    else 0

lemma groupSelectUnitary_unitary {A d : Type} [Fintype A] [DecidableEq A] [Fintype d] [DecidableEq d]
    (J b : ℕ) (g : Fin J) {U_O : Matrix (A × d) (A × d) ℂ}
    (hU : U_O ∈ Matrix.unitaryGroup (A × d) ℂ) :
    groupSelectUnitary J b g U_O ∈
      Matrix.unitaryGroup ((Fin b × A) × (Fin (J * b) → d)) ℂ := by
  have hUU : U_O * U_Oᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hU
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext ⟨⟨r₁, a₁⟩, x₁⟩ ⟨⟨r₂, a₂⟩, x₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, groupSelectUnitary, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
  by_cases hr : r₁ = r₂
  · subst hr
    set idx : Fin (J * b) := ⟨g.val * b + r₁.val, by
      have hg : g.val + 1 ≤ J := g.isLt
      have hlt : r₁.val < b := r₁.isLt
      nlinarith⟩
    rw [Finset.sum_eq_single r₁]
    · simp only [↓reduceIte, true_and]
      by_cases hother : ∀ s : Fin (J * b), s ≠ idx → x₁ s = x₂ s
      · let emb : d → (Fin (J * b) → d) := fun v => Function.update x₁ idx v
        have hsum : ∀ a : A,
            ∑ z : Fin (J * b) → d,
              (if ∀ s, s ≠ idx → x₁ s = z s then U_O (a₁, x₁ idx) (a, z idx) else 0) *
              star (if ∀ s, s ≠ idx → x₂ s = z s then U_O (a₂, x₂ idx) (a, z idx) else 0) =
            ∑ v : d, U_O (a₁, x₁ idx) (a, v) * star (U_O (a₂, x₂ idx) (a, v)) := by
          intro a
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.image emb Finset.univ))]
          · rw [Finset.sum_image]
            · refine Finset.sum_congr rfl fun v _ => ?_
              have h1 : ∀ s, s ≠ idx → x₁ s = emb v s := fun s hs => by simp [emb, hs]
              have h2 : ∀ s, s ≠ idx → x₂ s = emb v s := fun s hs => by
                simp [emb, hs, (hother s hs).symm]
              have hv : emb v idx = v := by simp [emb]
              rw [ite_eq_left_iff.mpr (fun hn => (hn h1).elim),
                ite_eq_left_iff.mpr (fun hn => (hn h2).elim), hv]
            · intro v₁ _ v₂ _ hv
              have := congrFun hv idx
              simpa [emb] using this
          · intro z _ hz
            by_cases h1 : ∀ s, s ≠ idx → x₁ s = z s
            · exfalso; apply hz
              rw [Finset.mem_image]
              refine ⟨z idx, Finset.mem_univ _, ?_⟩
              funext s
              by_cases hs : s = idx
              · subst hs; simp [emb]
              · simp [emb, hs, (h1 s hs).symm]
            · rw [ite_eq_right_iff.mpr (fun hc => (h1 hc).elim), zero_mul]
        simp_rw [hsum]
        have hUentry := congrFun₂ hUU (a₁, x₁ idx) (a₂, x₂ idx)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq] at hUentry
        rw [hUentry]
        have hxeq : x₁ = x₂ ↔ x₁ idx = x₂ idx := by
          constructor
          · intro h; rw [h]
          · intro h; funext s
            by_cases hs : s = idx
            · subst hs; exact h
            · exact hother s hs
        by_cases ha : a₁ = a₂ <;> by_cases hx : x₁ idx = x₂ idx <;> simp [ha, hx, hxeq]
      · have hne : x₁ ≠ x₂ := fun h => hother (fun s _ => congrFun h s)
        simp only [hne, and_false, ↓reduceIte]
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun z _ => ?_
        by_cases h1 : ∀ s, s ≠ idx → x₁ s = z s
        · have h2 : ¬ ∀ s, s ≠ idx → x₂ s = z s := fun h2 =>
            hother (fun s hs => (h1 s hs).trans (h2 s hs).symm)
          rw [ite_eq_right_iff.mpr (fun hc => (h2 hc).elim), star_zero, mul_zero]
        · rw [ite_eq_right_iff.mpr (fun hc => (h1 hc).elim), zero_mul]
    · intro r _ hr'
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun z _ => ?_
      simp [Ne.symm hr']
    · simp
  · simp only [hr, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun a _ =>
      Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : r₁ = r
    · have h2 : r₂ ≠ r := fun h => hr (h1.trans h.symm)
      simp [h1, h2]
    · simp [h1]

/-- Exact block encoding of the group average `groupAvgHerm J b g O` on `(Fin b × A) × (Fin (J*b) → d)`
    (`app_general_circuits.tex` L98–99): `P_bᴴ * groupSelectUnitary * P_b`. -/
def groupBlockEnc {A d : Type} [Fintype A] [DecidableEq A] [Fintype d] [DecidableEq d]
    (J b : ℕ) (hb : 0 < b) (g : Fin J) (U_O : Matrix (A × d) (A × d) ℂ) :
    Matrix ((Fin b × A) × (Fin (J * b) → d)) ((Fin b × A) × (Fin (J * b) → d)) ℂ :=
  let P := unifPrepFin b hb
  let liftP : Matrix ((Fin b × A) × (Fin (J * b) → d)) ((Fin b × A) × (Fin (J * b) → d)) ℂ :=
    Matrix.of fun p q => if p.1.2 = q.1.2 ∧ p.2 = q.2 then P p.1.1 q.1.1 else 0
  liftPᴴ * groupSelectUnitary J b g U_O * liftP

lemma groupBlockEnc_unitary {A d : Type} [Fintype A] [DecidableEq A] [Fintype d] [DecidableEq d]
    (J b : ℕ) (hb : 0 < b) (g : Fin J) {U_O : Matrix (A × d) (A × d) ℂ}
    (hU : U_O ∈ Matrix.unitaryGroup (A × d) ℂ) :
    groupBlockEnc J b hb g U_O ∈
      Matrix.unitaryGroup ((Fin b × A) × (Fin (J * b) → d)) ℂ := by
  let P := unifPrepFin b hb
  have hP_u : P * Pᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp (unifPrepFin_unitary hb)
  let liftP : Matrix ((Fin b × A) × (Fin (J * b) → d)) ((Fin b × A) × (Fin (J * b) → d)) ℂ :=
    Matrix.of fun p q => if p.1.2 = q.1.2 ∧ p.2 = q.2 then P p.1.1 q.1.1 else 0
  have hliftP_u : liftP ∈ Matrix.unitaryGroup ((Fin b × A) × (Fin (J * b) → d)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext ⟨⟨r₁, a₁⟩, x₁⟩ ⟨⟨r₂, a₂⟩, x₂⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, liftP, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
    by_cases hax : a₁ = a₂ ∧ x₁ = x₂
    · rcases hax with ⟨rfl, rfl⟩
      have hinner : ∀ r : Fin b, ∑ a : A, ∑ z : Fin (J * b) → d,
          (if a₁ = a ∧ x₁ = z then P r₁ r else 0) * star (if a₁ = a ∧ x₁ = z then P r₂ r else 0) =
          P r₁ r * star (P r₂ r) := by
        intro r
        rw [Finset.sum_eq_single a₁]
        · rw [Finset.sum_eq_single x₁]
          · simp
          · intro z _ hz; simp [Ne.symm hz]
          · simp
        · intro a _ ha; refine Finset.sum_eq_zero fun z _ => ?_; simp [Ne.symm ha]
        · simp
      simp_rw [hinner]
      have hPr := congrFun₂ hP_u r₁ r₂
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hPr
    · have hnot : ¬ ((r₁ = r₂ ∧ a₁ = a₂) ∧ x₁ = x₂) := fun h => hax ⟨h.1.2, h.2⟩
      simp only [hnot, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun a _ =>
        Finset.sum_eq_zero fun z _ => ?_
      by_cases h1 : a₁ = a ∧ x₁ = z
      · have h2 : ¬ (a₂ = a ∧ x₂ = z) := fun h => hax ⟨h1.1.trans h.1.symm, h1.2.trans h.2.symm⟩
        simp [h1, h2]
      · simp [h1]
  have hliftP'_u : liftPᴴ ∈ Matrix.unitaryGroup ((Fin b × A) × (Fin (J * b) → d)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    exact (Matrix.mem_unitaryGroup_iff').mp hliftP_u
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hliftP'_u (groupSelectUnitary_unitary J b g hU)) hliftP_u

lemma groupBlockEnc_zeroBlock {A d : Type} [Fintype A] [DecidableEq A] [Zero A]
    [Fintype d] [DecidableEq d]
    (J b : ℕ) (hb : 0 < b) [NeZero b] (g : Fin J)
    {U_O : Matrix (A × d) (A × d) ℂ} {O : HermitianMat d ℂ}
    (hO : zeroBlock U_O = O.mat) :
    zeroBlock (groupBlockEnc J b hb g U_O) = (groupAvgHerm J b g O).mat := by
  let P := unifPrepFin b hb
  let liftP : Matrix ((Fin b × A) × (Fin (J * b) → d)) ((Fin b × A) × (Fin (J * b) → d)) ℂ :=
    Matrix.of fun p q => if p.1.2 = q.1.2 ∧ p.2 = q.2 then P p.1.1 q.1.1 else 0
  have hpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  ext x y
  change (liftPᴴ * groupSelectUnitary J b g U_O * liftP) ((0, 0), x) ((0, 0), y) = _
  rw [Matrix.mul_assoc]
  have hSelP : ∀ (r : Fin b),
      (groupSelectUnitary J b g U_O * liftP) ((r, 0), x) ((0, 0), y) =
        groupSelectUnitary J b g U_O ((r, 0), x) ((r, 0), y) * P r 0 := by
    intro r
    simp only [Matrix.mul_apply, liftP, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single (0 : A)]
      · rw [Finset.sum_eq_single y]
        · simp
        · intro z _ hz; simp [hz]
        · simp
      · intro a _ ha; refine Finset.sum_eq_zero fun z _ => ?_; simp [ha]
      · simp
    · intro r' _ hr'
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun z _ => ?_
      simp [groupSelectUnitary, Ne.symm hr']
    · simp
  conv_lhs =>
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  have hL :
      ∑ r : Fin b, ∑ a : A, ∑ z : Fin (J * b) → d,
        star (liftP ((r, a), z) ((0, 0), x)) *
          (groupSelectUnitary J b g U_O * liftP) ((r, a), z) ((0, 0), y) =
      ∑ r : Fin b, star (P r 0) *
        (groupSelectUnitary J b g U_O ((r, 0), x) ((r, 0), y) * P r 0) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single (0 : A)]
    · rw [Finset.sum_eq_single x]
      · rw [hSelP r]; simp [liftP]
      · intro z _ hz; simp [liftP, hz]
      · simp
    · intro a _ ha; refine Finset.sum_eq_zero fun z _ => ?_; simp [liftP, ha]
    · simp
  rw [hL]
  simp only [groupAvgHerm, HermitianMat.mat_smul, HermitianMat.mat_finset_sum, Matrix.smul_apply,
    Matrix.sum_apply, Complex.real_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hP0 : star (P r 0) * P r 0 = ((b : ℂ))⁻¹ := by
    dsimp only [P]
    rw [unifPrepFin_col0 hb r, ← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hpos.le, Complex.ofReal_inv,
      Complex.ofReal_natCast]
  let idx : Fin (J * b) := ⟨g.val * b + r.val, by
    have hg : g.val + 1 ≤ J := g.isLt
    have hr : r.val < b := r.isLt
    nlinarith⟩
  have hsel_eq : groupSelectUnitary J b g U_O ((r, 0), x) ((r, 0), y) =
      (liftCopyHerm (J * b) idx O).mat x y := by
    change (if r = r then
        if ∀ s : Fin (J * b), s ≠ idx → x s = y s then
          U_O (0, x idx) (0, y idx)
        else 0 else 0) =
      if ∀ s : Fin (J * b), s ≠ idx → x s = y s then
        O.mat (x idx) (y idx)
      else 0
    simp only [↓reduceIte]
    split_ifs
    · exact congrFun₂ hO (x idx) (y idx)
    · rfl
  rw [hsel_eq]
  calc star (P r 0) * ((liftCopyHerm (J * b) idx O).mat x y * P r 0)
      = (star (P r 0) * P r 0) * (liftCopyHerm (J * b) idx O).mat x y := by ring
    _ = (((b : ℝ)⁻¹ : ℝ) : ℂ) * (liftCopyHerm (J * b) idx O).mat x y := by
        rw [hP0, Complex.ofReal_inv, Complex.ofReal_natCast]

lemma matFinProd_unitary {d : Type} [Fintype d] [DecidableEq d] :
    ∀ {t : ℕ} (U : Fin t → Matrix d d ℂ),
      (∀ i, U i ∈ Matrix.unitaryGroup d ℂ) → matFinProd t U ∈ Matrix.unitaryGroup d ℂ
  | 0, _, _ => Submonoid.one_mem _
  | k + 1, U, hU =>
      Submonoid.mul_mem _ (hU (Fin.last k)) (matFinProd_unitary (fun i => U i.castSucc) (fun _i => hU _))

/-- Telescoping clean-workspace vector error across a product `matFinProd J V` of `J` different
    clean-workspace unitaries simulating `matFinProd J U`. -/
lemma clean_prod_vec_error {w d : Type} [Fintype w] [DecidableEq w] [Zero w]
    [Fintype d] [DecidableEq d]
    {J : ℕ} (V : Fin J → Matrix (w × d) (w × d) ℂ)
    (hV : ∀ g, V g ∈ Matrix.unitaryGroup (w × d) ℂ)
    (U : Fin J → Matrix d d ℂ) (hU : ∀ g, U g ∈ Matrix.unitaryGroup d ℂ)
    {η : ℝ} (_hη : 0 ≤ η)
    (hstep : ∀ (g : Fin J) (φ : EuclideanSpace ℂ d), ‖φ‖ = 1 →
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (V g)
          (WithLp.toLp 2 (fun p : w × d => if p.1 = 0 then φ.ofLp p.2 else 0)) -
        WithLp.toLp 2 (fun p : w × d => if p.1 = 0 then (Matrix.toEuclideanCLM (𝕜 := ℂ) (U g) φ).ofLp p.2 else 0)‖ ≤ η)
    (ψ : EuclideanSpace ℂ d) (hψ : ‖ψ‖ = 1) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (matFinProd J V)
        (WithLp.toLp 2 (fun p : w × d => if p.1 = 0 then ψ.ofLp p.2 else 0)) -
      WithLp.toLp 2 (fun p : w × d => if p.1 = 0 then (Matrix.toEuclideanCLM (𝕜 := ℂ) (matFinProd J U) ψ).ofLp p.2 else 0)‖ ≤
      (J : ℝ) * η := by
  let emb : EuclideanSpace ℂ d → EuclideanSpace ℂ (w × d) :=
    fun φ => WithLp.toLp 2 (fun p : w × d => if p.1 = 0 then φ.ofLp p.2 else 0)
  have hemb_mul : ∀ (A B : Matrix (w × d) (w × d) ℂ) (v : EuclideanSpace ℂ (w × d)),
      Matrix.toEuclideanCLM (𝕜 := ℂ) (A * B) v =
        Matrix.toEuclideanCLM (𝕜 := ℂ) A (Matrix.toEuclideanCLM (𝕜 := ℂ) B v) := by
    intro A B v
    ext p
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec]
  have hU_mul : ∀ (A B : Matrix d d ℂ) (v : EuclideanSpace ℂ d),
      Matrix.toEuclideanCLM (𝕜 := ℂ) (A * B) v =
        Matrix.toEuclideanCLM (𝕜 := ℂ) A (Matrix.toEuclideanCLM (𝕜 := ℂ) B v) := by
    intro A B v
    ext p
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec]
  induction J with
  | zero =>
      simp only [matFinProd, Nat.cast_zero, zero_mul]
      have h1 : Matrix.toEuclideanCLM (𝕜 := ℂ) (1 : Matrix (w × d) (w × d) ℂ) (emb ψ) = emb ψ := by
        ext p; simp
      have h2 : Matrix.toEuclideanCLM (𝕜 := ℂ) (1 : Matrix d d ℂ) ψ = ψ := by
        ext p; simp
      change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (1 : Matrix (w × d) (w × d) ℂ) (emb ψ) -
        emb (Matrix.toEuclideanCLM (𝕜 := ℂ) (1 : Matrix d d ℂ) ψ)‖ ≤ 0
      rw [h1, h2, sub_self, norm_zero]
  | succ k ih =>
      simp only [matFinProd]
      let V' : Fin k → Matrix (w × d) (w × d) ℂ := fun i => V i.castSucc
      let U' : Fin k → Matrix d d ℂ := fun i => U i.castSucc
      have hU'_u : matFinProd k U' ∈ Matrix.unitaryGroup d ℂ :=
        matFinProd_unitary U' (fun i => hU _)
      set φ_k := Matrix.toEuclideanCLM (𝕜 := ℂ) (matFinProd k U') ψ
      have hφ_k_norm : ‖φ_k‖ = 1 := by rw [unitary_mulVec_norm hU'_u, hψ]
      have hih := ih V' (fun i => hV _) U' (fun i => hU _) (fun g => hstep g.castSucc)
      have h1 := hstep (Fin.last k) φ_k hφ_k_norm
      have htri :
          Matrix.toEuclideanCLM (𝕜 := ℂ) (V (Fin.last k) * matFinProd k V') (emb ψ) -
            emb (Matrix.toEuclideanCLM (𝕜 := ℂ) (U (Fin.last k) * matFinProd k U') ψ) =
          Matrix.toEuclideanCLM (𝕜 := ℂ) (V (Fin.last k))
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (matFinProd k V') (emb ψ) - emb φ_k) +
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (V (Fin.last k)) (emb φ_k) -
            emb (Matrix.toEuclideanCLM (𝕜 := ℂ) (U (Fin.last k)) φ_k)) := by
        rw [hemb_mul, hU_mul, map_sub]; abel
      change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (V (Fin.last k) * matFinProd k V') (emb ψ) -
        emb (Matrix.toEuclideanCLM (𝕜 := ℂ) (U (Fin.last k) * matFinProd k U') ψ)‖ ≤ _
      rw [htri]
      calc ‖_ + _‖
          ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (V (Fin.last k))
              (Matrix.toEuclideanCLM (𝕜 := ℂ) (matFinProd k V') (emb ψ) - emb φ_k)‖ +
            ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (V (Fin.last k)) (emb φ_k) -
              emb (Matrix.toEuclideanCLM (𝕜 := ℂ) (U (Fin.last k)) φ_k)‖ := norm_add_le _ _
        _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (matFinProd k V') (emb ψ) - emb φ_k‖ +
            ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (V (Fin.last k)) (emb φ_k) -
              emb (Matrix.toEuclideanCLM (𝕜 := ℂ) (U (Fin.last k)) φ_k)‖ := by
            rw [unitary_mulVec_norm (hV (Fin.last k))]
        _ ≤ (k : ℝ) * η + η := add_le_add hih h1
        _ = ((k + 1 : ℕ) : ℝ) * η := by push_cast; ring

/-- Clean-simulated grouped empirical phase-estimation unitary on
    `(TaylorAnc m_sim (Fin b × A) × Fin D) × (Fin (J * b) → d)` (`app_general_circuits.tex` L91–107),
    implementing `eq:grouped-powers` via `groupBlockEnc` and `lem_clean_sim` with reused clean
    workspace across all `J` groups. -/
def compiledPhaseSampler {A d : Type} [Fintype A] [DecidableEq A] [Zero A]
    [Fintype d] [DecidableEq d]
    (J b m c D r_sim m_sim : ℕ) (hb : 0 < b) [NeZero b] (hD : 0 < D)
    (U_O : Matrix (A × d) (A × d) ℂ) :
    Matrix ((TaylorAnc m_sim (Fin b × A) × Fin D) × (Fin (J * b) → d))
           ((TaylorAnc m_sim (Fin b × A) × Fin D) × (Fin (J * b) → d)) ℂ :=
  let W := TaylorAnc m_sim (Fin b × A)
  let Z : ℝ := ∑ j ∈ Finset.range D, (fejerConvCoeff m c j) ^ 2
  let e : Fin D ≃ Fin ((D - 1) + 1) := finCongr (Nat.sub_add_cancel hD).symm
  let v : Fin ((D - 1) + 1) → ℝ := fun k => fejerConvCoeff m c (e.symm k).val / Real.sqrt Z
  let P_raw := householderPrep v
  let P : Matrix (Fin D) (Fin D) ℂ := Matrix.of fun j l => P_raw (e j) (e l)
  let liftP : Matrix ((W × Fin D) × (Fin (J * b) → d)) ((W × Fin D) × (Fin (J * b) → d)) ℂ :=
    Matrix.of fun p q => if p.1.1 = q.1.1 ∧ p.2 = q.2 then P p.1.2 q.1.2 else 0
  let liftQFT' : Matrix ((W × Fin D) × (Fin (J * b) → d)) ((W × Fin D) × (Fin (J * b) → d)) ℂ :=
    Matrix.of fun p q => if p.1.1 = q.1.1 ∧ p.2 = q.2 then (qftMat D)ᴴ p.1.2 q.1.2 else 0
  let ctrlGroup : Fin J → Matrix ((W × Fin D) × (Fin (J * b) → d)) ((W × Fin D) × (Fin (J * b) → d)) ℂ :=
    fun g =>
      Matrix.of fun p q =>
        if p.1.2 = q.1.2 then
          cleanSimUnitary (groupBlockEnc J b hb g U_O) (-(p.1.2.val : ℝ) / (J : ℝ)) r_sim m_sim
            (p.1.1, p.2) (q.1.1, q.2)
        else 0
  liftQFT' * matFinProd J ctrlGroup * liftP

lemma compiledPhaseSampler_unitary {A d : Type} [Fintype A] [DecidableEq A] [Zero A]
    [Fintype d] [DecidableEq d]
    (J b m c D r_sim m_sim : ℕ) (hb : 0 < b) [NeZero b] (hm : 0 < m) (hc : 0 < c) (hD : c * m ≤ D)
    {U_O : Matrix (A × d) (A × d) ℂ} (hU : U_O ∈ Matrix.unitaryGroup (A × d) ℂ)
    (hr_sim : ∀ j : Fin D, |(-(j.val : ℝ) / (J : ℝ)) / (r_sim : ℝ)| ≤ 1 / 2) :
    have hD_pos : 0 < D := lt_of_lt_of_le (Nat.mul_pos hc hm) hD
    compiledPhaseSampler J b m c D r_sim m_sim hb hD_pos U_O ∈
      Matrix.unitaryGroup ((TaylorAnc m_sim (Fin b × A) × Fin D) × (Fin (J * b) → d)) ℂ := by
  intro hD_pos
  let W := TaylorAnc m_sim (Fin b × A)
  set Z : ℝ := ∑ j ∈ Finset.range D, (fejerConvCoeff m c j) ^ 2
  have hZ_pos : 0 < Z := lt_of_lt_of_le (by positivity) (fejerConvCoeff_sq_sum_ge hm hc hD)
  let e : Fin D ≃ Fin ((D - 1) + 1) := finCongr (Nat.sub_add_cancel hD_pos).symm
  let v : Fin ((D - 1) + 1) → ℝ := fun k => fejerConvCoeff m c (e.symm k).val / Real.sqrt Z
  have hv_norm : ∑ k : Fin ((D - 1) + 1), (v k) ^ 2 = 1 := by
    rw [Equiv.sum_comp e.symm (fun j : Fin D => (fejerConvCoeff m c j.val / Real.sqrt Z) ^ 2)]
    simp_rw [div_pow, Real.sq_sqrt hZ_pos.le]
    rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun j => (fejerConvCoeff m c j) ^ 2) D]
    exact div_self hZ_pos.ne'
  have hP_u : (Matrix.of fun j l => householderPrep v (e j) (e l)) ∈ Matrix.unitaryGroup (Fin D) ℂ := by
    have h1 := (Matrix.mem_unitaryGroup_iff).mp (householderPrep_unitary v hv_norm)
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext j₁ j₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Equiv.sum_comp e (fun k => householderPrep v (e j₁) k * star (householderPrep v (e j₂) k))]
    have hij := congrFun₂ h1 (e j₁) (e j₂)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose,
      Matrix.one_apply, e.injective.eq_iff] using hij
  have hQFT'_u : (qftMat D)ᴴ ∈ Matrix.unitaryGroup (Fin D) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    exact (Matrix.mem_unitaryGroup_iff').mp (qftMat_unitary hD_pos)
  have hlift_u : ∀ {M : Matrix (Fin D) (Fin D) ℂ}, M ∈ Matrix.unitaryGroup (Fin D) ℂ →
      (Matrix.of fun (p q : (W × Fin D) × (Fin (J * b) → d)) =>
        if p.1.1 = q.1.1 ∧ p.2 = q.2 then M p.1.2 q.1.2 else 0) ∈
        Matrix.unitaryGroup ((W × Fin D) × (Fin (J * b) → d)) ℂ := by
    intro M hM
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    have h1 : M * Mᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hM
    ext ⟨⟨w₁, y₁⟩, x₁⟩ ⟨⟨w₂, y₂⟩, x₂⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type,
      Matrix.one_apply, Prod.mk.injEq]
    by_cases hwx : w₁ = w₂ ∧ x₁ = x₂
    · rcases hwx with ⟨rfl, rfl⟩
      rw [Finset.sum_eq_single w₁]
      · have hinner : ∀ y : Fin D, ∑ z : Fin (J * b) → d,
            (if w₁ = w₁ ∧ x₁ = z then M y₁ y else 0) * star (if w₁ = w₁ ∧ x₁ = z then M y₂ y else 0) =
            M y₁ y * star (M y₂ y) := by
          intro y
          rw [Finset.sum_eq_single x₁]
          · simp
          · intro z _ hz; simp only [Ne.symm hz, and_false, ↓reduceIte, zero_mul]
          · simp
        trans ∑ y : Fin D, M y₁ y * star (M y₂ y)
        · exact Finset.sum_congr rfl fun y _ => hinner y
        · have hy := congrFun₂ h1 y₁ y₂
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hy
      · intro w _ hw
        refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
        simp [Ne.symm hw]
      · simp
    · have hnot : ¬ ((w₁ = w₂ ∧ y₁ = y₂) ∧ x₁ = x₂) := fun h => hwx ⟨h.1.1, h.2⟩
      simp only [hnot, ↓reduceIte]
      refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun y _ =>
        Finset.sum_eq_zero fun z _ => ?_
      by_cases h1 : w₁ = w ∧ x₁ = z
      · have h2 : ¬ (w₂ = w ∧ x₂ = z) := fun h => hwx ⟨h1.1.trans h.1.symm, h1.2.trans h.2.symm⟩
        simp [h1, h2]
      · simp [h1]
  have hctrl_g_u : ∀ g : Fin J,
      (Matrix.of fun (p q : (W × Fin D) × (Fin (J * b) → d)) =>
        if p.1.2 = q.1.2 then
          cleanSimUnitary (groupBlockEnc J b hb g U_O) (-(p.1.2.val : ℝ) / (J : ℝ)) r_sim m_sim
            (p.1.1, p.2) (q.1.1, q.2)
        else 0) ∈ Matrix.unitaryGroup ((W × Fin D) × (Fin (J * b) → d)) ℂ := by
    intro g
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext ⟨⟨w₁, y₁⟩, x₁⟩ ⟨⟨w₂, y₂⟩, x₂⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type,
      Matrix.one_apply, Prod.mk.injEq]
    by_cases hy : y₁ = y₂
    · subst hy
      have hG_u := groupBlockEnc_unitary J b hb g hU
      have hstep_u : cleanSimStepUnitary (m := m_sim) (groupBlockEnc J b hb g U_O)
          ((-(y₁.val : ℝ) / (J : ℝ)) / (r_sim : ℝ)) ∈ Matrix.unitaryGroup (W × (Fin (J * b) → d)) ℂ := by
        have hW_u := taylorLCUUnitary_unitary (m := m_sim) hG_u (hr_sim y₁)
        exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _
          (by rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_neg,
                Matrix.neg_mul, Matrix.mul_neg, neg_neg]
              exact (Matrix.mem_unitaryGroup_iff).mp hW_u)
          cleanReflect_unitary)
          (by rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
                Matrix.conjTranspose_conjTranspose]
              exact (Matrix.mem_unitaryGroup_iff').mp hW_u))
          cleanReflect_unitary) hW_u
      have hsim_u : cleanSimUnitary (groupBlockEnc J b hb g U_O) (-(y₁.val : ℝ) / (J : ℝ)) r_sim m_sim ∈
          Matrix.unitaryGroup (W × (Fin (J * b) → d)) ℂ :=
        Submonoid.pow_mem _ hstep_u r_sim
      have hS1 := (Matrix.mem_unitaryGroup_iff).mp hsim_u
      have hSxy := congrFun₂ hS1 (w₁, x₁) (w₂, x₂)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose,
        Matrix.one_apply, Prod.mk.injEq] at hSxy
      rw [Fintype.sum_prod_type] at hSxy
      have hcollapse :
          ∑ w : W, ∑ y : Fin D, ∑ z : Fin (J * b) → d,
            (if y₁ = y then cleanSimUnitary (groupBlockEnc J b hb g U_O) (-(y₁.val : ℝ) / (J : ℝ)) r_sim m_sim (w₁, x₁) (w, z) else 0) *
            star (if y₁ = y then cleanSimUnitary (groupBlockEnc J b hb g U_O) (-(y₁.val : ℝ) / (J : ℝ)) r_sim m_sim (w₂, x₂) (w, z) else 0) =
          ∑ w : W, ∑ z : Fin (J * b) → d,
            cleanSimUnitary (groupBlockEnc J b hb g U_O) (-(y₁.val : ℝ) / (J : ℝ)) r_sim m_sim (w₁, x₁) (w, z) *
            star (cleanSimUnitary (groupBlockEnc J b hb g U_O) (-(y₁.val : ℝ) / (J : ℝ)) r_sim m_sim (w₂, x₂) (w, z)) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.sum_eq_single y₁]
        · simp
        · intro y _ hy; refine Finset.sum_eq_zero fun z _ => ?_; simp only [Ne.symm hy, ↓reduceIte, zero_mul]
        · simp
      rw [hcollapse, hSxy]
      by_cases hw : w₁ = w₂ <;> by_cases hx : x₁ = x₂ <;> simp [hw, hx]
    · have hnot : ¬ ((w₁ = w₂ ∧ y₁ = y₂) ∧ x₁ = x₂) := fun h => hy h.1.2
      simp only [hnot, ↓reduceIte]
      refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun y _ =>
        Finset.sum_eq_zero fun z _ => ?_
      by_cases h1 : y₁ = y
      · have h2 : y₂ ≠ y := fun h => hy (h1.trans h.symm)
        simp [h1, h2]
      · simp [h1]
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (hlift_u hQFT'_u) (matFinProd_unitary _ hctrl_g_u)) (hlift_u hP_u)

open scoped Matrix.Norms.L2Operator in
/-- Clean-workspace vector error bound for `compiledPhaseSampler` against `idealPhaseUnitary`
    via `grouped_commuting_powers` (`eq:grouped-powers`) and `lem_clean_sim` (`lem:clean-sim`). -/
theorem compiledPhaseSampler_vec_err {A d : Type} [Fintype A] [DecidableEq A] [Zero A]
    [Fintype d] [DecidableEq d]
    {J b m c D X : ℕ} (hJ : 0 < J) (hb : 0 < b) [NeZero b] (hm : 0 < m) (hc : 0 < c)
    (hD : c * m ≤ D) (hX : 2 ≤ X)
    {U_O : Matrix (A × d) (A × d) ℂ} (hU : U_O ∈ Matrix.unitaryGroup (A × d) ℂ)
    {O : HermitianMat d ℂ} (hO : zeroBlock U_O = O.mat) :
    have hD_pos : 0 < D := lt_of_lt_of_le (Nat.mul_pos hc hm) hD
    have : NeZero D := ⟨hD_pos.ne'⟩
    let r_sim : ℕ := max 1 ⌈2 * (D : ℝ) / (J : ℝ)⌉₊
    let ξ_step : ℝ := 1 / (4 * (J : ℝ) * (X : ℝ))
    let m_sim : ℕ := ⌈2 * Real.logb 2 (4 * (r_sim : ℝ) / ξ_step)⌉₊
    let V_comp := compiledPhaseSampler J b m c D r_sim m_sim hb hD_pos U_O
    let V_id := idealPhaseUnitary (K := J * b) O m c D hD_pos
    V_comp ∈ Matrix.unitaryGroup ((TaylorAnc m_sim (Fin b × A) × Fin D) × (Fin (J * b) → d)) ℂ ∧
    ∀ ψ : EuclideanSpace ℂ (Fin (J * b) → d), ‖ψ‖ = 1 →
      let φ_in_c : EuclideanSpace ℂ ((TaylorAnc m_sim (Fin b × A) × Fin D) × (Fin (J * b) → d)) :=
        WithLp.toLp 2 (fun p => if p.1 = (0, 0) then ψ.ofLp p.2 else 0)
      let φ_in_i : EuclideanSpace ℂ ((Unit × Fin D) × (Fin (J * b) → d)) :=
        WithLp.toLp 2 (fun p => if p.1 = ((), 0) then ψ.ofLp p.2 else 0)
      let φ_c := Matrix.toEuclideanCLM (𝕜 := ℂ) V_comp φ_in_c
      let φ_i := Matrix.toEuclideanCLM (𝕜 := ℂ) V_id φ_in_i
      let φ_i_lift : EuclideanSpace ℂ ((TaylorAnc m_sim (Fin b × A) × Fin D) × (Fin (J * b) → d)) :=
        WithLp.toLp 2 (fun p => if p.1.1 = 0 then φ_i.ofLp (((), p.1.2), p.2) else 0)
      ‖φ_c - φ_i_lift‖ ≤ 1 / (4 * (X : ℝ)) := by
  intro hD_pos _ r_sim ξ_step m_sim V_comp V_id
  let W := TaylorAnc m_sim (Fin b × A)
  have hJpos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
  have hDposR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hr_ge1 : 1 ≤ r_sim := le_max_left _ _
  have hr_pos : (0 : ℝ) < (r_sim : ℝ) := Nat.cast_pos.mpr (by omega)
  have hξ_pos : 0 < ξ_step := by dsimp only [ξ_step]; positivity
  have hξ_lt1 : ξ_step < 1 := by
    dsimp only [ξ_step]
    rw [div_lt_one (by positivity)]
    have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
    have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    nlinarith
  have hr_half : ∀ j : Fin D, |(-(j.val : ℝ) / (J : ℝ)) / (r_sim : ℝ)| ≤ 1 / 2 := by
    intro j
    have hj_le : (j.val : ℝ) ≤ (D : ℝ) := by exact_mod_cast j.isLt.le
    have hceil_nat : ⌈2 * (D : ℝ) / (J : ℝ)⌉₊ ≤ r_sim := le_max_right _ _
    have hceil : 2 * (D : ℝ) / (J : ℝ) ≤ (r_sim : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hceil_nat)
    rw [abs_div, abs_div, abs_neg, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hJpos,
      abs_of_pos hr_pos, div_le_iff₀ hr_pos]
    have h1 : (j.val : ℝ) / (J : ℝ) ≤ (D : ℝ) / (J : ℝ) :=
      div_le_div_of_nonneg_right hj_le hJpos.le
    have h2 : 2 * ((D : ℝ) / (J : ℝ)) = 2 * (D : ℝ) / (J : ℝ) := by ring
    linarith
  have hVc_u : V_comp ∈ Matrix.unitaryGroup ((W × Fin D) × (Fin (J * b) → d)) ℂ :=
    compiledPhaseSampler_unitary J b m c D r_sim m_sim hb hm hc hD hU hr_half
  refine ⟨hVc_u, ?_⟩
  -- Show `16 * 2^(-m_sim) ≤ (ξ_step / r_sim)^2`
  have h16_le : 16 * (2 : ℝ) ^ (-(m_sim : ℤ)) ≤ (ξ_step / (r_sim : ℝ)) ^ 2 := by
    have hm_ge : 2 * Real.logb 2 (4 * (r_sim : ℝ) / ξ_step) ≤ (m_sim : ℝ) := Nat.le_ceil _
    have hpos : 0 < 4 * (r_sim : ℝ) / ξ_step := by positivity
    have hpow_le : (4 * (r_sim : ℝ) / ξ_step) ^ 2 ≤ (2 : ℝ) ^ m_sim := by
      have hbase : (4 * (r_sim : ℝ) / ξ_step) ^ 2 =
          (2 : ℝ) ^ (2 * Real.logb 2 (4 * (r_sim : ℝ) / ξ_step)) := by
        rw [mul_comm (2 : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_logb (by norm_num) (by norm_num) hpos, Real.rpow_two]
      rw [hbase, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hm_ge
    rw [_root_.zpow_neg, zpow_natCast]
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m_sim := by positivity
    rw [mul_inv_le_iff₀ h2m_pos]
    have hsq : (ξ_step / (r_sim : ℝ)) ^ 2 * (4 * (r_sim : ℝ) / ξ_step) ^ 2 = 16 := by
      field_simp [hξ_pos.ne', hr_pos.ne']; ring
    calc (16 : ℝ) = (ξ_step / (r_sim : ℝ)) ^ 2 * (4 * (r_sim : ℝ) / ξ_step) ^ 2 := hsq.symm
      _ ≤ (ξ_step / (r_sim : ℝ)) ^ 2 * (2 : ℝ) ^ m_sim :=
          mul_le_mul_of_nonneg_left hpow_le (sq_nonneg _)
  -- Per-(g, j) clean-workspace vector error `≤ ξ_step`
  have hgj_err : ∀ (g : Fin J) (j : Fin D) (φ : EuclideanSpace ℂ (Fin (J * b) → d)),
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
          (cleanSimUnitary (groupBlockEnc J b hb g U_O) (-(j.val : ℝ) / (J : ℝ)) r_sim m_sim)
          (WithLp.toLp 2 (fun p : W × (Fin (J * b) → d) => if p.1 = 0 then φ.ofLp p.2 else 0)) -
        WithLp.toLp 2 (fun p : W × (Fin (J * b) → d) =>
          if p.1 = 0 then
            (Matrix.toEuclideanCLM (𝕜 := ℂ)
              (unitaryEvol (groupAvgHerm J b g O) (-(j.val : ℝ) / (J : ℝ))) φ).ofLp p.2
          else 0)‖ ≤ ξ_step * ‖φ‖ := by
    intro g j φ
    by_cases hφ0 : φ = 0
    · subst hφ0
      have hzero : (WithLp.toLp 2 (fun p : W × (Fin (J * b) → d) =>
          if p.1 = 0 then (0 : EuclideanSpace ℂ (Fin (J * b) → d)).ofLp p.2 else 0)) = 0 := by
        ext p; simp
      rw [hzero, map_zero, map_zero, hzero, sub_self, norm_zero, norm_zero, mul_zero]
    · have hφ_pos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ0
      let φ₁ : EuclideanSpace ℂ (Fin (J * b) → d) := (‖φ‖⁻¹ : ℂ) • φ
      have hφ₁_norm : ‖φ₁‖ = 1 := by
        simp only [φ₁, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hφ_pos, inv_mul_cancel₀ hφ_pos.ne']
      let G := groupBlockEnc J b hb g U_O
      have hG_u := groupBlockEnc_unitary J b hb g hU
      have hG_zb : zeroBlock G = (groupAvgHerm J b g O).mat := groupBlockEnc_zeroBlock J b hb g hO
      have hG_norm : ‖(groupAvgHerm J b g O).mat‖ ≤ 1 := by
        rw [← hG_zb]
        exact zeroBlock_norm_le_one hG_u
      let xj : ℝ := (-(j.val : ℝ) / (J : ℝ)) / (r_sim : ℝ)
      have hxj : |xj| ≤ 1 / 2 := hr_half j
      let Wj := taylorLCUUnitary (m := m_sim) G xj
      let Vstep := cleanSimStepUnitary (m := m_sim) G xj
      have hWj_u : Wj ∈ Matrix.unitaryGroup (W × (Fin (J * b) → d)) ℂ :=
        taylorLCUUnitary_unitary hG_u hxj
      have hUx_u := unitaryEvol_unitary (groupAvgHerm J b g O) xj
      have hoaa := oblivious_aa_cubic_block hWj_u hUx_u
      have htrunc : ‖zeroBlock Wj - (1 / 2 : ℂ) • unitaryEvol (groupAvgHerm J b g O) xj‖ ≤
          (2 : ℝ) ^ (-(m_sim : ℤ) - 1) := by
        rw [taylorLCUUnitary_zeroBlock G hxj, hG_zb]
        exact taylor_truncation_error (groupAvgHerm J b g O) hG_norm hxj m_sim
      have hblock : ‖zeroBlock Vstep - unitaryEvol (groupAvgHerm J b g O) xj‖ ≤
          8 * (2 : ℝ) ^ (-(m_sim : ℤ)) :=
        (hoaa.2.2.2 m_sim htrunc).1.trans (hoaa.2.2.2 m_sim htrunc).2
      have hVstep_u : Vstep ∈ Matrix.unitaryGroup (W × (Fin (J * b) → d)) ℂ := hoaa.1
      have hUx_pow : (unitaryEvol (groupAvgHerm J b g O) xj) ^ r_sim =
          unitaryEvol (groupAvgHerm J b g O) (-(j.val : ℝ) / (J : ℝ)) := by
        have hpow_gen : ∀ k : ℕ, (unitaryEvol (groupAvgHerm J b g O) xj) ^ k =
            unitaryEvol (groupAvgHerm J b g O) ((k : ℝ) * xj) := by
          intro k
          induction k with
          | zero => simp
          | succ k ih => rw [pow_succ, ih, ← unitaryEvol_add]; congr 1; push_cast; ring
        rw [hpow_gen r_sim]; congr 1; dsimp only [xj]; exact mul_div_cancel₀ _ hr_pos.ne'
      have hunit :
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Vstep ^ r_sim)
              (WithLp.toLp 2 (fun p : W × (Fin (J * b) → d) => if p.1 = 0 then φ₁.ofLp p.2 else 0)) -
            WithLp.toLp 2 (fun p : W × (Fin (J * b) → d) =>
              if p.1 = 0 then (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol (groupAvgHerm J b g O) xj ^ r_sim) φ₁).ofLp p.2 else 0)‖ ≤
          ξ_step := by
        -- Use `clean_iter_vec_error` with trivial reference `Unit`
        let ψ1 : EuclideanSpace ℂ ((Fin (J * b) → d) × Unit) := WithLp.toLp 2 (fun p => φ₁.ofLp p.1)
        have hψ1 : ‖ψ1‖ = 1 := by
          have hsq : ‖ψ1‖ ^ 2 = ‖φ₁‖ ^ 2 := by
            simp [EuclideanSpace.norm_sq_eq, ψ1, Fintype.sum_prod_type]
          rw [hφ₁_norm] at hsq
          have hnn := norm_nonneg ψ1
          nlinarith only [hsq, hnn]
        have hstep1 : ∀ (v : EuclideanSpace ℂ ((Fin (J * b) → d) × Unit)), ‖v‖ = 1 →
            ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := Unit) Vstep) (embedClean v) -
              embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := Unit) (unitaryEvol (groupAvgHerm J b g O) xj)) v)‖ ≤
              ξ_step / (r_sim : ℝ) := by
          intro v hv
          have hsq := clean_step_vec_error (ref := Unit) hVstep_u hUx_u hblock v hv
          have h2_le : 2 * (8 * (2 : ℝ) ^ (-(m_sim : ℤ))) ≤ (ξ_step / (r_sim : ℝ)) ^ 2 := by
            linarith only [h16_le]
          have hsq' := hsq.trans h2_le
          have hnn : 0 ≤ ξ_step / (r_sim : ℝ) := div_nonneg hξ_pos.le hr_pos.le
          have hvn := norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := Unit) Vstep)
            (embedClean v) - embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ)
            (liftRef (ref := Unit) (unitaryEvol (groupAvgHerm J b g O) xj)) v))
          nlinarith only [hsq', hnn, hvn]
        have htot := clean_iter_vec_error hVstep_u hUx_u hstep1 r_sim ψ1 hψ1
        rw [mul_div_cancel₀ ξ_step hr_pos.ne'] at htot
        -- Norm of difference on `W × (Fin (J*b) → d)` equals norm on `W × ((Fin (J*b) → d) × Unit)`
        have hnorm_eq :
            ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Vstep ^ r_sim)
                (WithLp.toLp 2 (fun p : W × (Fin (J * b) → d) => if p.1 = 0 then φ₁.ofLp p.2 else 0)) -
              WithLp.toLp 2 (fun p : W × (Fin (J * b) → d) =>
                if p.1 = 0 then (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol (groupAvgHerm J b g O) xj ^ r_sim) φ₁).ofLp p.2 else 0)‖ =
            ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := Unit) (Vstep ^ r_sim)) (embedClean ψ1) -
              embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := Unit) (unitaryEvol (groupAvgHerm J b g O) xj ^ r_sim)) ψ1)‖ := by
          refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          conv_lhs => rw [Fintype.sum_prod_type]
          conv_rhs => rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.univ_unique, Finset.sum_singleton]
          refine congrArg (fun c : ℂ => ‖c‖ ^ 2) ?_
          simp only [PiLp.sub_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
            liftWorkRef, liftRef, embedClean, Matrix.of_apply, ψ1]
          congr 1
          · conv_lhs => rw [Fintype.sum_prod_type]
            conv_rhs => rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun w' _ => ?_
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [Finset.univ_unique, Finset.sum_singleton]; simp
          · by_cases hw : w = 0
            · simp only [hw, ↓reduceIte]
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [Finset.univ_unique, Finset.sum_singleton]
            · simp [hw]
        rw [hnorm_eq]
        exact htot
      -- Scale `φ₁` back by `‖φ‖`
      rw [hUx_pow] at hunit
      have hscale :
          Matrix.toEuclideanCLM (𝕜 := ℂ)
            (cleanSimUnitary (groupBlockEnc J b hb g U_O) (-(j.val : ℝ) / (J : ℝ)) r_sim m_sim)
            (WithLp.toLp 2 (fun p : W × (Fin (J * b) → d) => if p.1 = 0 then φ.ofLp p.2 else 0)) -
          WithLp.toLp 2 (fun p : W × (Fin (J * b) → d) =>
            if p.1 = 0 then
              (Matrix.toEuclideanCLM (𝕜 := ℂ)
                (unitaryEvol (groupAvgHerm J b g O) (-(j.val : ℝ) / (J : ℝ))) φ).ofLp p.2
            else 0) =
          (‖φ‖ : ℂ) •
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (Vstep ^ r_sim)
            (WithLp.toLp 2 (fun p : W × (Fin (J * b) → d) => if p.1 = 0 then φ₁.ofLp p.2 else 0)) -
          WithLp.toLp 2 (fun p : W × (Fin (J * b) → d) =>
            if p.1 = 0 then (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol (groupAvgHerm J b g O) (-(j.val : ℝ) / (J : ℝ))) φ₁).ofLp p.2 else 0)) := by
        set cφ : ℂ := (‖φ‖ : ℂ)
        have hφ_eq : φ = cφ • φ₁ := by
          dsimp only [φ₁, cφ]
          rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hφ_pos.ne'), one_smul]
        ext ⟨w, x⟩
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        have h1 : (WithLp.toLp 2 (fun p : W × (Fin (J * b) → d) => if p.1 = 0 then φ.ofLp p.2 else 0)) =
            cφ • WithLp.toLp 2 (fun p : W × (Fin (J * b) → d) => if p.1 = 0 then φ₁.ofLp p.2 else 0) := by
          ext ⟨w', x'⟩
          by_cases hw' : w' = 0
          · simp only [hw', ↓reduceIte, PiLp.smul_apply, smul_eq_mul]
            rw [hφ_eq]; rfl
          · simp [hw']
        rw [h1, map_smul, hφ_eq, map_smul]
        change (cφ • Matrix.toEuclideanCLM (𝕜 := ℂ) (Vstep ^ r_sim) _).ofLp (w, x) - _ = _
        by_cases hw : w = 0 <;> simp [hw, mul_sub]
      rw [hscale, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hφ_pos]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hunit hφ_pos.le
  -- Now prove vector error for `V_comp` vs `V_id` on any unit `ψ`
  intro ψ hψ
  -- Reassociate `(W × Fin D) × d ≃ W × (Fin D × d)` to apply `clean_prod_vec_error`
  let ctrlV : Fin J → Matrix (W × (Fin D × (Fin (J * b) → d))) (W × (Fin D × (Fin (J * b) → d))) ℂ :=
    fun g => Matrix.of fun p q =>
      if p.2.1 = q.2.1 then
        cleanSimUnitary (groupBlockEnc J b hb g U_O) (-(p.2.1.val : ℝ) / (J : ℝ)) r_sim m_sim
          (p.1, p.2.2) (q.1, q.2.2)
      else 0
  let ctrlU : Fin J → Matrix (Fin D × (Fin (J * b) → d)) (Fin D × (Fin (J * b) → d)) ℂ :=
    fun g => Matrix.of fun p q =>
      if p.1 = q.1 then
        unitaryEvol (groupAvgHerm J b g O) (-(p.1.val : ℝ) / (J : ℝ)) p.2 q.2
      else 0
  have hctrlV_u : ∀ g : Fin J, ctrlV g ∈ Matrix.unitaryGroup (W × (Fin D × (Fin (J * b) → d))) ℂ := by
    intro g
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext ⟨w₁, y₁, x₁⟩ ⟨w₂, y₂, x₂⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ctrlV, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
    by_cases hy : y₁ = y₂
    · subst hy
      have hG_u := groupBlockEnc_unitary J b hb g hU
      have hstep_u : cleanSimStepUnitary (m := m_sim) (groupBlockEnc J b hb g U_O)
          ((-(y₁.val : ℝ) / (J : ℝ)) / (r_sim : ℝ)) ∈ Matrix.unitaryGroup (W × (Fin (J * b) → d)) ℂ :=
        (oblivious_aa_cubic_block (taylorLCUUnitary_unitary hG_u (hr_half y₁))
          (unitaryEvol_unitary (groupAvgHerm J b g O) 0)).1
      have hpow_u : cleanSimUnitary (groupBlockEnc J b hb g U_O) (-(y₁.val : ℝ) / (J : ℝ)) r_sim m_sim ∈
          Matrix.unitaryGroup (W × (Fin (J * b) → d)) ℂ := Submonoid.pow_mem _ hstep_u r_sim
      have hS1 := (Matrix.mem_unitaryGroup_iff).mp hpow_u
      have hSxy := congrFun₂ hS1 (w₁, x₁) (w₂, x₂)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose,
        Matrix.one_apply, Prod.mk.injEq] at hSxy
      rw [Fintype.sum_prod_type] at hSxy
      have hcollapse :
          ∑ w : W, ∑ y : Fin D, ∑ z : Fin (J * b) → d,
            (if y₁ = y then cleanSimUnitary (groupBlockEnc J b hb g U_O) (-(y₁.val : ℝ) / (J : ℝ)) r_sim m_sim (w₁, x₁) (w, z) else 0) *
            star (if y₁ = y then cleanSimUnitary (groupBlockEnc J b hb g U_O) (-(y₁.val : ℝ) / (J : ℝ)) r_sim m_sim (w₂, x₂) (w, z) else 0) =
          ∑ w : W, ∑ z : Fin (J * b) → d,
            cleanSimUnitary (groupBlockEnc J b hb g U_O) (-(y₁.val : ℝ) / (J : ℝ)) r_sim m_sim (w₁, x₁) (w, z) *
            star (cleanSimUnitary (groupBlockEnc J b hb g U_O) (-(y₁.val : ℝ) / (J : ℝ)) r_sim m_sim (w₂, x₂) (w, z)) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.sum_eq_single y₁]
        · simp
        · intro y _ hy; refine Finset.sum_eq_zero fun z _ => ?_; simp [Ne.symm hy]
        · simp
      rw [hcollapse, hSxy]
      by_cases hw : w₁ = w₂ <;> by_cases hx : x₁ = x₂ <;> simp [hw, hx]
    · have hnot : ¬ (w₁ = w₂ ∧ y₁ = y₂ ∧ x₁ = x₂) := fun h => hy h.2.1
      simp only [hnot, ↓reduceIte]
      refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun y _ =>
        Finset.sum_eq_zero fun z _ => ?_
      by_cases h1 : y₁ = y
      · have h2 : y₂ ≠ y := fun h => hy (h1.trans h.symm)
        simp [h1, h2]
      · simp [h1]
  have hctrlU_u : ∀ g : Fin J, ctrlU g ∈ Matrix.unitaryGroup (Fin D × (Fin (J * b) → d)) ℂ := by
    intro g
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext ⟨y₁, x₁⟩ ⟨y₂, x₂⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ctrlU, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
    by_cases hy : y₁ = y₂
    · subst hy
      rw [Finset.sum_eq_single y₁]
      · simp only [↓reduceIte, true_and]
        have hE := (Matrix.mem_unitaryGroup_iff).mp
          (unitaryEvol_unitary (groupAvgHerm J b g O) (-(y₁.val : ℝ) / (J : ℝ)))
        have hx := congrFun₂ hE x₁ x₂
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose,
          Matrix.one_apply] using hx
      · intro y _ hne; refine Finset.sum_eq_zero fun z _ => ?_; simp [Ne.symm hne]
      · simp
    · simp only [hy, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ => ?_
      by_cases h1 : y₁ = y
      · have h2 : y₂ ≠ y := fun h => hy (h1.trans h.symm)
        simp [h1, h2]
      · simp [h1]
  -- Step bound for `ctrlV g` vs `ctrlU g` on `Fin D × (Fin (J * b) → d)`
  have hctrl_step : ∀ (g : Fin J) (φ : EuclideanSpace ℂ (Fin D × (Fin (J * b) → d))), ‖φ‖ = 1 →
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (ctrlV g)
          (WithLp.toLp 2 (fun p : W × (Fin D × (Fin (J * b) → d)) => if p.1 = 0 then φ.ofLp p.2 else 0)) -
        WithLp.toLp 2 (fun p : W × (Fin D × (Fin (J * b) → d)) =>
          if p.1 = 0 then (Matrix.toEuclideanCLM (𝕜 := ℂ) (ctrlU g) φ).ofLp p.2 else 0)‖ ≤ ξ_step := by
    intro g φ hφ
    have hsq :
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (ctrlV g)
            (WithLp.toLp 2 (fun p : W × (Fin D × (Fin (J * b) → d)) => if p.1 = 0 then φ.ofLp p.2 else 0)) -
          WithLp.toLp 2 (fun p : W × (Fin D × (Fin (J * b) → d)) =>
            if p.1 = 0 then (Matrix.toEuclideanCLM (𝕜 := ℂ) (ctrlU g) φ).ofLp p.2 else 0)‖ ^ 2 ≤
        ξ_step ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      have hslice : ∀ j : Fin D,
          ∑ w : W, ∑ x : Fin (J * b) → d,
            ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (ctrlV g)
                (WithLp.toLp 2 (fun p : W × (Fin D × (Fin (J * b) → d)) => if p.1 = 0 then φ.ofLp p.2 else 0)) -
              WithLp.toLp 2 (fun p : W × (Fin D × (Fin (J * b) → d)) =>
                if p.1 = 0 then (Matrix.toEuclideanCLM (𝕜 := ℂ) (ctrlU g) φ).ofLp p.2 else 0)).ofLp (w, j, x)‖ ^ 2 ≤
          ξ_step ^ 2 * ∑ x : Fin (J * b) → d, ‖φ.ofLp (j, x)‖ ^ 2 := by
        intro j
        let φj : EuclideanSpace ℂ (Fin (J * b) → d) := WithLp.toLp 2 (fun x => φ.ofLp (j, x))
        have hφj_sq : ‖φj‖ ^ 2 = ∑ x : Fin (J * b) → d, ‖φ.ofLp (j, x)‖ ^ 2 :=
          EuclideanSpace.norm_sq_eq φj
        have hEqj :
            ∑ w : W, ∑ x : Fin (J * b) → d,
              ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (ctrlV g)
                  (WithLp.toLp 2 (fun p : W × (Fin D × (Fin (J * b) → d)) => if p.1 = 0 then φ.ofLp p.2 else 0)) -
                WithLp.toLp 2 (fun p : W × (Fin D × (Fin (J * b) → d)) =>
                  if p.1 = 0 then (Matrix.toEuclideanCLM (𝕜 := ℂ) (ctrlU g) φ).ofLp p.2 else 0)).ofLp (w, j, x)‖ ^ 2 =
            ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
                (cleanSimUnitary (groupBlockEnc J b hb g U_O) (-(j.val : ℝ) / (J : ℝ)) r_sim m_sim)
                (WithLp.toLp 2 (fun p : W × (Fin (J * b) → d) => if p.1 = 0 then φj.ofLp p.2 else 0)) -
              WithLp.toLp 2 (fun p : W × (Fin (J * b) → d) =>
                if p.1 = 0 then
                  (Matrix.toEuclideanCLM (𝕜 := ℂ)
                    (unitaryEvol (groupAvgHerm J b g O) (-(j.val : ℝ) / (J : ℝ))) φj).ofLp p.2
                else 0)‖ ^ 2 := by
          conv_rhs => rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun x _ => ?_
          congr 2
          simp only [PiLp.sub_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
            ctrlV, ctrlU, Matrix.of_apply, φj]
          congr 1
          · conv_lhs => rw [Fintype.sum_prod_type]
            conv_rhs => rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun w' _ => ?_
            rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
            · simp
            · intro j' _ hj'; refine Finset.sum_eq_zero fun z _ => ?_; simp [Ne.symm hj']
            · simp
          · by_cases hw : w = 0
            · simp only [hw, ↓reduceIte]
              rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
              · simp
              · intro j' _ hj'; refine Finset.sum_eq_zero fun z _ => ?_; simp [Ne.symm hj']
              · simp
            · simp [hw]
        rw [hEqj, ← hφj_sq, ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hgj_err g j φj) 2
      calc _ ≤ ∑ j : Fin D, ξ_step ^ 2 * ∑ x : Fin (J * b) → d, ‖φ.ofLp (j, x)‖ ^ 2 :=
            Finset.sum_le_sum fun j _ => hslice j
        _ = ξ_step ^ 2 * ‖φ‖ ^ 2 := by
            rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        _ = ξ_step ^ 2 := by rw [hφ, one_pow, mul_one]
    have hnn := norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (ctrlV g)
      (WithLp.toLp 2 (fun p : W × (Fin D × (Fin (J * b) → d)) => if p.1 = 0 then φ.ofLp p.2 else 0)) -
      WithLp.toLp 2 (fun p : W × (Fin D × (Fin (J * b) → d)) =>
        if p.1 = 0 then (Matrix.toEuclideanCLM (𝕜 := ℂ) (ctrlU g) φ).ofLp p.2 else 0))
    nlinarith only [hsq, hnn, hξ_pos]
  -- Apply `clean_prod_vec_error` to `φ_prep := (P |0_D⟩) ⊗ ψ`
  set Z : ℝ := ∑ j ∈ Finset.range D, (fejerConvCoeff m c j) ^ 2
  have hZ_pos : 0 < Z := lt_of_lt_of_le (by positivity) (fejerConvCoeff_sq_sum_ge hm hc hD)
  let e : Fin D ≃ Fin ((D - 1) + 1) := finCongr (Nat.sub_add_cancel hD_pos).symm
  let v : Fin ((D - 1) + 1) → ℝ := fun k => fejerConvCoeff m c (e.symm k).val / Real.sqrt Z
  have hv_norm : ∑ k : Fin ((D - 1) + 1), (v k) ^ 2 = 1 := by
    rw [Equiv.sum_comp e.symm (fun j : Fin D => (fejerConvCoeff m c j.val / Real.sqrt Z) ^ 2)]
    simp_rw [div_pow, Real.sq_sqrt hZ_pos.le]
    rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun j => (fejerConvCoeff m c j) ^ 2) D]
    exact div_self hZ_pos.ne'
  let P : Matrix (Fin D) (Fin D) ℂ := Matrix.of fun j l => householderPrep v (e j) (e l)
  have hP_u : P ∈ Matrix.unitaryGroup (Fin D) ℂ := by
    have h1 := (Matrix.mem_unitaryGroup_iff).mp (householderPrep_unitary v hv_norm)
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext j₁ j₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, P, Matrix.of_apply, Matrix.one_apply]
    rw [Equiv.sum_comp e (fun k => householderPrep v (e j₁) k * star (householderPrep v (e j₂) k))]
    have hij := congrFun₂ h1 (e j₁) (e j₂)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose,
      Matrix.one_apply, e.injective.eq_iff] using hij
  let φ_prep : EuclideanSpace ℂ (Fin D × (Fin (J * b) → d)) :=
    WithLp.toLp 2 (fun p => P p.1 0 * ψ.ofLp p.2)
  have hφ_prep_norm : ‖φ_prep‖ = 1 := by
    have hsq : ‖φ_prep‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fintype.sum_prod_type, φ_prep, norm_mul, mul_pow]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, ← EuclideanSpace.norm_sq_eq ψ, hψ, one_pow, mul_one]
      have hPcol : ∑ j : Fin D, ‖P j 0‖ ^ 2 = 1 := by
        have hP' := (Matrix.mem_unitaryGroup_iff').mp hP_u
        have hC : ((∑ j : Fin D, ‖P j 0‖ ^ 2 : ℝ) : ℂ) = 1 := by
          rw [Complex.ofReal_sum]
          have hns : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := fun z => by
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          simp_rw [hns]
          have h00 := congrFun₂ hP' 0 0
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose,
            Matrix.one_apply] using h00
        have hre := congrArg Complex.re hC
        simpa only [Complex.ofReal_re, Complex.one_re] using hre
      exact hPcol
    have hnn := norm_nonneg φ_prep
    nlinarith only [hsq, hnn]
  have hprod_err := clean_prod_vec_error ctrlV hctrlV_u ctrlU hctrlU_u hξ_pos.le hctrl_step φ_prep hφ_prep_norm
  have hJξ : (J : ℝ) * ξ_step = 1 / (4 * (X : ℝ)) := by
    dsimp only [ξ_step]; field_simp [hJpos.ne', hXpos.ne']
  rw [hJξ] at hprod_err
  -- Match `matFinProd J ctrlU` with `ctrlE` via `grouped_commuting_powers`
  have hctrlU_prod : ∀ (j₁ j₂ : Fin D) (x₁ x₂ : Fin (J * b) → d),
      matFinProd J ctrlU (j₁, x₁) (j₂, x₂) =
        if j₁ = j₂ then unitaryEvol (copyAvgHerm (J * b) O) (-(j₁.val : ℝ)) x₁ x₂ else 0 := by
    intro j₁ j₂ x₁ x₂
    have hblock_prod : ∀ (t : ℕ) (F : Fin t → Fin D → Matrix (Fin (J * b) → d) (Fin (J * b) → d) ℂ)
        (j₁ j₂ : Fin D) (x₁ x₂ : Fin (J * b) → d),
        matFinProd t (fun g => Matrix.of fun (p q : Fin D × (Fin (J * b) → d)) =>
            if p.1 = q.1 then F g p.1 p.2 q.2 else 0) (j₁, x₁) (j₂, x₂) =
          if j₁ = j₂ then matFinProd t (fun g => F g j₁) x₁ x₂ else 0 := by
      intro t
      induction t with
      | zero =>
          intro F j₁ j₂ x₁ x₂
          simp only [matFinProd, Matrix.one_apply, Prod.mk.injEq]
          by_cases hj : j₁ = j₂ <;> simp [hj]
      | succ k ih =>
          intro F j₁ j₂ x₁ x₂
          simp only [matFinProd, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single j₁]
          · simp only [↓reduceIte]
            by_cases hj : j₁ = j₂
            · subst hj
              simp only [↓reduceIte]
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [ih (fun g => F g.castSucc) j₁ j₁ z x₂]
              simp
            · simp only [hj, ↓reduceIte]
              refine Finset.sum_eq_zero fun z _ => ?_
              rw [ih (fun g => F g.castSucc) j₁ j₂ z x₂]
              simp [hj]
          · intro j' _ hj'; refine Finset.sum_eq_zero fun z _ => ?_; simp [Ne.symm hj']
          · simp
    have h1 := hblock_prod J (fun g j => unitaryEvol (groupAvgHerm J b g O) (-(j.val : ℝ) / (J : ℝ))) j₁ j₂ x₁ x₂
    change matFinProd J (fun g => Matrix.of fun (p q : Fin D × (Fin (J * b) → d)) =>
        if p.1 = q.1 then unitaryEvol (groupAvgHerm J b g O) (-(p.1.val : ℝ) / (J : ℝ)) p.2 q.2 else 0)
        (j₁, x₁) (j₂, x₂) = _
    rw [h1]
    by_cases hj : j₁ = j₂
    · subst hj; simp only [↓reduceIte]
      have hgp := (grouped_commuting_powers J b hJ hb O).2.2 j₁.val 1 one_ne_zero
      have hsimp : -(((1 : ℝ) / (J : ℝ)) * ((j₁.val : ℝ) / (1 : ℝ))) = -(j₁.val : ℝ) / (J : ℝ) := by ring
      simp_rw [hsimp] at hgp
      rw [hgp]
    · simp [hj]
  -- Match `liftQFT'` unitary norm preservation: `‖φ_c - φ_i_lift‖ = ‖ctrlV_prod (emb φ_prep) - emb (ctrlU_prod φ_prep)‖`
  let liftQFT_c : Matrix ((W × Fin D) × (Fin (J * b) → d)) ((W × Fin D) × (Fin (J * b) → d)) ℂ :=
    Matrix.of fun p q => if p.1.1 = q.1.1 ∧ p.2 = q.2 then (qftMat D)ᴴ p.1.2 q.1.2 else 0
  have hQFT_c_u : liftQFT_c ∈ Matrix.unitaryGroup ((W × Fin D) × (Fin (J * b) → d)) ℂ := by
    have hQFT'_u : (qftMat D)ᴴ ∈ Matrix.unitaryGroup (Fin D) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
      exact (Matrix.mem_unitaryGroup_iff').mp (qftMat_unitary hD_pos)
    have h1 : (qftMat D)ᴴ * ((qftMat D)ᴴ)ᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hQFT'_u
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext ⟨⟨w₁, y₁⟩, x₁⟩ ⟨⟨w₂, y₂⟩, x₂⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, liftQFT_c, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
    by_cases hwx : w₁ = w₂ ∧ x₁ = x₂
    · rcases hwx with ⟨rfl, rfl⟩
      rw [Finset.sum_eq_single w₁]
      · have hinner : ∀ y : Fin D, ∑ z : Fin (J * b) → d,
            (if w₁ = w₁ ∧ x₁ = z then (qftMat D)ᴴ y₁ y else 0) *
            star (if w₁ = w₁ ∧ x₁ = z then (qftMat D)ᴴ y₂ y else 0) =
            (qftMat D)ᴴ y₁ y * star ((qftMat D)ᴴ y₂ y) := by
          intro y; rw [Finset.sum_eq_single x₁]
          · simp
          · intro z _ hz; simp [Ne.symm hz]
          · simp
        trans ∑ y : Fin D, (qftMat D)ᴴ y₁ y * star ((qftMat D)ᴴ y₂ y)
        · exact Finset.sum_congr rfl fun y _ => hinner y
        · have hy := congrFun₂ h1 y₁ y₂
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hy
      · intro w _ hw; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_; simp [Ne.symm hw]
      · simp
    · have hnot : ¬ ((w₁ = w₂ ∧ y₁ = y₂) ∧ x₁ = x₂) := fun h => hwx ⟨h.1.1, h.2⟩
      simp only [hnot, ↓reduceIte]
      refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun y _ =>
        Finset.sum_eq_zero fun z _ => ?_
      by_cases h1 : w₁ = w ∧ x₁ = z
      · have h2 : ¬ (w₂ = w ∧ x₂ = z) := fun h => hwx ⟨h1.1.trans h.1.symm, h1.2.trans h.2.symm⟩
        simp [h1, h2]
      · simp [h1]
  -- Define the pre-QFT vectors on `(W × Fin D) × (Fin (J*b) → d)`
  let reassoc : EuclideanSpace ℂ (W × (Fin D × (Fin (J * b) → d))) →
      EuclideanSpace ℂ ((W × Fin D) × (Fin (J * b) → d)) :=
    fun v => WithLp.toLp 2 (fun p => v.ofLp (p.1.1, p.1.2, p.2))
  have hreassoc_norm : ∀ v, ‖reassoc v‖ = ‖v‖ := by
    intro v
    have hsq : ‖reassoc v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
        Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rfl
    have h1 := norm_nonneg (reassoc v)
    have h2 := norm_nonneg v
    nlinarith only [hsq, h1, h2]
  let diff_pre : EuclideanSpace ℂ (W × (Fin D × (Fin (J * b) → d))) :=
    Matrix.toEuclideanCLM (𝕜 := ℂ) (matFinProd J ctrlV)
      (WithLp.toLp 2 (fun p : W × (Fin D × (Fin (J * b) → d)) => if p.1 = 0 then φ_prep.ofLp p.2 else 0)) -
    WithLp.toLp 2 (fun p : W × (Fin D × (Fin (J * b) → d)) =>
      if p.1 = 0 then (Matrix.toEuclideanCLM (𝕜 := ℂ) (matFinProd J ctrlU) φ_prep).ofLp p.2 else 0)
  -- Show `φ_c - φ_i_lift = toEuclideanCLM liftQFT_c (reassoc diff_pre)`
  have hctrl_reassoc : ∀ (t : ℕ)
      (F : Fin t → Matrix ((W × Fin D) × (Fin (J * b) → d)) ((W × Fin D) × (Fin (J * b) → d)) ℂ)
      (G : Fin t → Matrix (W × (Fin D × (Fin (J * b) → d))) (W × (Fin D × (Fin (J * b) → d))) ℂ),
      (∀ i p q, F i ((p.1, p.2.1), p.2.2) ((q.1, q.2.1), q.2.2) = G i p q) →
      ∀ p q, matFinProd t F ((p.1, p.2.1), p.2.2) ((q.1, q.2.1), q.2.2) = matFinProd t G p q := by
    intro t
    induction t with
    | zero =>
        intro F G _ p q
        rcases p with ⟨w₁, y₁, x₁⟩; rcases q with ⟨w₂, y₂, x₂⟩
        simp only [matFinProd, Matrix.one_apply, Prod.mk.injEq]
        by_cases h1 : w₁ = w₂ <;> by_cases h2 : y₁ = y₂ <;> by_cases h3 : x₁ = x₂ <;>
          simp [h1, h2, h3]
    | succ k ih =>
        intro F G hFG p q
        simp only [matFinProd, Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun y _ =>
          Finset.sum_congr rfl fun x _ => ?_
        rw [hFG (Fin.last k) p (w, y, x), ih (fun i => F i.castSucc) (fun i => G i.castSucc)
          (fun i => hFG i.castSucc) (w, y, x) q]
  have hQFT_eq :
      let φ_in_c : EuclideanSpace ℂ ((W × Fin D) × (Fin (J * b) → d)) :=
        WithLp.toLp 2 (fun p => if p.1 = (0, 0) then ψ.ofLp p.2 else 0)
      let φ_in_i : EuclideanSpace ℂ ((Unit × Fin D) × (Fin (J * b) → d)) :=
        WithLp.toLp 2 (fun p => if p.1 = ((), 0) then ψ.ofLp p.2 else 0)
      let φ_c := Matrix.toEuclideanCLM (𝕜 := ℂ) V_comp φ_in_c
      let φ_i := Matrix.toEuclideanCLM (𝕜 := ℂ) V_id φ_in_i
      let φ_i_lift : EuclideanSpace ℂ ((W × Fin D) × (Fin (J * b) → d)) :=
        WithLp.toLp 2 (fun p => if p.1.1 = 0 then φ_i.ofLp (((), p.1.2), p.2) else 0)
      φ_c - φ_i_lift = Matrix.toEuclideanCLM (𝕜 := ℂ) liftQFT_c (reassoc diff_pre) := by
    intro φ_in_c φ_in_i φ_c φ_i φ_i_lift
    -- Verify entrywise equality on `((w, y), x)`
    have hP_c : ∀ p : (W × Fin D) × (Fin (J * b) → d),
        ((Matrix.of fun (p q : (W × Fin D) × (Fin (J * b) → d)) =>
            if p.1.1 = q.1.1 ∧ p.2 = q.2 then P p.1.2 q.1.2 else 0) *ᵥ φ_in_c.ofLp) p =
          if p.1.1 = 0 then φ_prep.ofLp (p.1.2, p.2) else 0 := by
      intro ⟨⟨w, y⟩, x⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, φ_in_c, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (0 : W)]
      · rw [Finset.sum_eq_single (0 : Fin D)]
        · rw [Finset.sum_eq_single x]
          · by_cases hw : w = 0 <;> simp [hw, φ_prep]
          · intro z _ hz; simp [Ne.symm hz]
          · simp
        · intro j _ hj; refine Finset.sum_eq_zero fun z _ => ?_; simp [Prod.ext_iff, hj]
        · simp
      · intro w' _ hw'
        refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun z _ => ?_
        simp [Prod.ext_iff, hw']
      · simp
    have hP_i : ∀ p : (Unit × Fin D) × (Fin (J * b) → d),
        ((Matrix.of fun (p q : (Unit × Fin D) × (Fin (J * b) → d)) =>
            if p.2 = q.2 then P p.1.2 q.1.2 else 0) *ᵥ φ_in_i.ofLp) p =
          φ_prep.ofLp (p.1.2, p.2) := by
      intro ⟨⟨u, y⟩, x⟩
      cases u
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, φ_in_i, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single ()]
      · rw [Finset.sum_eq_single (0 : Fin D)]
        · rw [Finset.sum_eq_single x]
          · simp [φ_prep]
          · intro z _ hz; simp [Ne.symm hz]
          · simp
        · intro j _ hj; refine Finset.sum_eq_zero fun z _ => ?_; simp [Prod.ext_iff, hj]
        · simp
      · intro u _ hu; cases u; exact (hu rfl).elim
      · simp
    have hreassoc_sub : reassoc diff_pre =
        reassoc (Matrix.toEuclideanCLM (𝕜 := ℂ) (matFinProd J ctrlV)
          (WithLp.toLp 2 (fun p : W × (Fin D × (Fin (J * b) → d)) => if p.1 = 0 then φ_prep.ofLp p.2 else 0))) -
        reassoc (WithLp.toLp 2 (fun p : W × (Fin D × (Fin (J * b) → d)) =>
          if p.1 = 0 then (Matrix.toEuclideanCLM (𝕜 := ℂ) (matFinProd J ctrlU) φ_prep).ofLp p.2 else 0)) := rfl
    rw [hreassoc_sub, map_sub]
    ext ⟨⟨w, y⟩, x⟩
    simp only [PiLp.sub_apply, Matrix.ofLp_toEuclideanCLM, φ_c, φ_i_lift, φ_i, reassoc]
    congr 1
    · -- Compiled branch: `V_comp *ᵥ φ_in_c = liftQFT_c *ᵥ (matFinProd J ctrlV *ᵥ emb φ_prep)`
      change ((liftQFT_c * matFinProd J (fun g => Matrix.of fun (p q : (W × Fin D) × (Fin (J * b) → d)) =>
          if p.1.2 = q.1.2 then cleanSimUnitary (groupBlockEnc J b hb g U_O) (-(p.1.2.val : ℝ) / (J : ℝ)) r_sim m_sim (p.1.1, p.2) (q.1.1, q.2) else 0) *
        (Matrix.of fun (p q : (W × Fin D) × (Fin (J * b) → d)) =>
          if p.1.1 = q.1.1 ∧ p.2 = q.2 then P p.1.2 q.1.2 else 0)) *ᵥ φ_in_c.ofLp) ((w, y), x) = _
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hP_c_fun :
          (Matrix.of fun (p q : (W × Fin D) × (Fin (J * b) → d)) =>
              if p.1.1 = q.1.1 ∧ p.2 = q.2 then P p.1.2 q.1.2 else 0) *ᵥ φ_in_c.ofLp =
          fun p => if p.1.1 = 0 then φ_prep.ofLp (p.1.2, p.2) else 0 := funext hP_c
      rw [hP_c_fun]
      refine congrFun (congrArg (liftQFT_c *ᵥ ·) ?_) ((w, y), x)
      funext ⟨⟨w', y'⟩, x'⟩
      simp only [Matrix.mulVec, dotProduct]
      refine Fintype.sum_equiv (Equiv.prodAssoc W (Fin D) (Fin (J * b) → d)) _ _ fun ⟨⟨w'', y''⟩, x''⟩ => ?_
      rw [hctrl_reassoc J _ ctrlV (fun _ _ _ => rfl) (w', y', x') (w'', y'', x'')]
      rfl
    · -- Ideal branch: `φ_i_lift = liftQFT_c *ᵥ (emb (matFinProd J ctrlU *ᵥ φ_prep))`
      have hQ_rhs :
          (liftQFT_c *ᵥ fun p : (W × Fin D) × (Fin (J * b) → d) =>
            if p.1.1 = 0 then (matFinProd J ctrlU *ᵥ φ_prep.ofLp) (p.1.2, p.2) else 0) ((w, y), x) =
          if w = 0 then
            ∑ j : Fin D, (qftMat D)ᴴ y j * (matFinProd J ctrlU *ᵥ φ_prep.ofLp) (j, x)
          else 0 := by
        simp only [Matrix.mulVec, dotProduct, liftQFT_c, Matrix.of_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single (0 : W)]
        · by_cases hw : w = 0
          · simp only [hw, ↓reduceIte, true_and]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_eq_single x]
            · simp
            · intro z _ hz; simp [Ne.symm hz]
            · simp
          · simp [hw]
        · intro w' _ hw'; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_; simp [hw']
        · simp
      change (if w = 0 then _ else 0) =
        (liftQFT_c *ᵥ fun p : (W × Fin D) × (Fin (J * b) → d) =>
          if p.1.1 = 0 then (matFinProd J ctrlU *ᵥ φ_prep.ofLp) (p.1.2, p.2) else 0) ((w, y), x)
      rw [hQ_rhs]
      by_cases hw : w = 0
      · simp only [hw, ↓reduceIte]
        change (((Matrix.of fun (p q : (Unit × Fin D) × (Fin (J * b) → d)) =>
            if p.2 = q.2 then (qftMat D)ᴴ p.1.2 q.1.2 else 0) *
          (Matrix.of fun (p q : (Unit × Fin D) × (Fin (J * b) → d)) =>
            if p.1.2 = q.1.2 then unitaryEvol (copyAvgHerm (J * b) O) (-(p.1.2.val : ℝ)) p.2 q.2 else 0) *
          (Matrix.of fun (p q : (Unit × Fin D) × (Fin (J * b) → d)) =>
            if p.2 = q.2 then P p.1.2 q.1.2 else 0)) *ᵥ φ_in_i.ofLp) (((), y), x) = _
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        have hP_i_fun :
            (Matrix.of fun (p q : (Unit × Fin D) × (Fin (J * b) → d)) =>
                if p.2 = q.2 then P p.1.2 q.1.2 else 0) *ᵥ φ_in_i.ofLp =
            fun p => φ_prep.ofLp (p.1.2, p.2) := funext hP_i
        rw [hP_i_fun]
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single ()]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single x]
          · simp only [↓reduceIte]
            congr 1
            rw [Finset.sum_eq_single ()]
            · refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun z' _ => ?_
              rw [hctrlU_prod j j' x z']
            · intro u _ hu; cases u; exact (hu rfl).elim
            · simp
          · intro z _ hz; simp [Ne.symm hz]
          · simp
        · intro u _ hu; cases u; exact (hu rfl).elim
        · simp
      · simp [hw]
  dsimp only
  rw [hQFT_eq, unitary_mulVec_norm hQFT_c_u, hreassoc_norm]
  exact hprod_err

/-- Concrete resource accounting for Lemma H.1 (`lem:projective-phase`, `eq:grouped-cost`,
    `app_general_circuits.tex` L101–116):
    compiled Clifford+T gate count (parameterized by `SolovayKitaevSpec`) and auxiliary qubit count. -/
structure ProjectivePhaseResources where
  /-- Number of elementary (2-qubit / controlled-swap / table) gates before Clifford+T synthesis. -/
  elementaryGates : ℕ
  /-- Target Clifford+T synthesis bit precision `p_sk` per elementary gate. -/
  synthPrec : ℕ
  /-- Total Clifford+T gates after compiling all elementary gates via `sk.gateCount 2 p_sk`. -/
  cliffordTGates : ℕ
  /-- Total auxiliary qubits (`O(S + log(M / ε))`). -/
  auxQubits : ℕ

/-- Concrete resource counts for the compiled projective-phase circuit (`lem:projective-phase`):
    elementary 2-qubit / controlled-swap / table gates, Solovay-Kitaev synthesis precision `p_sk`
    guaranteeing total synthesis error `≤ 1 / (4 X)` (matching the `1 / (4 X)` clean-simulation
    error budget for combined compilation error `≤ 1 / (2 X)`), total Clifford+T gates, and total
    auxiliary qubits. -/
noncomputable def projectivePhaseResources (n M kExp xExp a S bAcc : ℕ)
    (sk : SolovayKitaevSpec) : ProjectivePhaseResources :=
  let K : ℕ := 2 ^ kExp
  let X : ℕ := 2 ^ xExp
  let b : ℕ := 2 ^ (kExp / 2)
  let J : ℕ := 2 ^ (kExp - kExp / 2)
  let c : ℕ := 1 + xExp
  let m : ℕ := 2 ^ Nat.clog 2 ⌈64 * Real.sqrt (K : ℝ)⌉₊
  let D : ℕ := 2 ^ Nat.clog 2 (c * m)
  let r_sim : ℕ := max 1 ⌈2 * (D : ℝ) / (J : ℝ)⌉₊
  let ξ_step : ℝ := 1 / (4 * (J : ℝ) * (X : ℝ))
  let m_sim : ℕ := ⌈2 * Real.logb 2 (4 * (r_sim : ℝ) / ξ_step)⌉₊
  let elemGates : ℕ :=
    2 * (J * r_sim * (3 * m_sim * (b * n + M * S + a + counterBits m_sim + 1) + 20 * (m_sim + 2)) +
      D * (Nat.clog 2 D + 1)) + M * D * (bAcc + 1)
  let p_sk : ℕ := max 1 (Nat.clog 2 (4 * (elemGates + 1) * X))
  { elementaryGates := elemGates
    synthPrec := p_sk
    cliffordTGates := elemGates * sk.gateCount 2 p_sk
    auxQubits := a + (kExp / 2) + counterBits m_sim + Nat.clog 2 (m_sim + 2) + 1 +
      Nat.clog 2 D + bAcc + 1 }

private lemma clog2_eq_zero_of_le_one {k : ℕ} (hk : k ≤ 1) : Nat.clog 2 k = 0 :=
  Nat.eq_zero_of_le_zero ((Nat.clog_le_iff_le_pow one_lt_two).mpr (by simpa using hk))

private lemma paperLog_le_self {A : ℝ} (hA : 2 ≤ A) : paperLog A ≤ A := by
  rw [paperLog_eq_logb hA]
  refine (Real.logb_le_iff_le_rpow one_lt_two (by linarith)).mpr ?_
  have hpow : (2 : ℝ) ^ A = Real.exp (A * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  rw [hpow]
  have hlog_le : Real.log A ≤ A * Real.log 2 := by
    have hA_pos : 0 < A := by linarith
    have h1' : Real.log (A / 2) ≤ A / 2 - 1 := Real.log_le_sub_one_of_pos (by linarith)
    rw [Real.log_div hA_pos.ne' (by norm_num)] at h1'
    have hlt1 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hgt_half : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    nlinarith only [hA, h1', hlt1, hgt_half]
  calc A = Real.exp (Real.log A) := (Real.exp_log (by linarith)).symm
    _ ≤ Real.exp (A * Real.log 2) := Real.exp_le_exp.mpr hlog_le

private lemma clog2_le_logb_add_one (N : ℕ) (hN : 1 ≤ N) :
    (Nat.clog 2 N : ℝ) ≤ Real.logb 2 (N : ℝ) + 1 := by
  by_cases h1 : N ≤ 1
  · have h0 : Nat.clog 2 N = 0 := clog2_eq_zero_of_le_one h1
    rw [h0, Nat.cast_zero]
    have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith [Real.logb_nonneg one_lt_two hNR]
  · have hge2 : 2 ≤ N := by omega
    have hcl_pos : 1 ≤ Nat.clog 2 N := by
      have h0 : 0 < Nat.clog 2 N := (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr (by omega)
      omega
    have hprev : 2 ^ (Nat.clog 2 N - 1) < N := (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (by omega)
    have hprevR : ((2 : ℝ) ^ (Nat.clog 2 N - 1)) < (N : ℝ) := by exact_mod_cast hprev
    have hlog_gt : ((Nat.clog 2 N - 1 : ℕ) : ℝ) < Real.logb 2 (N : ℝ) := by
      have := Real.logb_lt_logb one_lt_two (by positivity) hprevR
      rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at this
    rw [Nat.cast_sub hcl_pos, Nat.cast_one] at hlog_gt
    linarith only [hlog_gt]

private lemma clog2_succ_le_self (t : ℕ) : Nat.clog 2 (t + 1) ≤ t := by
  refine Nat.clog_le_of_le_pow ?_
  induction t with
  | zero => norm_num
  | succ k ih => rw [pow_succ]; omega

private lemma projective_phase_size_estimates {kExp xExp : ℕ}
    (hkExp : 1 ≤ kExp) (hxExp : 1 ≤ xExp) :
    let K : ℕ := 2 ^ kExp
    let X : ℕ := 2 ^ xExp
    let b : ℕ := 2 ^ (kExp / 2)
    let J : ℕ := 2 ^ (kExp - kExp / 2)
    let c : ℕ := 1 + xExp
    let m : ℕ := 2 ^ Nat.clog 2 ⌈64 * Real.sqrt (K : ℝ)⌉₊
    let D : ℕ := 2 ^ Nat.clog 2 (c * m)
    let r_sim : ℕ := max 1 ⌈2 * (D : ℝ) / (J : ℝ)⌉₊
    let ξ_step : ℝ := 1 / (4 * (J : ℝ) * (X : ℝ))
    let m_sim : ℕ := ⌈2 * Real.logb 2 (4 * (r_sim : ℝ) / ξ_step)⌉₊
    J * b = K ∧
    (J : ℝ) ≤ 2 * Real.sqrt (K : ℝ) ∧
    (D : ℝ) ≤ 260 * (c : ℝ) * Real.sqrt (K : ℝ) ∧
    (r_sim : ℝ) ≤ 521 * (c : ℝ) ∧
    Nat.clog 2 D ≤ 9 + xExp + kExp ∧
    (m_sim : ℝ) ≤ 31 + 2 * (kExp : ℝ) + 4 * (xExp : ℝ) := by
  intro K X b J c m D r_sim ξ_step m_sim
  have hJb : J * b = K := by
    dsimp only [J, b, K]
    rw [← pow_add, Nat.sub_add_cancel (Nat.div_le_self kExp 2)]
  have hJ_pos : 0 < J := pow_pos (by norm_num) _
  have hm_pos : 0 < m := pow_pos (by norm_num) _
  have hc_pos : 0 < c := by omega
  have hK_ge2 : 2 ≤ K := by
    have : 2 ^ 1 ≤ 2 ^ kExp := Nat.pow_le_pow_right (by norm_num) hkExp
    simpa [K] using this
  have hX_ge2 : 2 ≤ X := by
    have : 2 ^ 1 ≤ 2 ^ xExp := Nat.pow_le_pow_right (by norm_num) hxExp
    simpa [X] using this
  have hm_geK : 64 * Real.sqrt (K : ℝ) ≤ (m : ℝ) := by
    have h1 : ⌈64 * Real.sqrt (K : ℝ)⌉₊ ≤ m := Nat.le_pow_clog (by norm_num) _
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hsqrtK_ge1 : (1 : ℝ) ≤ Real.sqrt (K : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ K by omega))
  have hX_ge2R : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX_ge2
  have hr1_nat : 1 ≤ r_sim := le_max_left _ _
  have hr1 : (1 : ℝ) ≤ (r_sim : ℝ) := by exact_mod_cast hr1_nat
  have hsqrt_le_J : Real.sqrt (K : ℝ) ≤ (J : ℝ) := by
    have h2 : K ≤ J * J := by
      dsimp only [J, K]; rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2R : (K : ℝ) ≤ (J : ℝ) ^ 2 := by rw [sq]; exact_mod_cast h2
    calc Real.sqrt (K : ℝ) ≤ Real.sqrt ((J : ℝ) ^ 2) := Real.sqrt_le_sqrt h2R
      _ = (J : ℝ) := Real.sqrt_sq (Nat.cast_nonneg J)
  have hJ_le_2sqrt : (J : ℝ) ≤ 2 * Real.sqrt (K : ℝ) := by
    have h2 : J * J ≤ 2 * K := by
      dsimp only [J, K]; rw [← pow_add, ← pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2R : (J : ℝ) ^ 2 ≤ 4 * (K : ℝ) := by
      have : ((J * J : ℕ) : ℝ) ≤ ((2 * K : ℕ) : ℝ) := by exact_mod_cast h2
      push_cast at this; rw [sq]; linarith
    have hsq : (2 * Real.sqrt (K : ℝ)) ^ 2 = 4 * (K : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hK_pos.le]; ring
    have hJ0 : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
    have hsq0 : (0 : ℝ) ≤ Real.sqrt (K : ℝ) := Real.sqrt_nonneg (K : ℝ)
    nlinarith only [h2R, hsq, hJ0, hsq0]
  have hm_le : (m : ℝ) ≤ 130 * Real.sqrt (K : ℝ) := by
    have hlt : m ≤ 2 * ⌈64 * Real.sqrt (K : ℝ)⌉₊ := by
      dsimp only [m]
      by_cases h1 : ⌈64 * Real.sqrt (K : ℝ)⌉₊ ≤ 1
      · have hle : Nat.clog 2 ⌈64 * Real.sqrt (K : ℝ)⌉₊ = 0 := clog2_eq_zero_of_le_one h1
        have hpos : 1 ≤ ⌈64 * Real.sqrt (K : ℝ)⌉₊ := by
          have : (0 : ℝ) < 64 * Real.sqrt (K : ℝ) := by positivity
          exact Nat.ceil_pos.mpr this
        rw [hle]; omega
      · have hge2 : 2 ≤ ⌈64 * Real.sqrt (K : ℝ)⌉₊ := by omega
        have hcl_pos : 1 ≤ Nat.clog 2 ⌈64 * Real.sqrt (K : ℝ)⌉₊ := by
          have h0 : 0 < Nat.clog 2 ⌈64 * Real.sqrt (K : ℝ)⌉₊ :=
            (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr (by omega)
          omega
        have hprev : 2 ^ (Nat.clog 2 ⌈64 * Real.sqrt (K : ℝ)⌉₊ - 1) < ⌈64 * Real.sqrt (K : ℝ)⌉₊ :=
          (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (by omega)
        have hpow : 2 ^ Nat.clog 2 ⌈64 * Real.sqrt (K : ℝ)⌉₊ =
            2 * 2 ^ (Nat.clog 2 ⌈64 * Real.sqrt (K : ℝ)⌉₊ - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hcl_pos]
        omega
    have hceil_lt : (⌈64 * Real.sqrt (K : ℝ)⌉₊ : ℝ) < 64 * Real.sqrt (K : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hltR : (m : ℝ) ≤ 2 * (⌈64 * Real.sqrt (K : ℝ)⌉₊ : ℝ) := by exact_mod_cast hlt
    linarith
  have hD_le : (D : ℝ) ≤ 260 * (c : ℝ) * Real.sqrt (K : ℝ) := by
    have hcm_ge2 : 2 ≤ c * m := by
      have hm2 : 2 ≤ m := by
        have : (2 : ℝ) ≤ (m : ℝ) := by linarith [hm_geK, hsqrtK_ge1]
        exact_mod_cast this
      nlinarith
    have hcl_pos : 1 ≤ Nat.clog 2 (c * m) := by
      have h0 : 0 < Nat.clog 2 (c * m) := (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr (by omega)
      omega
    have hprev : 2 ^ (Nat.clog 2 (c * m) - 1) < c * m :=
      (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (by omega)
    have hD_lt : D ≤ 2 * (c * m) := by
      dsimp only [D]
      have hpow : 2 ^ Nat.clog 2 (c * m) = 2 * 2 ^ (Nat.clog 2 (c * m) - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hcl_pos]
      omega
    have hD_ltR : (D : ℝ) ≤ 2 * (c : ℝ) * (m : ℝ) := by
      have : (D : ℝ) ≤ ((2 * (c * m) : ℕ) : ℝ) := by exact_mod_cast hD_lt
      push_cast at this; linarith
    have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
    nlinarith only [hD_ltR, hm_le, hc0]
  have hr_le : (r_sim : ℝ) ≤ 521 * (c : ℝ) := by
    have hdiv : (D : ℝ) / (J : ℝ) ≤ 260 * (c : ℝ) := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hJ_pos)]
      have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
      calc (D : ℝ) ≤ 260 * (c : ℝ) * Real.sqrt (K : ℝ) := hD_le
        _ ≤ 260 * (c : ℝ) * (J : ℝ) := by nlinarith only [hsqrt_le_J, hc0]
    have hceil_lt : (⌈2 * (D : ℝ) / (J : ℝ)⌉₊ : ℝ) < 2 * (D : ℝ) / (J : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_pos
    have h2div : 2 * (D : ℝ) / (J : ℝ) = 2 * ((D : ℝ) / (J : ℝ)) := by ring
    have hmax : (r_sim : ℝ) = max 1 (⌈2 * (D : ℝ) / (J : ℝ)⌉₊ : ℝ) := by
      dsimp only [r_sim]; push_cast; rfl
    rw [hmax]
    exact max_le (by linarith) (by linarith)
  have h1x_le_X : c ≤ X := by
    have hpow_ge : ∀ t : ℕ, 1 ≤ t → 1 + t ≤ 2 ^ t := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => norm_num
      | succ k hk ih => rw [pow_succ]; omega
    exact hpow_ge xExp hxExp
  have hD_clog_le : Nat.clog 2 D ≤ 9 + xExp + kExp := by
    have hD_nat : D ≤ 2 ^ (9 + xExp + kExp) := by
      have hsqrtK_le_K : Real.sqrt (K : ℝ) ≤ (K : ℝ) := by
        have hsq := Real.sq_sqrt hK_pos.le
        nlinarith only [hsq, hsqrtK_ge1]
      have hD_R : (D : ℝ) ≤ ((2 ^ (9 + xExp + kExp) : ℕ) : ℝ) := by
        have h1 : (c : ℝ) ≤ (X : ℝ) := by exact_mod_cast h1x_le_X
        have h2 : (D : ℝ) ≤ 260 * (X : ℝ) * (K : ℝ) := by
          calc (D : ℝ) ≤ 260 * (c : ℝ) * Real.sqrt (K : ℝ) := hD_le
            _ ≤ 260 * (X : ℝ) * (K : ℝ) := by
                have hcx : 260 * (c : ℝ) ≤ 260 * (X : ℝ) := by linarith
                exact mul_le_mul hcx hsqrtK_le_K (Real.sqrt_nonneg _) (by positivity)
        have h3 : ((2 ^ (9 + xExp + kExp) : ℕ) : ℝ) = 512 * (X : ℝ) * (K : ℝ) := by
          dsimp only [X, K]; rw [pow_add, pow_add]; push_cast; norm_num
        have hXK : (0 : ℝ) ≤ (X : ℝ) * (K : ℝ) := by positivity
        linarith
      exact_mod_cast hD_R
    exact Nat.clog_le_of_le_pow hD_nat
  have hm_sim_le_kx : (m_sim : ℝ) ≤ 31 + 2 * (kExp : ℝ) + 4 * (xExp : ℝ) := by
    have hrew : 4 * (r_sim : ℝ) / ξ_step = 16 * (r_sim : ℝ) * (J : ℝ) * (X : ℝ) := by
      dsimp only [ξ_step]
      field_simp [Nat.cast_ne_zero.mpr hJ_pos.ne', Nat.cast_ne_zero.mpr (by omega : X ≠ 0)]
      ring
    have hprod_le : 4 * (r_sim : ℝ) / ξ_step ≤ (2 : ℝ) ^ (15 + kExp + 2 * xExp) := by
      rw [hrew]
      have hcX : (c : ℝ) ≤ (X : ℝ) := by exact_mod_cast h1x_le_X
      have hrX : (r_sim : ℝ) ≤ 521 * (X : ℝ) := by linarith [hr_le]
      have hJK : (J : ℝ) ≤ 2 * (K : ℝ) := by
        have hsq := Real.sq_sqrt hK_pos.le
        have : Real.sqrt (K : ℝ) ≤ (K : ℝ) := by nlinarith only [hsq, hsqrtK_ge1]
        linarith [hJ_le_2sqrt]
      have hpow_eq : (2 : ℝ) ^ (15 + kExp + 2 * xExp) = 32768 * (K : ℝ) * (X : ℝ) ^ 2 := by
        dsimp only [K, X]
        rw [pow_add, pow_add, mul_comm 2 xExp, pow_mul]
        push_cast; norm_num
      rw [hpow_eq]
      have h1 : 16 * (r_sim : ℝ) * (J : ℝ) ≤ 16 * (521 * (X : ℝ)) * (2 * (K : ℝ)) :=
        mul_le_mul (by linarith) hJK (Nat.cast_nonneg J) (by positivity)
      have h2 : 16 * (r_sim : ℝ) * (J : ℝ) * (X : ℝ) ≤ 16 * (521 * (X : ℝ)) * (2 * (K : ℝ)) * (X : ℝ) :=
        mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg X)
      have hKX2 : (0 : ℝ) ≤ (K : ℝ) * (X : ℝ) ^ 2 := by positivity
      linarith
    have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ_pos
    have hge1 : (1 : ℝ) ≤ 4 * (r_sim : ℝ) / ξ_step := by
      rw [hrew]
      have h12 : (1 : ℝ) ≤ (r_sim : ℝ) * (J : ℝ) := one_le_mul_of_one_le_of_one_le hr1 hJ1
      have h123 : (1 : ℝ) ≤ (r_sim : ℝ) * (J : ℝ) * (X : ℝ) :=
        one_le_mul_of_one_le_of_one_le h12 (by linarith)
      have h16 : 16 * (r_sim : ℝ) * (J : ℝ) * (X : ℝ) = 16 * ((r_sim : ℝ) * (J : ℝ) * (X : ℝ)) := by ring
      linarith
    have hlog_le : Real.logb 2 (4 * (r_sim : ℝ) / ξ_step) ≤ (15 + kExp + 2 * xExp : ℕ) := by
      calc Real.logb 2 (4 * (r_sim : ℝ) / ξ_step)
          ≤ Real.logb 2 ((2 : ℝ) ^ (15 + kExp + 2 * xExp)) :=
            Real.logb_le_logb_of_le one_lt_two (by linarith) hprod_le
        _ = ((15 + kExp + 2 * xExp : ℕ) : ℝ) := by
            rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
    have hlog_nn : 0 ≤ 2 * Real.logb 2 (4 * (r_sim : ℝ) / ξ_step) := by
      have := Real.logb_nonneg one_lt_two hge1
      linarith
    have hceil_lt : (m_sim : ℝ) < 2 * Real.logb 2 (4 * (r_sim : ℝ) / ξ_step) + 1 :=
      Nat.ceil_lt_add_one hlog_nn
    push_cast at hlog_le
    linarith
  exact ⟨hJb, hJ_le_2sqrt, hD_le, hr_le, hD_clog_le, hm_sim_le_kx⟩

private lemma projective_phase_gate_bound
    {n M kExp xExp a S bAcc cAcc D r_sim m_sim : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hkExp : 1 ≤ kExp) (hxExp : 1 ≤ xExp)
    (haS : a ≤ S) (hS : 1 ≤ S) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hbAcc : bAcc ≤ cAcc * xExp)
    (hJb : 2 ^ (kExp - kExp / 2) * 2 ^ (kExp / 2) = 2 ^ kExp)
    (hJ_le_2sqrt : ((2 ^ (kExp - kExp / 2) : ℕ) : ℝ) ≤ 2 * Real.sqrt ((2 ^ kExp : ℕ) : ℝ))
    (hD_le : (D : ℝ) ≤ 260 * ((1 + xExp : ℕ) : ℝ) * Real.sqrt ((2 ^ kExp : ℕ) : ℝ))
    (hr_le : (r_sim : ℝ) ≤ 521 * ((1 + xExp : ℕ) : ℝ))
    (hD_clog_le : Nat.clog 2 D ≤ 9 + xExp + kExp)
    (hm_sim_le_kx : (m_sim : ℝ) ≤ 31 + 2 * (kExp : ℝ) + 4 * (xExp : ℝ))
    (sk : SolovayKitaevSpec) :
    let K : ℕ := 2 ^ kExp
    let X : ℕ := 2 ^ xExp
    let b : ℕ := 2 ^ (kExp / 2)
    let J : ℕ := 2 ^ (kExp - kExp / 2)
    let elemGates : ℕ :=
      2 * (J * r_sim * (3 * m_sim * (b * n + M * S + a + counterBits m_sim + 1) + 20 * (m_sim + 2)) +
        D * (Nat.clog 2 D + 1)) + M * D * (bAcc + 1)
    let p_sk : ℕ := max 1 (Nat.clog 2 (4 * (elemGates + 1) * X))
    ((elemGates * sk.gateCount 2 p_sk : ℕ) : ℝ) ≤
      sk.constC * (4 : ℝ) ^ sk.polyDeg * (22000000 * ((cAcc + 1 : ℕ) : ℝ)) *
        (((35 + cAcc : ℕ) : ℝ) ^ sk.polyDeg) *
        ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) *
        (paperLog (max 2 ((M : ℝ) * (K : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) * (X : ℝ) / ε))) ^
          (sk.polyDeg + 3) := by
  intro K X b J elemGates p_sk
  have hK_ge2 : 2 ≤ K := by
    have : 2 ^ 1 ≤ 2 ^ kExp := Nat.pow_le_pow_right (by norm_num) hkExp
    simpa [K] using this
  have hX_ge2 : 2 ≤ X := by
    have : 2 ^ 1 ≤ 2 ^ xExp := Nat.pow_le_pow_right (by norm_num) hxExp
    simpa [X] using this
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hsqrtK_ge1 : (1 : ℝ) ≤ Real.sqrt (K : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ K by omega))
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hS_ge1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hX_ge2R : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX_ge2
  have hK_ge2R : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge2
  set A_big : ℝ := max 2 ((M : ℝ) * (K : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) * (X : ℝ) / ε)
  set L_big : ℝ := paperLog A_big
  have hA_ge2 : (2 : ℝ) ≤ A_big := le_max_left _ _
  have hL_ge1 : 1 ≤ L_big := paperLog_ge_one _
  have hL_eq : L_big = Real.logb 2 A_big := paperLog_eq_logb hA_ge2
  have hL_le_A : L_big ≤ A_big := paperLog_le_self hA_ge2
  have harg_ge_X : (X : ℝ) ≤ A_big := by
    refine le_trans ?_ (le_max_right _ _)
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have h12 : 1 ≤ (M : ℝ) * (K : ℝ) := one_le_mul_of_one_le_of_one_le hM_ge1 (by linarith only [hK_ge2R])
    have h34 : 1 ≤ ((n + 1 : ℕ) : ℝ) * (S : ℝ) := one_le_mul_of_one_le_of_one_le hn1 hS_ge1
    have h1234 : 1 ≤ (M : ℝ) * (K : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) := by
      have hmul := one_le_mul_of_one_le_of_one_le h12 h34
      have hrew : ((M : ℝ) * (K : ℝ)) * (((n + 1 : ℕ) : ℝ) * (S : ℝ)) =
          (M : ℝ) * (K : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) := by ring
      linarith only [hmul, hrew]
    have hfac : (1 : ℝ) ≤ (M : ℝ) * (K : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε :=
      (one_le_div hε0).mpr (by linarith only [h1234, hε1])
    have hmul := mul_le_mul_of_nonneg_right hfac (Nat.cast_nonneg (α := ℝ) X)
    have hrew : (M : ℝ) * (K : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε * (X : ℝ) =
        (M : ℝ) * (K : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) * (X : ℝ) / ε := by ring
    linarith only [hmul, hrew]
  have harg_ge_K : (K : ℝ) ≤ A_big := by
    refine le_trans ?_ (le_max_right _ _)
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have h1 : 1 ≤ (M : ℝ) * ((n + 1 : ℕ) : ℝ) := one_le_mul_of_one_le_of_one_le hM_ge1 hn1
    have h2 : 1 ≤ (S : ℝ) * (X : ℝ) := one_le_mul_of_one_le_of_one_le hS_ge1 (by linarith only [hX_ge2R])
    have h12 : 1 ≤ (M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) * (X : ℝ) := by
      have hmul := one_le_mul_of_one_le_of_one_le h1 h2
      have hrew : ((M : ℝ) * ((n + 1 : ℕ) : ℝ)) * ((S : ℝ) * (X : ℝ)) =
          (M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) * (X : ℝ) := by ring
      linarith only [hmul, hrew]
    have hfac : (1 : ℝ) ≤ (M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) * (X : ℝ) / ε :=
      (one_le_div hε0).mpr (by linarith only [h12, hε1])
    have hmul := mul_le_mul_of_nonneg_left hfac (Nat.cast_nonneg (α := ℝ) K)
    have hrew : (K : ℝ) * ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) * (X : ℝ) / ε) =
        (M : ℝ) * (K : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) * (X : ℝ) / ε := by ring
    linarith only [hmul, hrew]
  have hxExp_le_L : (xExp : ℝ) ≤ L_big := by
    have h1 : (xExp : ℝ) = paperLog (X : ℝ) := by
      rw [paperLog_eq_logb hX_ge2R]; dsimp only [X]; push_cast
      rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
    rw [h1]; exact paperLog_mono (by positivity) harg_ge_X
  have hkExp_le_L : (kExp : ℝ) ≤ L_big := by
    have h1 : (kExp : ℝ) = paperLog (K : ℝ) := by
      rw [paperLog_eq_logb hK_ge2R]; dsimp only [K]; push_cast
      rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
    rw [h1]; exact paperLog_mono (by positivity) harg_ge_K
  have hc_le_2L : ((1 + xExp : ℕ) : ℝ) ≤ 2 * L_big := by push_cast; linarith only [hxExp_le_L, hL_ge1]
  have hm_sim_le_37L : (m_sim : ℝ) ≤ 37 * L_big := by linarith only [hm_sim_le_kx, hxExp_le_L, hkExp_le_L, hL_ge1]
  have hcb_le_37L : (counterBits m_sim : ℝ) ≤ 37 * L_big := by
    have : (counterBits m_sim : ℝ) ≤ (m_sim : ℝ) := by exact_mod_cast clog2_succ_le_self m_sim
    linarith only [this, hm_sim_le_37L]
  set T : ℝ := (K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)
  have hMS_ge1 : (1 : ℝ) ≤ (M : ℝ) * (S : ℝ) := one_le_mul_of_one_le_of_one_le hM_ge1 hS_ge1
  have hsqrt_le_T : Real.sqrt (K : ℝ) ≤ T := by
    have hKn : 0 ≤ (K : ℝ) * (n : ℝ) := by positivity
    have h1 : Real.sqrt (K : ℝ) * 1 ≤ Real.sqrt (K : ℝ) * ((M : ℝ) * (S : ℝ)) :=
      mul_le_mul_of_nonneg_left hMS_ge1 (Real.sqrt_nonneg _)
    dsimp only [T]; linarith only [hKn, h1]
  have hsqrtMS_le_T : Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ) ≤ T := by
    have hKn : 0 ≤ (K : ℝ) * (n : ℝ) := by positivity
    dsimp only [T]; linarith only [hKn]
  have hT_ge1 : 1 ≤ T := le_trans hsqrtK_ge1 hsqrt_le_T
  have helem_le : (elemGates : ℝ) ≤ 22000000 * ((cAcc + 1 : ℕ) : ℝ) * L_big ^ 3 * T := by
    have ha_le_MS : (a : ℝ) ≤ (M : ℝ) * (S : ℝ) := by
      have haS_R : (a : ℝ) ≤ (S : ℝ) := by exact_mod_cast haS
      have hS0 : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
      nlinarith only [haS_R, hM_ge1, hS0]
    have hinner_le :
        3 * (m_sim : ℝ) * ((b : ℝ) * (n : ℝ) + (M : ℝ) * (S : ℝ) + (a : ℝ) + (counterBits m_sim : ℝ) + 1) +
          20 * ((m_sim : ℝ) + 2) ≤
        5220 * L_big ^ 2 * ((b : ℝ) * (n : ℝ) + (M : ℝ) * (S : ℝ)) := by
      have h1 : (a : ℝ) + (counterBits m_sim : ℝ) + 1 ≤ (39 * L_big) * ((M : ℝ) * (S : ℝ)) := by
        have h1' : (counterBits m_sim : ℝ) + 1 ≤ 38 * L_big := by linarith only [hcb_le_37L, hL_ge1]
        nlinarith only [ha_le_MS, h1', hL_ge1, hMS_ge1]
      have h2 : (b : ℝ) * (n : ℝ) + (M : ℝ) * (S : ℝ) + (a : ℝ) + (counterBits m_sim : ℝ) + 1 ≤
          (40 * L_big) * ((b : ℝ) * (n : ℝ) + (M : ℝ) * (S : ℝ)) := by
        have hbn : 0 ≤ (b : ℝ) * (n : ℝ) := by positivity
        nlinarith only [h1, hbn, hL_ge1, hMS_ge1]
      have h3 : 3 * (m_sim : ℝ) * ((b : ℝ) * (n : ℝ) + (M : ℝ) * (S : ℝ) + (a : ℝ) + (counterBits m_sim : ℝ) + 1) ≤
          3 * (37 * L_big) * ((40 * L_big) * ((b : ℝ) * (n : ℝ) + (M : ℝ) * (S : ℝ))) :=
        mul_le_mul (by linarith only [hm_sim_le_37L]) h2 (by positivity) (by positivity)
      have h3' : 3 * (37 * L_big) * ((40 * L_big) * ((b : ℝ) * (n : ℝ) + (M : ℝ) * (S : ℝ))) =
          4440 * L_big ^ 2 * ((b : ℝ) * (n : ℝ) + (M : ℝ) * (S : ℝ)) := by ring
      have h4 : 20 * ((m_sim : ℝ) + 2) ≤ 780 * L_big ^ 2 * ((b : ℝ) * (n : ℝ) + (M : ℝ) * (S : ℝ)) := by
        have h4a : 20 * ((m_sim : ℝ) + 2) ≤ 780 * L_big := by linarith only [hm_sim_le_37L, hL_ge1]
        have hL2 : L_big ≤ L_big ^ 2 := by nlinarith only [hL_ge1]
        have hsum_ge1 : 1 ≤ (b : ℝ) * (n : ℝ) + (M : ℝ) * (S : ℝ) := by
          have hbn : 0 ≤ (b : ℝ) * (n : ℝ) := by positivity
          linarith only [hbn, hMS_ge1]
        have hL20 : 0 ≤ L_big ^ 2 := by positivity
        nlinarith only [h4a, hL2, hsum_ge1, hL20]
      have hsum_eq : 4440 * L_big ^ 2 * ((b : ℝ) * (n : ℝ) + (M : ℝ) * (S : ℝ)) +
          780 * L_big ^ 2 * ((b : ℝ) * (n : ℝ) + (M : ℝ) * (S : ℝ)) =
          5220 * L_big ^ 2 * ((b : ℝ) * (n : ℝ) + (M : ℝ) * (S : ℝ)) := by ring
      linarith only [h3, h3', h4, hsum_eq]
    have hJ_bnMS : (J : ℝ) * ((b : ℝ) * (n : ℝ) + (M : ℝ) * (S : ℝ)) ≤ 2 * T := by
      have hJbR : (J : ℝ) * (b : ℝ) = (K : ℝ) := by exact_mod_cast hJb
      have h1 : (J : ℝ) * ((b : ℝ) * (n : ℝ)) = (K : ℝ) * (n : ℝ) := by rw [← mul_assoc, hJbR]
      have h2 : (J : ℝ) * ((M : ℝ) * (S : ℝ)) ≤ 2 * Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ) := by
        have hMS0 : 0 ≤ (M : ℝ) * (S : ℝ) := by positivity
        have hm := mul_le_mul_of_nonneg_right hJ_le_2sqrt hMS0
        have hr : 2 * Real.sqrt (K : ℝ) * ((M : ℝ) * (S : ℝ)) = 2 * Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ) := by ring
        linarith only [hm, hr]
      have hKn0 : 0 ≤ (K : ℝ) * (n : ℝ) := by positivity
      rw [mul_add, h1]; dsimp only [T]; linarith only [h2, hKn0]
    have hr_2L : (r_sim : ℝ) ≤ 1042 * L_big := by linarith only [hr_le, hc_le_2L]
    have hterm1 :
        2 * ((J : ℝ) * (r_sim : ℝ) *
          (3 * (m_sim : ℝ) * ((b : ℝ) * (n : ℝ) + (M : ℝ) * (S : ℝ) + (a : ℝ) + (counterBits m_sim : ℝ) + 1) +
            20 * ((m_sim : ℝ) + 2))) ≤
        21800000 * L_big ^ 3 * T := by
      have hA : (J : ℝ) * (r_sim : ℝ) *
          (3 * (m_sim : ℝ) * ((b : ℝ) * (n : ℝ) + (M : ℝ) * (S : ℝ) + (a : ℝ) + (counterBits m_sim : ℝ) + 1) +
            20 * ((m_sim : ℝ) + 2)) ≤
          (J : ℝ) * (1042 * L_big) * (5220 * L_big ^ 2 * ((b : ℝ) * (n : ℝ) + (M : ℝ) * (S : ℝ))) := by
        have hJr : (J : ℝ) * (r_sim : ℝ) ≤ (J : ℝ) * (1042 * L_big) :=
          mul_le_mul_of_nonneg_left hr_2L (Nat.cast_nonneg J)
        exact mul_le_mul hJr hinner_le (by positivity) (by positivity)
      have hB : (J : ℝ) * (1042 * L_big) * (5220 * L_big ^ 2 * ((b : ℝ) * (n : ℝ) + (M : ℝ) * (S : ℝ))) =
          5439240 * L_big ^ 3 * ((J : ℝ) * ((b : ℝ) * (n : ℝ) + (M : ℝ) * (S : ℝ))) := by ring
      rw [hB] at hA
      have hC : 5439240 * L_big ^ 3 * ((J : ℝ) * ((b : ℝ) * (n : ℝ) + (M : ℝ) * (S : ℝ))) ≤
          5439240 * L_big ^ 3 * (2 * T) :=
        mul_le_mul_of_nonneg_left hJ_bnMS (by positivity)
      have hC' : 2 * (5439240 * L_big ^ 3 * (2 * T)) = 21756960 * (L_big ^ 3 * T) := by ring
      have hG' : 21800000 * L_big ^ 3 * T = 21800000 * (L_big ^ 3 * T) := by ring
      have hL3T : 0 ≤ L_big ^ 3 * T := by positivity
      linarith only [hA, hC, hC', hG', hL3T]
    have hD_520 : (D : ℝ) ≤ 520 * L_big * Real.sqrt (K : ℝ) := by
      have h1 : 260 * ((1 + xExp : ℕ) : ℝ) ≤ 520 * L_big := by linarith only [hc_le_2L]
      have := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (K : ℝ))
      linarith only [hD_le, this]
    have hterm2 : 2 * ((D : ℝ) * ((Nat.clog 2 D : ℝ) + 1)) ≤ 12480 * L_big ^ 3 * T := by
      have hcl : (Nat.clog 2 D : ℝ) + 1 ≤ 12 * L_big := by
        have h1 : (Nat.clog 2 D : ℝ) ≤ 9 + (xExp : ℝ) + (kExp : ℝ) := by exact_mod_cast hD_clog_le
        linarith only [h1, hxExp_le_L, hkExp_le_L, hL_ge1]
      have hD_T : (D : ℝ) ≤ 520 * L_big * T := by
        have := mul_le_mul_of_nonneg_left hsqrt_le_T (by positivity : (0 : ℝ) ≤ 520 * L_big)
        linarith only [hD_520, this]
      have hmul := mul_le_mul hD_T hcl (by positivity) (by positivity)
      have hmul' : 520 * L_big * T * (12 * L_big) = 6240 * L_big ^ 2 * T := by ring
      have hL23 : L_big ^ 2 ≤ L_big ^ 3 := by nlinarith only [hL_ge1]
      have hL2T : 0 ≤ T := by linarith only [hT_ge1]
      nlinarith only [hmul, hmul', hL23, hL2T]
    have hterm3 : (M : ℝ) * (D : ℝ) * ((bAcc : ℝ) + 1) ≤
        520 * ((cAcc + 1 : ℕ) : ℝ) * L_big ^ 3 * T := by
      have hMD : (M : ℝ) * (D : ℝ) ≤ 520 * L_big * T := by
        have h1 : (M : ℝ) * (D : ℝ) ≤ (M : ℝ) * (520 * L_big * Real.sqrt (K : ℝ)) :=
          mul_le_mul_of_nonneg_left hD_520 (Nat.cast_nonneg M)
        have h2 : (M : ℝ) * Real.sqrt (K : ℝ) ≤ Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ) := by
          have h3 : Real.sqrt (K : ℝ) * (M : ℝ) * 1 ≤ Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ) :=
            mul_le_mul_of_nonneg_left hS_ge1 (by positivity)
          have h4 : (M : ℝ) * Real.sqrt (K : ℝ) = Real.sqrt (K : ℝ) * (M : ℝ) * 1 := by ring
          linarith only [h3, h4]
        have h3 : (M : ℝ) * (520 * L_big * Real.sqrt (K : ℝ)) = 520 * L_big * ((M : ℝ) * Real.sqrt (K : ℝ)) := by ring
        rw [h3] at h1
        have h4 := mul_le_mul_of_nonneg_left (h2.trans hsqrtMS_le_T) (by positivity : (0 : ℝ) ≤ 520 * L_big)
        linarith only [h1, h4]
      have hb1 : (bAcc : ℝ) + 1 ≤ ((cAcc + 1 : ℕ) : ℝ) * L_big := by
        have hb_R : (bAcc : ℝ) ≤ (cAcc : ℝ) * (xExp : ℝ) := by exact_mod_cast hbAcc
        have hcx : (cAcc : ℝ) * (xExp : ℝ) ≤ (cAcc : ℝ) * L_big :=
          mul_le_mul_of_nonneg_left hxExp_le_L (Nat.cast_nonneg cAcc)
        have hdist : ((cAcc + 1 : ℕ) : ℝ) * L_big = (cAcc : ℝ) * L_big + L_big := by push_cast; ring
        linarith only [hb_R, hcx, hL_ge1, hdist]
      have hmul := mul_le_mul hMD hb1 (by positivity) (by positivity)
      have hmul' : 520 * L_big * T * (((cAcc + 1 : ℕ) : ℝ) * L_big) =
          520 * ((cAcc + 1 : ℕ) : ℝ) * L_big ^ 2 * T := by ring
      have hL23 : L_big ^ 2 ≤ L_big ^ 3 := by nlinarith only [hL_ge1]
      have hT0 : 0 ≤ ((cAcc + 1 : ℕ) : ℝ) * T := by positivity
      nlinarith only [hmul, hmul', hL23, hT0]
    have hcAcc_ge1 : (1 : ℝ) ≤ ((cAcc + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos cAcc
    have hcast : (elemGates : ℝ) =
        2 * ((J : ℝ) * (r_sim : ℝ) *
          (3 * (m_sim : ℝ) * ((b : ℝ) * (n : ℝ) + (M : ℝ) * (S : ℝ) + (a : ℝ) + (counterBits m_sim : ℝ) + 1) +
            20 * ((m_sim : ℝ) + 2)) +
          (D : ℝ) * ((Nat.clog 2 D : ℝ) + 1)) +
        (M : ℝ) * (D : ℝ) * ((bAcc : ℝ) + 1) := by
      dsimp only [elemGates]; push_cast; ring
    rw [hcast, mul_add]
    have hL3T : 0 ≤ L_big ^ 3 * T := by positivity
    have h1a : 21800000 * L_big ^ 3 * T = 21800000 * (L_big ^ 3 * T) := by ring
    have h2a : 12480 * L_big ^ 3 * T = 12480 * (L_big ^ 3 * T) := by ring
    have h3a : 520 * ((cAcc + 1 : ℕ) : ℝ) * L_big ^ 3 * T =
        520 * (((cAcc + 1 : ℕ) : ℝ) * (L_big ^ 3 * T)) := by ring
    have hGa : 22000000 * ((cAcc + 1 : ℕ) : ℝ) * L_big ^ 3 * T =
        22000000 * (((cAcc + 1 : ℕ) : ℝ) * (L_big ^ 3 * T)) := by ring
    have hmul := mul_le_mul_of_nonneg_right hcAcc_ge1 hL3T
    rw [one_mul] at hmul
    have h3_nn : 0 ≤ ((cAcc + 1 : ℕ) : ℝ) * (L_big ^ 3 * T) := by positivity
    linarith only [hterm1, hterm2, hterm3, h1a, h2a, h3a, hGa, hmul, h3_nn]
  have hp_sk_le : (p_sk : ℝ) ≤ ((35 + cAcc : ℕ) : ℝ) * L_big := by
    have hT_le_2A : T ≤ 2 * A_big := by
      have hKn_le : (K : ℝ) * (n : ℝ) ≤ A_big := by
        refine le_trans ?_ (le_max_right _ _)
        have hn_le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
        have hfac : (1 : ℝ) ≤ (M : ℝ) * (S : ℝ) * (X : ℝ) / ε := by
          have h2 : 1 ≤ (M : ℝ) * (S : ℝ) * (X : ℝ) :=
            one_le_mul_of_one_le_of_one_le hMS_ge1 (by linarith only [hX_ge2R])
          exact (one_le_div hε0).mpr (by linarith only [h2, hε1])
        have h1 : (K : ℝ) * (n : ℝ) ≤ (K : ℝ) * ((n + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hn_le hK_pos.le
        have h2 : (K : ℝ) * ((n + 1 : ℕ) : ℝ) * 1 ≤
            (K : ℝ) * ((n + 1 : ℕ) : ℝ) * ((M : ℝ) * (S : ℝ) * (X : ℝ) / ε) :=
          mul_le_mul_of_nonneg_left hfac (by positivity)
        have hrew : (K : ℝ) * ((n + 1 : ℕ) : ℝ) * ((M : ℝ) * (S : ℝ) * (X : ℝ) / ε) =
            (M : ℝ) * (K : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) * (X : ℝ) / ε := by ring
        linarith only [h1, h2, hrew]
      have hMS_le : Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ) ≤ A_big := by
        refine le_trans ?_ (le_max_right _ _)
        have hsqrtK_le_K : Real.sqrt (K : ℝ) ≤ (K : ℝ) := by
          have hsq := Real.sq_sqrt hK_pos.le
          nlinarith only [hsq, hsqrtK_ge1]
        have h1 : Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ) ≤ (K : ℝ) * (M : ℝ) * (S : ℝ) := by
          have hMS0 : 0 ≤ (M : ℝ) * (S : ℝ) := by positivity
          have hm := mul_le_mul_of_nonneg_right hsqrtK_le_K hMS0
          have hr1 : Real.sqrt (K : ℝ) * ((M : ℝ) * (S : ℝ)) = Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ) := by ring
          have hr2 : (K : ℝ) * ((M : ℝ) * (S : ℝ)) = (K : ℝ) * (M : ℝ) * (S : ℝ) := by ring
          linarith only [hm, hr1, hr2]
        have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        have h1x : 1 ≤ ((n + 1 : ℕ) : ℝ) * (X : ℝ) :=
          one_le_mul_of_one_le_of_one_le hn1 (by linarith only [hX_ge2R])
        have hfac : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (X : ℝ) / ε :=
          (one_le_div hε0).mpr (by linarith only [h1x, hε1])
        have h2 : (K : ℝ) * (M : ℝ) * (S : ℝ) * 1 ≤
            (K : ℝ) * (M : ℝ) * (S : ℝ) * (((n + 1 : ℕ) : ℝ) * (X : ℝ) / ε) :=
          mul_le_mul_of_nonneg_left hfac (by positivity)
        have hrew : (K : ℝ) * (M : ℝ) * (S : ℝ) * (((n + 1 : ℕ) : ℝ) * (X : ℝ) / ε) =
            (M : ℝ) * (K : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) * (X : ℝ) / ε := by ring
        linarith only [h1, h2, hrew]
      dsimp only [T]; linarith only [hKn_le, hMS_le]
    have harg_le : ((4 * (elemGates + 1) * X : ℕ) : ℝ) ≤
        (2 : ℝ) ^ (28 + (cAcc + 1)) * A_big ^ (5 : ℕ) := by
      have hc1_le_pow : ((cAcc + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (cAcc + 1) := by
        have hnat : ∀ t : ℕ, t ≤ 2 ^ t := fun t => Nat.le_of_lt Nat.lt_two_pow_self
        exact_mod_cast hnat (cAcc + 1)
      have he1 : ((elemGates + 1 : ℕ) : ℝ) ≤ 44000002 * ((cAcc + 1 : ℕ) : ℝ) * A_big ^ 4 := by
        have hL3A3 : L_big ^ 3 ≤ A_big ^ 3 := pow_le_pow_left₀ (by linarith only [hL_ge1]) hL_le_A 3
        have h1 : L_big ^ 3 * T ≤ A_big ^ 3 * (2 * A_big) :=
          mul_le_mul hL3A3 hT_le_2A (by linarith only [hT_ge1]) (by positivity)
        have hc1_ge1 : (1 : ℝ) ≤ ((cAcc + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos cAcc
        have hA4_ge1 : (1 : ℝ) ≤ A_big ^ 4 := by
          have : (1 : ℝ) ^ 4 ≤ A_big ^ 4 := pow_le_pow_left₀ zero_le_one (by linarith only [hA_ge2]) 4
          linarith only [this]
        have h1' : 22000000 * ((cAcc + 1 : ℕ) : ℝ) * (A_big ^ 3 * (2 * A_big)) =
            44000000 * ((cAcc + 1 : ℕ) : ℝ) * A_big ^ 4 := by ring
        have h2 : (elemGates : ℝ) ≤ 44000000 * ((cAcc + 1 : ℕ) : ℝ) * A_big ^ 4 := by
          have hm := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 22000000 * ((cAcc + 1 : ℕ) : ℝ))
          have hl : 22000000 * ((cAcc + 1 : ℕ) : ℝ) * (L_big ^ 3 * T) =
              22000000 * ((cAcc + 1 : ℕ) : ℝ) * L_big ^ 3 * T := by ring
          linarith only [helem_le, hm, h1', hl]
        push_cast
        have hprod1 : 1 ≤ ((cAcc + 1 : ℕ) : ℝ) * A_big ^ 4 := one_le_mul_of_one_le_of_one_le hc1_ge1 hA4_ge1
        have hdist : 44000002 * ((cAcc + 1 : ℕ) : ℝ) * A_big ^ 4 =
            44000000 * ((cAcc + 1 : ℕ) : ℝ) * A_big ^ 4 + 2 * (((cAcc + 1 : ℕ) : ℝ) * A_big ^ 4) := by ring
        push_cast at h2 hprod1 hdist ⊢
        linarith only [h2, hprod1, hdist]
      have h4X : 4 * ((elemGates + 1 : ℕ) : ℝ) * (X : ℝ) ≤
          4 * (44000002 * ((cAcc + 1 : ℕ) : ℝ) * A_big ^ 4) * A_big :=
        mul_le_mul (by linarith only [he1]) harg_ge_X (Nat.cast_nonneg X) (by positivity)
      have hpow_split : (2 : ℝ) ^ (28 + (cAcc + 1)) * A_big ^ (5 : ℕ) =
          268435456 * (2 : ℝ) ^ (cAcc + 1) * A_big ^ 5 := by
        rw [pow_add]; norm_num
      rw [hpow_split]
      have hA5_nn : 0 ≤ A_big ^ 5 := by positivity
      have h1 : 176000008 * ((cAcc + 1 : ℕ) : ℝ) * A_big ^ 5 ≤
          268435456 * (2 : ℝ) ^ (cAcc + 1) * A_big ^ 5 := by
        have : 176000008 * ((cAcc + 1 : ℕ) : ℝ) ≤ 268435456 * (2 : ℝ) ^ (cAcc + 1) := by
          have h0 : 0 ≤ ((cAcc + 1 : ℕ) : ℝ) := by positivity
          have hm := mul_le_mul_of_nonneg_left hc1_le_pow (by norm_num : (0 : ℝ) ≤ 268435456)
          linarith only [h0, hm]
        exact mul_le_mul_of_nonneg_right this hA5_nn
      have h4X' : 4 * (44000002 * ((cAcc + 1 : ℕ) : ℝ) * A_big ^ 4) * A_big =
          176000008 * ((cAcc + 1 : ℕ) : ℝ) * A_big ^ 5 := by ring
      have hcast_lhs : ((4 * (elemGates + 1) * X : ℕ) : ℝ) =
          4 * ((elemGates + 1 : ℕ) : ℝ) * (X : ℝ) := by push_cast; ring
      rw [hcast_lhs]; linarith only [h4X, h4X', h1]
    have hclog_p : (Nat.clog 2 (4 * (elemGates + 1) * X) : ℝ) ≤ ((35 + cAcc : ℕ) : ℝ) * L_big := by
      have hpos : (0 : ℝ) < ((4 * (elemGates + 1) * X : ℕ) : ℝ) := by positivity
      have hlog_le : Real.logb 2 ((4 * (elemGates + 1) * X : ℕ) : ℝ) ≤
          (28 + (cAcc + 1) : ℕ) + 5 * L_big := by
        calc Real.logb 2 ((4 * (elemGates + 1) * X : ℕ) : ℝ)
            ≤ Real.logb 2 ((2 : ℝ) ^ (28 + (cAcc + 1)) * A_big ^ (5 : ℕ)) :=
              Real.logb_le_logb_of_le one_lt_two hpos harg_le
          _ = Real.logb 2 ((2 : ℝ) ^ (28 + (cAcc + 1))) + Real.logb 2 (A_big ^ (5 : ℕ)) :=
              Real.logb_mul (by positivity) (by positivity)
          _ = ((28 + (cAcc + 1) : ℕ) : ℝ) + 5 * L_big := by
              rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one,
                Real.logb_pow, ← hL_eq]; push_cast; ring
      have h1le : 1 ≤ 4 * (elemGates + 1) * X := by
        have hX1 : 1 ≤ X := by omega
        exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos elemGates)) hX1
      have hcl_le := clog2_le_logb_add_one (4 * (elemGates + 1) * X) h1le
      have hcAcc0 : (0 : ℝ) ≤ (cAcc : ℝ) := Nat.cast_nonneg cAcc
      push_cast at hlog_le hcl_le ⊢
      nlinarith only [hlog_le, hcl_le, hL_ge1, hcAcc0]
    have hmax : (p_sk : ℝ) = max 1 (Nat.clog 2 (4 * (elemGates + 1) * X) : ℝ) := by
      dsimp only [p_sk]; push_cast; rfl
    rw [hmax]
    have hcAcc0 : (0 : ℝ) ≤ (cAcc : ℝ) := Nat.cast_nonneg cAcc
    exact max_le (by push_cast; nlinarith only [hL_ge1, hcAcc0]) hclog_p
  have hsk_poly := sk.gateCount_poly 2 p_sk (le_max_left _ _)
  have hsk_bound : (sk.gateCount 2 p_sk : ℝ) ≤
      sk.constC * (4 : ℝ) ^ sk.polyDeg * (((35 + cAcc : ℕ) : ℝ) ^ sk.polyDeg) *
        L_big ^ sk.polyDeg := by
    have hp_pow : (p_sk : ℝ) ^ sk.polyDeg ≤ (((35 + cAcc : ℕ) : ℝ) * L_big) ^ sk.polyDeg :=
      pow_le_pow_left₀ (Nat.cast_nonneg p_sk) hp_sk_le sk.polyDeg
    rw [mul_pow] at hp_pow
    have h22 : ((2 ^ 2 : ℝ) ^ sk.polyDeg) = (4 : ℝ) ^ sk.polyDeg := by norm_num
    rw [h22] at hsk_poly
    calc (sk.gateCount 2 p_sk : ℝ)
        ≤ sk.constC * (4 : ℝ) ^ sk.polyDeg * (p_sk : ℝ) ^ sk.polyDeg := hsk_poly
      _ ≤ sk.constC * (4 : ℝ) ^ sk.polyDeg * ((((35 + cAcc : ℕ) : ℝ) ^ sk.polyDeg) * L_big ^ sk.polyDeg) :=
          mul_le_mul_of_nonneg_left hp_pow (by positivity [sk.constC_pos])
      _ = _ := by ring
  rw [Nat.cast_mul]
  calc (elemGates : ℝ) * (sk.gateCount 2 p_sk : ℝ)
      ≤ (22000000 * ((cAcc + 1 : ℕ) : ℝ) * L_big ^ 3 * T) *
          (sk.constC * (4 : ℝ) ^ sk.polyDeg * (((35 + cAcc : ℕ) : ℝ) ^ sk.polyDeg) * L_big ^ sk.polyDeg) :=
        mul_le_mul helem_le hsk_bound (Nat.cast_nonneg _) (by positivity)
    _ = sk.constC * (4 : ℝ) ^ sk.polyDeg * (22000000 * ((cAcc + 1 : ℕ) : ℝ)) *
          (((35 + cAcc : ℕ) : ℝ) ^ sk.polyDeg) * T * L_big ^ (sk.polyDeg + 3) := by
        rw [pow_add]; ring

private lemma projective_phase_aux_bound
    {M kExp xExp a S bAcc cAcc polyK D m_sim : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (haS : a ≤ S) (hε0 : 0 < ε)
    (hpolyK_K : ((2 ^ kExp : ℕ) : ℝ) ≤ ((M : ℝ) / ε) ^ polyK)
    (hpolyK_X : ((2 ^ xExp : ℕ) : ℝ) ≤ ((M : ℝ) / ε) ^ polyK)
    (hbAcc : bAcc ≤ cAcc * xExp)
    (hD_clog_le : Nat.clog 2 D ≤ 9 + xExp + kExp)
    (hm_sim_le_kx : (m_sim : ℝ) ≤ 31 + 2 * (kExp : ℝ) + 4 * (xExp : ℝ)) :
    ((a + (kExp / 2) + counterBits m_sim + Nat.clog 2 (m_sim + 2) + 1 +
        Nat.clog 2 D + bAcc + 1 : ℕ) : ℝ) ≤
      75 * ((S : ℝ) + (((cAcc + 15) * (polyK + 1) : ℕ) : ℝ) * paperLog ((M : ℝ) / ε)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  set P_log : ℝ := paperLog ((M : ℝ) / ε)
  have hPL_ge1 : 1 ≤ P_log := paperLog_ge_one _
  have hlog_le_PL : Real.logb 2 ((M : ℝ) / ε) ≤ P_log := by
    dsimp only [P_log]
    by_cases h2le : 2 ≤ (M : ℝ) / ε
    · rw [paperLog_eq_logb h2le]
    · push Not at h2le
      have hlog_le1 : Real.logb 2 ((M : ℝ) / ε) ≤ 1 := by
        calc Real.logb 2 ((M : ℝ) / ε) ≤ Real.logb 2 2 :=
              Real.logb_le_logb_of_le one_lt_two (by positivity) h2le.le
          _ = 1 := Real.logb_self_eq_one one_lt_two
      linarith only [hlog_le1, hPL_ge1]
  have hkExp_le : (kExp : ℝ) ≤ (polyK : ℝ) * P_log := by
    have h1 : (kExp : ℝ) = Real.logb 2 ((2 ^ kExp : ℕ) : ℝ) := by
      push_cast; rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
    have h2 : Real.logb 2 ((2 ^ kExp : ℕ) : ℝ) ≤ (polyK : ℝ) * Real.logb 2 ((M : ℝ) / ε) := by
      calc Real.logb 2 ((2 ^ kExp : ℕ) : ℝ)
          ≤ Real.logb 2 (((M : ℝ) / ε) ^ polyK) :=
            Real.logb_le_logb_of_le one_lt_two (by positivity) hpolyK_K
        _ = (polyK : ℝ) * Real.logb 2 ((M : ℝ) / ε) := by rw [Real.logb_pow]
    have h4 := mul_le_mul_of_nonneg_left hlog_le_PL (Nat.cast_nonneg polyK)
    linarith only [h1, h2, h4]
  have hxExp_le : (xExp : ℝ) ≤ (polyK : ℝ) * P_log := by
    have h1 : (xExp : ℝ) = Real.logb 2 ((2 ^ xExp : ℕ) : ℝ) := by
      push_cast; rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
    have h2 : Real.logb 2 ((2 ^ xExp : ℕ) : ℝ) ≤ (polyK : ℝ) * Real.logb 2 ((M : ℝ) / ε) := by
      calc Real.logb 2 ((2 ^ xExp : ℕ) : ℝ)
          ≤ Real.logb 2 (((M : ℝ) / ε) ^ polyK) :=
            Real.logb_le_logb_of_le one_lt_two (by positivity) hpolyK_X
        _ = (polyK : ℝ) * Real.logb 2 ((M : ℝ) / ε) := by rw [Real.logb_pow]
    have h4 := mul_le_mul_of_nonneg_left hlog_le_PL (Nat.cast_nonneg polyK)
    linarith only [h1, h2, h4]
  have ha_R : (a : ℝ) ≤ (S : ℝ) := by exact_mod_cast haS
  have hdiv_R : ((kExp / 2 : ℕ) : ℝ) ≤ (kExp : ℝ) := by exact_mod_cast Nat.div_le_self kExp 2
  have hcb_R : (counterBits m_sim : ℝ) ≤ (m_sim : ℝ) := by exact_mod_cast clog2_succ_le_self m_sim
  have hcm2_R : (Nat.clog 2 (m_sim + 2) : ℝ) ≤ (m_sim : ℝ) + 1 := by
    have : Nat.clog 2 (m_sim + 2) ≤ m_sim + 1 := clog2_succ_le_self (m_sim + 1)
    exact_mod_cast this
  have hD_cl_R : (Nat.clog 2 D : ℝ) ≤ 9 + (xExp : ℝ) + (kExp : ℝ) := by exact_mod_cast hD_clog_le
  have hbAcc_R : (bAcc : ℝ) ≤ (cAcc : ℝ) * (xExp : ℝ) := by exact_mod_cast hbAcc
  have hbAcc_PL : (bAcc : ℝ) ≤ (cAcc : ℝ) * (polyK : ℝ) * P_log := by
    have h := mul_le_mul_of_nonneg_left hxExp_le (Nat.cast_nonneg cAcc)
    rw [← mul_assoc] at h
    linarith only [hbAcc_R, h]
  have hrhs_exp : (((cAcc + 15) * (polyK + 1) : ℕ) : ℝ) * P_log =
      (cAcc : ℝ) * (polyK : ℝ) * P_log + (cAcc : ℝ) * P_log + 15 * (polyK : ℝ) * P_log + 15 * P_log := by
    push_cast; ring
  have hcP : 0 ≤ (cAcc : ℝ) * P_log := by positivity
  have hcpP : 0 ≤ (cAcc : ℝ) * (polyK : ℝ) * P_log := by positivity
  have hpP : 0 ≤ (polyK : ℝ) * P_log := by positivity
  have hS0 : 0 ≤ (S : ℝ) := Nat.cast_nonneg S
  rw [hrhs_exp]
  push_cast
  linarith only [ha_R, hdiv_R, hcb_R, hcm2_R, hD_cl_R, hbAcc_PL, hm_sim_le_kx, hkExp_le, hxExp_le,
    hPL_ge1, hcP, hcpP, hpP, hS0]

private lemma projective_phase_resource_bounds
    {n M kExp xExp a S bAcc cAcc polyK : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hkExp : 1 ≤ kExp) (hxExp : 1 ≤ xExp)
    (haS : a ≤ S) (hS : 1 ≤ S) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hpolyK_K : ((2 ^ kExp : ℕ) : ℝ) ≤ ((M : ℝ) / ε) ^ polyK)
    (hpolyK_X : ((2 ^ xExp : ℕ) : ℝ) ≤ ((M : ℝ) / ε) ^ polyK)
    (hbAcc : bAcc ≤ cAcc * xExp)
    (sk : SolovayKitaevSpec) :
    let K : ℕ := 2 ^ kExp
    let X : ℕ := 2 ^ xExp
    let b : ℕ := 2 ^ (kExp / 2)
    let J : ℕ := 2 ^ (kExp - kExp / 2)
    let c : ℕ := 1 + xExp
    let m : ℕ := 2 ^ Nat.clog 2 ⌈64 * Real.sqrt (K : ℝ)⌉₊
    let D : ℕ := 2 ^ Nat.clog 2 (c * m)
    let r_sim : ℕ := max 1 ⌈2 * (D : ℝ) / (J : ℝ)⌉₊
    let ξ_step : ℝ := 1 / (4 * (J : ℝ) * (X : ℝ))
    let m_sim : ℕ := ⌈2 * Real.logb 2 (4 * (r_sim : ℝ) / ξ_step)⌉₊
    let elemGates : ℕ :=
      2 * (J * r_sim * (3 * m_sim * (b * n + M * S + a + counterBits m_sim + 1) + 20 * (m_sim + 2)) +
        D * (Nat.clog 2 D + 1)) + M * D * (bAcc + 1)
    let p_sk : ℕ := max 1 (Nat.clog 2 (4 * (elemGates + 1) * X))
    ((elemGates * sk.gateCount 2 p_sk : ℕ) : ℝ) ≤
      sk.constC * (4 : ℝ) ^ sk.polyDeg * (22000000 * ((cAcc + 1 : ℕ) : ℝ)) *
        (((35 + cAcc : ℕ) : ℝ) ^ sk.polyDeg) *
        ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) *
        (paperLog (max 2 ((M : ℝ) * (K : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) * (X : ℝ) / ε))) ^
          (sk.polyDeg + 3) ∧
    ((a + (kExp / 2) + counterBits m_sim + Nat.clog 2 (m_sim + 2) + 1 +
        Nat.clog 2 D + bAcc + 1 : ℕ) : ℝ) ≤
      75 * ((S : ℝ) + (((cAcc + 15) * (polyK + 1) : ℕ) : ℝ) * paperLog ((M : ℝ) / ε)) := by
  obtain ⟨hJb, hJ_le, hD_le, hr_le, hD_clog, hm_sim⟩ := projective_phase_size_estimates hkExp hxExp
  exact ⟨projective_phase_gate_bound hM hkExp hxExp haS hS hε0 hε1 hbAcc hJb hJ_le hD_le hr_le
      hD_clog hm_sim sk,
    projective_phase_aux_bound hM haS hε0 hpolyK_K hpolyK_X hbAcc hD_clog hm_sim⟩

open scoped Matrix.Norms.L2Operator in
/-- **Lemma H.1 (`lem:projective-phase`, `sec_general_st.tex` L9–19, `app_general_circuits.tex` L64–118):**
    For `K = 2^kExp ≥ 2`, `X = 2^xExp ≥ 2` polynomial in `M, 1/ε` (`K, X ≤ (M / ε)^polyK`),
    `M` Hermitian contractions `O_i` on `n` qubits (`‖O_i‖ ≤ 1`) with `a`-ancilla (`a ≤ S`)
    block encodings `U_O i`, any `bAcc`-bit (`bAcc ≤ cAcc * xExp`) dyadic acceptance table
    `acc i y ≤ 2^bAcc`, and any finite-precision Solovay-Kitaev synthesizer `sk : SolovayKitaevSpec`:
    Let `res := projectivePhaseResources n M kExp xExp a S bAcc sk` be the circuit's concrete
    resource counts. Then:
    1. Grouping `K = J * b` copies into `J = 2^(kExp - kExp/2)` groups of size `b = 2^(kExp/2)`
       and running `compiledPhaseSampler` (`eq:grouped-powers` + `lem_clean_sim` at error `1 / (4 X)`)
       yields genuine sampler unitaries `V_comp i` whose Born-rule reading (and ANY synthesized
       circuit distribution `p_synth` within TV `≤ 1 / (4 X)` of `V_comp i`, e.g. from SK synthesis)
       is coupled to the i.i.d. `K`-copy spectral law of `bar O_i` within `1 / (2 √K)` except prob
       `≤ 1 / X` (`1/(4X)` clean-sim + `1/(4X)` synthesis + `1/(2X)` Fejér tail).
    2. The compiled effects `E_i, I - E_i` have EXACT (`scale = 1, error = 0`) indexed block
       encodings (`compiledEffect_blockEncoding`, `compiledComplEffect_blockEncoding`).
    3. Every 2-qubit rotation gate compiles via `sk.synth_approx` to a genuine `CliffordTGate 2`
       word of length `≤ sk.gateCount 2 res.synthPrec` within spectral error `2^(-res.synthPrec)`,
       with total SK synthesis error `res.elementaryGates * 2^(-res.synthPrec) ≤ 1 / (4 X)`,
       total Clifford+T gate count `res.cliffordTGates = Õ(K n + √K M S)`, and total auxiliary
       qubits `res.auxQubits = O(S + log(M / ε))`. -/
theorem lem_projective_phase {n M kExp xExp a S bAcc cAcc polyK : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hkExp : 1 ≤ kExp) (hxExp : 1 ≤ xExp)
    (haS : a ≤ S) (hS : 1 ≤ S) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hpolyK_K : ((2 ^ kExp : ℕ) : ℝ) ≤ ((M : ℝ) / ε) ^ polyK)
    (hpolyK_X : ((2 ^ xExp : ℕ) : ℝ) ≤ ((M : ℝ) / ε) ^ polyK)
    (hbAcc : bAcc ≤ cAcc * xExp)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO_norm : ∀ i, ‖(O i).mat‖ ≤ 1)
    (U_O : Fin M → Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
    (hU_O : ∀ i, U_O i ∈ Matrix.unitaryGroup (QubitVec a × QubitVec n) ℂ)
    (hU_zb : ∀ i, zeroBlock (U_O i) = (O i).mat)
    (sk : SolovayKitaevSpec) :
    let K : ℕ := 2 ^ kExp
    let X : ℕ := 2 ^ xExp
    let b : ℕ := 2 ^ (kExp / 2)
    let J : ℕ := 2 ^ (kExp - kExp / 2)
    let c : ℕ := 1 + xExp
    let m : ℕ := 2 ^ Nat.clog 2 ⌈64 * Real.sqrt (K : ℝ)⌉₊
    let D : ℕ := 2 ^ Nat.clog 2 (c * m)
    let s : ℕ := Nat.clog 2 ⌈4 * Real.sqrt (K : ℝ)⌉₊
    let r_sim : ℕ := max 1 ⌈2 * (D : ℝ) / (J : ℝ)⌉₊
    let ξ_step : ℝ := 1 / (4 * (J : ℝ) * (X : ℝ))
    let m_sim : ℕ := ⌈2 * Real.logb 2 (4 * (r_sim : ℝ) / ξ_step)⌉₊
    let W := TaylorAnc m_sim (Fin b × QubitVec a)
    let V_comp : Fin M → Matrix ((W × Fin D) × (Fin (J * b) → QubitVec n))
        ((W × Fin D) × (Fin (J * b) → QubitVec n)) ℂ :=
      fun i => compiledPhaseSampler J b m c D r_sim m_sim
        (Nat.pow_pos Nat.zero_lt_two) (Nat.pow_pos Nat.zero_lt_two) (U_O i)
    let res : ProjectivePhaseResources := projectivePhaseResources n M kExp xExp a S bAcc sk
    ∃ (hV : ∀ i, V_comp i ∈ Matrix.unitaryGroup ((W × Fin D) × (Fin (J * b) → QubitVec n)) ℂ),
      J * b = K ∧
      -- (1) Genuine coupling of every compiled (or `≤ 1/(4X)`-synthesized) sampler output to the
      --     spectral law of `bar O_i` within `1 / (2 √K)` except prob `≤ 1 / X`
      (∀ (i : Fin M) (ρ : MState (QubitVec n)) (p_synth : ProbDistribution (Fin D)),
        tvDist p_synth ((samplerPOVM (V_comp i) (hV i)).measure (ρ ⊗ᴹ^ (J * b))) ≤ 1 / (4 * (X : ℝ)) →
        ∃ ν : ProbDistribution (Fin D × (Fin (J * b) → QubitVec n)),
          probMap Prod.fst ν = p_synth ∧
          probMap Prod.snd ν = probProdPi (fun _ : Fin (J * b) => spectralLaw (O i) ρ) ∧
          probEvent ν (fun p => 1 / (2 * Real.sqrt ((J * b : ℕ) : ℝ)) <
              |dyadicPhase s D p.1 - copyAvgEig (J * b) (O i) p.2|) ≤ 1 / (X : ℝ)) ∧
      -- (2) Exact indexed block encodings of compiled effects `E_i` and `I - E_i`
      (∀ (acc : Fin M → Fin D → ℕ), (∀ i y, acc i y ≤ 2 ^ bAcc) →
        IsBlockEncoding (indexedEffectUnitary (b := bAcc) V_comp acc true)
          (indexedBlockDiag fun i => (compiledEffect (b := bAcc) V_comp hV acc i).mat) 1 0 ∧
        IsBlockEncoding (indexedEffectUnitary (b := bAcc) V_comp acc false)
          (indexedBlockDiag fun i => (1 - compiledEffect (b := bAcc) V_comp hV acc i).mat) 1 0) ∧
      -- (3) Solovay-Kitaev synthesis + explicit `≤ 1 / (4 X)` synthesis budget + gate/ancilla bounds
      (∀ (G G_hat : Matrix (Fin 2 → Qubit) (Fin 2 → Qubit) ℂ),
        G ∈ Matrix.unitaryGroup (Fin 2 → Qubit) ℂ →
        (∀ x y, ‖G_hat x y - G x y‖ ≤ (2 : ℝ) ^ (-(sk.entryBits 2 res.synthPrec : ℝ))) →
        ∃ (w : List (CliffordTGate 2)) (φ : ℝ),
          w.length ≤ sk.gateCount 2 res.synthPrec ∧
          ‖Complex.exp (Complex.I * φ) • evalCliffordTWord w - G‖ ≤ (2 : ℝ) ^ (-(res.synthPrec : ℝ))) ∧
      (res.elementaryGates : ℝ) * (2 : ℝ) ^ (-(res.synthPrec : ℝ)) ≤ 1 / (4 * (X : ℝ)) ∧
      (res.cliffordTGates : ℝ) ≤
        sk.constC * (4 : ℝ) ^ sk.polyDeg * (22000000 * ((cAcc + 1 : ℕ) : ℝ)) *
          (((35 + cAcc : ℕ) : ℝ) ^ sk.polyDeg) *
          ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) *
          (paperLog (max 2 ((M : ℝ) * (K : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) * (X : ℝ) / ε))) ^
            (sk.polyDeg + 3) ∧
      (res.auxQubits : ℝ) ≤
        75 * ((S : ℝ) + (((cAcc + 15) * (polyK + 1) : ℕ) : ℝ) * paperLog ((M : ℝ) / ε)) := by
  intro K X b J c m D s r_sim ξ_step m_sim W V_comp res
  have hb_pos : 0 < b := Nat.pow_pos Nat.zero_lt_two
  have hD_pos : 0 < D := Nat.pow_pos Nat.zero_lt_two
  have hJb : J * b = K := by
    dsimp only [J, b, K]
    rw [← pow_add, Nat.sub_add_cancel (Nat.div_le_self kExp 2)]
  have hJ_pos : 0 < J := Nat.pow_pos Nat.zero_lt_two
  have hm_pos : 0 < m := Nat.pow_pos Nat.zero_lt_two
  have hc_pos : 0 < c := by omega
  have hK_ge2 : 2 ≤ K := by
    have : 2 ^ 1 ≤ 2 ^ kExp := Nat.pow_le_pow_right (by norm_num) hkExp
    simpa [K] using this
  have hX_ge2 : 2 ≤ X := by
    have : 2 ^ 1 ≤ 2 ^ xExp := Nat.pow_le_pow_right (by norm_num) hxExp
    simpa [X] using this
  have hm_ge : 64 * Real.sqrt ((J * b : ℕ) : ℝ) ≤ (m : ℝ) := by
    rw [hJb]
    have h1 : ⌈64 * Real.sqrt (K : ℝ)⌉₊ ≤ m := Nat.le_pow_clog (by norm_num) _
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hD_ge : (1 + xExp) * m ≤ D := Nat.le_pow_clog (by norm_num) _
  have hs_ge : 4 * Real.sqrt ((J * b : ℕ) : ℝ) ≤ (2 : ℝ) ^ s := by
    rw [hJb]
    have h1 : ⌈4 * Real.sqrt (K : ℝ)⌉₊ ≤ 2 ^ s := Nat.le_pow_clog (by norm_num) _
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hvec_all : ∀ i : Fin M,
      V_comp i ∈ Matrix.unitaryGroup ((W × Fin D) × (Fin (J * b) → QubitVec n)) ℂ ∧
      ∀ ψ : EuclideanSpace ℂ (Fin (J * b) → QubitVec n), ‖ψ‖ = 1 →
        let φ_in_c : EuclideanSpace ℂ ((W × Fin D) × (Fin (J * b) → QubitVec n)) :=
          WithLp.toLp 2 (fun p => if p.1 = (0, 0) then ψ.ofLp p.2 else 0)
        let φ_in_i : EuclideanSpace ℂ ((Unit × Fin D) × (Fin (J * b) → QubitVec n)) :=
          WithLp.toLp 2 (fun p => if p.1 = ((), 0) then ψ.ofLp p.2 else 0)
        let φ_c := Matrix.toEuclideanCLM (𝕜 := ℂ) (V_comp i) φ_in_c
        let φ_i := Matrix.toEuclideanCLM (𝕜 := ℂ) (idealPhaseUnitary (K := J * b) (O i) m c D hD_pos) φ_in_i
        let φ_i_lift : EuclideanSpace ℂ ((W × Fin D) × (Fin (J * b) → QubitVec n)) :=
          WithLp.toLp 2 (fun p => if p.1.1 = 0 then φ_i.ofLp (((), p.1.2), p.2) else 0)
        ‖φ_c - φ_i_lift‖ ≤ 1 / (4 * (X : ℝ)) := by
    intro i
    exact compiledPhaseSampler_vec_err hJ_pos hb_pos hm_pos hc_pos hD_ge hX_ge2 (hU_O i) (hU_zb i)
  have hV : ∀ i, V_comp i ∈ Matrix.unitaryGroup ((W × Fin D) × (Fin (J * b) → QubitVec n)) ℂ :=
    fun i => (hvec_all i).1
  obtain ⟨hgate_bd, haux_bd⟩ := projective_phase_resource_bounds (n := n) (M := M) (kExp := kExp)
    (xExp := xExp) (a := a) (S := S) (bAcc := bAcc) (cAcc := cAcc) (polyK := polyK) (ε := ε)
    hM hkExp hxExp haS hS hε0 hε1 hpolyK_K hpolyK_X hbAcc sk
  refine ⟨hV, hJb, ?_, ?_, ?_, ?_, hgate_bd, haux_bd⟩
  · -- Part (1): Clean-sim TV `≤ 1/(4X)` + synthesized TV `≤ 1/(4X)` + Fejér tail `≤ 1/(2X)` = `1/X`
    intro i ρ p_synth hsynth_tv
    have hK_ge1 : 1 ≤ J * b := by omega
    have hVid_u := idealPhaseUnitary_unitary (K := J * b) (O i) hm_pos hc_pos hD_ge
    have htv_clean : tvDist ((samplerPOVM (V_comp i) (hV i)).measure (ρ ⊗ᴹ^ (J * b)))
        ((samplerPOVM (idealPhaseUnitary (K := J * b) (O i) m c D hD_pos) hVid_u).measure (ρ ⊗ᴹ^ (J * b))) ≤
        1 / (4 * (X : ℝ)) :=
      samplerPOVM_tvDist_le_vec_err (hV i) hVid_u (by positivity) (hvec_all i).2 (ρ ⊗ᴹ^ (J * b))
    have htv_tot : tvDist p_synth
        ((samplerPOVM (idealPhaseUnitary (K := J * b) (O i) m c D hD_pos) hVid_u).measure (ρ ⊗ᴹ^ (J * b))) ≤
        1 / (2 * (X : ℝ)) := by
      have htri := tvDist_triangle p_synth ((samplerPOVM (V_comp i) (hV i)).measure (ρ ⊗ᴹ^ (J * b)))
        ((samplerPOVM (idealPhaseUnitary (K := J * b) (O i) m c D hD_pos) hVid_u).measure (ρ ⊗ᴹ^ (J * b)))
      have hsum : 1 / (4 * (X : ℝ)) + 1 / (4 * (X : ℝ)) = 1 / (2 * (X : ℝ)) := by ring
      linarith only [htri, hsynth_tv, htv_clean, hsum]
    have hid := lem_projective_phase_ideal hK_ge1 hxExp hm_ge hD_ge hs_ge (O i) (hO_norm i) ρ
    exact hid.2 p_synth htv_tot
  · -- Part (2): Exact indexed block encodings of compiled effects
    intro acc hacc
    exact ⟨compiledEffect_blockEncoding V_comp hV acc hacc,
      compiledComplEffect_blockEncoding V_comp hV acc hacc⟩
  · -- Part (3a): Solovay-Kitaev Clifford+T synthesis of any 2-qubit gate
    intro G G_hat hG happrox
    exact sk.synth_approx 2 res.synthPrec G G_hat hG (le_max_left _ _) happrox
  · -- Part (3b): Total Solovay-Kitaev synthesis error `res.elementaryGates * 2^(-res.synthPrec) ≤ 1 / (4 X)`
    have hcl_le : 4 * (res.elementaryGates + 1) * X ≤ 2 ^ res.synthPrec := by
      have h1 : Nat.clog 2 (4 * (res.elementaryGates + 1) * X) ≤ res.synthPrec := le_max_right _ _
      exact (Nat.le_pow_clog (by norm_num) _).trans (Nat.pow_le_pow_right (by norm_num) h1)
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ res.synthPrec := by positivity
    have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
    have hcast : (res.elementaryGates : ℝ) * (4 * (X : ℝ)) ≤ (2 : ℝ) ^ res.synthPrec := by
      have h1 : ((4 * (res.elementaryGates + 1) * X : ℕ) : ℝ) ≤ ((2 ^ res.synthPrec : ℕ) : ℝ) := by
        exact_mod_cast hcl_le
      push_cast at h1
      nlinarith only [h1, hX_pos]
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, ← div_eq_mul_inv,
      div_le_div_iff₀ hpow_pos (by positivity : (0 : ℝ) < 4 * (X : ℝ)), one_mul]
    exact hcast

end ProjectivePhase

/-! ## Section 4: Moving-Cutoff Interval Refinement Stage & Lemma H.2 (`lem:interval-stage`) -/

section IntervalStage

lemma probEvent_map {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (p : ProbDistribution α) (E : β → Prop) [DecidablePred E] :
    probEvent (probMap f p) E = probEvent p (fun x => E (f x)) := by
  classical
  unfold probEvent
  simp_rw [probMap_apply]
  rw [← Finset.sum_biUnion]
  · congr 1
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro h; exact ⟨f x, h, rfl⟩
  · intro y₁ _ y₂ _ hne
    exact Finset.disjoint_filter.mpr fun x _ h1 h2 => hne (h1.symm.trans h2)

/-- Prefix-suffix splitting equivalence `(Fin j → α) × (Fin (K - j) → α) ≃ (Fin K → α)` for `j ≤ K`. -/
def splitEquiv {α : Type*} (K j : ℕ) (hj : j ≤ K) :
    (Fin j → α) × (Fin (K - j) → α) ≃ (Fin K → α) where
  toFun uv t :=
    if ht : t.val < j then uv.1 ⟨t.val, ht⟩
    else uv.2 ⟨t.val - j, by omega⟩
  invFun x :=
    (fun t => x ⟨t.val, lt_of_lt_of_le t.isLt hj⟩,
     fun t => x ⟨j + t.val, by have := t.isLt; omega⟩)
  left_inv uv := by
    ext t
    · simp only [t.isLt, ↓reduceDIte, Fin.eta]
    · have hnot : ¬ j + t.val < j := by omega
      simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
  right_inv x := by
    funext t
    by_cases ht : t.val < j
    · simp only [ht, ↓reduceDIte]
    · simp only [ht, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp; omega

/-- Prefix projection of `x : Fin K → α` onto its first `j ≤ K` coordinates. -/
def prefixOf {α : Type*} (K j : ℕ) (hj : j ≤ K) (x : Fin K → α) : Fin j → α :=
  fun t => x ⟨t.val, lt_of_lt_of_le t.isLt hj⟩

lemma prefixOf_splitEquiv {α : Type*} (K j : ℕ) (hj : j ≤ K)
    (u : Fin j → α) (v : Fin (K - j) → α) :
    prefixOf K j hj (splitEquiv K j hj (u, v)) = u := by
  funext t
  simp [prefixOf, splitEquiv, t.isLt]

lemma probProdPi_split {α : Type*} [Fintype α] (ν : ProbDistribution α)
    (K j : ℕ) (hj : j ≤ K) (u : Fin j → α) (v : Fin (K - j) → α) :
    (probProdPi (fun _ : Fin K => ν) (splitEquiv K j hj (u, v)) : ℝ) =
      (probProdPi (fun _ : Fin j => ν) u : ℝ) *
      (probProdPi (fun _ : Fin (K - j) => ν) v : ℝ) := by
  simp only [probProdPi_apply]
  have hpart : (Finset.univ : Finset (Fin K)) =
      Finset.univ.filter (fun t : Fin K => t.val < j) ∪
      Finset.univ.filter (fun t : Fin K => ¬ t.val < j) := by
    ext t
    by_cases hlt : t.val < j
    · simp [hlt]
    · simp [hlt]; omega
  have hdisj : Disjoint
      (Finset.univ.filter (fun t : Fin K => t.val < j))
      (Finset.univ.filter (fun t : Fin K => ¬ t.val < j)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  conv_lhs => rw [hpart, Finset.prod_union hdisj]
  congr 1
  · refine Finset.prod_bij (fun (t : Fin K) ht => ⟨t.val, (Finset.mem_filter.mp ht).2⟩)
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro t₁ _ t₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin j → ℕ) h)
    · intro s _; exact ⟨⟨s.val, lt_of_lt_of_le s.isLt hj⟩, by simp [s.isLt], Fin.ext rfl⟩
    · intro t ht
      have hlt : t.val < j := (Finset.mem_filter.mp ht).2
      simp [splitEquiv, hlt]
  · refine Finset.prod_bij
      (fun (t : Fin K) ht => ⟨t.val - j, by
        have hlt := t.isLt
        have hge : ¬ t.val < j := (Finset.mem_filter.mp ht).2
        omega⟩)
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro t₁ ht₁ t₂ ht₂ h
      have hge1 : ¬ t₁.val < j := (Finset.mem_filter.mp ht₁).2
      have hge2 : ¬ t₂.val < j := (Finset.mem_filter.mp ht₂).2
      have hv := congrArg Fin.val h; dsimp at hv
      exact Fin.ext (by omega)
    · intro s _
      refine ⟨⟨j + s.val, by have := s.isLt; omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · apply Fin.ext; dsimp; omega
    · intro t ht
      have hge : ¬ t.val < j := (Finset.mem_filter.mp ht).2
      simp [splitEquiv, hge]

lemma sum_splitEquiv {α : Type*} (f : α → ℝ) (K j : ℕ) (hj : j ≤ K)
    (u : Fin j → α) (v : Fin (K - j) → α) :
    ∑ t : Fin K, f (splitEquiv K j hj (u, v) t) =
      (∑ t : Fin j, f (u t)) + ∑ t : Fin (K - j), f (v t) := by
  have hpart : (Finset.univ : Finset (Fin K)) =
      Finset.univ.filter (fun t : Fin K => t.val < j) ∪
      Finset.univ.filter (fun t : Fin K => ¬ t.val < j) := by
    ext t
    by_cases hlt : t.val < j
    · simp [hlt]
    · simp [hlt]; omega
  have hdisj : Disjoint
      (Finset.univ.filter (fun t : Fin K => t.val < j))
      (Finset.univ.filter (fun t : Fin K => ¬ t.val < j)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  conv_lhs => rw [hpart, Finset.sum_union hdisj]
  congr 1
  · refine Finset.sum_bij (fun (t : Fin K) ht => ⟨t.val, (Finset.mem_filter.mp ht).2⟩)
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro t₁ _ t₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin j → ℕ) h)
    · intro s _; exact ⟨⟨s.val, lt_of_lt_of_le s.isLt hj⟩, by simp [s.isLt], Fin.ext rfl⟩
    · intro t ht
      have hlt : t.val < j := (Finset.mem_filter.mp ht).2
      simp [splitEquiv, hlt]
  · refine Finset.sum_bij
      (fun (t : Fin K) ht => ⟨t.val - j, by
        have hlt := t.isLt
        have hge : ¬ t.val < j := (Finset.mem_filter.mp ht).2
        omega⟩)
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro t₁ ht₁ t₂ ht₂ h
      have hge1 : ¬ t₁.val < j := (Finset.mem_filter.mp ht₁).2
      have hge2 : ¬ t₂.val < j := (Finset.mem_filter.mp ht₂).2
      have hv := congrArg Fin.val h; dsimp at hv
      exact Fin.ext (by omega)
    · intro s _
      refine ⟨⟨j + s.val, by have := s.isLt; omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · apply Fin.ext; dsimp; omega
    · intro t ht
      have hge : ¬ t.val < j := (Finset.mem_filter.mp ht).2
      simp [splitEquiv, hge]

/-- Parameter inequalities for Lemma H.2 (`sec_general_st.tex` L29–97, Blueprint §4.4):
    explicit `0 < w ∧ w ≤ 2` yields `Δ ≤ 1/2`, `h ≤ Δ/32`, `2/K ≤ Δ/32`,
    `exp(-K Δ^2 / 32) ≤ q^(-11) =: β`, `15/16 < 1 - β - 1/X`, `15 β / (1 - β) ≤ 1 / (2 q)`,
    and `1 / (1 - β) ≤ 2`. -/
lemma interval_stage_params {L q X K : ℕ} {w : ℝ}
    (hw0 : 0 < w) (hw2 : w ≤ 2) (hq : 2 ≤ q) (hX : 256 ≤ X)
    (hK_bound : 256 * Real.logb 2 (q : ℝ) ≤ (K : ℝ) * (w / (4 * ((L : ℝ) + 1))) ^ 2) :
    let Δ : ℝ := w / (4 * ((L : ℝ) + 1))
    let h : ℝ := 1 / (2 * Real.sqrt (K : ℝ))
    let β : ℝ := ((q : ℝ) ^ (11 : ℕ))⁻¹
    (0 < Δ ∧ Δ ≤ 1 / 2) ∧
    (0 < (K : ℝ) ∧ 1 ≤ K) ∧
    h ≤ Δ / 32 ∧
    2 / (K : ℝ) ≤ Δ / 32 ∧
    Real.exp (-(K : ℝ) * Δ ^ 2 / 32) ≤ β ∧
    (0 < β ∧ β ≤ 1 / 2048) ∧
    15 / 16 < 1 - β - 1 / (X : ℝ) ∧
    15 * β / (1 - β) ≤ 1 / (2 * (q : ℝ)) ∧
    1 / (1 - β) ≤ 2 := by
  intro Δ h β
  have hL1 : (1 : ℝ) ≤ (L : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) L]
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; positivity
  have hΔ_le : Δ ≤ 1 / 2 := by
    dsimp only [Δ]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hq2R : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hlogq_ge1 : 1 ≤ Real.logb 2 (q : ℝ) := by
    rw [← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_le_logb_of_le one_lt_two (by norm_num) hq2R
  have hKΔ2_ge256 : 256 ≤ (K : ℝ) * Δ ^ 2 := by linarith
  have hK_posR : 0 < (K : ℝ) := by
    by_contra hle; push Not at hle
    have hK0 : (K : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg K)
    rw [hK0, zero_mul] at hKΔ2_ge256; linarith
  have hK_ge1 : 1 ≤ K := Nat.cast_pos.mp hK_posR
  have hh_le : h ≤ Δ / 32 := by
    dsimp only [h]
    have hsqrtK : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hK_posR
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h16 : 16 ≤ Real.sqrt (K : ℝ) * Δ := by
      have hsq : (16 : ℝ) ^ 2 ≤ (Real.sqrt (K : ℝ) * Δ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hK_posR.le]; linarith
      nlinarith [mul_nonneg hsqrtK.le hΔ_pos.le]
    linarith
  have hstep_le : 2 / (K : ℝ) ≤ Δ / 32 := by
    rw [div_le_div_iff₀ hK_posR (by norm_num)]
    have hKΔ : 512 ≤ (K : ℝ) * Δ := by
      have h1 : (K : ℝ) * Δ ^ 2 ≤ (K : ℝ) * Δ * (1 / 2) := by
        have : Δ ^ 2 ≤ Δ * (1 / 2) := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left this hK_posR.le]
      linarith
    linarith
  have hexp_le : Real.exp (-(K : ℝ) * Δ ^ 2 / 32) ≤ β := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog2_lt : Real.log 2 < 8 / 11 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by linarith)
    have h11log : 11 * Real.log (q : ℝ) ≤ 8 * Real.logb 2 (q : ℝ) := by
      rw [Real.logb, ← mul_div_assoc, le_div_iff₀ hlog2_pos]
      have := mul_le_mul_of_nonneg_right hlog2_lt.le hlogq_nn
      linarith
    have harg : 11 * Real.log (q : ℝ) ≤ (K : ℝ) * Δ ^ 2 / 32 := by linarith
    have hβ_eq : β = Real.exp (-11 * Real.log (q : ℝ)) := by
      dsimp only [β]
      rw [neg_mul, Real.exp_neg, show (11 : ℝ) * Real.log (q : ℝ) = ((11 : ℕ) : ℝ) * Real.log (q : ℝ) by norm_num,
        Real.exp_nat_mul, Real.exp_log (by linarith)]
    rw [hβ_eq]
    exact Real.exp_le_exp.mpr (by linarith)
  have hq11_ge : (2048 : ℝ) ≤ (q : ℝ) ^ (11 : ℕ) := by
    have : (2 : ℝ) ^ (11 : ℕ) ≤ (q : ℝ) ^ (11 : ℕ) := pow_le_pow_left₀ (by norm_num) hq2R 11
    norm_num at this; exact this
  have hβ_pos : 0 < β := by dsimp only [β]; positivity
  have hβ_le : β ≤ 1 / 2048 := by
    dsimp only [β]; rw [one_div]; exact inv_anti₀ (by norm_num) hq11_ge
  have hX_inv : 1 / (X : ℝ) ≤ 1 / 256 := by
    have hXR : (256 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    exact one_div_le_one_div_of_le (by norm_num) hXR
  have h1516 : 15 / 16 < 1 - β - 1 / (X : ℝ) := by linarith
  have h1mβ : 0 < 1 - β := by linarith
  have hratio : 15 * β / (1 - β) ≤ 1 / (2 * (q : ℝ)) := by
    rw [div_le_div_iff₀ h1mβ (by positivity)]
    have hq10 : (1024 : ℝ) ≤ (q : ℝ) ^ (10 : ℕ) := by
      have : (2 : ℝ) ^ (10 : ℕ) ≤ (q : ℝ) ^ (10 : ℕ) := pow_le_pow_left₀ (by norm_num) hq2R 10
      norm_num at this; exact this
    have hq11 : (30 * (q : ℝ) + 1) ≤ (q : ℝ) ^ (11 : ℕ) := by
      have hmul : (q : ℝ) * (1024 : ℝ) ≤ (q : ℝ) * (q : ℝ) ^ (10 : ℕ) :=
        mul_le_mul_of_nonneg_left hq10 (by linarith)
      rw [← pow_succ', show (10 + 1 : ℕ) = 11 by norm_num] at hmul
      linarith
    have hmulβ : (30 * (q : ℝ) + 1) * β ≤ 1 := by
      dsimp only [β]
      rw [mul_inv_le_iff₀ (by positivity), one_mul]
      exact hq11
    linarith
  have h1_div : 1 / (1 - β) ≤ 2 := by
    rw [div_le_iff₀ h1mβ]; linarith
  exact ⟨⟨hΔ_pos, hΔ_le⟩, ⟨hK_posR, hK_ge1⟩, hh_le, hstep_le, hexp_le,
    ⟨hβ_pos, hβ_le⟩, h1516, hratio, h1_div⟩

/-- Prefix conditional expectation martingale `A_j(u) = E[Y | x_1 = u_1, ..., x_j = u_j]` for
    i.i.d. draws `x_1, ..., x_K` (`sec_general_st.tex` L77–80). -/
def prefixMartingale {Ω : Type*} (K : ℕ) (val : Ω → ℝ) (μ s' c₀ : ℝ)
    (j : ℕ) (u : Fin j → Ω) : ℝ :=
  s' * ((K : ℝ)⁻¹ * ((∑ t : Fin j, val (u t)) + ((K - j : ℕ) : ℝ) * μ) - c₀)

/-- Conditional one-sided Hoeffding tails of `Y - A_j` at distance `Δ / 4` given ANY prefix `u`
    of length `j ≤ K` (`sec_general_st.tex` L80–82). -/
lemma prefix_hoeffding_tails {Ω : Type*} [Fintype Ω]
    (ν : ProbDistribution Ω) (val : Ω → ℝ)
    (hval : ∀ ω, -1 ≤ val ω ∧ val ω ≤ 1)
    {K j : ℕ} (hK : 0 < K) (hj : j ≤ K)
    {s' c₀ Δ : ℝ} (hs' : s' = 1 ∨ s' = -1) (hΔ : 0 < Δ)
    (u : Fin j → Ω) :
    let μ := probExpect ν val
    let ν_rem := probProdPi (fun _ : Fin (K - j) => ν)
    let Y : (Fin (K - j) → Ω) → ℝ :=
      fun v => prefixMartingale K val μ s' c₀ K (splitEquiv K j hj (u, v))
    let A_u : ℝ := prefixMartingale K val μ s' c₀ j u
    probEvent ν_rem (fun v => Δ / 4 ≤ Y v - A_u) ≤ Real.exp (-(K : ℝ) * Δ ^ 2 / 32) ∧
    probEvent ν_rem (fun v => Δ / 4 ≤ A_u - Y v) ≤ Real.exp (-(K : ℝ) * Δ ^ 2 / 32) := by
  intro μ ν_rem Y A_u
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hdiff_eq : ∀ v : Fin (K - j) → Ω,
      Y v - A_u = (K : ℝ)⁻¹ * ∑ t : Fin (K - j), (s' * val (v t) - s' * μ) := by
    intro v
    dsimp only [Y, A_u, prefixMartingale]
    rw [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero, sum_splitEquiv val K j hj u v,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    ring
  by_cases hjK : j = K
  · -- Zero remaining draws: `Y v - A_u = 0`, so both events at distance `Δ / 4 > 0` are empty!
    have hY0 : ∀ v : Fin (K - j) → Ω, Y v - A_u = 0 := by
      intro v
      rw [hdiff_eq v]
      have : IsEmpty (Fin (K - j)) := ⟨fun t => by have := t.isLt; omega⟩
      simp
    constructor
    · have hemp : probEvent ν_rem (fun v => Δ / 4 ≤ Y v - A_u) = 0 := by
        unfold probEvent
        refine Finset.sum_eq_zero fun v hv => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        rw [hY0 v] at hv; linarith
      rw [hemp]; exact (Real.exp_pos _).le
    · have hemp : probEvent ν_rem (fun v => Δ / 4 ≤ A_u - Y v) = 0 := by
        unfold probEvent
        refine Finset.sum_eq_zero fun v hv => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        have : A_u - Y v = 0 := by linarith [hY0 v]
        linarith
      rw [hemp]; exact (Real.exp_pos _).le
  · -- `r := K - j > 0`: apply `hoeffding_finset` on the `r` independent remaining draws
    have hr_pos : 0 < K - j := by omega
    have hr_posR : (0 : ℝ) < ((K - j : ℕ) : ℝ) := Nat.cast_pos.mpr hr_pos
    have hr_leK : ((K - j : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.sub_le K j
    have hV_eq : ∑ _t : Fin (K - j), ((1 : ℝ) - (-1 : ℝ)) ^ 2 = 4 * ((K - j : ℕ) : ℝ) := by
      simp [Finset.sum_const, Finset.card_univ]; ring
    have hV_pos : 0 < ∑ _t : Fin (K - j), ((1 : ℝ) - (-1 : ℝ)) ^ 2 := by rw [hV_eq]; positivity
    have hexp_mono :
        Real.exp (-2 * ((K : ℝ) * (Δ / 4)) ^ 2 / ∑ _t : Fin (K - j), ((1 : ℝ) - (-1 : ℝ)) ^ 2) ≤
        Real.exp (-(K : ℝ) * Δ ^ 2 / 32) := by
      rw [hV_eq]
      refine Real.exp_le_exp.mpr ?_
      have h1 : (K : ℝ) * Δ ^ 2 / 32 ≤ 2 * ((K : ℝ) * (Δ / 4)) ^ 2 / (4 * ((K - j : ℕ) : ℝ)) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have hKΔ2 : 0 ≤ (K : ℝ) * Δ ^ 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hr_leK hKΔ2]
      have hneg1 : -2 * ((K : ℝ) * (Δ / 4)) ^ 2 / (4 * ((K - j : ℕ) : ℝ)) =
          -(2 * ((K : ℝ) * (Δ / 4)) ^ 2 / (4 * ((K - j : ℕ) : ℝ))) := by ring
      have hneg2 : -(K : ℝ) * Δ ^ 2 / 32 = -((K : ℝ) * Δ ^ 2 / 32) := by ring
      linarith
    have hbound_pos : ∀ (_t : Fin (K - j)) (ω : Ω), (-1 : ℝ) ≤ s' * val ω ∧ s' * val ω ≤ 1 := by
      intro _ ω
      rcases hval ω with ⟨h1, h2⟩
      rcases hs' with rfl | rfl <;> constructor <;> linarith
    have hbound_neg : ∀ (_t : Fin (K - j)) (ω : Ω), (-1 : ℝ) ≤ -(s' * val ω) ∧ -(s' * val ω) ≤ 1 := by
      intro _ ω
      rcases hbound_pos ⟨0, hr_pos⟩ ω with ⟨h1, h2⟩
      constructor <;> linarith
    have hmean_pos : probExpect ν (fun ω => s' * val ω) = s' * μ := by
      dsimp only [μ]; exact probExpect_smul ν s' val
    have hmean_neg : probExpect ν (fun ω => -(s' * val ω)) = -(s' * μ) := by
      have : (fun ω => -(s' * val ω)) = (fun ω => (-s') * val ω) := by funext ω; ring
      rw [this, probExpect_smul ν (-s') val]; dsimp only [μ]; ring
    constructor
    · have hhoef := hoeffding_finset (m := K - j) (fun _ => ν) (fun _ ω => s' * val ω)
        (fun _ => -1) (fun _ => 1) hbound_pos (t := (K : ℝ) * (Δ / 4)) (by positivity) hV_pos
      refine le_trans ?_ (hhoef.trans hexp_mono)
      refine probEvent_mono ν_rem fun v hv => ?_
      simp only [hmean_pos]
      rw [hdiff_eq v, inv_mul_eq_div, le_div_iff₀ hKpos] at hv
      linarith
    · have hhoef := hoeffding_finset (m := K - j) (fun _ => ν) (fun _ ω => -(s' * val ω))
        (fun _ => -1) (fun _ => 1) hbound_neg (t := (K : ℝ) * (Δ / 4)) (by positivity) hV_pos
      refine le_trans ?_ (hhoef.trans hexp_mono)
      refine probEvent_mono ν_rem fun v hv => ?_
      simp only [hmean_neg]
      have hneg_sum : ∑ t : Fin (K - j), (-(s' * val (v t)) - -(s' * μ)) =
          -(∑ t : Fin (K - j), (s' * val (v t) - s' * μ)) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hneg_sum]
      have hv' : Δ / 4 ≤ -(Y v - A_u) := by linarith
      rw [hdiff_eq v, inv_mul_eq_div, ← neg_div, le_div_iff₀ hKpos] at hv'
      linarith

/-- **Stopping-time prefix-martingale tail ratio (`sec_general_st.tex` L76–93):**
    Revealing i.i.d. draws `x_1, ..., x_K` one by one and stopping at the first `j` where
    `A_j = E[Y | x_1..x_j] ≥ Δ / 2` (with `A_0 < Δ / 2` and step size `2 / K ≤ Δ / 32`),
    the crossing probability `P` satisfies
    `(1 - β) * P ≤ Pr[Y > h]` and `Pr[Y > Δ - h] ≤ β * P`. -/
theorem stopping_martingale_tail_ratio {Ω : Type*} [Fintype Ω]
    (ν : ProbDistribution Ω) (val : Ω → ℝ)
    (hval : ∀ ω, -1 ≤ val ω ∧ val ω ≤ 1)
    {K : ℕ} (hK : 0 < K)
    {s' c₀ Δ h β : ℝ} (hs' : s' = 1 ∨ s' = -1)
    (hΔ : 0 < Δ) (hh_le : h ≤ Δ / 32) (hstep : 2 / (K : ℝ) ≤ Δ / 32)
    (hβ_exp : Real.exp (-(K : ℝ) * Δ ^ 2 / 32) ≤ β)
    (hA0 : s' * (probExpect ν val - c₀) < Δ / 2) :
    let μ_K := probProdPi (fun _ : Fin K => ν)
    let Y : (Fin K → Ω) → ℝ := fun x => s' * ((K : ℝ)⁻¹ * (∑ t : Fin K, val (x t)) - c₀)
    ∃ P : ℝ, 0 ≤ P ∧
      (1 - β) * P ≤ probEvent μ_K (fun x => h < Y x) ∧
      probEvent μ_K (fun x => Δ - h < Y x) ≤ β * P := by
  classical
  intro μ_K Y
  set μ := probExpect ν val
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hμ_bounds : -1 ≤ μ ∧ μ ≤ 1 := by
    constructor
    · calc (-1 : ℝ) = probExpect ν (fun _ => -1) := (probExpect_const ν (-1)).symm
        _ ≤ probExpect ν val := probExpect_mono ν fun ω => (hval ω).1
    · calc probExpect ν val ≤ probExpect ν (fun _ => 1) := probExpect_mono ν fun ω => (hval ω).2
        _ = 1 := probExpect_const ν 1
  -- First-crossing predicate at step `j : Fin (K + 1)` on prefix `u : Fin j.val → Ω`
  let firstCross : (j : Fin (K + 1)) → (Fin j.val → Ω) → Prop :=
    fun j u =>
      Δ / 2 ≤ prefixMartingale K val μ s' c₀ j.val u ∧
      ∀ l : Fin j.val,
        prefixMartingale K val μ s' c₀ l.val (fun t => u ⟨t.val, lt_trans t.isLt l.isLt⟩) < Δ / 2
  let crossSlice : Fin (K + 1) → Finset (Fin K → Ω) :=
    fun j => Finset.univ.filter (fun x => firstCross j (prefixOf K j.val (Nat.le_of_lt_succ j.isLt) x))
  let crossAll : Finset (Fin K → Ω) := Finset.univ.biUnion crossSlice
  -- Pairwise disjointness of `crossSlice j`
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (K + 1))) crossSlice := by
    intro j₁ _ j₂ _ hne
    change Disjoint (crossSlice j₁) (crossSlice j₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [crossSlice, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hlt2 := hx₂.2 ⟨j₁.val, hlt⟩
      have heq : (fun t : Fin j₁.val => prefixOf K j₂.val (Nat.le_of_lt_succ j₂.isLt) x
          ⟨t.val, lt_trans t.isLt hlt⟩) = prefixOf K j₁.val (Nat.le_of_lt_succ j₁.isLt) x := rfl
      rw [heq] at hlt2
      linarith [hx₁.1]
    · have hlt1 := hx₁.2 ⟨j₂.val, hgt⟩
      have heq : (fun t : Fin j₂.val => prefixOf K j₁.val (Nat.le_of_lt_succ j₁.isLt) x
          ⟨t.val, lt_trans t.isLt hgt⟩) = prefixOf K j₂.val (Nat.le_of_lt_succ j₂.isLt) x := rfl
      rw [heq] at hlt1
      linarith [hx₂.1]
  -- Overshoot bound at any first-crossing prefix `u`: `Δ/2 ≤ A_j(u) < Δ/2 + Δ/32`
  have hovershoot : ∀ (j : Fin (K + 1)) (u : Fin j.val → Ω),
      firstCross j u →
      Δ / 2 ≤ prefixMartingale K val μ s' c₀ j.val u ∧
      prefixMartingale K val μ s' c₀ j.val u < Δ / 2 + Δ / 32 := by
    intro j u hfc
    refine ⟨hfc.1, ?_⟩
    have hj_pos : 0 < j.val := by
      by_contra h0
      have hj0 : j.val = 0 := by omega
      have hge := hfc.1
      have hA_zero : prefixMartingale K val μ s' c₀ j.val u = s' * (μ - c₀) := by
        unfold prefixMartingale
        have hsum0 : ∑ t : Fin j.val, val (u t) = 0 :=
          Finset.sum_eq_zero fun t _ => (Nat.not_lt_zero t.val (hj0 ▸ t.isLt)).elim
        rw [hsum0, zero_add, hj0, Nat.sub_zero, ← mul_assoc, inv_mul_cancel₀ hKpos.ne', one_mul]
      rw [hA_zero] at hge
      linarith
    let prev : Fin j.val := ⟨j.val - 1, by omega⟩
    have hprev_lt := hfc.2 prev
    -- Step size `A_j(u) - A_{j-1}(u) = (s' / K) * (val (u prev) - μ) ≤ 2 / K ≤ Δ / 32`
    have hstep_eq :
        prefixMartingale K val μ s' c₀ j.val u -
          prefixMartingale K val μ s' c₀ prev.val (fun t => u ⟨t.val, lt_trans t.isLt prev.isLt⟩) =
        s' * (K : ℝ)⁻¹ * (val (u prev) - μ) := by
      unfold prefixMartingale
      have hj_eq : j.val = prev.val + 1 := by dsimp only [prev]; omega
      have hsum_split :
          ∑ t : Fin j.val, val (u t) =
            (∑ t : Fin prev.val, val (u ⟨t.val, lt_trans t.isLt prev.isLt⟩)) + val (u prev) := by
        have hpart : (Finset.univ : Finset (Fin j.val)) =
            Finset.univ.filter (fun t : Fin j.val => t.val < prev.val) ∪ {prev} := by
          ext t; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
            Finset.mem_singleton, true_iff]
          by_cases hlt : t.val < prev.val
          · exact Or.inl hlt
          · right; apply Fin.ext; dsimp only [prev] at hlt ⊢; omega
        have hdisj_p : Disjoint (Finset.univ.filter (fun t : Fin j.val => t.val < prev.val)) {prev} := by
          rw [Finset.disjoint_singleton_right, Finset.mem_filter]; omega
        conv_lhs => rw [hpart, Finset.sum_union hdisj_p, Finset.sum_singleton]
        congr 1
        refine Finset.sum_bij (fun (t : Fin j.val) ht => ⟨t.val, (Finset.mem_filter.mp ht).2⟩)
          ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro t₁ _ t₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin prev.val → ℕ) h)
        · intro s _; exact ⟨⟨s.val, lt_trans s.isLt prev.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.isLt⟩, Fin.ext rfl⟩
        · intro t _; rfl
      have hsub_eq : ((K - prev.val : ℕ) : ℝ) = ((K - j.val : ℕ) : ℝ) + 1 := by
        have h1 : K - prev.val = (K - j.val) + 1 := by
          have := Nat.le_of_lt_succ j.isLt; dsimp only [prev]; omega
        rw [h1, Nat.cast_add, Nat.cast_one]
      rw [hsum_split, hsub_eq]
      ring
    have hstep_abs : s' * (K : ℝ)⁻¹ * (val (u prev) - μ) ≤ 2 / (K : ℝ) := by
      have hdiff_le : |val (u prev) - μ| ≤ 2 := abs_le.mpr ⟨by linarith [(hval (u prev)).1, hμ_bounds.2],
        by linarith [(hval (u prev)).2, hμ_bounds.1]⟩
      have hs'_abs : |s'| = 1 := by rcases hs' with rfl | rfl <;> norm_num
      calc s' * (K : ℝ)⁻¹ * (val (u prev) - μ)
          ≤ |s' * (K : ℝ)⁻¹ * (val (u prev) - μ)| := le_abs_self _
        _ = (K : ℝ)⁻¹ * |val (u prev) - μ| := by
            rw [abs_mul, abs_mul, hs'_abs, one_mul, abs_of_pos (inv_pos.mpr hKpos)]
        _ ≤ (K : ℝ)⁻¹ * 2 := mul_le_mul_of_nonneg_left hdiff_le (inv_pos.mpr hKpos).le
        _ = 2 / (K : ℝ) := by ring
    linarith
  -- Define `P := ∑ x ∈ crossAll, μ_K x`
  set P : ℝ := ∑ x ∈ crossAll, (μ_K x : ℝ)
  have hP_eq : P = ∑ j : Fin (K + 1), ∑ x ∈ crossSlice j, (μ_K x : ℝ) :=
    Finset.sum_biUnion hdisj
  have hP_nn : 0 ≤ P := Finset.sum_nonneg fun x _ => prob_nonneg μ_K x
  -- Per-slice lower and upper bounds via `splitEquiv` + `prefix_hoeffding_tails`
  have hslice_bounds : ∀ j : Fin (K + 1),
      (1 - β) * (∑ x ∈ crossSlice j, (μ_K x : ℝ)) ≤
        ∑ x ∈ (crossSlice j).filter (fun x => h < Y x), (μ_K x : ℝ) ∧
      ∑ x ∈ (crossSlice j).filter (fun x => Δ - h < Y x), (μ_K x : ℝ) ≤
        β * (∑ x ∈ crossSlice j, (μ_K x : ℝ)) := by
    intro j
    have hj : j.val ≤ K := Nat.le_of_lt_succ j.isLt
    let e := splitEquiv (α := Ω) K j.val hj
    let μ_j := probProdPi (fun _ : Fin j.val => ν)
    let μ_rem := probProdPi (fun _ : Fin (K - j.val) => ν)
    have hY_eq : ∀ u v, Y (e (u, v)) = prefixMartingale K val μ s' c₀ K (e (u, v)) := by
      intro u v
      simp only [Y, prefixMartingale, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    -- Rewrite any `crossSlice j` sum as sum over `(u, v)` with `firstCross j u`
    have hslice_sum : ∀ (Q : (Fin K → Ω) → Prop) [DecidablePred Q],
        ∑ x ∈ (crossSlice j).filter Q, (μ_K x : ℝ) =
        ∑ u ∈ Finset.univ.filter (firstCross j), (μ_j u : ℝ) *
          probEvent μ_rem (fun v => Q (e (u, v))) := by
      intro Q _
      have h1 : ∑ x : Fin K → Ω, (if x ∈ crossSlice j ∧ Q x then (μ_K x : ℝ) else 0) =
          ∑ p : (Fin j.val → Ω) × (Fin (K - j.val) → Ω),
            if e p ∈ crossSlice j ∧ Q (e p) then (μ_K (e p) : ℝ) else 0 :=
        (Equiv.sum_comp e (fun x => if x ∈ crossSlice j ∧ Q x then (μ_K x : ℝ) else 0)).symm
      rw [show ∑ x ∈ (crossSlice j).filter Q, (μ_K x : ℝ) =
          ∑ x : Fin K → Ω, (if x ∈ crossSlice j ∧ Q x then (μ_K x : ℝ) else 0) by
        rw [← Finset.sum_filter]; congr 1; ext x; simp]
      rw [h1, Fintype.sum_prod_type]
      have hu_rew : ∀ u : Fin j.val → Ω,
          ∑ v : Fin (K - j.val) → Ω,
            (if e (u, v) ∈ crossSlice j ∧ Q (e (u, v)) then (μ_K (e (u, v)) : ℝ) else 0) =
          if firstCross j u then (μ_j u : ℝ) * probEvent μ_rem (fun v => Q (e (u, v))) else 0 := by
        intro u
        by_cases hfc : firstCross j u
        · simp only [hfc, ↓reduceIte]
          unfold probEvent
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun v _ => ?_
          have hmem : e (u, v) ∈ crossSlice j := by
            simp only [crossSlice, Finset.mem_filter, Finset.mem_univ, true_and]
            rwa [prefixOf_splitEquiv]
          by_cases hq : Q (e (u, v))
          · simp only [hmem, hq, and_self, ↓reduceIte]
            exact probProdPi_split ν K j.val hj u v
          · simp [hmem, hq]
        · simp only [hfc, ↓reduceIte]
          refine Finset.sum_eq_zero fun v _ => ?_
          have hnot : e (u, v) ∉ crossSlice j := by
            simp only [crossSlice, Finset.mem_filter, Finset.mem_univ, true_and]
            rwa [prefixOf_splitEquiv]
          simp [hnot]
      simp_rw [hu_rew]
      rw [← Finset.sum_filter]
    have hslice_tot : ∑ x ∈ crossSlice j, (μ_K x : ℝ) =
        ∑ u ∈ Finset.univ.filter (firstCross j), (μ_j u : ℝ) := by
      have h := hslice_sum (fun _ => True)
      have htrue : (crossSlice j).filter (fun _ => True) = crossSlice j := by ext x; simp
      rw [htrue] at h
      rw [h]
      refine Finset.sum_congr rfl fun u _ => ?_
      have h1 : probEvent μ_rem (fun _ => True) = 1 := by
        unfold probEvent; simp [μ_rem.normalized]
      rw [h1, mul_one]
    constructor
    · rw [hslice_sum (fun x => h < Y x), hslice_tot, Finset.mul_sum]
      refine Finset.sum_le_sum fun u hu => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hov := hovershoot j u hu
      have htail := (prefix_hoeffding_tails ν val hval hK hj hs' (c₀ := c₀) hΔ u).2.trans hβ_exp
      have hcompl : probEvent μ_rem (fun v => ¬ (h < Y (e (u, v)))) ≤ β := by
        refine (probEvent_mono μ_rem fun v hv => ?_).trans htail
        push Not at hv
        change Δ / 4 ≤ prefixMartingale K val μ s' c₀ j.val u - prefixMartingale K val μ s' c₀ K (e (u, v))
        rw [← hY_eq u v]
        linarith
      have hsum1 : probEvent μ_rem (fun v => h < Y (e (u, v))) +
          probEvent μ_rem (fun v => ¬ (h < Y (e (u, v)))) = 1 := by
        unfold probEvent
        rw [Finset.sum_filter_add_sum_filter_not, μ_rem.normalized]
      have hge : 1 - β ≤ probEvent μ_rem (fun v => h < Y (e (u, v))) := by linarith
      have := mul_le_mul_of_nonneg_left hge (prob_nonneg μ_j u)
      linarith
    · rw [hslice_sum (fun x => Δ - h < Y x), hslice_tot, Finset.mul_sum]
      refine Finset.sum_le_sum fun u hu => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hov := hovershoot j u hu
      have htail := (prefix_hoeffding_tails ν val hval hK hj hs' (c₀ := c₀) hΔ u).1.trans hβ_exp
      have hle : probEvent μ_rem (fun v => Δ - h < Y (e (u, v))) ≤ β := by
        refine (probEvent_mono μ_rem fun v hv => ?_).trans htail
        change Δ / 4 ≤ prefixMartingale K val μ s' c₀ K (e (u, v)) - prefixMartingale K val μ s' c₀ j.val u
        rw [← hY_eq u v]
        linarith
      have := mul_le_mul_of_nonneg_left hle (prob_nonneg μ_j u)
      linarith
  refine ⟨P, hP_nn, ?_, ?_⟩
  · -- `(1 - β) * P ≤ Pr[Y > h]`
    have hsum_low : (1 - β) * P ≤
        ∑ j : Fin (K + 1), ∑ x ∈ (crossSlice j).filter (fun x => h < Y x), (μ_K x : ℝ) := by
      rw [hP_eq, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => (hslice_bounds j).1
    have hdisj_sub : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (K + 1)))
        (fun j => (crossSlice j).filter (fun x => h < Y x)) := by
      intro j₁ hj₁ j₂ hj₂ hne
      exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (hdisj hj₁ hj₂ hne)
    rw [← Finset.sum_biUnion hdisj_sub] at hsum_low
    refine hsum_low.trans ?_
    unfold probEvent
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => prob_nonneg μ_K x)
    intro x hx
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter] at hx ⊢
    rcases hx with ⟨_, _, hgt⟩
    exact hgt
  · -- `Pr[Y > Δ - h] ≤ β * P`
    have hsum_up :
        ∑ j : Fin (K + 1), ∑ x ∈ (crossSlice j).filter (fun x => Δ - h < Y x), (μ_K x : ℝ) ≤
        β * P := by
      rw [hP_eq, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => (hslice_bounds j).2
    have hdisj_sub : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (K + 1)))
        (fun j => (crossSlice j).filter (fun x => Δ - h < Y x)) := by
      intro j₁ hj₁ j₂ hj₂ hne
      exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (hdisj hj₁ hj₂ hne)
    rw [← Finset.sum_biUnion hdisj_sub] at hsum_up
    refine le_trans ?_ hsum_up
    unfold probEvent
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => prob_nonneg μ_K x)
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    -- Since `A_K(x) = Y(x) > Δ - h > Δ / 2`, `x` crosses at some minimal index `j₀ ≤ K`
    have hex : ∃ n : ℕ, ∃ hn : n ≤ K, Δ / 2 ≤ prefixMartingale K val μ s' c₀ n (prefixOf K n hn x) := by
      refine ⟨K, le_rfl, ?_⟩
      have hAK : prefixMartingale K val μ s' c₀ K (prefixOf K K le_rfl x) = Y x := by
        simp only [prefixMartingale, Y, prefixOf, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
      rw [hAK]; linarith
    let n₀ := Nat.find hex
    have hn₀_spec := Nat.find_spec hex
    rcases hn₀_spec with ⟨hn₀_le, hn₀_ge⟩
    let j₀ : Fin (K + 1) := ⟨n₀, Nat.lt_succ_of_le hn₀_le⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    refine ⟨j₀, ?_, hx⟩
    simp only [crossSlice, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hn₀_ge, fun l => ?_⟩
    by_contra hge; push Not at hge
    have hl_le : l.val ≤ K := le_trans l.isLt.le hn₀_le
    have hmin := Nat.find_min hex l.isLt
    exact hmin ⟨hl_le, hge⟩

/-- Stage alarm probability `α_i = Pr[s_i * (z_i - p_i) > k * Δ]` for label `i` at stage `k`. -/
def stageAlarmProb {M : ℕ} {Y : Type*} [Fintype Y]
    (p_read : Fin M → ProbDistribution Y) (z : Y → ℝ)
    (p : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (s : Fin M → ℝ) (i : Fin M) : ℝ :=
  probEvent (p_read i) (fun y => (k : ℝ) * Δ < s i * (z y - p i))

/-- Total stage alarm potential `Φ_k(s) = ∑_{i=1}^M α_i` (`sec_general_st.tex` L41). -/
def stagePotential {M : ℕ} {Y : Type*} [Fintype Y]
    (p_read : Fin M → ProbDistribution Y) (z : Y → ℝ)
    (p : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (s : Fin M → ℝ) : ℝ :=
  ∑ i : Fin M, stageAlarmProb p_read z p Δ k s i

/-- Next stage sign choice: reverse `s_i` if `h_hat i > 1/4`, else keep `s_i` (`sec_general_st.tex` L43). -/
def stageNextSign {M : ℕ} (s h_hat : Fin M → ℝ) : Fin M → ℝ :=
  fun i => if (1 / 4 : ℝ) < h_hat i then -s i else s i

/-- **Lemma H.2, Part (1) — Commitment alarm (`sec_general_st.tex` L48, L94–97):**
    If any covered mean `μ_{i₀}` is lost at commitment (`s_{i₀} * (μ_{i₀} - p_{i₀}) > w / 4`),
    then `Φ_L ≥ 15 / 16`. -/
theorem lem_interval_stage_commit {M L q X K : ℕ} {w : ℝ} {Ω Y : Type*}
    [Fintype Ω] [DecidableEq Ω] [Fintype Y] [DecidableEq Y]
    (hw0 : 0 < w) (hw2 : w ≤ 2) (hq : 2 ≤ q) (hX : 256 ≤ X)
    (hK_bound : 256 * Real.logb 2 (q : ℝ) ≤ (K : ℝ) * (w / (4 * ((L : ℝ) + 1))) ^ 2)
    (ν : Fin M → ProbDistribution Ω)
    (val : Fin M → Ω → ℝ) (hval : ∀ i ω, -1 ≤ val i ω ∧ val i ω ≤ 1)
    (p_read : Fin M → ProbDistribution Y) (z : Y → ℝ)
    (hcouple : ∀ i : Fin M,
      ∃ π : ProbDistribution (Y × (Fin K → Ω)),
        probMap Prod.fst π = p_read i ∧
        probMap Prod.snd π = probProdPi (fun _ : Fin K => ν i) ∧
        probEvent π (fun q => 1 / (2 * Real.sqrt (K : ℝ)) <
            |z q.1 - (K : ℝ)⁻¹ * ∑ t : Fin K, val i (q.2 t)|) ≤ 1 / (X : ℝ))
    (p s : Fin M → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hlost : ∃ i₀ : Fin M, w / 4 < s i₀ * (probExpect (ν i₀) (val i₀) - p i₀)) :
    let Δ : ℝ := w / (4 * ((L : ℝ) + 1))
    (15 / 16 : ℝ) ≤ stagePotential p_read z p Δ L s := by
  intro Δ
  have hp := interval_stage_params hw0 hw2 hq hX hK_bound
  rcases hp with ⟨⟨hΔ_pos, _⟩, ⟨hK_posR, hK_ge1⟩, hh_le, _, hexp_le, _, h1516, _, _⟩
  set h : ℝ := 1 / (2 * Real.sqrt (K : ℝ))
  set β : ℝ := ((q : ℝ) ^ (11 : ℕ))⁻¹
  rcases hlost with ⟨i₀, hi₀⟩
  obtain ⟨π, hπ1, hπ2, hπ_bad⟩ := hcouple i₀
  have hL1Δ : w / 4 = ((L : ℝ) + 1) * Δ := by
    dsimp only [Δ]
    have hL1 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    field_simp [hL1.ne']
  set μ := probExpect (ν i₀) (val i₀)
  set μ_K := probProdPi (fun _ : Fin K => ν i₀)
  -- Ideal `K`-copy average satisfies `Pr[s i₀ * (avg - p i₀) ≤ L * Δ + h] ≤ β`
  have htail : probEvent μ_K
      (fun x => s i₀ * ((K : ℝ)⁻¹ * (∑ t : Fin K, val i₀ (x t)) - p i₀) ≤ (L : ℝ) * Δ + h) ≤ β := by
    have hhoef := (prefix_hoeffding_tails (ν i₀) (val i₀) (hval i₀) hK_ge1 (Nat.zero_le K)
      (hs i₀) (c₀ := p i₀) hΔ_pos (Fin.elim0 : Fin 0 → Ω)).2.trans hexp_le
    -- Convert `splitEquiv K 0` to `μ_K`
    have hEq : probEvent μ_K
        (fun x => s i₀ * ((K : ℝ)⁻¹ * (∑ t : Fin K, val i₀ (x t)) - p i₀) ≤ (L : ℝ) * Δ + h) =
        probEvent (probProdPi (fun _ : Fin (K - 0) => ν i₀))
          (fun v => s i₀ * ((K : ℝ)⁻¹ * (∑ t : Fin K, val i₀ (splitEquiv K 0 (Nat.zero_le K) (Fin.elim0, v) t)) - p i₀) ≤
            (L : ℝ) * Δ + h) := by
      let e0 : (Fin (K - 0) → Ω) ≃ (Fin K → Ω) :=
        { toFun := fun v => splitEquiv K 0 (Nat.zero_le K) (Fin.elim0, v)
          invFun := fun x => (splitEquiv K 0 (Nat.zero_le K)).symm x |>.2
          left_inv := fun v => by
            have := (splitEquiv K 0 (Nat.zero_le K)).left_inv (Fin.elim0, v)
            exact congrArg Prod.snd this
          right_inv := fun x => by
            dsimp only
            have heq : (Fin.elim0, ((splitEquiv K 0 (Nat.zero_le K)).symm x).2) =
                (splitEquiv K 0 (Nat.zero_le K)).symm x :=
              Prod.ext (funext fun t => Fin.elim0 t) rfl
            rw [heq, (splitEquiv K 0 (Nat.zero_le K)).apply_symm_apply] }
      unfold probEvent
      rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp e0]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hprob := probProdPi_split (ν i₀) K 0 (Nat.zero_le K) Fin.elim0 v
      have h1 : (probProdPi (fun _ : Fin 0 => ν i₀) Fin.elim0 : ℝ) = 1 := by simp [probProdPi_apply]
      rw [h1, one_mul] at hprob
      dsimp only [e0, Equiv.coe_fn_mk, μ_K]
      rw [hprob]
    rw [hEq]
    refine (probEvent_mono _ fun v hv => ?_).trans hhoef
    have hA0_eq : prefixMartingale K (val i₀) μ (s i₀) (p i₀) 0 Fin.elim0 = s i₀ * (μ - p i₀) := by
      unfold prefixMartingale
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, Nat.sub_zero]
      rw [← mul_assoc, inv_mul_cancel₀ hK_posR.ne', one_mul]
    have hY_eq : prefixMartingale K (val i₀) μ (s i₀) (p i₀) K
        (splitEquiv K 0 (Nat.zero_le K) (Fin.elim0, v)) =
        s i₀ * ((K : ℝ)⁻¹ * (∑ t : Fin K, val i₀ (splitEquiv K 0 (Nat.zero_le K) (Fin.elim0, v) t)) - p i₀) := by
      simp [prefixMartingale]
    change Δ / 4 ≤ prefixMartingale K (val i₀) μ (s i₀) (p i₀) 0 Fin.elim0 -
      prefixMartingale K (val i₀) μ (s i₀) (p i₀) K (splitEquiv K 0 (Nat.zero_le K) (Fin.elim0, v))
    rw [hA0_eq, hY_eq]
    linarith
  -- Transfer to `stageAlarmProb` via coupling `π`
  have halarm_ge : 1 - β - 1 / (X : ℝ) ≤ stageAlarmProb p_read z p Δ L s i₀ := by
    have hcompl_le : probEvent (p_read i₀) (fun y => ¬ ((L : ℝ) * Δ < s i₀ * (z y - p i₀))) ≤ β + 1 / (X : ℝ) := by
      have hm1 : probEvent (p_read i₀) (fun y => ¬ ((L : ℝ) * Δ < s i₀ * (z y - p i₀))) =
          probEvent π (fun q => ¬ ((L : ℝ) * Δ < s i₀ * (z q.1 - p i₀))) := by
        rw [← hπ1, probEvent_map]
      have hm2 : probEvent μ_K
          (fun x => s i₀ * ((K : ℝ)⁻¹ * (∑ t : Fin K, val i₀ (x t)) - p i₀) ≤ (L : ℝ) * Δ + h) =
          probEvent π (fun q => s i₀ * ((K : ℝ)⁻¹ * (∑ t : Fin K, val i₀ (q.2 t)) - p i₀) ≤ (L : ℝ) * Δ + h) := by
        rw [← hπ2, probEvent_map]
      rw [hm1]
      have hunion :
          probEvent π (fun q => ¬ ((L : ℝ) * Δ < s i₀ * (z q.1 - p i₀))) ≤
          probEvent π (fun q => s i₀ * ((K : ℝ)⁻¹ * (∑ t : Fin K, val i₀ (q.2 t)) - p i₀) ≤ (L : ℝ) * Δ + h) +
          probEvent π (fun q => h < |z q.1 - (K : ℝ)⁻¹ * ∑ t : Fin K, val i₀ (q.2 t)|) := by
        refine (probEvent_mono π fun q hq => ?_).trans (probEvent_union_le π _ _)
        by_contra hneither
        push Not at hq hneither
        rcases hneither with ⟨hgt, hclose⟩
        have hs_abs : |s i₀| = 1 := by rcases hs i₀ with h1 | h1 <;> simp [h1]
        have hdiff : |s i₀ * (z q.1 - p i₀) - s i₀ * ((K : ℝ)⁻¹ * (∑ t : Fin K, val i₀ (q.2 t)) - p i₀)| ≤ h := by
          have : s i₀ * (z q.1 - p i₀) - s i₀ * ((K : ℝ)⁻¹ * (∑ t : Fin K, val i₀ (q.2 t)) - p i₀) =
              s i₀ * (z q.1 - (K : ℝ)⁻¹ * ∑ t : Fin K, val i₀ (q.2 t)) := by ring
          rw [this, abs_mul, hs_abs, one_mul]; exact hclose
        have := (abs_le.mp hdiff).1
        linarith
      rw [← hm2] at hunion
      linarith
    have hsum1 : stageAlarmProb p_read z p Δ L s i₀ +
        probEvent (p_read i₀) (fun y => ¬ ((L : ℝ) * Δ < s i₀ * (z y - p i₀))) = 1 := by
      unfold stageAlarmProb probEvent
      rw [Finset.sum_filter_add_sum_filter_not, (p_read i₀).normalized]
    linarith
  have hsingle_le : stageAlarmProb p_read z p Δ L s i₀ ≤ stagePotential p_read z p Δ L s :=
    Finset.single_le_sum (f := stageAlarmProb p_read z p Δ L s)
      (fun i _ => Finset.sum_nonneg fun y _ => prob_nonneg (p_read i) y) (Finset.mem_univ i₀)
  linarith

/-- **Lemma H.2, Part (2) — Moving-cutoff contraction (`eq:soft-moments`, `sec_general_st.tex` L49–94):**
    For any stage `k : ℕ` and any estimates `h_hat : Fin M → ℝ`,
    `Φ_{k+1}(s') ≤ Φ_k(s) / (2 q) + #{i : |h_hat i - α_i / 2| ≥ 7/32} + 2 M / X`. -/
theorem lem_interval_stage_contract {M L q X K : ℕ} {w : ℝ} {Ω Y : Type*}
    [Fintype Ω] [DecidableEq Ω] [Fintype Y] [DecidableEq Y]
    (hw0 : 0 < w) (hw2 : w ≤ 2) (hq : 2 ≤ q) (hX : 256 ≤ X)
    (hK_bound : 256 * Real.logb 2 (q : ℝ) ≤ (K : ℝ) * (w / (4 * ((L : ℝ) + 1))) ^ 2)
    (ν : Fin M → ProbDistribution Ω)
    (val : Fin M → Ω → ℝ) (hval : ∀ i ω, -1 ≤ val i ω ∧ val i ω ≤ 1)
    (p_read : Fin M → ProbDistribution Y) (z : Y → ℝ)
    (hcouple : ∀ i : Fin M,
      ∃ π : ProbDistribution (Y × (Fin K → Ω)),
        probMap Prod.fst π = p_read i ∧
        probMap Prod.snd π = probProdPi (fun _ : Fin K => ν i) ∧
        probEvent π (fun q => 1 / (2 * Real.sqrt (K : ℝ)) <
            |z q.1 - (K : ℝ)⁻¹ * ∑ t : Fin K, val i (q.2 t)|) ≤ 1 / (X : ℝ))
    (p s h_hat : Fin M → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1) (k : ℕ) :
    let Δ : ℝ := w / (4 * ((L : ℝ) + 1))
    let s' := stageNextSign s h_hat
    let α := stageAlarmProb p_read z p Δ k s
    stagePotential p_read z p Δ (k + 1) s' ≤
      stagePotential p_read z p Δ k s / (2 * (q : ℝ)) +
      ((Finset.univ.filter (fun i : Fin M => (7 / 32 : ℝ) ≤ |h_hat i - α i / 2|)).card : ℝ) +
      2 * (M : ℝ) / (X : ℝ) := by
  intro Δ s' α
  have hp := interval_stage_params hw0 hw2 hq hX hK_bound
  rcases hp with ⟨⟨hΔ_pos, _⟩, ⟨hK_posR, hK_ge1⟩, hh_le, hstep_le, hexp_le,
    ⟨hβ_pos, hβ_le⟩, h1516, hratio, h1_div⟩
  set h : ℝ := 1 / (2 * Real.sqrt (K : ℝ))
  set β : ℝ := ((q : ℝ) ^ (11 : ℕ))⁻¹
  have h1mβ_pos : 0 < 1 - β := by linarith
  -- Per-label bound: if `|h_hat i - α i / 2| < 7/32`, then `α'_i ≤ α_i / (2 q) + 2 / X`
  have huncounted : ∀ i : Fin M, |h_hat i - α i / 2| < 7 / 32 →
      stageAlarmProb p_read z p Δ (k + 1) s' i ≤ α i / (2 * (q : ℝ)) + 2 / (X : ℝ) := by
    intro i hacc
    obtain ⟨π, hπ1, hπ2, hπ_bad⟩ := hcouple i
    set μ := probExpect (ν i) (val i)
    set μ_K := probProdPi (fun _ : Fin K => ν i)
    set c₀ : ℝ := p i + s i * (k : ℝ) * Δ
    have hs'_sign : s' i = 1 ∨ s' i = -1 := by
      dsimp only [s', stageNextSign]
      split_ifs <;> rcases hs i with h1 | h1 <;> simp [h1]
    have hs_sq : s i * s i = 1 := by rcases hs i with h1 | h1 <;> rw [h1] <;> norm_num
    have hs'_abs : |s' i| = 1 := by rcases hs'_sign with h1 | h1 <;> simp [h1]
    let Z_fn : Y → ℝ := fun y => s' i * (z y - c₀)
    let Y_fn : (Fin K → Ω) → ℝ := fun x => s' i * ((K : ℝ)⁻¹ * (∑ t : Fin K, val i (x t)) - c₀)
    -- Prediction error `p_err ≤ min(15/16, 15 * α i)` and coupling bounds
    have hpred : ∃ p_err : ℝ,
        p_err ≤ 15 / 16 ∧ p_err ≤ 15 * α i ∧
        probEvent μ_K (fun x => h < Y_fn x) ≤ p_err + 1 / (X : ℝ) ∧
        stageAlarmProb p_read z p Δ (k + 1) s' i ≤
          probEvent μ_K (fun x => Δ - h < Y_fn x) + 1 / (X : ℝ) := by
      have hα_nn : 0 ≤ α i := Finset.sum_nonneg fun y _ => prob_nonneg (p_read i) y
      -- Common coupling transfer for `α' ≤ Pr[Y > Δ - h] + 1/X`
      have hnext_couple :
          stageAlarmProb p_read z p Δ (k + 1) s' i ≤
            probEvent μ_K (fun x => Δ - h < Y_fn x) + 1 / (X : ℝ) := by
        have hm1 : stageAlarmProb p_read z p Δ (k + 1) s' i =
            probEvent π (fun q => ((k + 1 : ℕ) : ℝ) * Δ < s' i * (z q.1 - p i)) := by
          unfold stageAlarmProb; rw [← hπ1, probEvent_map]
        have hm2 : probEvent μ_K (fun x => Δ - h < Y_fn x) =
            probEvent π (fun q => Δ - h < Y_fn q.2) := by
          rw [← hπ2, probEvent_map]
        rw [hm1, hm2]
        refine le_trans (probEvent_mono π fun q hq_ev => ?_)
          ((probEvent_union_le π _ _).trans (add_le_add le_rfl hπ_bad))
        by_contra hneither; push Not at hneither
        rcases hneither with ⟨hYle, hclose⟩
        have hZ_gt_Δ : Δ < Z_fn q.1 := by
          dsimp only [Z_fn, c₀, s', stageNextSign] at hq_ev ⊢
          split_ifs at hq_ev ⊢ with hrev
          · have h1 : (-s i) * (z q.1 - (p i + s i * (k : ℝ) * Δ)) =
                (-s i) * (z q.1 - p i) + (s i * s i) * (k : ℝ) * Δ := by ring
            rw [h1, hs_sq, one_mul]
            push_cast at hq_ev
            have hk0 : (0 : ℝ) ≤ (k : ℝ) * Δ := by positivity
            linarith
          · have h1 : s i * (z q.1 - (p i + s i * (k : ℝ) * Δ)) =
                s i * (z q.1 - p i) - (s i * s i) * (k : ℝ) * Δ := by ring
            rw [h1, hs_sq, one_mul]
            push_cast at hq_ev
            linarith
        have hdiff : |Z_fn q.1 - Y_fn q.2| ≤ h := by
          have : Z_fn q.1 - Y_fn q.2 = s' i * (z q.1 - (K : ℝ)⁻¹ * ∑ t : Fin K, val i (q.2 t)) := by
            dsimp only [Z_fn, Y_fn]; ring
          rw [this, abs_mul, hs'_abs, one_mul]; exact hclose
        have := (abs_le.mp hdiff).2
        linarith
      by_cases hrev : (1 / 4 : ℝ) < h_hat i
      · -- Reverse case (`s' i = -s i`): `p_err = 1 - α i`
        have hs'_eq : s' i = -s i := by simp only [s', stageNextSign, hrev, ↓reduceIte]
        have hα_gt : 1 / 16 < α i := by
          have := (abs_lt.mp hacc).2; linarith
        refine ⟨1 - α i, by linarith, by linarith, ?_, hnext_couple⟩
        have hm1 : probEvent μ_K (fun x => h < Y_fn x) = probEvent π (fun q => h < Y_fn q.2) := by
          rw [← hπ2, probEvent_map]
        have hcompl : 1 - α i = probEvent π (fun q => ¬ ((k : ℝ) * Δ < s i * (z q.1 - p i))) := by
          have hmap : probEvent (p_read i) (fun y => ¬ ((k : ℝ) * Δ < s i * (z y - p i))) =
              probEvent π (fun q => ¬ ((k : ℝ) * Δ < s i * (z q.1 - p i))) := by
            rw [← hπ1, probEvent_map]
          rw [← hmap]
          have hsum1 : α i + probEvent (p_read i) (fun y => ¬ ((k : ℝ) * Δ < s i * (z y - p i))) = 1 := by
            unfold α stageAlarmProb probEvent
            rw [Finset.sum_filter_add_sum_filter_not, (p_read i).normalized]
          linarith
        rw [hm1, hcompl]
        refine le_trans (probEvent_mono π fun q hq_ev => ?_)
          ((probEvent_union_le π _ _).trans (add_le_add le_rfl hπ_bad))
        by_contra hneither; push Not at hneither
        rcases hneither with ⟨halt, hclose⟩
        have hZ_lt : Z_fn q.1 < 0 := by
          dsimp only [Z_fn, c₀]; rw [hs'_eq]
          have h1 : (-s i) * (z q.1 - (p i + s i * (k : ℝ) * Δ)) =
              (s i * s i) * (k : ℝ) * Δ - s i * (z q.1 - p i) := by ring
          rw [h1, hs_sq, one_mul]; linarith
        have hdiff : |Z_fn q.1 - Y_fn q.2| ≤ h := by
          have : Z_fn q.1 - Y_fn q.2 = s' i * (z q.1 - (K : ℝ)⁻¹ * ∑ t : Fin K, val i (q.2 t)) := by
            dsimp only [Z_fn, Y_fn]; ring
          rw [this, abs_mul, hs'_abs, one_mul]; exact hclose
        have := (abs_le.mp hdiff).1
        linarith
      · -- Keep case (`s' i = s i`): `p_err = α i`
        have hs'_eq : s' i = s i := by simp only [s', stageNextSign, hrev, ↓reduceIte]
        have hα_lt : α i < 15 / 16 := by
          have := (abs_lt.mp hacc).1; linarith
        refine ⟨α i, hα_lt.le, by linarith, ?_, hnext_couple⟩
        have hm1 : probEvent μ_K (fun x => h < Y_fn x) = probEvent π (fun q => h < Y_fn q.2) := by
          rw [← hπ2, probEvent_map]
        have hα_eq : α i = probEvent π (fun q => (k : ℝ) * Δ < s i * (z q.1 - p i)) := by
          unfold α stageAlarmProb; rw [← hπ1, probEvent_map]
        rw [hm1, hα_eq]
        refine le_trans (probEvent_mono π fun q hq_ev => ?_)
          ((probEvent_union_le π _ _).trans (add_le_add le_rfl hπ_bad))
        by_contra hneither; push Not at hneither
        rcases hneither with ⟨hle, hclose⟩
        have hZ_le : Z_fn q.1 ≤ 0 := by
          dsimp only [Z_fn, c₀]; rw [hs'_eq]
          have h1 : s i * (z q.1 - (p i + s i * (k : ℝ) * Δ)) =
              s i * (z q.1 - p i) - (s i * s i) * (k : ℝ) * Δ := by ring
          rw [h1, hs_sq, one_mul]; linarith
        have hdiff : |Z_fn q.1 - Y_fn q.2| ≤ h := by
          have : Z_fn q.1 - Y_fn q.2 = s' i * (z q.1 - (K : ℝ)⁻¹ * ∑ t : Fin K, val i (q.2 t)) := by
            dsimp only [Z_fn, Y_fn]; ring
          rw [this, abs_mul, hs'_abs, one_mul]; exact hclose
        have := (abs_le.mp hdiff).1
        linarith
    rcases hpred with ⟨p_err, hp_le1516, hp_le15α, hYh_le, hα'_le⟩
    -- Prove starting level `A_0 = s' i * (μ - c₀) < Δ / 2` (else `p_err ≥ 1 - β - 1/X > 15/16`)
    have hA0_lt : s' i * (μ - c₀) < Δ / 2 := by
      by_contra hge; push Not at hge
      have hhoef := (prefix_hoeffding_tails (ν i) (val i) (hval i) hK_ge1 (Nat.zero_le K)
        hs'_sign (c₀ := c₀) hΔ_pos (Fin.elim0 : Fin 0 → Ω)).2.trans hexp_le
      have hY_le_h : probEvent μ_K (fun x => ¬ (h < Y_fn x)) ≤ β := by
        let e0 : (Fin (K - 0) → Ω) ≃ (Fin K → Ω) :=
          { toFun := fun v => splitEquiv K 0 (Nat.zero_le K) (Fin.elim0, v)
            invFun := fun x => (splitEquiv K 0 (Nat.zero_le K)).symm x |>.2
            left_inv := fun v => congrArg Prod.snd ((splitEquiv K 0 (Nat.zero_le K)).left_inv (Fin.elim0, v))
            right_inv := fun x => by
              dsimp only
              have heq : (Fin.elim0, ((splitEquiv K 0 (Nat.zero_le K)).symm x).2) =
                  (splitEquiv K 0 (Nat.zero_le K)).symm x :=
                Prod.ext (funext fun t => Fin.elim0 t) rfl
              rw [heq, (splitEquiv K 0 (Nat.zero_le K)).apply_symm_apply] }
        have hEq : probEvent μ_K (fun x => ¬ (h < Y_fn x)) =
            probEvent (probProdPi (fun _ : Fin (K - 0) => ν i)) (fun v => ¬ (h < Y_fn (e0 v))) := by
          unfold probEvent
          rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp e0]
          refine Finset.sum_congr rfl fun v _ => ?_
          have hprob := probProdPi_split (ν i) K 0 (Nat.zero_le K) Fin.elim0 v
          have h1 : (probProdPi (fun _ : Fin 0 => ν i) Fin.elim0 : ℝ) = 1 := by simp [probProdPi_apply]
          rw [h1, one_mul] at hprob
          dsimp only [e0, Equiv.coe_fn_mk, μ_K]
          rw [hprob]
        rw [hEq]
        refine (probEvent_mono _ fun v hv => ?_).trans hhoef
        push Not at hv
        have hA0_eq : prefixMartingale K (val i) μ (s' i) c₀ 0 Fin.elim0 = s' i * (μ - c₀) := by
          unfold prefixMartingale
          simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, Nat.sub_zero]
          rw [← mul_assoc, inv_mul_cancel₀ hK_posR.ne', one_mul]
        have hY_eq : prefixMartingale K (val i) μ (s' i) c₀ K (e0 v) = Y_fn (e0 v) := by
          simp [prefixMartingale, Y_fn]
        change Δ / 4 ≤ prefixMartingale K (val i) μ (s' i) c₀ 0 Fin.elim0 -
          prefixMartingale K (val i) μ (s' i) c₀ K (e0 v)
        rw [hA0_eq, hY_eq]
        linarith
      have hsum1 : probEvent μ_K (fun x => h < Y_fn x) +
          probEvent μ_K (fun x => ¬ (h < Y_fn x)) = 1 := by
        unfold probEvent; rw [Finset.sum_filter_add_sum_filter_not, μ_K.normalized]
      linarith
    -- Apply `stopping_martingale_tail_ratio`
    obtain ⟨P, _, hP_low, hP_up⟩ :=
      stopping_martingale_tail_ratio (ν i) (val i) (hval i) hK_ge1 hs'_sign hΔ_pos
        hh_le hstep_le hexp_le hA0_lt
    have hP_le : P ≤ (p_err + 1 / (X : ℝ)) / (1 - β) :=
      (le_div_iff₀ h1mβ_pos).mpr (by linarith)
    have hα_nn : 0 ≤ α i := Finset.sum_nonneg fun y _ => prob_nonneg (p_read i) y
    calc stageAlarmProb p_read z p Δ (k + 1) s' i
        ≤ β * P + 1 / (X : ℝ) := by linarith
      _ ≤ β * ((p_err + 1 / (X : ℝ)) / (1 - β)) + 1 / (X : ℝ) := by
          nlinarith [mul_le_mul_of_nonneg_left hP_le hβ_pos.le]
      _ = (β / (1 - β)) * p_err + (1 / (1 - β)) * (1 / (X : ℝ)) := by
          field_simp [h1mβ_pos.ne']; ring
      _ ≤ (15 * β / (1 - β)) * α i + 2 * (1 / (X : ℝ)) := by
          have h1 : (β / (1 - β)) * p_err ≤ (15 * β / (1 - β)) * α i := by
            have hmul := mul_le_mul_of_nonneg_left hp_le15α (div_nonneg hβ_pos.le h1mβ_pos.le)
            have heq : (β / (1 - β)) * (15 * α i) = (15 * β / (1 - β)) * α i := by ring
            linarith
          have h2 : (1 / (1 - β)) * (1 / (X : ℝ)) ≤ 2 * (1 / (X : ℝ)) :=
            mul_le_mul_of_nonneg_right h1_div (by positivity)
          linarith
      _ ≤ (1 / (2 * (q : ℝ))) * α i + 2 / (X : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_right hratio hα_nn
          have heq : 2 * (1 / (X : ℝ)) = 2 / (X : ℝ) := by ring
          linarith
      _ = α i / (2 * (q : ℝ)) + 2 / (X : ℝ) := by ring
  -- Sum over all `i : Fin M`, charging `1` per inaccurate label
  unfold stagePotential
  calc ∑ i : Fin M, stageAlarmProb p_read z p Δ (k + 1) s' i
      ≤ ∑ i : Fin M, (α i / (2 * (q : ℝ)) +
          (if (7 / 32 : ℝ) ≤ |h_hat i - α i / 2| then (1 : ℝ) else 0) + 2 / (X : ℝ)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases herr : (7 / 32 : ℝ) ≤ |h_hat i - α i / 2|
        · simp only [herr, ↓reduceIte]
          have hle1 : stageAlarmProb p_read z p Δ (k + 1) s' i ≤ 1 := probEvent_le_one _ _
          have hα_nn : 0 ≤ α i / (2 * (q : ℝ)) :=
            div_nonneg (Finset.sum_nonneg fun y _ => prob_nonneg (p_read i) y) (by positivity)
          have hX_nn : 0 ≤ 2 / (X : ℝ) := by positivity
          linarith
        · simp only [herr, ↓reduceIte, add_zero]
          push Not at herr
          exact huncounted i herr
    _ = (∑ i : Fin M, α i) / (2 * (q : ℝ)) +
        ((Finset.univ.filter (fun i : Fin M => (7 / 32 : ℝ) ≤ |h_hat i - α i / 2|)).card : ℝ) +
        2 * (M : ℝ) / (X : ℝ) := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_filter,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        ring

/-- **Lemma H.2 (`lem:interval-stage`, `sec_general_st.tex` L47–98, Blueprint §4.4):**
    Combined commitment-alarm and moving-cutoff contraction lemma with explicit width bound
    `0 < w ∧ w ≤ 2`. -/
theorem lem_interval_stage {M L q X K : ℕ} {w : ℝ} {Ω Y : Type*}
    [Fintype Ω] [DecidableEq Ω] [Fintype Y] [DecidableEq Y]
    (hw0 : 0 < w) (hw2 : w ≤ 2) (hq : 2 ≤ q) (hX : 256 ≤ X)
    (hK_bound : 256 * Real.logb 2 (q : ℝ) ≤ (K : ℝ) * (w / (4 * ((L : ℝ) + 1))) ^ 2)
    (ν : Fin M → ProbDistribution Ω)
    (val : Fin M → Ω → ℝ) (hval : ∀ i ω, -1 ≤ val i ω ∧ val i ω ≤ 1)
    (p_read : Fin M → ProbDistribution Y) (z : Y → ℝ)
    (hcouple : ∀ i : Fin M,
      ∃ π : ProbDistribution (Y × (Fin K → Ω)),
        probMap Prod.fst π = p_read i ∧
        probMap Prod.snd π = probProdPi (fun _ : Fin K => ν i) ∧
        probEvent π (fun q => 1 / (2 * Real.sqrt (K : ℝ)) <
            |z q.1 - (K : ℝ)⁻¹ * ∑ t : Fin K, val i (q.2 t)|) ≤ 1 / (X : ℝ))
    (p : Fin M → ℝ) :
    let Δ : ℝ := w / (4 * ((L : ℝ) + 1))
    -- Part (1): Commitment alarm if any covered mean is lost
    (∀ (s : Fin M → ℝ), (∀ i, s i = 1 ∨ s i = -1) →
      (∃ i₀ : Fin M, w / 4 < s i₀ * (probExpect (ν i₀) (val i₀) - p i₀)) →
      (15 / 16 : ℝ) ≤ stagePotential p_read z p Δ L s) ∧
    -- Part (2): Moving-cutoff contraction `eq:soft-moments`
    (∀ (k : ℕ) (s h_hat : Fin M → ℝ), (∀ i, s i = 1 ∨ s i = -1) →
      stagePotential p_read z p Δ (k + 1) (stageNextSign s h_hat) ≤
        stagePotential p_read z p Δ k s / (2 * (q : ℝ)) +
        ((Finset.univ.filter (fun i : Fin M =>
          (7 / 32 : ℝ) ≤ |h_hat i - stageAlarmProb p_read z p Δ k s i / 2|)).card : ℝ) +
        2 * (M : ℝ) / (X : ℝ)) :=
  ⟨fun s hs hlost =>
      lem_interval_stage_commit hw0 hw2 hq hX hK_bound ν val hval p_read z hcouple p s hs hlost,
   fun k s h_hat hs =>
      lem_interval_stage_contract hw0 hw2 hq hX hK_bound ν val hval p_read z hcouple p s h_hat hs k⟩

open scoped Matrix.Norms.L2Operator in
/-- Quantum instantiation of **Lemma H.2 (`lem:interval-stage`)** directly on mixed state
    `ρ : MState d` and Hermitian contractions `O : Fin M → HermitianMat d ℂ` (`‖(O i).mat‖ ≤ 1`),
    connecting the spectral coupling of Lemma H.1 to true expectations `ρ.exp_val (O i)`. -/
theorem lem_interval_stage_quantum {M L q X K : ℕ} {w : ℝ} {d Y : Type}
    [Fintype d] [DecidableEq d] [Fintype Y] [DecidableEq Y]
    (hw0 : 0 < w) (hw2 : w ≤ 2) (hq : 2 ≤ q) (hX : 256 ≤ X)
    (hK_bound : 256 * Real.logb 2 (q : ℝ) ≤ (K : ℝ) * (w / (4 * ((L : ℝ) + 1))) ^ 2)
    (ρ : MState d) (O : Fin M → HermitianMat d ℂ) (hO : ∀ i, ‖(O i).mat‖ ≤ 1)
    (p_read : Fin M → ProbDistribution Y) (z : Y → ℝ)
    (hcouple : ∀ i : Fin M,
      ∃ π : ProbDistribution (Y × (Fin K → d)),
        probMap Prod.fst π = p_read i ∧
        probMap Prod.snd π = probProdPi (fun _ : Fin K => spectralLaw (O i) ρ) ∧
        probEvent π (fun q => 1 / (2 * Real.sqrt (K : ℝ)) <
            |z q.1 - copyAvgEig K (O i) q.2|) ≤ 1 / (X : ℝ))
    (p : Fin M → ℝ) :
    let Δ : ℝ := w / (4 * ((L : ℝ) + 1))
    (∀ (s : Fin M → ℝ), (∀ i, s i = 1 ∨ s i = -1) →
      (∃ i₀ : Fin M, w / 4 < s i₀ * (ρ.exp_val (O i₀) - p i₀)) →
      (15 / 16 : ℝ) ≤ stagePotential p_read z p Δ L s) ∧
    (∀ (k : ℕ) (s h_hat : Fin M → ℝ), (∀ i, s i = 1 ∨ s i = -1) →
      stagePotential p_read z p Δ (k + 1) (stageNextSign s h_hat) ≤
        stagePotential p_read z p Δ k s / (2 * (q : ℝ)) +
        ((Finset.univ.filter (fun i : Fin M =>
          (7 / 32 : ℝ) ≤ |h_hat i - stageAlarmProb p_read z p Δ k s i / 2|)).card : ℝ) +
        2 * (M : ℝ) / (X : ℝ)) := by
  have hval : ∀ (i : Fin M) (e : d), -1 ≤ (O i).H.eigenvalues e ∧ (O i).H.eigenvalues e ≤ 1 :=
    fun i e => eigenvalues_abs_le_one_of_opNorm_le_one (O i) (hO i) e
  have hres := lem_interval_stage hw0 hw2 hq hX hK_bound
    (fun i => spectralLaw (O i) ρ) (fun i => (O i).H.eigenvalues) hval
    p_read z hcouple p
  refine ⟨?_, hres.2⟩
  intro s hs ⟨i₀, hi₀⟩
  exact hres.1 s hs ⟨i₀, by rwa [spectralLaw_expect (O i₀) ρ]⟩

end IntervalStage

end WUP.BlockEncoding


