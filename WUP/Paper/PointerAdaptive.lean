import WUP.Paper.PointerReadout
import WUP.Paper.PointerRate

/-!
# Error of an adaptive sequence of compiled pointers

A continuation may inspect the entire rounded history and the remaining
quantum state. We assemble its POVM backwards, including the readout and
discarded registers. A hybrid argument charges the uniform single-step
bound once per query, independently of the number of bins.
-/

noncomputable section
namespace WUP.NoisyAverages

open WUP.Foundations Matrix Finset
open scoped ComplexOrder

section Adaptive

variable {D S Y A : Type} [Fintype D] [DecidableEq D] [Fintype S] [DecidableEq S]
    [Fintype Y] [Fintype A]

/-- Pull the continuation back through a measurement. The label a can
include discarded registers, which the policy is free to ignore. -/
def readPOVM (K : A → Matrix D S ℂ) (hK : ∑ a, (K a)ᴴ * K a = 1)
    (M : A → POVM Y D) : POVM Y S :=
  let E (y : Y) := ∑ a, (K a)ᴴ * ((M a).mats y).mat * K a
  have hE (y : Y) : (E y).PosSemidef :=
    Matrix.posSemidef_sum _ fun a _ =>
      (HermitianMat.zero_le_iff.mp ((M a).nonneg y)).conjTranspose_mul_mul_same (K a)
  let F : Y → HermitianMat S ℂ := fun y => ⟨E y, (hE y).isHermitian⟩
  { mats := F
    nonneg := fun y => HermitianMat.zero_le_iff.mpr (hE y)
    normalized := by
      apply Subtype.ext
      change (∑ y, F y).mat = (1 : HermitianMat S ℂ).mat
      rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
      change ∑ y, E y = 1
      unfold E
      rw [Finset.sum_comm, ← hK]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hn := congrArg HermitianMat.mat (M a).normalized
      rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one] at hn
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, hn, Matrix.mul_one] }

private def matrixTV (M L : POVM Y S) (σ : Matrix S S ℂ) :=
  (1/2 : ℝ) * ∑ y, |((M.mats y).mat * σ).trace.re - ((L.mats y).mat * σ).trace.re|

/-- Extend a uniform bound on states to positive matrices of any trace. -/
private theorem matrixTV_le (M L : POVM Y S) {δ : ℝ}
    (h : ∀ ρ, tvDist (M.measure ρ) (L.measure ρ) ≤ δ)
    {σ : Matrix S S ℂ} (hσ : σ.PosSemidef) :
    matrixTV M L σ ≤ σ.trace.re * δ := by
  let t := σ.trace.re
  have ht : 0 ≤ t := (Complex.nonneg_iff.mp hσ.trace_nonneg).1
  rcases ht.eq_or_lt with ht | ht
  · have hz := hσ.trace_eq_zero_iff.mp (Complex.ext ht.symm
      (Complex.nonneg_iff.mp hσ.trace_nonneg).2.symm)
    simp [matrixTV, hz]
  let ρ : MState S :=
    { M := ⟨t⁻¹ • σ, (hσ.smul (inv_nonneg.mpr ht.le)).isHermitian⟩
      nonneg := HermitianMat.zero_le_iff.mpr (hσ.smul (inv_nonneg.mpr ht.le))
      tr := by
        change (t⁻¹ • σ).trace.re = 1
        rw [Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
        exact inv_mul_cancel₀ ht.ne' }
  have he (P : POVM Y S) (y : Y) : ((P.mats y).mat * σ).trace.re = t * (P.measure ρ y : ℝ) := by
    change _ = t * ((P.mats y).mat * (t⁻¹ • σ)).trace.re
    rw [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul,
      ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
  unfold matrixTV
  simp_rw [he M, he L, ← mul_sub, abs_mul, abs_of_pos ht, ← Finset.mul_sum]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h ρ) ht.le

omit [DecidableEq D] [DecidableEq S] in
private theorem pull_trace (U : Matrix D S ℂ) (E : Matrix D D ℂ) (σ : Matrix S S ℂ) :
    (Uᴴ * E * U * σ).trace = (E * (U * σ * Uᴴ)).trace := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

private theorem read_value (K : A → Matrix D S ℂ) (hK : ∑ a, (K a)ᴴ * K a = 1)
    (M : A → POVM Y D) (σ : Matrix S S ℂ) (y : Y) :
    (((readPOVM K hK M).mats y).mat * σ).trace.re =
      ∑ a, (((M a).mats y).mat * (K a * σ * (K a)ᴴ)).trace.re := by
  change ((∑ a, (K a)ᴴ * ((M a).mats y).mat * K a) * σ).trace.re = _
  simp only [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum, pull_trace]

theorem readPOVM_tv (K : A → Matrix D S ℂ) (hK : ∑ a, (K a)ᴴ * K a = 1)
    (M L : A → POVM Y D) {δ : ℝ}
    (h : ∀ a ρ, tvDist ((M a).measure ρ) ((L a).measure ρ) ≤ δ) (ρ : MState S) :
    tvDist ((readPOVM K hK M).measure ρ) ((readPOVM K hK L).measure ρ) ≤ δ := by
  let σ (a : A) := K a * ρ.m * (K a)ᴴ
  have hs (a : A) : (σ a).PosSemidef :=
    (HermitianMat.zero_le_iff.mp ρ.nonneg).mul_mul_conjTranspose_same _
  have hn : ∑ a, (σ a).trace.re = 1 := by
    unfold σ
    simp_rw [Matrix.trace_mul_cycle (K _) ρ.m, ← Complex.re_sum, ← Matrix.trace_sum,
      ← Matrix.sum_mul, hK, Matrix.one_mul]
    exact ρ.tr
  change matrixTV _ _ ρ.m ≤ δ
  unfold matrixTV
  simp_rw [read_value, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ a, matrixTV (M a) (L a) (σ a) := by
      unfold matrixTV σ
      rw [← Finset.mul_sum, Finset.sum_comm (s := (univ : Finset A))]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun y _ => Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ ≤ ∑ a, (σ a).trace.re * δ :=
      Finset.sum_le_sum fun a _ => matrixTV_le _ _ (h a) (hs a)
    _ = δ := by rw [← Finset.sum_mul, hn, one_mul]

theorem isoTV (V : Matrix S D ℂ) (hV : Vᴴ * V = 1)
    (M L : POVM Y S) {δ : ℝ}
    (h : ∀ ρ, tvDist (M.measure ρ) (L.measure ρ) ≤ δ) (ρ : MState D) :
    tvDist ((isoPullbackPOVM V hV M).measure ρ) ((isoPullbackPOVM V hV L).measure ρ) ≤ δ := by
  unfold tvDist
  simp_rw [isoPullbackPOVM_measure_eq]
  have hs : (V * ρ.m * Vᴴ).PosSemidef :=
    (HermitianMat.zero_le_iff.mp ρ.nonneg).mul_mul_conjTranspose_same _
  have h' := matrixTV_le M L h hs
  rw [Matrix.trace_mul_cycle, hV, Matrix.one_mul, show ρ.m.trace.re = 1 from ρ.tr, one_mul] at h'
  exact h'

variable (V : List ℤ → Matrix S D ℂ) (hV : ∀ h, (V h)ᴴ * V h = 1)
    (K : List ℤ → A → Matrix D S ℂ) (hK : ∀ h, ∑ a, (K h a)ᴴ * K h a = 1)
    (label : A → ℤ)

/-- Each round embeds the input by V, calls U, and reads out K. The
terminal POVM may depend on every reported label. -/
def adaptivePOVM (U : Matrix S S ℂ) (hU : U ∈ Matrix.unitaryGroup S ℂ)
    (leaf : List ℤ → POVM Y D) (hist : List ℤ) : ℕ → POVM Y D
  | 0 => leaf hist
  | m+1 =>
    isoPullbackPOVM (V hist) (hV hist) (directUnitaryPOVM U hU
      (readPOVM (K hist) (hK hist) fun a =>
        adaptivePOVM U hU leaf (hist ++ [label a]) m))

/-- One application of the uniform bound at the root, then one induction
bound averaged over the branches of the ideal root. -/
theorem adaptivePOVM_tv
    (U W : Matrix S S ℂ) (hU : U ∈ Matrix.unitaryGroup S ℂ)
    (hW : W ∈ Matrix.unitaryGroup S ℂ)
    {δ : ℝ} (step : ∀ (M : POVM Y S) (ρ : MState S),
      tvDist ((directUnitaryPOVM U hU M).measure ρ)
        ((directUnitaryPOVM W hW M).measure ρ) ≤ δ)
    (leaf : List ℤ → POVM Y D) (hist : List ℤ) (m : ℕ) (ρ : MState D) :
    tvDist ((adaptivePOVM V hV K hK label U hU leaf hist m).measure ρ)
      ((adaptivePOVM V hV K hK label W hW leaf hist m).measure ρ) ≤ m * δ := by
  induction m generalizing hist ρ with
  | zero => simp [adaptivePOVM, tvDist]
  | succ m ih =>
    rw [adaptivePOVM, adaptivePOVM, Nat.cast_succ, add_mul, one_mul, add_comm]
    apply isoTV
    intro σ
    let L := readPOVM (K hist) (hK hist) fun a =>
      adaptivePOVM V hV K hK label U hU leaf (hist ++ [label a]) m
    refine (tvDist_triangle _ ((directUnitaryPOVM W hW L).measure σ) _).trans ?_
    apply add_le_add (step L σ)
    exact isoTV W (Matrix.mem_unitaryGroup_iff'.mp hW) _ _
      (readPOVM_tv _ _ _ _ (fun a => ih (hist ++ [label a]))) σ

private def bornWeight (M : POVM Y D) (σ : Matrix D D ℂ) (y : Y) :=
  ((M.mats y).mat * σ).trace.re

private theorem iso_value (B : Matrix S D ℂ) (hB : Bᴴ * B = 1)
    (M : POVM Y S) (σ : Matrix D D ℂ) (y : Y) :
    bornWeight (isoPullbackPOVM B hB M) σ y =
      bornWeight M (B * σ * Bᴴ) y :=
  congrArg Complex.re (pull_trace B (M.mats y).mat σ)

private theorem adaptive_value
    (U : Matrix S S ℂ) (hU : U ∈ Matrix.unitaryGroup S ℂ)
    (leaf : List ℤ → POVM Y D) (hist : List ℤ) (m : ℕ) (σ : Matrix D D ℂ) (y : Y) :
    bornWeight (adaptivePOVM V hV K hK label U hU leaf hist (m+1)) σ y =
      ∑ a, bornWeight (adaptivePOVM V hV K hK label U hU leaf (hist ++ [label a]) m)
        ((K hist a * U * V hist) * σ * (K hist a * U * V hist)ᴴ) y := by
  rw [adaptivePOVM, iso_value, directUnitaryPOVM, iso_value]
  simp only [bornWeight, read_value, Matrix.conjTranspose_mul, Matrix.mul_assoc]

omit [Fintype A] in
private theorem bornWeight_sum (M : POVM Y D) (s : Finset A) (σ : A → Matrix D D ℂ) (y : Y) :
    (∑ a ∈ s, bornWeight M (σ a) y) = bornWeight M (∑ a ∈ s, σ a) y := by
  simp only [bornWeight, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]

/-- The classical readout can combine many Kraus labels into one bin. -/
private theorem adaptive_grouped {B : Type} [Fintype B] [DecidableEq B]
    (g : A → B) (b : B → ℤ)
    (U : Matrix S S ℂ) (hU : U ∈ Matrix.unitaryGroup S ℂ)
    (leaf : List ℤ → POVM Y D) (hist : List ℤ) (m : ℕ) (σ : Matrix D D ℂ) (y : Y) :
    bornWeight (adaptivePOVM V hV K hK (b ∘ g) U hU leaf hist (m+1)) σ y =
      ∑ i, bornWeight (adaptivePOVM V hV K hK (b ∘ g) U hU leaf (hist ++ [b i]) m)
        (∑ a ∈ univ.filter (fun a => g a = i),
          (K hist a * U * V hist) * σ * (K hist a * U * V hist)ᴴ) y := by
  rw [adaptive_value, ← Finset.sum_fiberwise_of_maps_to (g := g) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← bornWeight_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Function.comp_apply, (Finset.mem_filter.mp ha).2]

/-- A deterministic report of the classical record. -/
private def report [DecidableEq Y] (y : Y) : POVM Y D where
  mats z := if y = z then 1 else 0
  nonneg z := by split <;> simp
  normalized := by simp

end Adaptive

abbrev Record (N r m : ℕ) := Fin m → Fin (N+2*r)

variable {N r d m : ℕ}

def recordValues (N r : ℕ) (xs : Record N r m) : Fin m → ℤ :=
  fun j => ((xs j).val : ℤ) - r

private theorem recordLabels_injective (N r m : ℕ) :
    Function.Injective (recordLabels N r (m := m)) := by
  intro x y he
  have h := List.ofFn_injective he
  funext i
  apply Fin.ext
  simpa using congrFun h i

private def outputRecord (N : ℕ) (hr : 0 < r) (m : ℕ) : List ℤ → Record N r m :=
  letI : Nonempty (Record N r m) := ⟨fun _ => ⟨0, by omega⟩⟩
  Function.invFun (recordLabels N r)

private theorem outputRecord_labels (hr : 0 < r) (xs : Record N r m) :
    outputRecord N hr m (recordLabels N r xs) = xs := by
  let : Nonempty (Record N r m) := ⟨fun _ => ⟨0, by omega⟩⟩
  exact Function.leftInverse_invFun (recordLabels_injective N r m) xs

variable (f : Fin N → Fin d) (hr : 0 < r)
    (T : List ℤ → Matrix (QubitVec d) (QubitVec d) ℂ)
    (hT : ∀ h, T h ∈ Matrix.unitaryGroup (QubitVec d) ℂ)

private def physicalPOVM {Y : Type} [Fintype Y] (N : ℕ)
    (U : Matrix (pointerSystem N r d) (pointerSystem N r d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup _ ℂ) (leaf : List ℤ → POVM Y (QubitVec d))
    (hist : List ℤ) (m : ℕ) :=
  adaptivePOVM (fun h => readV N r (T h)) (fun h => readV_iso N r _ (hT h))
    (fun h => readK N r (T h)) (fun h => readK_complete N r _ (hT h))
    ((fun i : Fin (N+2*r) => (i.val : ℤ) - r) ∘ readBin N hr) U hU leaf hist m

/-- Complete finite transcript distribution, including the decoding rule
on any unused workspace words produced by approximate synthesis. -/
def pointerLaw (N : ℕ) (m : ℕ)
    (U : Matrix (pointerSystem N r d) (pointerSystem N r d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup _ ℂ) (ρ : MState (QubitVec d)) :
    ProbDistribution (Record N r m) :=
  (physicalPOVM hr T hT N U hU (fun h => report (outputRecord N hr m h)) [] m).measure ρ

def idealLaw (m : ℕ) (ρ : MState (QubitVec d)) :=
  pointerLaw hr T hT N m (pointerIdeal f r) (pointerIdeal_mem f hr) ρ

def compiledLaw (m p : ℕ) (ρ : MState (QubitVec d)) :=
  pointerLaw hr T hT N m (evalCliffordTWord (pointerWord f r p))
    (evalCliffordTWord_mem_unitary _) ρ

theorem pointer_adaptive_tv (m p : ℕ) (hp : 1 ≤ p) (ρ : MState (QubitVec d)) :
    tvDist (compiledLaw f hr T hT m p ρ) (idealLaw f hr T hT m ρ) ≤
      (m : ℝ) * (2 : ℝ)^(-(p : ℝ)) :=
  adaptivePOVM_tv (fun h => readV N r (T h)) (fun h => readV_iso N r _ (hT h))
    (fun h => readK N r (T h)) (fun h => readK_complete N r _ (hT h))
    ((fun i : Fin (N+2*r) => (i.val : ℤ) - r) ∘ readBin N hr) _ _ _ _
    (pointer_compile_tv f hr p hp)
    (fun h => report (outputRecord N hr m h)) [] m ρ

private theorem ideal_weights {Y : Type} [Fintype Y] (leaf : List ℤ → POVM Y (QubitVec d))
    (hist : List ℤ) (m : ℕ) (σ : Matrix (QubitVec d) (QubitVec d) ℂ) (y : Y) :
    bornWeight (physicalPOVM hr T hT N (pointerIdeal f r) (pointerIdeal_mem f hr) leaf hist m) σ y =
      ∑ xs : Record N r m, bornWeight (leaf (hist ++ recordLabels N r xs))
        (circuitRecord f r T σ hist (List.ofFn xs)) y := by
  induction m generalizing hist σ with
  | zero => simp [physicalPOVM, adaptivePOVM, recordLabels, circuitRecord]
  | succ m ih =>
    let e := Fin.consEquiv (fun _ : Fin (m+1) => Fin (N + 2*r))
    have he (i : Fin (N + 2*r)) (xs : Record N r m) :
        recordLabels N r (e (i, xs)) = ((i.val : ℤ) - r) :: recordLabels N r xs := by
      simp [e, Fin.consEquiv, recordLabels, List.ofFn_succ]
    have he' (i : Fin (N + 2*r)) (xs : Record N r m) :
        List.ofFn (e (i, xs)) = i :: List.ofFn xs := by
      simp [e, Fin.consEquiv, List.ofFn_succ]
    unfold physicalPOVM at ih ⊢
    rw [adaptive_grouped, ← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [readStep_eq f hr _ (hT hist), ih]
    simp_rw [he, he', circuitRecord, List.append_assoc, List.singleton_append]

/-- The ideal finite transcript law is exactly the trace of the nested
continuous instrument integrated over each record of bins. -/
theorem idealLaw_eq {w : ℝ} (hN : 0 < N) (hw : (N : ℝ) * w = r)
    (ρ : MState (QubitVec d)) (xs : Record N r m) :
    (idealLaw f hr T hT m ρ xs : ℝ) =
      (continuousRecord w (fun h => countProjector (fun x => x ∘ f) (T h))
        ρ.m [] (recordLabels N r xs)).trace.re := by
  change bornWeight (physicalPOVM hr T hT N (pointerIdeal f r) (pointerIdeal_mem f hr)
    (fun h => report (outputRecord N hr m h)) [] m) ρ.m xs = _
  rw [ideal_weights]
  simp only [List.nil_append, outputRecord_labels]
  rw [Finset.sum_eq_single_of_mem xs (Finset.mem_univ _)]
  · rw [circuitRecord_eq f hN hw hr]
    simp [bornWeight, report, recordLabels, List.map_ofFn, Function.comp_def]
  · intro ys _ hne
    simp [bornWeight, report, hne]

/-- Logarithmic precision suffices, even for the joint law of all m queries. -/
def recordBits (m : ℕ) := Nat.clog 2 (30*m + 1) + 1

theorem recordBits_error (m : ℕ) :
    (m : ℝ) * (2 : ℝ)^(-(recordBits m : ℝ)) < 1/30 := by
  have hn : 30*m + 1 ≤ 2 ^ recordBits m :=
    (Nat.le_pow_clog one_lt_two _).trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))
  have h : (30:ℝ)*m + 1 ≤ 2 ^ recordBits m := by exact_mod_cast hn
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, ← div_eq_mul_inv,
    div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- Probability of an arbitrary event on the rounded, integer-valued record. -/
def binEvent (N r : ℕ) (Q : ProbDistribution (Record N r m))
    (E : Set (Fin m → ℤ)) : ℝ := by
  classical
  exact probEvent Q (fun xs => recordValues N r xs ∈ E)

/-- Probability computed directly by integrating the continuous protocol on
the bins in E. The workspace is never observed by the adaptive policy. -/
def roundedMass (r : ℕ) (w : ℝ) (ρ : MState (QubitVec d))
    (E : Set (Fin m → ℤ)) : ℝ := by
  classical
  exact ∑ xs ∈ univ.filter (fun xs : Record N r m => recordValues N r xs ∈ E),
    (continuousRecord w (fun h => countProjector (fun x => x ∘ f) (T h))
      ρ.m [] (recordLabels N r xs)).trace.re

theorem pointer_event_tv {w : ℝ} (hN : 0 < N) (hw : (N : ℝ) * w = r)
    (p : ℕ) (hp : 1 ≤ p) (ρ : MState (QubitVec d)) (E : Set (Fin m → ℤ)) :
    |roundedMass f T r w ρ E - binEvent N r (compiledLaw f hr T hT m p ρ) E| ≤
      (m : ℝ) * (2 : ℝ)^(-(p : ℝ)) := by
  classical
  have he : roundedMass f T r w ρ E = binEvent N r (idealLaw f hr T hT m ρ) E := by
    unfold roundedMass binEvent probEvent
    exact Finset.sum_congr rfl fun xs _ => (idealLaw_eq f hr T hT hN hw ρ xs).symm
  rw [he, abs_sub_comm]
  exact (abs_event_diff_le_tvDist _ _ _).trans (pointer_adaptive_tv f hr T hT m p hp ρ)

def compiledEvent (m : ℕ) (ρ : MState (QubitVec d)) :=
  binEvent N r (compiledLaw f hr T hT m (recordBits m) ρ)

/-- The external continuous theorem supplies success for P. Its rounded
law is specified by the integrated instruments. No approximation or TV
hypothesis is required for the actual finite circuit. -/
theorem compiled_simultaneous {ε C t w : ℝ} (rate : PointerRate m ε C t w N r)
    (ρ : MState (QubitVec d)) (μ : (Fin m → ℤ) → Fin m → ℝ)
    (P : Set (Fin m → ℝ) → ℝ) (mono : Monotone P)
    (bins : ∀ E, P {y | pointerBin N ∘ y ∈ E} = roundedMass f T r w ρ E)
    (copw : 9/10 ≤ P {y | ∀ i, |y i - (1 + μ (pointerBin N ∘ y) i)/2| ≤ t}) :
    13/15 ≤ compiledEvent f rate.radius T hT m ρ
      {z | ∀ i, |midpointMean N (z i) - μ z i| ≤ ε} ∧
    2/3 < compiledEvent f rate.radius T hT m ρ
      {z | ∀ i, |midpointMean N (z i) - μ z i| ≤ ε} := by
  apply rate.simultaneous μ P _ mono copw
  intro E
  rw [bins]
  exact (pointer_event_tv f rate.radius T hT rate.positive rate.grid (recordBits m)
    (Nat.succ_pos _) ρ E).trans (recordBits_error m).le

theorem binEvent_mono (N r : ℕ) (Q : ProbDistribution (Record N r m)) :
    Monotone (binEvent N r Q) := by
  classical
  intro E F hef
  unfold binEvent
  exact probEvent_mono Q (fun _ hx => hef hx)

/-- Direct version using only the continuous mass of bins that contain
some successful readout. Rounding succeeds throughout every such bin. -/
theorem compiled_from_bin_mass {ε C t w : ℝ} (rate : PointerRate m ε C t w N r)
    (ρ : MState (QubitVec d)) (μ : (Fin m → ℤ) → Fin m → ℝ)
    (copw : 9/10 ≤ roundedMass f T r w ρ
      {z | ∃ y : Fin m → ℝ, z = pointerBin N ∘ y ∧ ∀ i, |y i - (1 + μ z i)/2| ≤ t}) :
    13/15 < compiledEvent f rate.radius T hT m ρ
      {z | ∀ i, |midpointMean N (z i) - μ z i| ≤ ε} := by
  let E : Set (Fin m → ℤ) :=
    {z | ∃ y : Fin m → ℝ, z = pointerBin N ∘ y ∧ ∀ i, |y i - (1 + μ z i)/2| ≤ t}
  have htv := (pointer_event_tv f rate.radius T hT rate.positive rate.grid
    (recordBits m) (Nat.succ_pos _) ρ E).trans_lt (recordBits_error m)
  have hgood : 13/15 < compiledEvent f rate.radius T hT m ρ E := by
    unfold compiledEvent
    change 9/10 ≤ roundedMass f T r w ρ E at copw
    linarith [(abs_lt.mp htv).2]
  refine hgood.trans_le ?_
  apply binEvent_mono
  rintro z ⟨y, rfl, hy⟩ i
  exact midpointMean_error rate.positive rate.error (hy i)

end WUP.NoisyAverages
