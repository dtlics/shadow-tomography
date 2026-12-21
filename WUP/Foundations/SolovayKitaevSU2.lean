import WUP.Foundations

/-!
# Solovay–Kitaev Theorem for Single-Qubit Unitaries `U(2)` (`WUP.Foundations.SolovayKitaevSU2`)

Self-contained, zero-axiom, zero-`sorry` proof of the Dawson–Nielsen / Kitaev single-qubit
Solovay–Kitaev gate synthesis theorem over `{H, T, T†}` (`CliffordTGate 1`):

1. **Quaternion model of `SU(2)` (`Quat4`, `su2Mat`):**
   Every `U ∈ U(2)` factors as `exp(i φ) • su2Mat q` with unit quaternion `q ∈ S³`, and
   `‖su2Mat q₁ - su2Mat q₂‖ = qDist q₁ q₂` **identically** in the L2 spectral operator norm.
2. **Exact `SU(2)` group-commutator factorization (`su2_group_commutator`):**
   Every `Δ ∈ S³` with `qDist Δ 1 ≤ 1 / 2` factors as `Δ = V W V⁻¹ W⁻¹` with
   `qDist V 1, qDist W 1 ≤ √(qDist Δ 1)` via pure-imaginary quaternion bisector conjugation.
3. **Density of `{H, T, T†}` in `SU(2)` (`cliffordT_dense_su2`):**
   Using `A = e^{-iπ/8} T`, `B = (-i H) A (-i H)†`, `C = A B` (`2 cos(θ) = -1/2 + √2`),
   a 2-adic parity recurrence proves `p_k` is odd for all `k ≥ 1`, hence `C^k ≠ ±I` by
   `irrational_sqrt_two`. Pigeonhole on `S¹` yields dense rotations around axis `n₁`,
   `Z = T⁴` conjugates `n₁` to `n₂` with `|n₁ · n₂| < 1/2`, Rodrigues rotation produces
   an exact orthogonal axis `e₂ ⊥ n₁`, and global ZYZ Euler factorization covers all of `S³`.
4. **Compactness `1/100`-net & Dawson–Nielsen recursion (`sk_su2_synth`):**
   Compactness of `S³ ⊂ ℝ⁴` extracts a finite `1/100`-net of max word length `L₀`.
   The commutator perturbation bound `ε_{k+1} ≤ 5 ε_k^{3/2}` shrinks error super-exponentially
   as `ε_k = (1/25) · 2^{-2 (3/2)^k}` in word length `≤ 5^k L₀`. Using `(3/2)^4 = 81/16 > 5`,
   for every `p ≥ 1` and `U ∈ U(2)` there exist `w : List (CliffordTGate 1)` and `φ : ℝ` with
   `w.length ≤ skSU2Const * p ^ 4` and `‖exp(i φ) • evalCliffordTWord w - U‖ ≤ 2^(-p)`.
-/

noncomputable section

namespace WUP.Foundations

open BigOperators Matrix Set
open scoped ComplexOrder Matrix.Norms.L2Operator

/-! ## Section 1: Single-Qubit Semantics, Inversion & L2 Operator Norm Lifting -/

section SingleQubitSemantics

/-- Single-qubit `2 × 2` semantics of a `CliffordTGate 1` gate on `Qubit`. -/
def eval1QGate : CliffordTGate 1 → Matrix Qubit Qubit ℂ
  | .H _ => hadamard1Mat
  | .T _ => tGate1Mat
  | .Tdag _ => tDagGate1Mat
  | .CNOT ctrl tgt hne => False.elim (hne (Subsingleton.elim ctrl tgt))

/-- Single-qubit `2 × 2` semantics of a `List (CliffordTGate 1)` word on `Qubit`. -/
def eval1QWord : List (CliffordTGate 1) → Matrix Qubit Qubit ℂ
  | [] => 1
  | g :: gs => eval1QGate g * eval1QWord gs

/-- Lift a `2 × 2` matrix on `Qubit` to `Fin 1 → Qubit`. -/
def lift1QMat (M : Matrix Qubit Qubit ℂ) : Matrix (Fin 1 → Qubit) (Fin 1 → Qubit) ℂ :=
  Matrix.submatrix M (fun x => x 0) (fun y => y 0)

private def gateInv1Q : CliffordTGate 1 → CliffordTGate 1
  | .H i => .H i
  | .T i => .Tdag i
  | .Tdag i => .T i
  | .CNOT ctrl tgt hne => .CNOT ctrl tgt hne

private def wordInv1Q (w : List (CliffordTGate 1)) : List (CliffordTGate 1) :=
  (w.map gateInv1Q).reverse

private lemma wordInv1Q_length (w : List (CliffordTGate 1)) :
    (wordInv1Q w).length = w.length := by
  simp [wordInv1Q]

private lemma eval1QWord_append (w₁ w₂ : List (CliffordTGate 1)) :
    eval1QWord (w₁ ++ w₂) = eval1QWord w₁ * eval1QWord w₂ := by
  induction w₁ with
  | nil => simp [eval1QWord]
  | cons g gs ih => simp [eval1QWord, ih, Matrix.mul_assoc]

private lemma eval1QGate_inv (g : CliffordTGate 1) :
    eval1QGate (gateInv1Q g) = (eval1QGate g)ᴴ := by
  cases g with
  | H i =>
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [eval1QGate, gateInv1Q, hadamard1Mat, Matrix.conjTranspose_apply]
  | T i =>
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [eval1QGate, gateInv1Q, tGate1Mat, tDagGate1Mat, Matrix.conjTranspose_apply,
        ← Complex.exp_conj]
    congr 1; simp [neg_div, map_ofNat]
  | Tdag i =>
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [eval1QGate, gateInv1Q, tGate1Mat, tDagGate1Mat, Matrix.conjTranspose_apply,
        ← Complex.exp_conj]
    congr 1; simp [map_ofNat]
  | CNOT ctrl tgt hne => exact False.elim (hne (Subsingleton.elim ctrl tgt))

private lemma eval1QWord_inv (w : List (CliffordTGate 1)) :
    eval1QWord (wordInv1Q w) = (eval1QWord w)ᴴ := by
  induction w with
  | nil => simp [wordInv1Q, eval1QWord]
  | cons g gs ih =>
    simp only [wordInv1Q, List.map_cons, List.reverse_cons, eval1QWord_append, eval1QWord,
      Matrix.mul_one, Matrix.conjTranspose_mul]
    rw [show eval1QWord (gs.map gateInv1Q).reverse = eval1QWord (wordInv1Q gs) from rfl,
      ih, eval1QGate_inv]

private lemma lift1QMat_one : lift1QMat (1 : Matrix Qubit Qubit ℂ) = 1 := by
  ext x y
  simp only [lift1QMat, Matrix.submatrix_apply, Matrix.one_apply]
  have hiff : x 0 = y 0 ↔ x = y :=
    ⟨fun h => funext fun i => by rw [Subsingleton.elim i 0]; exact h, fun h => congrFun h 0⟩
  simp only [hiff]

private lemma lift1QMat_mul (A B : Matrix Qubit Qubit ℂ) :
    lift1QMat (A * B) = lift1QMat A * lift1QMat B := by
  ext x y
  simp only [lift1QMat, Matrix.submatrix_apply, Matrix.mul_apply]
  let e : (Fin 1 → Qubit) ≃ Qubit :=
    { toFun := fun z => z 0
      invFun := fun b _ => b
      left_inv := fun z => funext fun i => by rw [Subsingleton.elim i 0]
      right_inv := fun _ => rfl }
  exact (Fintype.sum_equiv e (fun z => A (x 0) (z 0) * B (z 0) (y 0))
    (fun b => A (x 0) b * B b (y 0)) (fun _ => rfl)).symm

private lemma lift1QMat_smul (c : ℂ) (A : Matrix Qubit Qubit ℂ) :
    lift1QMat (c • A) = c • lift1QMat A := by
  ext x y; rfl

private lemma lift1QMat_sub (A B : Matrix Qubit Qubit ℂ) :
    lift1QMat (A - B) = lift1QMat A - lift1QMat B := by
  ext x y; rfl

private lemma evalCliffordTGate_eq_lift1QMat (g : CliffordTGate 1) :
    evalCliffordTGate g = lift1QMat (eval1QGate g) := by
  cases g with
  | H i =>
    ext x y
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp only [evalCliffordTGate, eval1QGate, liftSingleQubitGate, lift1QMat, Matrix.submatrix_apply]
    simp
  | T i =>
    ext x y
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp only [evalCliffordTGate, eval1QGate, liftSingleQubitGate, lift1QMat, Matrix.submatrix_apply]
    simp
  | Tdag i =>
    ext x y
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp only [evalCliffordTGate, eval1QGate, liftSingleQubitGate, lift1QMat, Matrix.submatrix_apply]
    simp
  | CNOT ctrl tgt hne => exact False.elim (hne (Subsingleton.elim ctrl tgt))

private lemma evalCliffordTWord_eq_lift1QMat (w : List (CliffordTGate 1)) :
    evalCliffordTWord w = lift1QMat (eval1QWord w) := by
  induction w with
  | nil => simp [evalCliffordTWord, eval1QWord, lift1QMat_one]
  | cons g gs ih =>
    simp only [evalCliffordTWord, eval1QWord, evalCliffordTGate_eq_lift1QMat, ih, lift1QMat_mul]

private def unlift1QMat (M : Matrix (Fin 1 → Qubit) (Fin 1 → Qubit) ℂ) : Matrix Qubit Qubit ℂ :=
  Matrix.submatrix M (fun a _ => a) (fun b _ => b)

private lemma lift1QMat_unlift1QMat (M : Matrix (Fin 1 → Qubit) (Fin 1 → Qubit) ℂ) :
    lift1QMat (unlift1QMat M) = M := by
  ext x y
  simp only [lift1QMat, unlift1QMat, Matrix.submatrix_apply]
  have hx : (fun _ : Fin 1 => x 0) = x := funext fun i => by rw [Subsingleton.elim i 0]
  have hy : (fun _ : Fin 1 => y 0) = y := funext fun i => by rw [Subsingleton.elim i 0]
  rw [hx, hy]

private lemma unlift1QMat_mem_unitary {U : Matrix (Fin 1 → Qubit) (Fin 1 → Qubit) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 1 → Qubit) ℂ) :
    unlift1QMat U ∈ Matrix.unitaryGroup Qubit ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hU ⊢
  ext a b
  have h := congrFun (congrFun hU (fun _ => a)) (fun _ => b)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
    unlift1QMat, Matrix.submatrix_apply] at h ⊢
  let e : (Fin 1 → Qubit) ≃ Qubit :=
    { toFun := fun z => z 0
      invFun := fun c _ => c
      left_inv := fun z => funext fun i => by rw [Subsingleton.elim i 0]
      right_inv := fun _ => rfl }
  have hsum : (∑ c : Qubit, star (U (fun _ => c) (fun _ => a)) * U (fun _ => c) (fun _ => b)) =
      ∑ z : Fin 1 → Qubit, star (U z (fun _ => a)) * U z (fun _ => b) :=
    Fintype.sum_equiv e.symm
      (fun c => star (U (fun _ => c) (fun _ => a)) * U (fun _ => c) (fun _ => b))
      (fun z => star (U z (fun _ => a)) * U z (fun _ => b))
      (fun _ => rfl)
  rw [hsum, h]
  have hiff : ((fun _ : Fin 1 => a) = (fun _ : Fin 1 => b)) ↔ a = b :=
    ⟨fun heq => congrFun heq 0, fun heq => by subst heq; rfl⟩
  simp only [hiff]

private lemma l2_opNorm_lift1QMat_le (M : Matrix Qubit Qubit ℂ) :
    ‖lift1QMat M‖ ≤ ‖M‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x => ?_
  let e : (Fin 1 → Qubit) ≃ Qubit :=
    { toFun := fun z => z 0
      invFun := fun c _ => c
      left_inv := fun z => funext fun i => by rw [Subsingleton.elim i 0]
      right_inv := fun _ => rfl }
  let y : EuclideanSpace ℂ Qubit := WithLp.toLp 2 (fun b => x.ofLp (e.symm b))
  have hy_norm : ‖y‖ = ‖x‖ := by
    have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, y]
      exact Fintype.sum_equiv e.symm (fun b => ‖x.ofLp (e.symm b)‖ ^ 2)
        (fun z => ‖x.ofLp z‖ ^ 2) (fun _ => rfl)
    nlinarith [norm_nonneg y, norm_nonneg x]
  have hmul_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (lift1QMat M) x‖ =
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M y‖ := by
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (lift1QMat M) x‖ ^ 2 =
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M y‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanCLM]
      refine (Fintype.sum_equiv e.symm (fun b => ‖(M *ᵥ y.ofLp) b‖ ^ 2)
        (fun z => ‖(lift1QMat M *ᵥ x.ofLp) z‖ ^ 2) fun b => ?_).symm
      congr 2
      simp only [Matrix.mulVec, dotProduct, lift1QMat, Matrix.submatrix_apply, y]
      exact Fintype.sum_equiv e.symm
        (fun c => M b c * x.ofLp (e.symm c))
        (fun w => M (e.symm b 0) (w 0) * x.ofLp w)
        (fun _ => rfl)
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (lift1QMat M) x),
      norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) M y)]
  calc ‖((Matrix.toEuclideanLin (𝕜 := ℂ)).trans LinearMap.toContinuousLinearMap) (lift1QMat M) x‖
      = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (lift1QMat M) x‖ := rfl
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M y‖ := hmul_norm
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ y
    _ = ‖M‖ * ‖x‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM, hy_norm]

private lemma l2_opNorm_one_qubit : ‖(1 : Matrix Qubit Qubit ℂ)‖ = 1 := by
  have h1 : (1 : Matrix Qubit Qubit ℂ) = Matrix.diagonal (fun _ : Qubit => (1 : ℂ)) :=
    Matrix.diagonal_one.symm
  rw [h1, Matrix.l2_opNorm_diagonal, Pi.norm_def]
  have hne : (Finset.univ : Finset Qubit).Nonempty := Finset.univ_nonempty
  simp [Finset.sup_const hne]

end SingleQubitSemantics

/-! ## Section 2: Quaternion Algebra `Quat4`, `SU(2)` Isometry & `U(2)` Factorization -/

section QuatSU2

/-- Real quaternion `(w, x, y, z)` representing `w I - i (x X + y Y + z Z)`. -/
@[ext]
private structure Quat4 where
  w : ℝ
  x : ℝ
  y : ℝ
  z : ℝ

private def qOne : Quat4 := ⟨1, 0, 0, 0⟩

private def qAdd (a b : Quat4) : Quat4 := ⟨a.w + b.w, a.x + b.x, a.y + b.y, a.z + b.z⟩

private def qSub (a b : Quat4) : Quat4 := ⟨a.w - b.w, a.x - b.x, a.y - b.y, a.z - b.z⟩

private def qNeg (a : Quat4) : Quat4 := ⟨-a.w, -a.x, -a.y, -a.z⟩

private def qConj (a : Quat4) : Quat4 := ⟨a.w, -a.x, -a.y, -a.z⟩

/-- Quaternion product matching `(w₁ I - i v₁·σ)(w₂ I - i v₂·σ) = (w₁w₂ - v₁·v₂)I - i(w₁v₂ + w₂v₁ + v₁×v₂)·σ`. -/
private def qMul (a b : Quat4) : Quat4 :=
  ⟨a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z,
   a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y,
   a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x,
   a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w⟩

private def qNormSq (a : Quat4) : ℝ := a.w ^ 2 + a.x ^ 2 + a.y ^ 2 + a.z ^ 2

private def qNorm (a : Quat4) : ℝ := Real.sqrt (qNormSq a)

private def qDist (a b : Quat4) : ℝ := qNorm (qSub a b)

private def qComm (a b : Quat4) : Quat4 := qMul (qMul a b) (qMul (qConj a) (qConj b))

private lemma qNormSq_nonneg (a : Quat4) : 0 ≤ qNormSq a := by
  dsimp only [qNormSq]; positivity

private lemma qNorm_nonneg (a : Quat4) : 0 ≤ qNorm a := Real.sqrt_nonneg _

private lemma qDist_nonneg (a b : Quat4) : 0 ≤ qDist a b := qNorm_nonneg _

private lemma qNorm_sq (a : Quat4) : qNorm a ^ 2 = qNormSq a :=
  Real.sq_sqrt (qNormSq_nonneg a)

private lemma qMul_assoc (a b c : Quat4) : qMul (qMul a b) c = qMul a (qMul b c) := by
  ext <;> dsimp only [qMul] <;> ring

private lemma qMul_one (a : Quat4) : qMul a qOne = a := by
  ext <;> dsimp only [qMul, qOne] <;> ring

private lemma qOne_mul (a : Quat4) : qMul qOne a = a := by
  ext <;> dsimp only [qMul, qOne] <;> ring

private lemma qConj_one : qConj qOne = qOne := by
  ext <;> simp [qConj, qOne]

private lemma qConj_conj (a : Quat4) : qConj (qConj a) = a := by
  ext <;> simp [qConj]

private lemma qConj_mul_rev (a b : Quat4) : qConj (qMul a b) = qMul (qConj b) (qConj a) := by
  ext <;> dsimp only [qConj, qMul] <;> ring

private lemma qNormSq_one : qNormSq qOne = 1 := by
  simp [qNormSq, qOne]

private lemma qNormSq_conj (a : Quat4) : qNormSq (qConj a) = qNormSq a := by
  dsimp only [qNormSq, qConj]; ring

private lemma qNormSq_mul (a b : Quat4) : qNormSq (qMul a b) = qNormSq a * qNormSq b := by
  dsimp only [qNormSq, qMul]; ring

private lemma qNorm_mul (a b : Quat4) : qNorm (qMul a b) = qNorm a * qNorm b := by
  dsimp only [qNorm]
  rw [qNormSq_mul, Real.sqrt_mul (qNormSq_nonneg a)]

private lemma qNorm_conj (a : Quat4) : qNorm (qConj a) = qNorm a := by
  dsimp only [qNorm]; rw [qNormSq_conj]

private lemma qNorm_sub_comm (a b : Quat4) : qDist a b = qDist b a := by
  dsimp only [qDist, qNorm, qNormSq, qSub]
  congr 1; ring

private lemma qMul_conj {a : Quat4} (ha : qNormSq a = 1) : qMul a (qConj a) = qOne := by
  dsimp only [qNormSq] at ha
  ext <;> dsimp only [qMul, qConj, qOne] <;> linarith

private lemma qConj_mul {a : Quat4} (ha : qNormSq a = 1) : qMul (qConj a) a = qOne := by
  dsimp only [qNormSq] at ha
  ext <;> dsimp only [qMul, qConj, qOne] <;> linarith

private lemma qSub_mul (a b c : Quat4) : qMul (qSub a b) c = qSub (qMul a c) (qMul b c) := by
  ext <;> dsimp only [qMul, qSub] <;> ring

private lemma qMul_sub (a b c : Quat4) : qMul a (qSub b c) = qSub (qMul a b) (qMul a c) := by
  ext <;> dsimp only [qMul, qSub] <;> ring

private lemma qAdd_mul (a b c : Quat4) : qMul (qAdd a b) c = qAdd (qMul a c) (qMul b c) := by
  ext <;> dsimp only [qMul, qAdd] <;> ring

private lemma qMul_add (a b c : Quat4) : qMul a (qAdd b c) = qAdd (qMul a b) (qMul a c) := by
  ext <;> dsimp only [qMul, qAdd] <;> ring

private lemma qConj_sub (a b : Quat4) : qConj (qSub a b) = qSub (qConj a) (qConj b) := by
  ext <;> dsimp only [qConj, qSub] <;> ring

private lemma qNorm_add_le (a b : Quat4) : qNorm (qAdd a b) ≤ qNorm a + qNorm b := by
  have hcs : (a.w * b.w + a.x * b.x + a.y * b.y + a.z * b.z) ^ 2 ≤ qNormSq a * qNormSq b := by
    dsimp only [qNormSq]
    nlinarith [sq_nonneg (a.w * b.x - a.x * b.w), sq_nonneg (a.w * b.y - a.y * b.w),
      sq_nonneg (a.w * b.z - a.z * b.w), sq_nonneg (a.x * b.y - a.y * b.x),
      sq_nonneg (a.x * b.z - a.z * b.x), sq_nonneg (a.y * b.z - a.z * b.y)]
  have hdot : a.w * b.w + a.x * b.x + a.y * b.y + a.z * b.z ≤ qNorm a * qNorm b := by
    have hnn : 0 ≤ qNorm a * qNorm b := mul_nonneg (qNorm_nonneg a) (qNorm_nonneg b)
    have hsq : (qNorm a * qNorm b) ^ 2 = qNormSq a * qNormSq b := by
      rw [mul_pow, qNorm_sq, qNorm_sq]
    nlinarith [hcs, hsq, hnn]
  have hsq_le : qNormSq (qAdd a b) ≤ (qNorm a + qNorm b) ^ 2 := by
    have ha := qNorm_sq a
    have hb := qNorm_sq b
    dsimp only [qNormSq, qAdd] at ha hb ⊢
    nlinarith [hdot]
  calc qNorm (qAdd a b) = Real.sqrt (qNormSq (qAdd a b)) := rfl
    _ ≤ Real.sqrt ((qNorm a + qNorm b) ^ 2) := Real.sqrt_le_sqrt hsq_le
    _ = qNorm a + qNorm b := Real.sqrt_sq (add_nonneg (qNorm_nonneg a) (qNorm_nonneg b))

private lemma qNorm_sub_le (a b : Quat4) : qNorm (qSub a b) ≤ qNorm a + qNorm b := by
  have h := qNorm_add_le a (qNeg b)
  have h1 : qAdd a (qNeg b) = qSub a b := by ext <;> dsimp only [qAdd, qNeg, qSub] <;> ring
  have h2 : qNorm (qNeg b) = qNorm b := by
    dsimp only [qNorm, qNormSq, qNeg]; congr 1; ring
  rw [h1, h2] at h; exact h

private lemma qDist_triangle (a b c : Quat4) : qDist a c ≤ qDist a b + qDist b c := by
  have h : qSub a c = qAdd (qSub a b) (qSub b c) := by
    ext <;> dsimp only [qSub, qAdd] <;> ring
  dsimp only [qDist]; rw [h]; exact qNorm_add_le _ _

private lemma qDist_mul_left {u : Quat4} (hu : qNormSq u = 1) (a b : Quat4) :
    qDist (qMul u a) (qMul u b) = qDist a b := by
  dsimp only [qDist]
  rw [← qMul_sub, qNorm_mul]
  have : qNorm u = 1 := by dsimp only [qNorm]; rw [hu, Real.sqrt_one]
  rw [this, one_mul]

private lemma qDist_mul_right {u : Quat4} (hu : qNormSq u = 1) (a b : Quat4) :
    qDist (qMul a u) (qMul b u) = qDist a b := by
  dsimp only [qDist]
  rw [← qSub_mul, qNorm_mul]
  have : qNorm u = 1 := by dsimp only [qNorm]; rw [hu, Real.sqrt_one]
  rw [this, mul_one]

private lemma qDist_conj (a b : Quat4) : qDist (qConj a) (qConj b) = qDist a b := by
  dsimp only [qDist]; rw [← qConj_sub, qNorm_conj]

private lemma qDist_mul_le {a₁ a₂ b₁ b₂ : Quat4} (ha₁ : qNormSq a₁ = 1) (hb₂ : qNormSq b₂ = 1) :
    qDist (qMul a₁ b₁) (qMul a₂ b₂) ≤ qDist a₁ a₂ + qDist b₁ b₂ := by
  calc qDist (qMul a₁ b₁) (qMul a₂ b₂)
      ≤ qDist (qMul a₁ b₁) (qMul a₁ b₂) + qDist (qMul a₁ b₂) (qMul a₂ b₂) := qDist_triangle _ _ _
    _ = qDist b₁ b₂ + qDist a₁ a₂ := by rw [qDist_mul_left ha₁, qDist_mul_right hb₂]
    _ = qDist a₁ a₂ + qDist b₁ b₂ := add_comm _ _

private lemma qDist_one_sq {q : Quat4} (hq : qNormSq q = 1) :
    qDist q qOne ^ 2 = 2 * (1 - q.w) := by
  rw [qDist, qNorm_sq]
  dsimp only [qNormSq, qSub, qOne] at hq ⊢
  linarith

/-- Embedding of `Quat4` into `2 × 2` complex matrices: `w I - i (x X + y Y + z Z)`. -/
private def su2Mat (q : Quat4) : Matrix Qubit Qubit ℂ :=
  !![(q.w : ℂ) - Complex.I * (q.z : ℂ), -(q.y : ℂ) - Complex.I * (q.x : ℂ);
     (q.y : ℂ) - Complex.I * (q.x : ℂ), (q.w : ℂ) + Complex.I * (q.z : ℂ)]

private lemma su2Mat_one : su2Mat qOne = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [su2Mat, qOne]

private lemma su2Mat_sub (a b : Quat4) : su2Mat (qSub a b) = su2Mat a - su2Mat b := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [su2Mat, qSub] <;> ring

private lemma su2Mat_mul (a b : Quat4) : su2Mat (qMul a b) = su2Mat a * su2Mat b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [su2Mat, qMul, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

private lemma su2Mat_conj (a : Quat4) : su2Mat (qConj a) = (su2Mat a)ᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [su2Mat, qConj, Matrix.conjTranspose_apply]

private lemma su2Mat_conjTranspose_mul_self (a : Quat4) :
    (su2Mat a)ᴴ * su2Mat a = (qNormSq a : ℂ) • (1 : Matrix Qubit Qubit ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [su2Mat, qNormSq, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-- Exact isometry: the L2 spectral operator norm of `su2Mat a` equals `qNorm a`. -/
private lemma l2_opNorm_su2Mat (a : Quat4) : ‖su2Mat a‖ = qNorm a := by
  have hsq : ‖su2Mat a‖ * ‖su2Mat a‖ = qNormSq a := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self (su2Mat a), su2Mat_conjTranspose_mul_self,
      norm_smul, l2_opNorm_one_qubit, mul_one, Complex.norm_real, Real.norm_of_nonneg (qNormSq_nonneg a)]
  have hnn : 0 ≤ ‖su2Mat a‖ := norm_nonneg _
  dsimp only [qNorm]
  rw [← Real.sqrt_sq hnn, sq, hsq]

private lemma l2_opNorm_su2Mat_sub (a b : Quat4) : ‖su2Mat a - su2Mat b‖ = qDist a b := by
  rw [← su2Mat_sub, l2_opNorm_su2Mat]; rfl

/-- Every `U ∈ U(2)` factors as `exp(i θ) • su2Mat q` with `qNormSq q = 1`. -/
private lemma unitary2_factor_su2 {U : Matrix Qubit Qubit ℂ} (hU : U ∈ Matrix.unitaryGroup Qubit ℂ) :
    ∃ (θ : ℝ) (q : Quat4), qNormSq q = 1 ∧ U = Complex.exp (Complex.I * θ) • su2Mat q := by
  have hUhU : Uᴴ * U = 1 := by
    have := (Matrix.mem_unitaryGroup_iff').mp hU; simpa [Matrix.star_eq_conjTranspose] using this
  have hUUh : U * Uᴴ = 1 := by
    have := (Matrix.mem_unitaryGroup_iff).mp hU; simpa [Matrix.star_eq_conjTranspose] using this
  have hdet_norm : ‖U.det‖ = 1 := by
    have hd : (Uᴴ * U).det = 1 := by rw [hUhU, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_conjTranspose] at hd
    have hmul : ‖U.det‖ * ‖U.det‖ = 1 := by
      have h1 : ‖star U.det * U.det‖ = 1 := by rw [hd, norm_one]
      simpa [norm_mul, norm_star] using h1
    nlinarith [norm_nonneg U.det]
  let α : ℝ := Complex.arg U.det
  let φ : ℝ := -α / 2
  let V : Matrix Qubit Qubit ℂ := Complex.exp (Complex.I * φ) • U
  have hexp_norm : ‖Complex.exp (Complex.I * φ)‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I φ
  have hVhV : Vᴴ * V = 1 := by
    have hstar : star (Complex.exp (Complex.I * φ)) * Complex.exp (Complex.I * φ) = 1 := by
      rw [RCLike.star_def, mul_comm, Complex.mul_conj', hexp_norm]; norm_num
    calc Vᴴ * V = (star (Complex.exp (Complex.I * φ)) • Uᴴ) * (Complex.exp (Complex.I * φ) • U) := by
            simp [V, Matrix.conjTranspose_smul]
      _ = (star (Complex.exp (Complex.I * φ)) * Complex.exp (Complex.I * φ)) • (Uᴴ * U) := by
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = 1 := by rw [hstar, hUhU, one_smul]
  have hVdet : V.det = 1 := by
    have hcard : Fintype.card Qubit = 2 := Fintype.card_fin 2
    rw [Matrix.det_smul, hcard]
    have hsq : Complex.exp (Complex.I * φ) ^ 2 = Complex.exp (-(Complex.arg U.det * Complex.I)) := by
      rw [sq, ← Complex.exp_add]; congr 1; simp only [φ, α]; push_cast; ring
    have hpolar : (‖U.det‖ : ℂ) * Complex.exp (Complex.arg U.det * Complex.I) = U.det :=
      Complex.norm_mul_exp_arg_mul_I U.det
    rw [hdet_norm, Complex.ofReal_one, one_mul] at hpolar
    calc Complex.exp (Complex.I * φ) ^ 2 * U.det
        = Complex.exp (-(Complex.arg U.det * Complex.I)) *
            Complex.exp (Complex.arg U.det * Complex.I) := by rw [hsq, hpolar]
      _ = Complex.exp (-(Complex.arg U.det * Complex.I) + Complex.arg U.det * Complex.I) :=
            (Complex.exp_add _ _).symm
      _ = 1 := by rw [neg_add_cancel, Complex.exp_zero]
  set a : ℂ := V 0 0
  set b : ℂ := V 0 1
  set c : ℂ := V 1 0
  set d : ℂ := V 1 1
  have hdet_eq : a * d - b * c = 1 := by
    have := Matrix.det_fin_two V; rw [hVdet] at this; exact this.symm
  have h00 : star a * a + star c * c = 1 := by
    have := congrFun (congrFun hVhV 0) 0
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, a, c] using this
  have h01 : star a * b + star c * d = 0 := by
    have := congrFun (congrFun hVhV 0) 1
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, a, b, c, d] using this
  have h11 : star b * b + star d * d = 1 := by
    have := congrFun (congrFun hVhV 1) 1
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, b, d] using this
  have h10 : star b * a + star d * c = 0 := by
    have := congrFun (congrFun hVhV 1) 0
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, a, b, c, d] using this
  have hd_eq : d = star a := by
    have hsub : d - star a = 0 := by
      calc d - star a = (star a * a + star c * c) * d - star a * (a * d - b * c) := by
              rw [h00, hdet_eq]; ring
        _ = c * (star a * b + star c * d) := by ring
        _ = 0 := by rw [h01, mul_zero]
    exact sub_eq_zero.mp hsub
  have hc_eq : c = -star b := by
    have hadd : c + star b = 0 := by
      calc c + star b = (star b * b + star d * d) * c + star b * (a * d - b * c) := by
              rw [h11, hdet_eq]; ring
        _ = d * (star b * a + star d * c) := by ring
        _ = 0 := by rw [h10, mul_zero]
    exact eq_neg_of_add_eq_zero_left hadd
  let q : Quat4 := ⟨a.re, -b.im, -b.re, -a.im⟩
  have hq_norm : qNormSq q = 1 := by
    have hre : (star a * a + star c * c).re = 1 := by rw [h00]; simp
    have hc2 : star c * c = star b * b := by rw [hc_eq]; simp [mul_comm]
    rw [hc2] at hre
    have hre_exp : (star a * a + star b * b).re = a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2 := by
      simp [Complex.mul_re, sq]; ring
    dsimp only [qNormSq, q]; linarith
  have hV_eq : V = su2Mat q := by
    ext i j
    fin_cases i <;> fin_cases j
    · change a = (a.re : ℂ) - Complex.I * ((-a.im : ℝ) : ℂ)
      apply Complex.ext <;> simp
    · change b = -((-b.re : ℝ) : ℂ) - Complex.I * ((-b.im : ℝ) : ℂ)
      apply Complex.ext <;> simp
    · change c = ((-b.re : ℝ) : ℂ) - Complex.I * ((-b.im : ℝ) : ℂ)
      rw [hc_eq]; apply Complex.ext <;> simp
    · change d = (a.re : ℂ) + Complex.I * ((-a.im : ℝ) : ℂ)
      rw [hd_eq]; apply Complex.ext <;> simp
  refine ⟨-φ, q, hq_norm, ?_⟩
  rw [← hV_eq]
  simp only [V, smul_smul, ← Complex.exp_add]
  have hzero : Complex.I * ↑(-φ) + Complex.I * ↑φ = 0 := by push_cast; ring
  rw [hzero, Complex.exp_zero, one_smul]

end QuatSU2

/-! ## Section 3: Exact `SU(2)` Group-Commutator Factorization & Perturbation Bound -/

section GroupCommutator

/-- Pure-imaginary conjugation of equal-length 3-vectors `u` to `v`:
    produces a unit quaternion `S` such that `S · (0, u) · S⁻¹ = (0, v)`. -/
private lemma quat_conj_vec_eq (ux uy uz vx vy vz : ℝ)
    (hlen : ux ^ 2 + uy ^ 2 + uz ^ 2 = vx ^ 2 + vy ^ 2 + vz ^ 2) :
    ∃ S : Quat4, qNormSq S = 1 ∧
      qMul (qMul S ⟨0, ux, uy, uz⟩) (qConj S) = ⟨0, vx, vy, vz⟩ := by
  by_cases hsum : (ux + vx) ^ 2 + (uy + vy) ^ 2 + (uz + vz) ^ 2 = 0
  · have hux : vx = -ux := by nlinarith [sq_nonneg (ux + vx), sq_nonneg (uy + vy), sq_nonneg (uz + vz)]
    have huy : vy = -uy := by nlinarith [sq_nonneg (ux + vx), sq_nonneg (uy + vy), sq_nonneg (uz + vz)]
    have huz : vz = -uz := by nlinarith [sq_nonneg (ux + vx), sq_nonneg (uy + vy), sq_nonneg (uz + vz)]
    -- Pick a unit vector orthogonal to `(ux, uy, uz)`
    by_cases hxy : ux ^ 2 + uy ^ 2 = 0
    · have hx0 : ux = 0 := by nlinarith [sq_nonneg ux, sq_nonneg uy]
      have hy0 : uy = 0 := by nlinarith [sq_nonneg ux, sq_nonneg uy]
      refine ⟨⟨0, 1, 0, 0⟩, by norm_num [qNormSq], ?_⟩
      ext <;> simp [qMul, qConj, hux, huy, huz, hx0, hy0]
    · have hpos : 0 < ux ^ 2 + uy ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hxy)
      set r := Real.sqrt (ux ^ 2 + uy ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
      have hr2 : r ^ 2 = ux ^ 2 + uy ^ 2 := Real.sq_sqrt hpos.le
      refine ⟨⟨0, -uy / r, ux / r, 0⟩, ?_, ?_⟩
      · dsimp only [qNormSq]; field_simp [hr_pos.ne']; linarith
      · rw [hux, huy, huz]
        ext <;> dsimp only [qMul, qConj] <;> field_simp [hr_pos.ne']
        · ring
        · linear_combination ux * hr2
        · linear_combination uy * hr2
        · linear_combination uz * hr2
  · have hpos : 0 < (ux + vx) ^ 2 + (uy + vy) ^ 2 + (uz + vz) ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm hsum)
    set r := Real.sqrt ((ux + vx) ^ 2 + (uy + vy) ^ 2 + (uz + vz) ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
    have hr2 : r ^ 2 = (ux + vx) ^ 2 + (uy + vy) ^ 2 + (uz + vz) ^ 2 := Real.sq_sqrt hpos.le
    refine ⟨⟨0, (ux + vx) / r, (uy + vy) / r, (uz + vz) / r⟩, ?_, ?_⟩
    · dsimp only [qNormSq]; field_simp [hr_pos.ne']; linarith
    · ext <;> dsimp only [qMul, qConj] <;> field_simp [hr_pos.ne']
      · ring
      · linear_combination -vx * hr2 + (ux + vx) * hlen
      · linear_combination -vy * hr2 + (uy + vy) * hlen
      · linear_combination -vz * hr2 + (uz + vz) * hlen

/-- **Exact `SU(2)` group-commutator factorization:**
    for every `Δ ∈ S³` with `qDist Δ qOne ≤ 1 / 2`, there exist `V, W ∈ S³` with
    `qComm V W = Δ` and `qDist V qOne, qDist W qOne ≤ √(qDist Δ qOne)` (constant 1!). -/
private lemma su2_group_commutator {Δ : Quat4} (hΔ : qNormSq Δ = 1) (hsmall : qDist Δ qOne ≤ 1 / 2) :
    ∃ V W : Quat4,
      qNormSq V = 1 ∧ qNormSq W = 1 ∧
      qComm V W = Δ ∧
      qDist V qOne ≤ Real.sqrt (qDist Δ qOne) ∧
      qDist W qOne ≤ Real.sqrt (qDist Δ qOne) := by
  set d := qDist Δ qOne
  have hd0 : 0 ≤ d := qDist_nonneg Δ qOne
  have hs2_le : d / 2 ≤ 1 := by linarith
  set s := Real.sqrt (d / 2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = d / 2 := Real.sq_sqrt (by linarith)
  have h1ms2 : 0 ≤ 1 - s ^ 2 := by linarith
  set c := Real.sqrt (1 - s ^ 2)
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hc2 : c ^ 2 = 1 - s ^ 2 := Real.sq_sqrt h1ms2
  have hcs1 : c ^ 2 + s ^ 2 = 1 := by linarith
  let V₀ : Quat4 := ⟨c, s, 0, 0⟩
  let W₀ : Quat4 := ⟨c, 0, s, 0⟩
  have hV₀ : qNormSq V₀ = 1 := by dsimp only [qNormSq, V₀]; linarith
  have hW₀ : qNormSq W₀ = 1 := by dsimp only [qNormSq, W₀]; linarith
  let C₀ := qComm V₀ W₀
  have hC₀_norm : qNormSq C₀ = 1 := by
    dsimp only [C₀, qComm]
    rw [qNormSq_mul, qNormSq_mul, qNormSq_mul, qNormSq_conj, qNormSq_conj, hV₀, hW₀]; norm_num
  have hC₀_w : C₀.w = 1 - 2 * s ^ 4 := by
    dsimp only [C₀, qComm, qMul, qConj, V₀, W₀]
    nlinarith [hcs1]
  have hΔ_w : Δ.w = 1 - d ^ 2 / 2 := by
    have := qDist_one_sq hΔ; linarith
  have hw_eq : C₀.w = Δ.w := by
    rw [hC₀_w, hΔ_w]
    have hs4 : s ^ 4 = d ^ 2 / 4 := by
      have : s ^ 4 = (s ^ 2) ^ 2 := by ring
      rw [this, hs2]; ring
    linarith
  have him_len : C₀.x ^ 2 + C₀.y ^ 2 + C₀.z ^ 2 = Δ.x ^ 2 + Δ.y ^ 2 + Δ.z ^ 2 := by
    dsimp only [qNormSq] at hC₀_norm hΔ
    rw [hw_eq] at hC₀_norm; linarith
  obtain ⟨S, hS_norm, hS_conj⟩ := quat_conj_vec_eq C₀.x C₀.y C₀.z Δ.x Δ.y Δ.z him_len
  have hSC₀ : qMul (qMul S C₀) (qConj S) = Δ := by
    have hsplit : ∀ q : Quat4, q = qAdd ⟨q.w, 0, 0, 0⟩ ⟨0, q.x, q.y, q.z⟩ := fun q => by
      ext <;> dsimp only [qAdd] <;> ring
    have hreal : ∀ r : ℝ, qMul (qMul S ⟨r, 0, 0, 0⟩) (qConj S) = ⟨r, 0, 0, 0⟩ := fun r => by
      dsimp only [qNormSq] at hS_norm
      ext <;> dsimp only [qMul, qConj]
      · linear_combination r * hS_norm
      · ring
      · ring
      · ring
    rw [hsplit C₀, qMul_add, qAdd_mul, hreal C₀.w, hS_conj, hw_eq]
    exact (hsplit Δ).symm
  let V := qMul (qMul S V₀) (qConj S)
  let W := qMul (qMul S W₀) (qConj S)
  have hV_norm : qNormSq V = 1 := by
    dsimp only [V]; rw [qNormSq_mul, qNormSq_mul, qNormSq_conj, hS_norm, hV₀]; norm_num
  have hW_norm : qNormSq W = 1 := by
    dsimp only [W]; rw [qNormSq_mul, qNormSq_mul, qNormSq_conj, hS_norm, hW₀]; norm_num
  have hcomm_conj : qComm V W = qMul (qMul S C₀) (qConj S) := by
    dsimp only [qComm, V, W, C₀]
    rw [qConj_mul_rev, qConj_mul_rev, qConj_conj, qConj_mul_rev, qConj_mul_rev, qConj_conj]
    simp only [qMul_assoc]
    have hSS : qMul (qConj S) S = qOne := qConj_mul hS_norm
    rw [← qMul_assoc (qConj S) S, hSS, qOne_mul]
    rw [← qMul_assoc (qConj S) S, hSS, qOne_mul]
    rw [← qMul_assoc (qConj S) S, hSS, qOne_mul]
  have hV₀_dist : qDist V₀ qOne ≤ Real.sqrt d := by
    have hsq : qDist V₀ qOne ^ 2 ≤ d := by
      rw [qDist_one_sq hV₀]
      have hc_le1 : c ≤ 1 := by nlinarith only [hc2, hc0, sq_nonneg s]
      have h2c : 2 * (1 - c) ≤ 2 * (1 - c ^ 2) := by nlinarith only [hc0, hc_le1]
      dsimp only [V₀]; linarith only [h2c, hc2, hs2]
    calc qDist V₀ qOne = Real.sqrt (qDist V₀ qOne ^ 2) := (Real.sqrt_sq (qDist_nonneg _ _)).symm
      _ ≤ Real.sqrt d := Real.sqrt_le_sqrt hsq
  have hW₀_dist : qDist W₀ qOne ≤ Real.sqrt d := by
    have hsq : qDist W₀ qOne ^ 2 ≤ d := by
      rw [qDist_one_sq hW₀]
      have hc_le1 : c ≤ 1 := by nlinarith only [hc2, hc0, sq_nonneg s]
      have h2c : 2 * (1 - c) ≤ 2 * (1 - c ^ 2) := by nlinarith only [hc0, hc_le1]
      dsimp only [W₀]; linarith only [h2c, hc2, hs2]
    calc qDist W₀ qOne = Real.sqrt (qDist W₀ qOne ^ 2) := (Real.sqrt_sq (qDist_nonneg _ _)).symm
      _ ≤ Real.sqrt d := Real.sqrt_le_sqrt hsq
  have hdist_conj : ∀ U : Quat4, qDist (qMul (qMul S U) (qConj S)) qOne = qDist U qOne := fun U => by
    have h1 : qOne = qMul (qMul S qOne) (qConj S) := by rw [qMul_one, qMul_conj hS_norm]
    conv_lhs => rw [h1]
    rw [qDist_mul_right (by rw [qNormSq_conj]; exact hS_norm), qDist_mul_left hS_norm]
  exact ⟨V, W, hV_norm, hW_norm, hcomm_conj.trans hSC₀,
    (hdist_conj V₀).trans_le hV₀_dist, (hdist_conj W₀).trans_le hW₀_dist⟩

/-- **Dawson–Nielsen commutator perturbation bound:**
    if `qDist V 1, qDist W 1 ≤ √ε` and `qDist V' V, qDist W' W ≤ ε` with `0 ≤ ε ≤ 1/64`,
    then `qDist (qComm V' W') (qComm V W) ≤ 5 * ε * √ε`. -/
private lemma qComm_perturb_le {V W V' W' : Quat4} {ε : ℝ}
    (hV : qNormSq V = 1) (hW : qNormSq W = 1) (hV' : qNormSq V' = 1) (hW' : qNormSq W' = 1)
    (hε0 : 0 ≤ ε) (hε_le : ε ≤ 1 / 64)
    (hV1 : qDist V qOne ≤ Real.sqrt ε) (hW1 : qDist W qOne ≤ Real.sqrt ε)
    (hdV : qDist V' V ≤ ε) (hdW : qDist W' W ≤ ε) :
    qDist (qComm V' W') (qComm V W) ≤ 5 * ε * Real.sqrt ε := by
  have hsq_le : Real.sqrt ε ≤ 1 / 8 := by
    calc Real.sqrt ε ≤ Real.sqrt (1 / 64) := Real.sqrt_le_sqrt hε_le
      _ = 1 / 8 := by rw [show (1 / 64 : ℝ) = (1 / 8) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq0 : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε
  have hV'1 : qDist V' qOne ≤ Real.sqrt ε + ε := by linarith [qDist_triangle V' V qOne, hdV, hV1]
  have hW'1 : qDist W' qOne ≤ Real.sqrt ε + ε := by linarith [qDist_triangle W' W qOne, hdW, hW1]
  -- Express `qComm A B - 1 = (A B - B A) A⁻¹ B⁻¹`
  let brack : Quat4 → Quat4 → Quat4 := fun A B => qSub (qMul A B) (qMul B A)
  have hcomm_brack : ∀ A B : Quat4, qNormSq A = 1 → qNormSq B = 1 →
      qSub (qComm A B) qOne = qMul (brack A B) (qMul (qConj A) (qConj B)) := fun A B hA hB => by
    dsimp only [qComm, brack]
    rw [qSub_mul]
    congr 1
    rw [qMul_assoc, ← qMul_assoc A (qConj A), qMul_conj hA, qOne_mul, qMul_conj hB]
  have hdiff_eq : qSub (qComm V' W') (qComm V W) =
      qAdd (qMul (qSub (brack V' W') (brack V W)) (qMul (qConj V) (qConj W)))
           (qMul (brack V' W') (qSub (qMul (qConj V') (qConj W')) (qMul (qConj V) (qConj W)))) := by
    have h1 : qSub (qComm V' W') (qComm V W) =
        qSub (qSub (qComm V' W') qOne) (qSub (qComm V W) qOne) := by
      ext <;> dsimp only [qSub, qOne] <;> ring
    rw [h1, hcomm_brack V' W' hV' hW', hcomm_brack V W hV hW]
    ext <;> dsimp only [qAdd, qSub, qMul] <;> ring
  -- Term 1: `brack V' W' - brack V W`
  have hbrack_diff : qSub (brack V' W') (brack V W) =
      qSub (qAdd (qMul (qSub V' V) (qSub W qOne)) (qMul (qSub V' qOne) (qSub W' W)))
           (qAdd (qMul (qSub W' W) (qSub V qOne)) (qMul (qSub W' qOne) (qSub V' V))) := by
    ext <;> dsimp only [brack, qSub, qAdd, qMul, qOne] <;> ring
  have hterm1_norm : qNorm (qSub (brack V' W') (brack V W)) ≤ 4 * ε * Real.sqrt ε + 2 * ε ^ 2 := by
    rw [hbrack_diff]
    calc qNorm _ ≤ qNorm (qAdd (qMul (qSub V' V) (qSub W qOne)) (qMul (qSub V' qOne) (qSub W' W))) +
          qNorm (qAdd (qMul (qSub W' W) (qSub V qOne)) (qMul (qSub W' qOne) (qSub V' V))) := qNorm_sub_le _ _
      _ ≤ (qNorm (qMul (qSub V' V) (qSub W qOne)) + qNorm (qMul (qSub V' qOne) (qSub W' W))) +
          (qNorm (qMul (qSub W' W) (qSub V qOne)) + qNorm (qMul (qSub W' qOne) (qSub V' V))) :=
            add_le_add (qNorm_add_le _ _) (qNorm_add_le _ _)
      _ = (qDist V' V * qDist W qOne + qDist V' qOne * qDist W' W) +
          (qDist W' W * qDist V qOne + qDist W' qOne * qDist V' V) := by
            simp only [qNorm_mul]; rfl
      _ ≤ (ε * Real.sqrt ε + (Real.sqrt ε + ε) * ε) + (ε * Real.sqrt ε + (Real.sqrt ε + ε) * ε) := by
            have h1 := mul_le_mul hdV hW1 (qDist_nonneg _ _) hε0
            have h2 := mul_le_mul hV'1 hdW (qDist_nonneg _ _) (by linarith)
            have h3 := mul_le_mul hdW hV1 (qDist_nonneg _ _) hε0
            have h4 := mul_le_mul hW'1 hdV (qDist_nonneg _ _) (by linarith)
            linarith
      _ = 4 * ε * Real.sqrt ε + 2 * ε ^ 2 := by ring
  -- Term 2: `brack V' W'` and `qConj V' * qConj W' - qConj V * qConj W`
  have hbrack'_eq : brack V' W' =
      qSub (qMul (qSub V' qOne) (qSub W' qOne)) (qMul (qSub W' qOne) (qSub V' qOne)) := by
    ext <;> dsimp only [brack, qSub, qMul, qOne] <;> ring
  have hbrack'_norm : qNorm (brack V' W') ≤ 2 * (Real.sqrt ε + ε) ^ 2 := by
    rw [hbrack'_eq]
    calc qNorm _ ≤ qNorm (qMul (qSub V' qOne) (qSub W' qOne)) + qNorm (qMul (qSub W' qOne) (qSub V' qOne)) :=
            qNorm_sub_le _ _
      _ = qDist V' qOne * qDist W' qOne + qDist W' qOne * qDist V' qOne := by
            simp only [qNorm_mul]; rfl
      _ ≤ (Real.sqrt ε + ε) * (Real.sqrt ε + ε) + (Real.sqrt ε + ε) * (Real.sqrt ε + ε) := by
            have h1 := mul_le_mul hV'1 hW'1 (qDist_nonneg _ _) (by linarith)
            have h2 := mul_le_mul hW'1 hV'1 (qDist_nonneg _ _) (by linarith)
            linarith
      _ = 2 * (Real.sqrt ε + ε) ^ 2 := by ring
  have hconj_diff : qDist (qMul (qConj V') (qConj W')) (qMul (qConj V) (qConj W)) ≤ 2 * ε := by
    calc qDist (qMul (qConj V') (qConj W')) (qMul (qConj V) (qConj W))
        ≤ qDist (qConj V') (qConj V) + qDist (qConj W') (qConj W) :=
          qDist_mul_le (by rw [qNormSq_conj]; exact hV') (by rw [qNormSq_conj]; exact hW)
      _ = qDist V' V + qDist W' W := by rw [qDist_conj, qDist_conj]
      _ ≤ 2 * ε := by linarith
  have hVW_norm : qNorm (qMul (qConj V) (qConj W)) = 1 := by
    dsimp only [qNorm]
    rw [qNormSq_mul, qNormSq_conj, qNormSq_conj, hV, hW]; simp
  calc qDist (qComm V' W') (qComm V W)
      = qNorm (qSub (qComm V' W') (qComm V W)) := rfl
    _ ≤ qNorm (qMul (qSub (brack V' W') (brack V W)) (qMul (qConj V) (qConj W))) +
        qNorm (qMul (brack V' W') (qSub (qMul (qConj V') (qConj W')) (qMul (qConj V) (qConj W)))) := by
          rw [hdiff_eq]; exact qNorm_add_le _ _
    _ = qNorm (qSub (brack V' W') (brack V W)) * 1 +
        qNorm (brack V' W') * qDist (qMul (qConj V') (qConj W')) (qMul (qConj V) (qConj W)) := by
          rw [qNorm_mul, hVW_norm, qNorm_mul]; rfl
    _ ≤ (4 * ε * Real.sqrt ε + 2 * ε ^ 2) + 2 * (Real.sqrt ε + ε) ^ 2 * (2 * ε) := by
          have h2 := mul_le_mul hbrack'_norm hconj_diff (qDist_nonneg _ _) (by positivity)
          linarith
    _ ≤ 5 * ε * Real.sqrt ε := by
          have hsq2 : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε0
          have hε_sq : ε = Real.sqrt ε * Real.sqrt ε := by nlinarith [hsq2]
          nlinarith [hsq_le, hsq0, hε0, hε_le, hsq2]

end GroupCommutator

/-! ## Section 4: Density of `{H, T, T†}` in `SU(2)` via Irrational Rotation & Orthogonal Euler -/

section CliffordTDensity

/-- `QRep w q`: the 1-qubit Clifford+T word `w` implements `su2Mat q` up to global phase. -/
private def QRep (w : List (CliffordTGate 1)) (q : Quat4) : Prop :=
  qNormSq q = 1 ∧ ∃ φ : ℝ, Complex.exp (Complex.I * φ) • eval1QWord w = su2Mat q

private lemma QRep_one : QRep [] qOne :=
  ⟨qNormSq_one, 0, by simp [eval1QWord, su2Mat_one]⟩

private lemma QRep_append {w₁ w₂ : List (CliffordTGate 1)} {q₁ q₂ : Quat4}
    (h₁ : QRep w₁ q₁) (h₂ : QRep w₂ q₂) : QRep (w₁ ++ w₂) (qMul q₁ q₂) := by
  refine ⟨by rw [qNormSq_mul, h₁.1, h₂.1, mul_one], ?_⟩
  obtain ⟨φ₁, hφ₁⟩ := h₁.2
  obtain ⟨φ₂, hφ₂⟩ := h₂.2
  refine ⟨φ₁ + φ₂, ?_⟩
  rw [eval1QWord_append, su2Mat_mul, ← hφ₁, ← hφ₂, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← Complex.exp_add]
  congr 1; congr 1; push_cast; ring

private lemma QRep_inv {w : List (CliffordTGate 1)} {q : Quat4} (h : QRep w q) :
    QRep (wordInv1Q w) (qConj q) := by
  refine ⟨by rw [qNormSq_conj]; exact h.1, ?_⟩
  obtain ⟨φ, hφ⟩ := h.2
  refine ⟨-φ, ?_⟩
  rw [eval1QWord_inv, su2Mat_conj, ← hφ, Matrix.conjTranspose_smul]
  congr 1
  rw [RCLike.star_def, ← Complex.exp_conj]
  congr 1; simp

private def qH : Quat4 := ⟨0, (Real.sqrt 2)⁻¹, 0, (Real.sqrt 2)⁻¹⟩

private def qT : Quat4 := ⟨Real.cos (Real.pi / 8), 0, 0, Real.sin (Real.pi / 8)⟩

private lemma qH_norm : qNormSq qH = 1 := by
  dsimp only [qNormSq, qH]
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

private lemma qT_norm : qNormSq qT = 1 := by
  dsimp only [qNormSq, qT]
  have := Real.cos_sq_add_sin_sq (Real.pi / 8); linarith

private lemma QRep_H : QRep [.H 0] qH := by
  refine ⟨qH_norm, -Real.pi / 2, ?_⟩
  have hexp : Complex.exp (Complex.I * ((-Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
    have hcos : Complex.cos ((-Real.pi / 2 : ℝ) : ℂ) = 0 := by
      rw [← Complex.ofReal_cos, neg_div, Real.cos_neg, Real.cos_pi_div_two]; simp
    have hsin : Complex.sin ((-Real.pi / 2 : ℝ) : ℂ) = -1 := by
      rw [← Complex.ofReal_sin, neg_div, Real.sin_neg, Real.sin_pi_div_two]; simp
    rw [hcos, hsin]; ring
  rw [hexp]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eval1QWord, eval1QGate, hadamard1Mat, su2Mat, qH]

private lemma QRep_T : QRep [.T 0] qT := by
  refine ⟨qT_norm, -Real.pi / 8, ?_⟩
  have hexp_neg : Complex.exp (Complex.I * ((-Real.pi / 8 : ℝ) : ℂ)) =
      (Real.cos (Real.pi / 8) : ℂ) - Complex.I * (Real.sin (Real.pi / 8) : ℂ) := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [neg_div, Real.cos_neg, Real.sin_neg]; push_cast; ring
  have hexp_pos : Complex.exp (Complex.I * ((-Real.pi / 8 : ℝ) : ℂ)) *
      Complex.exp (Complex.I * Real.pi / 4) =
      (Real.cos (Real.pi / 8) : ℂ) + Complex.I * (Real.sin (Real.pi / 8) : ℂ) := by
    rw [← Complex.exp_add]
    have harg : Complex.I * ((-Real.pi / 8 : ℝ) : ℂ) + Complex.I * Real.pi / 4 =
        ((Real.pi / 8 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  have h1 : eval1QWord [.T 0] = tGate1Mat := by simp [eval1QWord, eval1QGate]
  rw [h1]
  ext i j
  fin_cases i <;> fin_cases j
  · change Complex.exp (Complex.I * ((-Real.pi / 8 : ℝ) : ℂ)) * 1 =
      (Real.cos (Real.pi / 8) : ℂ) - Complex.I * (Real.sin (Real.pi / 8) : ℂ)
    rw [mul_one]; exact hexp_neg
  · change Complex.exp (Complex.I * ((-Real.pi / 8 : ℝ) : ℂ)) * 0 = -(0 : ℂ) - Complex.I * 0
    simp
  · change Complex.exp (Complex.I * ((-Real.pi / 8 : ℝ) : ℂ)) * 0 = (0 : ℂ) - Complex.I * 0
    simp
  · change Complex.exp (Complex.I * ((-Real.pi / 8 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * Real.pi / 4) =
      (Real.cos (Real.pi / 8) : ℂ) + Complex.I * (Real.sin (Real.pi / 8) : ℂ)
    exact hexp_pos

/-- Axis-angle quaternion `cos θ + sin θ · (u₀ i + u₁ j + u₂ k)` (half-angle `θ`). -/
private def rotAxis (u : Fin 3 → ℝ) (θ : ℝ) : Quat4 :=
  ⟨Real.cos θ, Real.sin θ * u 0, Real.sin θ * u 1, Real.sin θ * u 2⟩

private def dot3 (u v : Fin 3 → ℝ) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

private def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

private lemma rotAxis_norm {u : Fin 3 → ℝ} (hu : dot3 u u = 1) (θ : ℝ) :
    qNormSq (rotAxis u θ) = 1 := by
  dsimp only [qNormSq, rotAxis, dot3] at hu ⊢
  nlinarith [Real.cos_sq_add_sin_sq θ, hu]

private lemma rotAxis_add {u : Fin 3 → ℝ} (hu : dot3 u u = 1) (θ₁ θ₂ : ℝ) :
    qMul (rotAxis u θ₁) (rotAxis u θ₂) = rotAxis u (θ₁ + θ₂) := by
  dsimp only [dot3] at hu
  ext <;> dsimp only [qMul, rotAxis]
  · rw [Real.cos_add]; linear_combination -(Real.sin θ₁ * Real.sin θ₂) * hu
  · rw [Real.sin_add]; ring
  · rw [Real.sin_add]; ring
  · rw [Real.sin_add]; ring

private lemma rotAxis_conj (u : Fin 3 → ℝ) (θ : ℝ) :
    qConj (rotAxis u θ) = rotAxis u (-θ) := by
  ext <;> simp [qConj, rotAxis, Real.cos_neg, Real.sin_neg]

private lemma qDist_rotAxis_le {u : Fin 3 → ℝ} (hu : dot3 u u = 1) (θ₁ θ₂ : ℝ) :
    qDist (rotAxis u θ₁) (rotAxis u θ₂) ≤ |θ₁ - θ₂| := by
  have hsq : qDist (rotAxis u θ₁) (rotAxis u θ₂) ^ 2 = (2 * Real.sin ((θ₁ - θ₂) / 2)) ^ 2 := by
    rw [qDist, qNorm_sq]
    dsimp only [qNormSq, qSub, rotAxis, dot3] at hu ⊢
    have hcos : Real.cos (θ₁ - θ₂) = Real.cos θ₁ * Real.cos θ₂ + Real.sin θ₁ * Real.sin θ₂ :=
      Real.cos_sub θ₁ θ₂
    have h2 : Real.cos (θ₁ - θ₂) = 1 - 2 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
      have := Real.cos_two_mul ((θ₁ - θ₂) / 2)
      rw [show 2 * ((θ₁ - θ₂) / 2) = θ₁ - θ₂ by ring] at this
      nlinarith [this, Real.cos_sq_add_sin_sq ((θ₁ - θ₂) / 2)]
    have h1 := Real.cos_sq_add_sin_sq θ₁
    have h2' := Real.cos_sq_add_sin_sq θ₂
    nlinarith [hu, hcos, h2, h1, h2']
  have h1 : qDist (rotAxis u θ₁) (rotAxis u θ₂) = |2 * Real.sin ((θ₁ - θ₂) / 2)| := by
    rw [← Real.sqrt_sq (qDist_nonneg _ _), hsq, Real.sqrt_sq_eq_abs]
  rw [h1, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hsin := Real.abs_sin_le_abs (x := (θ₁ - θ₂) / 2)
  rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hsin
  linarith

/-- Conjugation action of a quaternion `q` on a 3-vector `v`. -/
private def conjVec (q : Quat4) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let r := qMul (qMul q ⟨0, v 0, v 1, v 2⟩) (qConj q)
  ![r.x, r.y, r.z]

private lemma conjVec_quat (q : Quat4) (v : Fin 3 → ℝ) :
    qMul (qMul q ⟨0, v 0, v 1, v 2⟩) (qConj q) =
      ⟨0, conjVec q v 0, conjVec q v 1, conjVec q v 2⟩ := by
  ext
  · dsimp only [qMul, qConj]; ring
  · rfl
  · rfl
  · rfl

private lemma conj_rotAxis {q : Quat4} (hq : qNormSq q = 1) (v : Fin 3 → ℝ) (θ : ℝ) :
    qMul (qMul q (rotAxis v θ)) (qConj q) = rotAxis (conjVec q v) θ := by
  have hsplit : rotAxis v θ = qAdd ⟨Real.cos θ, 0, 0, 0⟩
      ⟨0, Real.sin θ * v 0, Real.sin θ * v 1, Real.sin θ * v 2⟩ := by
    ext <;> simp [rotAxis, qAdd]
  have hreal : qMul (qMul q ⟨Real.cos θ, 0, 0, 0⟩) (qConj q) = ⟨Real.cos θ, 0, 0, 0⟩ := by
    dsimp only [qNormSq] at hq
    ext <;> dsimp only [qMul, qConj]
    · linear_combination Real.cos θ * hq
    · ring
    · ring
    · ring
  have him : qMul (qMul q ⟨0, Real.sin θ * v 0, Real.sin θ * v 1, Real.sin θ * v 2⟩) (qConj q) =
      ⟨0, Real.sin θ * conjVec q v 0, Real.sin θ * conjVec q v 1, Real.sin θ * conjVec q v 2⟩ := by
    ext <;> dsimp only [conjVec, qMul, qConj, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;> ring
  rw [hsplit, qMul_add, qAdd_mul, hreal, him]
  ext <;> simp [rotAxis, qAdd]

private lemma dot3_conjVec_self {q : Quat4} (hq : qNormSq q = 1) (v : Fin 3 → ℝ) :
    dot3 (conjVec q v) (conjVec q v) = dot3 v v := by
  have h1 : qNormSq (qMul (qMul q ⟨0, v 0, v 1, v 2⟩) (qConj q)) = dot3 v v := by
    rw [qNormSq_mul, qNormSq_mul, qNormSq_conj, hq, one_mul, mul_one]
    dsimp only [qNormSq, dot3]; ring
  rw [conjVec_quat] at h1
  dsimp only [qNormSq, dot3] at h1 ⊢
  linarith

private lemma dot3_rotAxis_conjVec {u v : Fin 3 → ℝ} (hu : dot3 u u = 1) (hv : dot3 v v = 1) (φ : ℝ) :
    dot3 v (conjVec (rotAxis u φ) v) =
      (dot3 u v) ^ 2 + (1 - (dot3 u v) ^ 2) * Real.cos (2 * φ) := by
  rw [Real.cos_two_mul]
  dsimp only [dot3, conjVec, rotAxis, qMul, qConj, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hu hv ⊢
  linear_combination
    (2 * (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) ^ 2 - 1) * Real.cos_sq_add_sin_sq φ +
    (Real.cos φ ^ 2 - Real.sin φ ^ 2) * hv -
    Real.sin φ ^ 2 * (v 0 * v 0 + v 1 * v 1 + v 2 * v 2) * hu

/-- Exact global ZYZ Euler factorization in ANY right-handed orthonormal basis `(e₁, e₂, e₃)` of `ℝ³`. -/
private lemma su2_euler_ortho {e₁ e₂ : Fin 3 → ℝ} (he₁ : dot3 e₁ e₁ = 1) (he₂ : dot3 e₂ e₂ = 1)
    (horth : dot3 e₁ e₂ = 0) {q : Quat4} (hq : qNormSq q = 1) :
    ∃ α β γ : ℝ, q = qMul (qMul (rotAxis e₁ α) (rotAxis e₂ β)) (rotAxis e₁ γ) := by
  let e₃ : Fin 3 → ℝ := cross3 e₁ e₂
  have he₃ : dot3 e₃ e₃ = 1 := by
    dsimp only [dot3, e₃, cross3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at he₁ he₂ horth ⊢
    nlinarith [he₁, he₂, horth]
  have h13 : dot3 e₁ e₃ = 0 := by
    dsimp only [dot3, e₃, cross3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have h23 : dot3 e₂ e₃ = 0 := by
    dsimp only [dot3, e₃, cross3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  let qv : Fin 3 → ℝ := ![q.x, q.y, q.z]
  let a : ℝ := dot3 qv e₁
  let b : ℝ := dot3 qv e₂
  let c : ℝ := dot3 qv e₃
  -- Orthonormal basis expansion `qv = a e₁ + b e₂ + c e₃`
  have hbasis : ∀ k : Fin 3, qv k = a * e₁ k + b * e₂ k + c * e₃ k := by
    -- Compute the determinant of the orthogonal matrix `[e₁, e₂, e₃]`: it equals `1`, hence `Eᵀ E = I → E Eᵀ = I`!
    let E : Matrix (Fin 3) (Fin 3) ℝ := fun i j =>
      if j = 0 then e₁ i else if j = 1 then e₂ i else e₃ i
    have hEtE : Eᵀ * E = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]
      simp only [Matrix.transpose_apply]
      dsimp only [E]
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
          ↓reduceIte] <;>
        dsimp only [dot3] at he₁ he₂ he₃ horth h13 h23 <;>
        linarith
    have hEEt : E * Eᵀ = 1 := mul_eq_one_comm.mp hEtE
    intro k
    have hrow : ∀ j : Fin 3, (E * Eᵀ) k j = (if k = j then 1 else 0) := fun j => by
      rw [hEEt, Matrix.one_apply]
    have h0 := hrow 0; have h1 := hrow 1; have h2 := hrow 2
    rw [Matrix.mul_apply, Fin.sum_univ_three] at h0 h1 h2
    simp only [Matrix.transpose_apply] at h0 h1 h2
    dsimp only [E] at h0 h1 h2
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte] at h0 h1 h2
    fin_cases k <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
        ↓reduceIte, a, b, c, dot3, qv, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at h0 h1 h2 ⊢ <;>
      linear_combination -q.x * h0 - q.y * h1 - q.z * h2
  have hsum_sq : q.w ^ 2 + a ^ 2 + b ^ 2 + c ^ 2 = 1 := by
    have h0 := hbasis 0; have h1 := hbasis 1; have h2 := hbasis 2
    dsimp only [qv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    dsimp only [qNormSq] at hq
    dsimp only [dot3] at he₁ he₂ he₃ horth h13 h23
    rw [h0, h1, h2] at hq
    linear_combination hq - a ^ 2 * he₁ - b ^ 2 * he₂ - c ^ 2 * he₃ -
      2 * a * b * horth - 2 * a * c * h13 - 2 * b * c * h23
  let r₁ : ℝ := Real.sqrt (q.w ^ 2 + a ^ 2)
  let r₂ : ℝ := Real.sqrt (b ^ 2 + c ^ 2)
  have hr₁0 : 0 ≤ r₁ := Real.sqrt_nonneg _
  have hr₂0 : 0 ≤ r₂ := Real.sqrt_nonneg _
  have hr₁_sq : r₁ ^ 2 = q.w ^ 2 + a ^ 2 := Real.sq_sqrt (by positivity)
  have hr₂_sq : r₂ ^ 2 = b ^ 2 + c ^ 2 := Real.sq_sqrt (by positivity)
  have hr_sum : r₁ ^ 2 + r₂ ^ 2 = 1 := by linarith
  have hr₁_le1 : r₁ ≤ 1 := by nlinarith [hr_sum, hr₁0, sq_nonneg r₂]
  let β : ℝ := Real.arccos r₁
  have hcosβ : Real.cos β = r₁ := Real.cos_arccos (by linarith) hr₁_le1
  have hsinβ : Real.sin β = r₂ := by
    rw [Real.sin_arccos, show 1 - r₁ ^ 2 = r₂ ^ 2 by linarith, Real.sqrt_sq hr₂0]
  let z₁ : ℂ := ⟨q.w, a⟩
  let z₂ : ℂ := ⟨b, c⟩
  have hz₁_norm : ‖z₁‖ = r₁ := by
    rw [Complex.norm_def, Complex.normSq_apply]; dsimp only [r₁, z₁]; ring_nf
  have hz₂_norm : ‖z₂‖ = r₂ := by
    rw [Complex.norm_def, Complex.normSq_apply]; dsimp only [r₂, z₂]; ring_nf
  let θp : ℝ := Complex.arg z₁
  let θm : ℝ := Complex.arg z₂
  have hzp := Complex.norm_mul_exp_arg_mul_I z₁
  have hzm := Complex.norm_mul_exp_arg_mul_I z₂
  rw [hz₁_norm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at hzp
  rw [hz₂_norm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at hzm
  have hw_eq : r₁ * Real.cos θp = q.w := by
    have := congrArg Complex.re hzp
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, z₁] at this
    exact this
  have ha_eq : r₁ * Real.sin θp = a := by
    have := congrArg Complex.im hzp
    simp only [Complex.mul_im, Complex.add_im, Complex.mul_re, Complex.add_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, sub_zero, add_zero, zero_add, mul_one, z₁] at this
    exact this
  have hb_eq : r₂ * Real.cos θm = b := by
    have := congrArg Complex.re hzm
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, z₂] at this
    exact this
  have hc_eq : r₂ * Real.sin θm = c := by
    have := congrArg Complex.im hzm
    simp only [Complex.mul_im, Complex.add_im, Complex.mul_re, Complex.add_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, sub_zero, add_zero, zero_add, mul_one, z₂] at this
    exact this
  refine ⟨(θp + θm) / 2, β, (θp - θm) / 2, ?_⟩
  -- Check Euler product in `(e₁, e₂, e₃)` coordinates
  have hαpγ : (θp + θm) / 2 + (θp - θm) / 2 = θp := by ring
  have hαmγ : (θp + θm) / 2 - (θp - θm) / 2 = θm := by ring
  have hc_add : Real.cos ((θp + θm) / 2) * Real.cos ((θp - θm) / 2) -
      Real.sin ((θp + θm) / 2) * Real.sin ((θp - θm) / 2) = Real.cos θp := by
    rw [← Real.cos_add, hαpγ]
  have hs_add : Real.sin ((θp + θm) / 2) * Real.cos ((θp - θm) / 2) +
      Real.cos ((θp + θm) / 2) * Real.sin ((θp - θm) / 2) = Real.sin θp := by
    rw [← Real.sin_add, hαpγ]
  have hc_sub : Real.cos ((θp + θm) / 2) * Real.cos ((θp - θm) / 2) +
      Real.sin ((θp + θm) / 2) * Real.sin ((θp - θm) / 2) = Real.cos θm := by
    rw [← Real.cos_sub, hαmγ]
  have hs_sub : Real.sin ((θp + θm) / 2) * Real.cos ((θp - θm) / 2) -
      Real.cos ((θp + θm) / 2) * Real.sin ((θp - θm) / 2) = Real.sin θm := by
    rw [← Real.sin_sub, hαmγ]
  have hprod : qMul (qMul (rotAxis e₁ ((θp + θm) / 2)) (rotAxis e₂ β)) (rotAxis e₁ ((θp - θm) / 2)) =
      ⟨Real.cos β * Real.cos θp,
       Real.cos β * Real.sin θp * e₁ 0 + Real.sin β * Real.cos θm * e₂ 0 + Real.sin β * Real.sin θm * e₃ 0,
       Real.cos β * Real.sin θp * e₁ 1 + Real.sin β * Real.cos θm * e₂ 1 + Real.sin β * Real.sin θm * e₃ 1,
       Real.cos β * Real.sin θp * e₁ 2 + Real.sin β * Real.cos θm * e₂ 2 + Real.sin β * Real.sin θm * e₃ 2⟩ := by
    dsimp only [dot3] at he₁ horth
    ext <;> dsimp only [qMul, rotAxis, e₃, cross3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    · linear_combination Real.cos β * hc_add -
        Real.cos β * Real.sin ((θp + θm) / 2) * Real.sin ((θp - θm) / 2) * he₁ -
        Real.sin β * (Real.sin ((θp + θm) / 2) * Real.cos ((θp - θm) / 2) +
          Real.cos ((θp + θm) / 2) * Real.sin ((θp - θm) / 2)) * horth
    · linear_combination Real.cos β * e₁ 0 * hs_add + Real.sin β * e₂ 0 * hc_sub +
        Real.sin β * (e₁ 1 * e₂ 2 - e₁ 2 * e₂ 1) * hs_sub +
        Real.sin β * Real.sin ((θp + θm) / 2) * Real.sin ((θp - θm) / 2) * e₂ 0 * he₁ -
        2 * Real.sin ((θp + θm) / 2) * Real.sin β * Real.sin ((θp - θm) / 2) * e₁ 0 * horth
    · linear_combination Real.cos β * e₁ 1 * hs_add + Real.sin β * e₂ 1 * hc_sub +
        Real.sin β * (e₁ 2 * e₂ 0 - e₁ 0 * e₂ 2) * hs_sub +
        Real.sin β * Real.sin ((θp + θm) / 2) * Real.sin ((θp - θm) / 2) * e₂ 1 * he₁ -
        2 * Real.sin ((θp + θm) / 2) * Real.sin β * Real.sin ((θp - θm) / 2) * e₁ 1 * horth
    · linear_combination Real.cos β * e₁ 2 * hs_add + Real.sin β * e₂ 2 * hc_sub +
        Real.sin β * (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0) * hs_sub +
        Real.sin β * Real.sin ((θp + θm) / 2) * Real.sin ((θp - θm) / 2) * e₂ 2 * he₁ -
        2 * Real.sin ((θp + θm) / 2) * Real.sin β * Real.sin ((θp - θm) / 2) * e₁ 2 * horth
  rw [hprod, hcosβ, hsinβ, hw_eq, ha_eq, hb_eq, hc_eq]
  have h0 := hbasis 0; have h1 := hbasis 1; have h2 := hbasis 2
  dsimp only [qv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
  ext <;> simp [h0, h1, h2]

/-! ### 2-Adic Irrationality Proof for `C = A B` (`2 cos(θ) = -1/2 + √2`) -/

private def chebP : ℕ → ℤ
  | 0 => 2
  | 1 => -1
  | n + 2 => -chebP (n + 1) + 4 * chebQ (n + 1) - 4 * chebP n
where
  chebQ : ℕ → ℤ
    | 0 => 0
    | 1 => 2
    | n + 2 => 2 * chebP (n + 1) - chebQ (n + 1) - 4 * chebQ n

private lemma chebP_odd : ∀ n : ℕ, 1 ≤ n → chebP n % 2 = 1
  | 0, h => by omega
  | 1, _ => by decide
  | n + 2, _ => by
    have ih := chebP_odd (n + 1) (by omega)
    dsimp only [chebP]
    omega

private lemma cheb_cos_formula (θ : ℝ) (h1 : 2 * Real.cos θ = -1 / 2 + Real.sqrt 2) :
    ∀ n : ℕ, 2 * Real.cos ((n : ℝ) * θ) =
      ((chebP n : ℝ) + (chebP.chebQ n : ℝ) * Real.sqrt 2) / (2 : ℝ) ^ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [chebP, chebP.chebQ]
    | 1 =>
      simp only [Nat.cast_one, one_mul, chebP, chebP.chebQ, Int.cast_neg, Int.cast_one,
        Int.cast_ofNat, pow_one]
      linarith
    | m + 2 =>
      have ihm1 := ih (m + 1) (by omega)
      have ihm0 := ih m (by omega)
      have hrec : 2 * Real.cos (((m + 2 : ℕ) : ℝ) * θ) =
          (2 * Real.cos θ) * (2 * Real.cos (((m + 1 : ℕ) : ℝ) * θ)) - 2 * Real.cos ((m : ℝ) * θ) := by
        have hadd := Real.cos_add (((m + 1 : ℕ) : ℝ) * θ) θ
        have hsub := Real.cos_sub (((m + 1 : ℕ) : ℝ) * θ) θ
        have h1' : (((m + 1 : ℕ) : ℝ) * θ) + θ = (((m + 2 : ℕ) : ℝ) * θ) := by push_cast; ring
        have h2' : (((m + 1 : ℕ) : ℝ) * θ) - θ = ((m : ℝ) * θ) := by push_cast; ring
        rw [h1'] at hadd; rw [h2'] at hsub
        linarith
      rw [hrec, h1, ihm1, ihm0]
      dsimp only [chebP, chebP.chebQ]
      have h2ne : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      push_cast
      simp only [pow_succ]
      field_simp [h2ne]
      ring_nf; rw [hsq2]; ring

private lemma no_nat_sq_eq_two_mul_sq : ∀ a b : ℕ, b ≠ 0 → a ^ 2 ≠ 2 * b ^ 2 := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b hb heq
    have ha_even : 2 ∣ a := by
      by_contra hodd
      have h1 : a = 2 * (a / 2) + 1 := by omega
      have h2 : a ^ 2 % 2 = 1 := by rw [h1]; ring_nf; omega
      omega
    obtain ⟨a', rfl⟩ := ha_even
    have hb_even : 2 ∣ b := by
      by_contra hodd
      have h1 : b = 2 * (b / 2) + 1 := by omega
      rw [h1] at heq; ring_nf at heq; omega
    obtain ⟨b', rfl⟩ := hb_even
    have ha'_lt : a' < 2 * a' := by
      have : 2 * a' ≠ 0 := by intro h0; rw [h0] at heq; simp at heq; omega
      omega
    exact ih a' ha'_lt b' (by omega) (by nlinarith)

private lemma cos_ne_pm_one_of_cheb (θ : ℝ) (h1 : 2 * Real.cos θ = -1 / 2 + Real.sqrt 2)
    {n : ℕ} (hn : 1 ≤ n) : Real.cos ((n : ℝ) * θ) ≠ 1 ∧ Real.cos ((n : ℝ) * θ) ≠ -1 := by
  have hform := cheb_cos_formula θ h1 n
  have hodd := chebP_odd n hn
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hne : ∀ s : ℤ, s = 1 ∨ s = -1 → Real.cos ((n : ℝ) * θ) ≠ (s : ℝ) := by
    intro s hs heq
    rw [heq] at hform
    have hmul : (2 : ℝ) * (s : ℝ) * (2 : ℝ) ^ n = (chebP n : ℝ) + (chebP.chebQ n : ℝ) * Real.sqrt 2 := by
      have := (div_eq_iff h2pos.ne').mp hform.symm
      linarith
    by_cases hq0 : chebP.chebQ n = 0
    · rw [hq0, Int.cast_zero, zero_mul, add_zero] at hmul
      have hint : chebP n = s * (2 : ℤ) ^ (n + 1) := by
        have hcast : ((s * (2 : ℤ) ^ (n + 1) : ℤ) : ℝ) = (chebP n : ℝ) := by
          push_cast; rw [pow_succ]; linarith
        exact_mod_cast hcast.symm
      have heven : chebP n % 2 = 0 := by
        rw [hint, pow_succ]
        have : s * ((2 : ℤ) ^ n * 2) = 2 * (s * (2 : ℤ) ^ n) := by ring
        rw [this]; omega
      omega
    · set u : ℤ := s * (2 : ℤ) ^ (n + 1) - chebP n
      set v : ℤ := chebP.chebQ n
      have huv_real : (u : ℝ) = (v : ℝ) * Real.sqrt 2 := by
        dsimp only [u, v]; push_cast; rw [pow_succ]; linarith
      have hsq_real : ((u ^ 2 : ℤ) : ℝ) = ((2 * v ^ 2 : ℤ) : ℝ) := by
        push_cast; rw [huv_real, mul_pow, Real.sq_sqrt (by norm_num)]; ring
      have hsq_int : u ^ 2 = 2 * v ^ 2 := by exact_mod_cast hsq_real
      have hsq_nat_z : ((u.natAbs ^ 2 : ℕ) : ℤ) = ((2 * v.natAbs ^ 2 : ℕ) : ℤ) := by
        push_cast; rw [sq_abs, sq_abs]; exact hsq_int
      exact no_nat_sq_eq_two_mul_sq u.natAbs v.natAbs (Int.natAbs_ne_zero.mpr hq0)
        (by exact_mod_cast hsq_nat_z)
  exact ⟨by simpa using hne 1 (Or.inl rfl), by simpa using hne (-1) (Or.inr rfl)⟩

/-- Pigeonhole density on `S¹`: if `cos(k α) ≠ 1` for all `k ≥ 1`, then `{k α mod 2π : k ∈ ℕ}` is dense. -/
private lemma irrational_circle_dense' (α : ℝ) (hα : ∀ k : ℕ, 1 ≤ k → Real.cos ((k : ℝ) * α) ≠ 1)
    (θ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (m : ℤ), |(k : ℝ) * α - θ - (m : ℝ) * (2 * Real.pi)| < ε := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  let N : ℕ := max 1 (Nat.ceil (2 * Real.pi / ε) + 1)
  have hNpos : 0 < N := by omega
  have hN_gt : 2 * Real.pi / (N : ℝ) < ε := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hNpos)]
    have hceil : 2 * Real.pi / ε ≤ (Nat.ceil (2 * Real.pi / ε) : ℝ) := Nat.le_ceil _
    have hNge : (Nat.ceil (2 * Real.pi / ε) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast le_max_right 1 _
    have : 2 * Real.pi / ε < (N : ℝ) := by linarith
    linarith [(div_lt_iff₀ hε).mp this]
  let frac : ℝ → ℝ := fun x => x - (⌊x / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi)
  have hfrac_mem : ∀ x : ℝ, 0 ≤ frac x ∧ frac x < 2 * Real.pi := fun x => by
    dsimp only [frac]
    have h1 := Int.floor_le (x / (2 * Real.pi))
    have h2 := Int.lt_floor_add_one (x / (2 * Real.pi))
    rw [le_div_iff₀ h2pi] at h1
    rw [div_lt_iff₀ h2pi] at h2
    exact ⟨by linarith, by linarith⟩
  let bucket : Fin (N + 1) → Fin N := fun k =>
    ⟨min (N - 1) (Nat.floor (frac ((k.val : ℝ) * α) * (N : ℝ) / (2 * Real.pi))), by omega⟩
  have hcard : Fintype.card (Fin N) < Fintype.card (Fin (N + 1)) := by simp
  obtain ⟨j₁, j₂, hne, hbeq⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
  have hfloor_lt : ∀ x : ℝ, 0 ≤ x → x < 2 * Real.pi →
      Nat.floor (x * (N : ℝ) / (2 * Real.pi)) < N := fun x hx0 hxlt => by
    rw [Nat.floor_lt (by positivity)]
    rw [div_lt_iff₀ h2pi]
    have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
    nlinarith [hxlt, hN_rpos]
  have hmin_eq : ∀ k : Fin (N + 1),
      (bucket k).val = Nat.floor (frac ((k.val : ℝ) * α) * (N : ℝ) / (2 * Real.pi)) := fun k => by
    have hlt := hfloor_lt (frac ((k.val : ℝ) * α)) (hfrac_mem _).1 (hfrac_mem _).2
    simp only [bucket, min_eq_right (Nat.le_sub_one_of_lt hlt)]
  have hfeq : Nat.floor (frac ((j₁.val : ℝ) * α) * (N : ℝ) / (2 * Real.pi)) =
      Nat.floor (frac ((j₂.val : ℝ) * α) * (N : ℝ) / (2 * Real.pi)) := by
    rw [← hmin_eq j₁, ← hmin_eq j₂, hbeq]
  have hdiff_lt : |frac ((j₁.val : ℝ) * α) - frac ((j₂.val : ℝ) * α)| < 2 * Real.pi / (N : ℝ) := by
    set n0 := Nat.floor (frac ((j₁.val : ℝ) * α) * (N : ℝ) / (2 * Real.pi))
    have h1a : (n0 : ℝ) ≤ frac ((j₁.val : ℝ) * α) * (N : ℝ) / (2 * Real.pi) :=
      Nat.floor_le (by have := (hfrac_mem ((j₁.val : ℝ) * α)).1; positivity)
    have h1b : frac ((j₁.val : ℝ) * α) * (N : ℝ) / (2 * Real.pi) < (n0 : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h2a : (n0 : ℝ) ≤ frac ((j₂.val : ℝ) * α) * (N : ℝ) / (2 * Real.pi) := by
      rw [hfeq]; exact Nat.floor_le (by have := (hfrac_mem ((j₂.val : ℝ) * α)).1; positivity)
    have h2b : frac ((j₂.val : ℝ) * α) * (N : ℝ) / (2 * Real.pi) < (n0 : ℝ) + 1 := by
      rw [hfeq]; exact Nat.lt_floor_add_one _
    have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
    have hsub : (frac ((j₁.val : ℝ) * α) - frac ((j₂.val : ℝ) * α)) * (N : ℝ) / (2 * Real.pi) =
        frac ((j₁.val : ℝ) * α) * (N : ℝ) / (2 * Real.pi) -
        frac ((j₂.val : ℝ) * α) * (N : ℝ) / (2 * Real.pi) := by ring
    rw [abs_lt]
    constructor
    · rw [← neg_div, div_lt_iff₀ hN_rpos]
      have hlt : -1 < (frac ((j₁.val : ℝ) * α) - frac ((j₂.val : ℝ) * α)) * (N : ℝ) / (2 * Real.pi) := by linarith
      have := (lt_div_iff₀ h2pi).mp hlt; linarith
    · rw [lt_div_iff₀ hN_rpos]
      have hlt : (frac ((j₁.val : ℝ) * α) - frac ((j₂.val : ℝ) * α)) * (N : ℝ) / (2 * Real.pi) < 1 := by linarith
      have := (div_lt_iff₀ h2pi).mp hlt; linarith
  have hj_ord : ∃ (a b : ℕ), a < b ∧ |frac ((b : ℝ) * α) - frac ((a : ℝ) * α)| < ε := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨j₁.val, j₂.val, hlt, by rw [abs_sub_comm]; exact hdiff_lt.trans hN_gt⟩
    · exact ⟨j₂.val, j₁.val, hgt, hdiff_lt.trans hN_gt⟩
  obtain ⟨a, b, hab, hstep_lt⟩ := hj_ord
  let d : ℕ := b - a
  have hd_pos : 1 ≤ d := by omega
  let δ : ℝ := frac ((b : ℝ) * α) - frac ((a : ℝ) * α)
  let m₀ : ℤ := ⌊(b : ℝ) * α / (2 * Real.pi)⌋ - ⌊(a : ℝ) * α / (2 * Real.pi)⌋
  have hδ_eq : (d : ℝ) * α - (m₀ : ℝ) * (2 * Real.pi) = δ := by
    have hba : (d : ℝ) = (b : ℝ) - (a : ℝ) := by exact_mod_cast Nat.cast_sub hab.le
    dsimp only [δ, frac, m₀]; rw [hba]; push_cast; ring
  have hδ_ne : δ ≠ 0 := by
    intro h0
    have hcos : Real.cos ((d : ℝ) * α) = 1 := by
      have : (d : ℝ) * α = (m₀ : ℝ) * (2 * Real.pi) := by linarith
      rw [this, Real.cos_int_mul_two_pi]
    exact hα d hd_pos hcos
  by_cases hδ_pos : 0 < δ
  · let t : ℝ := frac θ
    have ht := hfrac_mem θ
    let r : ℕ := Nat.floor (t / δ)
    have hr1 : (r : ℝ) * δ ≤ t :=
      (le_div_iff₀ hδ_pos).mp (Nat.floor_le (div_nonneg ht.1 hδ_pos.le))
    have hr2 : t < ((r : ℝ) + 1) * δ := (div_lt_iff₀ hδ_pos).mp (Nat.lt_floor_add_one _)
    refine ⟨r * d, (r : ℤ) * m₀ - ⌊θ / (2 * Real.pi)⌋, ?_⟩
    have hval : ((r * d : ℕ) : ℝ) * α - θ - (((r : ℤ) * m₀ - ⌊θ / (2 * Real.pi)⌋ : ℤ) : ℝ) * (2 * Real.pi) =
        (r : ℝ) * δ - t := by
      push_cast; dsimp only [t, frac]; linear_combination (r : ℝ) * hδ_eq
    rw [hval, abs_lt]
    have hδ_lt : δ < ε := by rwa [abs_of_pos hδ_pos] at hstep_lt
    constructor <;> linarith
  · have hδ_neg : δ < 0 := lt_of_le_of_ne (not_lt.mp hδ_pos) hδ_ne
    have hnd_pos : 0 < -δ := by linarith
    let t : ℝ := 2 * Real.pi - frac θ
    have ht := hfrac_mem θ
    let r : ℕ := Nat.floor (t / (-δ))
    have hr1 : (r : ℝ) * (-δ) ≤ t :=
      (le_div_iff₀ hnd_pos).mp (Nat.floor_le (div_nonneg (by linarith [ht.2]) hnd_pos.le))
    have hr2 : t < ((r : ℝ) + 1) * (-δ) := (div_lt_iff₀ hnd_pos).mp (Nat.lt_floor_add_one _)
    refine ⟨r * d, (r : ℤ) * m₀ - ⌊θ / (2 * Real.pi)⌋ - 1, ?_⟩
    have hval : ((r * d : ℕ) : ℝ) * α - θ - (((r : ℤ) * m₀ - ⌊θ / (2 * Real.pi)⌋ - 1 : ℤ) : ℝ) * (2 * Real.pi) =
        t - (r : ℝ) * (-δ) := by
      push_cast; dsimp only [t, frac]; linear_combination (r : ℝ) * hδ_eq
    rw [hval, abs_lt]
    have hnd_lt : -δ < ε := by rwa [abs_of_neg hδ_neg] at hstep_lt
    constructor <;> linarith

/-- **Density of `{H, T, T†}` in `SU(2)`:**
    for every `q ∈ S³` and `ε > 0`, there exist `w : List (CliffordTGate 1)` and `q_w ∈ S³`
    with `QRep w q_w` and `qDist q_w q < ε`. -/
private lemma cliffordT_dense_su2 {q : Quat4} (hq : qNormSq q = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (w : List (CliffordTGate 1)) (q_w : Quat4), QRep w q_w ∧ qDist q_w q < ε := by
  -- 1. Build `qZ = qT^4 = (0, 0, 0, 1)`, `qB = qH qT qH⁻¹`, `qC = qT qB`
  let wB : List (CliffordTGate 1) := [.H 0] ++ [.T 0] ++ wordInv1Q [.H 0]
  let qB : Quat4 := qMul (qMul qH qT) (qConj qH)
  have hQRep_B : QRep wB qB := QRep_append (QRep_append QRep_H QRep_T) (QRep_inv QRep_H)
  let wC : List (CliffordTGate 1) := [.T 0] ++ wB
  let qC : Quat4 := qMul qT qB
  have hQRep_C : QRep wC qC := QRep_append QRep_T hQRep_B
  let wZ : List (CliffordTGate 1) := ([.T 0] ++ [.T 0]) ++ ([.T 0] ++ [.T 0])
  let qZ : Quat4 := qMul (qMul qT qT) (qMul qT qT)
  have hQRep_Z : QRep wZ qZ :=
    QRep_append (QRep_append QRep_T QRep_T) (QRep_append QRep_T QRep_T)
  -- Explicit trig values at `π / 8`
  have hcos_sq : Real.cos (Real.pi / 8) ^ 2 = (2 + Real.sqrt 2) / 4 := by
    have h2 := Real.cos_two_mul (Real.pi / 8)
    rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four] at h2
    linarith
  have hsin_sq : Real.sin (Real.pi / 8) ^ 2 = (2 - Real.sqrt 2) / 4 := by
    linarith [Real.cos_sq_add_sin_sq (Real.pi / 8), hcos_sq]
  have hsc : Real.sin (Real.pi / 8) * Real.cos (Real.pi / 8) = Real.sqrt 2 / 4 := by
    have h2 := Real.sin_two_mul (Real.pi / 8)
    rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.sin_pi_div_four] at h2
    linarith
  have hqZ_eq : qZ = ⟨0, 0, 0, 1⟩ := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    ext <;> dsimp only [qZ, qMul, qT]
    · nlinarith [hcos_sq, hsin_sq, hsq2]
    · ring
    · ring
    · nlinarith [hcos_sq, hsin_sq, hsc, hsq2]
  have hqB_eq : qB = ⟨Real.cos (Real.pi / 8), Real.sin (Real.pi / 8), 0, 0⟩ := by
    have hsq2 : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
      rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    ext <;> dsimp only [qB, qMul, qConj, qH, qT] <;> ring_nf <;> (try rw [hsq2]) <;> ring
  have hqC_w : qC.w = (2 + Real.sqrt 2) / 4 := by
    dsimp only [qC, qMul]; rw [hqB_eq]; dsimp only [qT]; linarith [hcos_sq]
  have hqC_x : qC.x = Real.sqrt 2 / 4 := by
    dsimp only [qC, qMul]; rw [hqB_eq]; dsimp only [qT]; linarith [hsc]
  have hqC_y : qC.y = (2 - Real.sqrt 2) / 4 := by
    dsimp only [qC, qMul]; rw [hqB_eq]; dsimp only [qT]; linarith [hsin_sq]
  have hqC_z : qC.z = Real.sqrt 2 / 4 := by
    dsimp only [qC, qMul]; rw [hqB_eq]; dsimp only [qT]; linarith [hsc]
  have hsq2_gt : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq2_lt : Real.sqrt 2 < 2 := by
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hqC_w_lt1 : qC.w < 1 := by rw [hqC_w]; linarith
  have hqC_w_gt0 : 0 < qC.w := by rw [hqC_w]; linarith
  -- Express `qC = rotAxis n₁ α_C`
  let α_C : ℝ := Real.arccos qC.w
  have hcosα : Real.cos α_C = qC.w := Real.cos_arccos (by linarith) hqC_w_lt1.le
  have hsinα_pos : 0 < Real.sin α_C := by
    rw [Real.sin_arccos]; exact Real.sqrt_pos.mpr (by nlinarith only [hqC_w_gt0, hqC_w_lt1])
  have hsinα_sq : Real.sin α_C ^ 2 = qC.x ^ 2 + qC.y ^ 2 + qC.z ^ 2 := by
    have h1 := hQRep_C.1; dsimp only [qNormSq] at h1
    have hcs := Real.cos_sq_add_sin_sq α_C; rw [hcosα] at hcs
    linarith only [hcs, h1]
  let n₁ : Fin 3 → ℝ := ![qC.x / Real.sin α_C, qC.y / Real.sin α_C, qC.z / Real.sin α_C]
  have hn₁_unit : dot3 n₁ n₁ = 1 := by
    dsimp only [dot3, n₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hsinα_pos.ne']; linarith
  have hqC_rot : qC = rotAxis n₁ α_C := by
    ext
    · exact hcosα.symm
    · simp only [rotAxis, n₁, Matrix.cons_val_zero]; field_simp [hsinα_pos.ne']
    · simp only [rotAxis, n₁, Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp [hsinα_pos.ne']
    · simp only [rotAxis, n₁, Matrix.cons_val, Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp [hsinα_pos.ne']
  -- Powers `C^k` are `QRep` and have irrational angle `α_C`
  have h2cos2α : 2 * Real.cos (2 * α_C) = -1 / 2 + Real.sqrt 2 := by
    rw [Real.cos_two_mul, hcosα, hqC_w]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    ring_nf; rw [hsq2]; ring
  have hα_irr : ∀ k : ℕ, 1 ≤ k → Real.cos ((k : ℝ) * α_C) ≠ 1 := by
    intro k hk heq
    have h2 : Real.cos ((k : ℝ) * (2 * α_C)) = 1 := by
      have : (k : ℝ) * (2 * α_C) = 2 * ((k : ℝ) * α_C) := by ring
      rw [this, Real.cos_two_mul, heq]; norm_num
    exact (cos_ne_pm_one_of_cheb (2 * α_C) h2cos2α hk).1 h2
  have hQRep_powC : ∀ k : ℕ, ∃ w : List (CliffordTGate 1), QRep w (rotAxis n₁ ((k : ℝ) * α_C)) := by
    intro k; induction k with
    | zero =>
      refine ⟨[], ?_⟩
      have : rotAxis n₁ ((0 : ℕ) * α_C) = qOne := by ext <;> simp [rotAxis, qOne]
      rw [this]; exact QRep_one
    | succ k ih =>
      obtain ⟨wk, hwk⟩ := ih
      refine ⟨wk ++ wC, ?_⟩
      have hmul : qMul (rotAxis n₁ ((k : ℝ) * α_C)) qC = rotAxis n₁ (((k + 1 : ℕ) : ℝ) * α_C) := by
        rw [hqC_rot, rotAxis_add hn₁_unit]; congr 1; push_cast; ring
      rw [← hmul]; exact QRep_append hwk hQRep_C
  -- Dense approximation on `rotAxis n₁`
  have hdense_n₁ : ∀ (θ : ℝ) {η : ℝ}, 0 < η →
      ∃ (w : List (CliffordTGate 1)) (qw : Quat4), QRep w qw ∧ qDist qw (rotAxis n₁ θ) < η := by
    intro θ η hη
    obtain ⟨k, m, hkm⟩ := irrational_circle_dense' α_C hα_irr θ hη
    obtain ⟨wk, hwk⟩ := hQRep_powC k
    refine ⟨wk, rotAxis n₁ ((k : ℝ) * α_C), hwk, ?_⟩
    have hper : rotAxis n₁ θ = rotAxis n₁ (θ + (m : ℝ) * (2 * Real.pi)) := by
      ext <;> dsimp only [rotAxis]
      · exact (Real.cos_add_int_mul_two_pi θ m).symm
      · rw [Real.sin_add_int_mul_two_pi]
      · rw [Real.sin_add_int_mul_two_pi]
      · rw [Real.sin_add_int_mul_two_pi]
    rw [hper]
    calc qDist (rotAxis n₁ ((k : ℝ) * α_C)) (rotAxis n₁ (θ + (m : ℝ) * (2 * Real.pi)))
        ≤ |(k : ℝ) * α_C - (θ + (m : ℝ) * (2 * Real.pi))| := qDist_rotAxis_le hn₁_unit _ _
      _ = |(k : ℝ) * α_C - θ - (m : ℝ) * (2 * Real.pi)| := by ring_nf
      _ < η := hkm
  -- Conjugate `n₁` by `qZ` to get `n₂` with `|dot3 n₁ n₂| < 1/2`
  let n₂ : Fin 3 → ℝ := conjVec qZ n₁
  have hn₂_unit : dot3 n₂ n₂ = 1 := by
    rw [dot3_conjVec_self hQRep_Z.1, hn₁_unit]
  have hd_bound : (dot3 n₁ n₂) ^ 2 < 1 / 4 := by
    have hn₂_vals : n₂ = ![-n₁ 0, -n₁ 1, n₁ 2] := by
      funext k; fin_cases k <;> simp [n₂, conjVec, hqZ_eq, qMul, qConj]
    have hdot_eq : dot3 n₁ n₂ = -((qC.y) ^ 2) / Real.sin α_C ^ 2 := by
      rw [hn₂_vals]
      dsimp only [dot3, n₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hqC_x, hqC_z]; field_simp [hsinα_pos.ne']; ring
    have hsin2_val : Real.sin α_C ^ 2 = (5 - 2 * Real.sqrt 2) / 8 := by
      rw [hsinα_sq, hqC_x, hqC_y, hqC_z]
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      ring_nf; rw [hsq2]; ring
    have hy2_val : qC.y ^ 2 = (3 - 2 * Real.sqrt 2) / 8 := by
      rw [hqC_y]
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      ring_nf; rw [hsq2]; ring
    have hfrac_lt : (3 - 2 * Real.sqrt 2) / (5 - 2 * Real.sqrt 2) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by linarith only [hsq2_lt]) (by norm_num)]
      linarith only [hsq2_gt]
    have hfrac_nn : 0 ≤ (3 - 2 * Real.sqrt 2) / (5 - 2 * Real.sqrt 2) := by
      have h1 : 0 ≤ (3 - 2 * Real.sqrt 2) / 8 := by rw [← hy2_val]; positivity
      exact div_nonneg (by linarith only [h1]) (by linarith only [hsq2_lt])
    have hdot_val : dot3 n₁ n₂ = -((3 - 2 * Real.sqrt 2) / (5 - 2 * Real.sqrt 2)) := by
      rw [hdot_eq, hsin2_val, hy2_val]; field_simp
    rw [hdot_val]; nlinarith only [hfrac_lt, hfrac_nn]
  -- Dense approximation on `rotAxis n₂` via `qZ` conjugation
  have hdense_n₂ : ∀ (θ : ℝ) {η : ℝ}, 0 < η →
      ∃ (w : List (CliffordTGate 1)) (qw : Quat4), QRep w qw ∧ qDist qw (rotAxis n₂ θ) < η := by
    intro θ η hη
    obtain ⟨w, qw, hqw, hdist⟩ := hdense_n₁ θ hη
    refine ⟨wZ ++ w ++ wordInv1Q wZ, qMul (qMul qZ qw) (qConj qZ),
      QRep_append (QRep_append hQRep_Z hqw) (QRep_inv hQRep_Z), ?_⟩
    have htarget : rotAxis n₂ θ = qMul (qMul qZ (rotAxis n₁ θ)) (qConj qZ) :=
      (conj_rotAxis hQRep_Z.1 n₁ θ).symm
    rw [htarget, qDist_mul_right (by rw [qNormSq_conj]; exact hQRep_Z.1), qDist_mul_left hQRep_Z.1]
    exact hdist
  -- Construct exact orthogonal axis `e₂ := conjVec (rotAxis n₂ (β₀ / 2)) n₁ ⊥ n₁`
  let d : ℝ := dot3 n₁ n₂
  have h1md2 : 0 < 1 - d ^ 2 := by linarith [hd_bound]
  let c0 : ℝ := -(d ^ 2) / (1 - d ^ 2)
  have hc0_lo : -1 ≤ c0 := by
    dsimp only [c0]; rw [le_div_iff₀ h1md2]; linarith [hd_bound]
  have hc0_hi : c0 ≤ 1 := by
    dsimp only [c0]; rw [div_le_iff₀ h1md2]; nlinarith only [sq_nonneg d, hd_bound]
  let β₀ : ℝ := Real.arccos c0
  let qR₀ : Quat4 := rotAxis n₂ (β₀ / 2)
  have hqR₀_norm : qNormSq qR₀ = 1 := rotAxis_norm hn₂_unit _
  let e₂ : Fin 3 → ℝ := conjVec qR₀ n₁
  have he₂_unit : dot3 e₂ e₂ = 1 := by rw [dot3_conjVec_self hqR₀_norm, hn₁_unit]
  have horth : dot3 n₁ e₂ = 0 := by
    have hdot := dot3_rotAxis_conjVec hn₂_unit hn₁_unit (β₀ / 2)
    have hsym : dot3 n₂ n₁ = d := by dsimp only [d, dot3]; ring
    rw [hsym, show 2 * (β₀ / 2) = β₀ by ring, Real.cos_arccos hc0_lo hc0_hi] at hdot
    dsimp only [e₂, qR₀]; rw [hdot]; dsimp only [c0]; field_simp [h1md2.ne']; ring
  -- Global ZYZ Euler factorization `q = R_{n₁}(α) · (qR₀ · R_{n₁}(β) · qR₀⁻¹) · R_{n₁}(γ)`
  obtain ⟨α, β, γ, hq_euler⟩ := su2_euler_ortho hn₁_unit he₂_unit horth hq
  have hη : 0 < ε / 5 := by linarith
  obtain ⟨w₁, q₁, hq₁, hd₁⟩ := hdense_n₁ α hη
  obtain ⟨wR, qR, hqR, hdR⟩ := hdense_n₂ (β₀ / 2) hη
  obtain ⟨w₂, q₂, hq₂, hd₂⟩ := hdense_n₁ β hη
  obtain ⟨w₃, q₃, hq₃, hd₃⟩ := hdense_n₁ γ hη
  refine ⟨w₁ ++ wR ++ w₂ ++ wordInv1Q wR ++ w₃,
    qMul (qMul q₁ (qMul (qMul qR q₂) (qConj qR))) q₃, ?_, ?_⟩
  · have hmid := QRep_append (QRep_append hqR hq₂) (QRep_inv hqR)
    have hleft := QRep_append hq₁ hmid
    have hall := QRep_append hleft hq₃
    simpa [List.append_assoc] using hall
  · have he₂_rot : rotAxis e₂ β = qMul (qMul qR₀ (rotAxis n₁ β)) (qConj qR₀) :=
      (conj_rotAxis hqR₀_norm n₁ β).symm
    rw [hq_euler, he₂_rot]
    have hR2_norm : qNormSq (qMul (qMul qR q₂) (qConj qR)) = 1 := by
      rw [qNormSq_mul, qNormSq_mul, qNormSq_conj, hqR.1, hq₂.1]; norm_num
    have hR02_norm : qNormSq (qMul (qMul qR₀ (rotAxis n₁ β)) (qConj qR₀)) = 1 := by
      rw [qNormSq_mul, qNormSq_mul, qNormSq_conj, hqR₀_norm, rotAxis_norm hn₁_unit]; norm_num
    have hinner : qDist (qMul (qMul qR q₂) (qConj qR))
        (qMul (qMul qR₀ (rotAxis n₁ β)) (qConj qR₀)) < 3 * (ε / 5) := by
      have h1 : qDist (qMul qR q₂) (qMul qR₀ (rotAxis n₁ β)) ≤ qDist qR qR₀ + qDist q₂ (rotAxis n₁ β) :=
        qDist_mul_le hqR.1 (rotAxis_norm hn₁_unit β)
      have h2 : qDist (qMul (qMul qR q₂) (qConj qR)) (qMul (qMul qR₀ (rotAxis n₁ β)) (qConj qR₀)) ≤
          qDist (qMul qR q₂) (qMul qR₀ (rotAxis n₁ β)) + qDist (qConj qR) (qConj qR₀) :=
        qDist_mul_le (by rw [qNormSq_mul, hqR.1, hq₂.1, mul_one]) (by rw [qNormSq_conj]; exact hqR₀_norm)
      rw [qDist_conj] at h2
      linarith
    have hleft : qDist (qMul q₁ (qMul (qMul qR q₂) (qConj qR)))
        (qMul (rotAxis n₁ α) (qMul (qMul qR₀ (rotAxis n₁ β)) (qConj qR₀))) < 4 * (ε / 5) := by
      have h1 := qDist_mul_le hq₁.1 hR02_norm
        (a₂ := rotAxis n₁ α) (b₁ := qMul (qMul qR q₂) (qConj qR))
      linarith
    have htot := qDist_mul_le
      (a₁ := qMul q₁ (qMul (qMul qR q₂) (qConj qR)))
      (a₂ := qMul (rotAxis n₁ α) (qMul (qMul qR₀ (rotAxis n₁ β)) (qConj qR₀)))
      (b₁ := q₃) (b₂ := rotAxis n₁ γ)
      (by rw [qNormSq_mul, hq₁.1, hR2_norm, mul_one]) (rotAxis_norm hn₁_unit γ)
    linarith

end CliffordTDensity

/-! ## Section 5: Compactness Finite `1/100`-Net & Dawson–Nielsen Recursion (`sk_su2_synth`) -/

section DawsonNielsen

private def toFin4 (q : Quat4) : Fin 4 → ℝ := ![q.w, q.x, q.y, q.z]

private def ofFin4 (p : Fin 4 → ℝ) : Quat4 := ⟨p 0, p 1, p 2, p 3⟩

private lemma ofFin4_toFin4 (q : Quat4) : ofFin4 (toFin4 q) = q := by
  ext <;> rfl

private lemma qDist_ofFin4_le (p₁ p₂ : Fin 4 → ℝ) :
    qDist (ofFin4 p₁) (ofFin4 p₂) ≤ 2 * ‖p₁ - p₂‖ := by
  have hcomp : ∀ i : Fin 4, (p₁ i - p₂ i) ^ 2 ≤ ‖p₁ - p₂‖ ^ 2 := fun i => by
    have h1 : |p₁ i - p₂ i| ≤ ‖p₁ - p₂‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (p₁ - p₂) i
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hsq : qNormSq (qSub (ofFin4 p₁) (ofFin4 p₂)) ≤ (2 * ‖p₁ - p₂‖) ^ 2 := by
    dsimp only [qNormSq, qSub, ofFin4]
    linarith [hcomp 0, hcomp 1, hcomp 2, hcomp 3]
  calc qDist (ofFin4 p₁) (ofFin4 p₂) = Real.sqrt (qNormSq (qSub (ofFin4 p₁) (ofFin4 p₂))) := rfl
    _ ≤ Real.sqrt ((2 * ‖p₁ - p₂‖) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = 2 * ‖p₁ - p₂‖ := Real.sqrt_sq (by positivity)

private lemma norm_toFin4_sub_le (q₁ q₂ : Quat4) :
    ‖toFin4 q₁ - toFin4 q₂‖ ≤ qDist q₁ q₂ := by
  rw [pi_norm_le_iff_of_nonneg (qDist_nonneg q₁ q₂)]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  fin_cases i <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      qNormSq, qSub, toFin4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    nlinarith only [sq_nonneg (q₁.w - q₂.w), sq_nonneg (q₁.x - q₂.x),
      sq_nonneg (q₁.y - q₂.y), sq_nonneg (q₁.z - q₂.z)]

/-- Compactness of `S³ ⊂ ℝ⁴` extracts a finite `1/100`-net of Clifford+T words of bounded length `L₀`. -/
private lemma exists_su2_eps0_net :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧
      ∀ q : Quat4, qNormSq q = 1 →
        ∃ (w : List (CliffordTGate 1)) (qw : Quat4),
          w.length ≤ L₀ ∧ QRep w qw ∧ qDist qw q ≤ 1 / 100 := by
  let S3 : Set (Fin 4 → ℝ) := {p | qNormSq (ofFin4 p) = 1}
  have hClosed : IsClosed S3 := by
    have hcont : Continuous (fun p : Fin 4 → ℝ => qNormSq (ofFin4 p)) := by
      dsimp only [qNormSq, ofFin4]
      fun_prop
    exact isClosed_singleton.preimage hcont
  have hBounded : Bornology.IsBounded S3 := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin 4 → ℝ)]
    refine ⟨1, fun p hp => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    rw [Real.norm_eq_abs]
    have hp1 : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = 1 := hp
    fin_cases i <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, abs_le] <;>
      constructor <;>
      nlinarith only [hp1, sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
  have hCompact : IsCompact S3 := Metric.isCompact_of_isClosed_isBounded hClosed hBounded
  -- Choose a `1/200`-net witness for every `p ∈ S3`
  have hcov_pt : ∀ p : S3, ∃ (w : List (CliffordTGate 1)) (qw : Quat4),
      QRep w qw ∧ qDist qw (ofFin4 p.1) < 1 / 200 := fun p =>
    cliffordT_dense_su2 p.2 (by norm_num)
  let wOf : S3 → List (CliffordTGate 1) := fun p => (hcov_pt p).choose
  let qOf : S3 → Quat4 := fun p => (hcov_pt p).choose_spec.choose
  have hspec : ∀ p : S3, QRep (wOf p) (qOf p) ∧ qDist (qOf p) (ofFin4 p.1) < 1 / 200 :=
    fun p => (hcov_pt p).choose_spec.choose_spec
  have hsub : S3 ⊆ ⋃ p : S3, Metric.ball (toFin4 (qOf p)) (1 / 200) := by
    intro p hp
    refine Set.mem_iUnion.mpr ⟨⟨p, hp⟩, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 := norm_toFin4_sub_le (ofFin4 p) (qOf ⟨p, hp⟩)
    have h2 : toFin4 (ofFin4 p) = p := by funext i; fin_cases i <;> rfl
    rw [h2, qNorm_sub_comm] at h1
    exact h1.trans_lt (hspec ⟨p, hp⟩).2
  obtain ⟨F, hF_cov⟩ := hCompact.elim_finite_subcover
    (fun p : S3 => Metric.ball (toFin4 (qOf p)) (1 / 200))
    (fun _ => Metric.isOpen_ball) hsub
  let L₀ : ℕ := max 1 (F.sup (fun p => (wOf p).length))
  refine ⟨L₀, le_max_left 1 _, fun q hq => ?_⟩
  have hmem : toFin4 q ∈ S3 := by
    change qNormSq (ofFin4 (toFin4 q)) = 1; rw [ofFin4_toFin4]; exact hq
  have hmemU := hF_cov hmem
  simp only [Set.mem_iUnion] at hmemU
  obtain ⟨p, hpF, hball⟩ := hmemU
  rw [Metric.mem_ball, dist_eq_norm] at hball
  refine ⟨wOf p, qOf p, (Finset.le_sup (f := fun p => (wOf p).length) hpF).trans (le_max_right 1 _),
    (hspec p).1, ?_⟩
  have hdist : qDist (qOf p) q ≤ 2 * ‖toFin4 q - toFin4 (qOf p)‖ := by
    rw [qNorm_sub_comm]
    simpa only [ofFin4_toFin4] using qDist_ofFin4_le (toFin4 q) (toFin4 (qOf p))
  linarith

/-- Concrete base net word-length constant `L₀ ≥ 1` for the `1/100`-net of `SU(2)`. -/
private def skNetLen : ℕ := exists_su2_eps0_net.choose

private lemma skNetLen_pos : 1 ≤ skNetLen := exists_su2_eps0_net.choose_spec.1

private lemma skNet_spec {q : Quat4} (hq : qNormSq q = 1) :
    ∃ (w : List (CliffordTGate 1)) (qw : Quat4),
      w.length ≤ skNetLen ∧ QRep w qw ∧ qDist qw q ≤ 1 / 100 :=
  exists_su2_eps0_net.choose_spec.2 q hq

/-- Super-exponential error schedule `ε_k := (1 / 25) * 2 ^ (-2 * (3 / 2)^k)`. -/
private def skEps (k : ℕ) : ℝ := (1 / 25 : ℝ) * (2 : ℝ) ^ (-2 * (3 / 2 : ℝ) ^ k)

private lemma skEps_pos (k : ℕ) : 0 < skEps k := by
  dsimp only [skEps]; positivity

private lemma skEps_zero : (1 / 100 : ℝ) ≤ skEps 0 := by
  dsimp only [skEps]
  rw [pow_zero, mul_one, show (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 by norm_num]
  norm_num

private lemma skEps_le_64 (k : ℕ) : skEps k ≤ 1 / 64 := by
  dsimp only [skEps]
  have h1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hpow : (2 : ℝ) ^ (-2 * (3 / 2 : ℝ) ^ k) ≤ (2 : ℝ) ^ (-(2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  rw [show (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 by norm_num] at hpow
  linarith

private lemma skEps_step (k : ℕ) : 5 * skEps k * Real.sqrt (skEps k) = skEps (k + 1) := by
  have hsqrt : Real.sqrt (skEps k) = (1 / 5 : ℝ) * (2 : ℝ) ^ (-((3 / 2 : ℝ) ^ k)) := by
    dsimp only [skEps]
    rw [Real.sqrt_mul (by norm_num),
      show (1 / 25 : ℝ) = (1 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
    congr 2; ring
  rw [hsqrt]
  dsimp only [skEps]
  have hmul : (2 : ℝ) ^ (-2 * (3 / 2 : ℝ) ^ k) * (2 : ℝ) ^ (-((3 / 2 : ℝ) ^ k)) =
      (2 : ℝ) ^ (-2 * (3 / 2 : ℝ) ^ (k + 1)) := by
    rw [← Real.rpow_add (by norm_num)]
    congr 1; rw [pow_succ]; ring
  calc 5 * ((1 / 25 : ℝ) * (2 : ℝ) ^ (-2 * (3 / 2 : ℝ) ^ k)) *
        ((1 / 5 : ℝ) * (2 : ℝ) ^ (-((3 / 2 : ℝ) ^ k)))
      = (1 / 25 : ℝ) * ((2 : ℝ) ^ (-2 * (3 / 2 : ℝ) ^ k) * (2 : ℝ) ^ (-((3 / 2 : ℝ) ^ k))) := by ring
    _ = (1 / 25 : ℝ) * (2 : ℝ) ^ (-2 * (3 / 2 : ℝ) ^ (k + 1)) := by rw [hmul]

/-- **Dawson–Nielsen recursion on `SU(2)`:**
    at depth `k`, every `q ∈ S³` is approximated within `skEps k = (1/25) · 2^{-2(3/2)^k}`
    by a `CliffordTGate 1` word of length `≤ 5^k * skNetLen`. -/
private lemma sk_su2_recurse :
    ∀ (k : ℕ) (q : Quat4), qNormSq q = 1 →
      ∃ (w : List (CliffordTGate 1)) (qw : Quat4),
        w.length ≤ 5 ^ k * skNetLen ∧ QRep w qw ∧ qDist qw q ≤ skEps k
  | 0, q, hq => by
      obtain ⟨w, qw, hlen, hrep, hdist⟩ := skNet_spec hq
      exact ⟨w, qw, by simpa using hlen, hrep, hdist.trans skEps_zero⟩
  | k + 1, q, hq => by
      obtain ⟨w₀, q₀, hlen₀, hrep₀, hdist₀⟩ := sk_su2_recurse k q hq
      let Δ : Quat4 := qMul q (qConj q₀)
      have hΔ_norm : qNormSq Δ = 1 := by
        dsimp only [Δ]; rw [qNormSq_mul, qNormSq_conj, hq, hrep₀.1, mul_one]
      have hΔ_dist : qDist Δ qOne ≤ skEps k := by
        have h1 : qOne = qMul q₀ (qConj q₀) := (qMul_conj hrep₀.1).symm
        dsimp only [Δ]; conv_lhs => rw [h1]
        rw [qDist_mul_right (by rw [qNormSq_conj]; exact hrep₀.1), qNorm_sub_comm]
        exact hdist₀
      obtain ⟨V, W, hV_norm, hW_norm, hcomm, hV1, hW1⟩ :=
        su2_group_commutator hΔ_norm (hΔ_dist.trans ((skEps_le_64 k).trans (by norm_num)))
      obtain ⟨wV, qV, hlenV, hrepV, hdistV⟩ := sk_su2_recurse k V hV_norm
      obtain ⟨wW, qW, hlenW, hrepW, hdistW⟩ := sk_su2_recurse k W hW_norm
      let w_new : List (CliffordTGate 1) := wV ++ wW ++ wordInv1Q wV ++ wordInv1Q wW ++ w₀
      let q_new : Quat4 := qMul (qComm qV qW) q₀
      refine ⟨w_new, q_new, ?_, ?_, ?_⟩
      · simp only [w_new, List.length_append, wordInv1Q_length]
        have hpow : 5 ^ (k + 1) * skNetLen = 5 * (5 ^ k * skNetLen) := by rw [pow_succ']; ring
        omega
      · have hcomm_rep : QRep (wV ++ wW ++ wordInv1Q wV ++ wordInv1Q wW) (qComm qV qW) := by
          have h1 := QRep_append (QRep_append hrepV hrepW) (QRep_append (QRep_inv hrepV) (QRep_inv hrepW))
          dsimp only [qComm]
          simpa only [List.append_assoc] using h1
        exact QRep_append hcomm_rep hrep₀
      · have hq_eq : q = qMul Δ q₀ := by
          dsimp only [Δ]; rw [qMul_assoc, qConj_mul hrep₀.1, qMul_one]
        calc qDist q_new q = qDist (qMul (qComm qV qW) q₀) (qMul Δ q₀) := by rw [hq_eq]
          _ = qDist (qComm qV qW) Δ := qDist_mul_right hrep₀.1 _ _
          _ = qDist (qComm qV qW) (qComm V W) := by rw [hcomm]
          _ ≤ 5 * skEps k * Real.sqrt (skEps k) :=
                qComm_perturb_le hV_norm hW_norm hrepV.1 hrepW.1 (skEps_pos k).le (skEps_le_64 k)
                  (hV1.trans (Real.sqrt_le_sqrt hΔ_dist)) (hW1.trans (Real.sqrt_le_sqrt hΔ_dist))
                  hdistV hdistW
          _ = skEps (k + 1) := skEps_step k

private lemma exists_pow_three_halves_ge (p : ℕ) : ∃ k : ℕ, (p : ℝ) ≤ (3 / 2 : ℝ) ^ k := by
  refine ⟨2 * p, ?_⟩
  have h1 : (p : ℝ) ≤ (2 : ℝ) ^ p := by exact_mod_cast (Nat.lt_two_pow_self (n := p)).le
  have h2 : (2 : ℝ) ^ p ≤ ((3 / 2 : ℝ) ^ 2) ^ p := pow_le_pow_left₀ (by norm_num) (by norm_num) p
  rw [← pow_mul] at h2
  exact h1.trans h2

private def skDepth (p : ℕ) : ℕ := Nat.find (exists_pow_three_halves_ge p)

private lemma skDepth_spec (p : ℕ) : (p : ℝ) ≤ (3 / 2 : ℝ) ^ (skDepth p) :=
  Nat.find_spec (exists_pow_three_halves_ge p)

private lemma five_pow_skDepth_le {p : ℕ} (hp : 1 ≤ p) : 5 ^ skDepth p ≤ 5 * p ^ 4 := by
  have h5_le : ∀ m : ℕ, (5 : ℝ) ^ m ≤ ((3 / 2 : ℝ) ^ m) ^ 4 := fun m => by
    rw [← pow_mul, mul_comm m 4, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) m
  cases hk : skDepth p with
  | zero =>
    have hp4 : 1 ≤ p ^ 4 := Nat.one_le_pow 4 p hp
    simp only [pow_zero]; omega
  | succ m =>
    have hmin : ¬((p : ℝ) ≤ (3 / 2 : ℝ) ^ m) :=
      Nat.find_min (exists_pow_three_halves_ge p)
        (by change m < skDepth p; rw [hk]; exact Nat.lt_succ_self m)
    have hlt : (3 / 2 : ℝ) ^ m < (p : ℝ) := not_le.mp hmin
    have hreal : ((5 ^ (m + 1) : ℕ) : ℝ) ≤ ((5 * p ^ 4 : ℕ) : ℝ) := by
      push_cast
      rw [pow_succ']
      have hm := h5_le m
      have hp4 : ((3 / 2 : ℝ) ^ m) ^ 4 ≤ (p : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) hlt.le 4
      nlinarith
    exact_mod_cast hreal

/-- Universal constant prefactor `C_sk ≥ 1` in the `SU(2)` Solovay–Kitaev length bound `C_sk * p^4`. -/
def skSU2Const : ℕ := 5 * skNetLen

lemma skSU2Const_pos : 1 ≤ skSU2Const := by
  have := skNetLen_pos; dsimp only [skSU2Const]; omega

/-- **Single-qubit Solovay–Kitaev theorem on `Matrix Qubit Qubit ℂ`:**
    every `U ∈ U(2)` is synthesized to L2 spectral operator error `≤ 2^(-p)` up to global phase
    by a `CliffordTGate 1` word of length `≤ skSU2Const * p^4`. -/
theorem sk_su2_synth_mat (U : Matrix Qubit Qubit ℂ) (hU : U ∈ Matrix.unitaryGroup Qubit ℂ)
    (p : ℕ) (hp : 1 ≤ p) :
    ∃ (w : List (CliffordTGate 1)) (φ : ℝ),
      w.length ≤ skSU2Const * p ^ 4 ∧
      ‖Complex.exp (Complex.I * φ) • eval1QWord w - U‖ ≤ (2 : ℝ) ^ (-(p : ℝ)) := by
  obtain ⟨θ, q, hq, hU_eq⟩ := unitary2_factor_su2 hU
  obtain ⟨w, qw, hlen, hrep, hdist⟩ := sk_su2_recurse (skDepth p) q hq
  obtain ⟨φw, hφw⟩ := hrep.2
  refine ⟨w, θ + φw, ?_, ?_⟩
  · calc w.length ≤ 5 ^ skDepth p * skNetLen := hlen
      _ ≤ (5 * p ^ 4) * skNetLen := Nat.mul_le_mul_right skNetLen (five_pow_skDepth_le hp)
      _ = skSU2Const * p ^ 4 := by dsimp only [skSU2Const]; ring
  · have hphase : Complex.exp (Complex.I * ((θ + φw : ℝ) : ℂ)) • eval1QWord w - U =
        Complex.exp (Complex.I * θ) • (su2Mat qw - su2Mat q) := by
      rw [hU_eq, ← hφw, smul_sub, smul_smul, ← Complex.exp_add]
      congr 3; push_cast; ring
    have hexp_norm : ‖Complex.exp (Complex.I * θ)‖ = 1 := by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
    rw [hphase, norm_smul, hexp_norm, one_mul, l2_opNorm_su2Mat_sub]
    have hpow : (2 : ℝ) ^ (-2 * (3 / 2 : ℝ) ^ skDepth p) ≤ (2 : ℝ) ^ (-(p : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [skDepth_spec p])
    have h125 : skEps (skDepth p) ≤ (2 : ℝ) ^ (-(p : ℝ)) := by
      dsimp only [skEps]
      have hpos : 0 < (2 : ℝ) ^ (-2 * (3 / 2 : ℝ) ^ skDepth p) := by positivity
      linarith
    exact hdist.trans h125

/-- **Single-qubit Solovay–Kitaev theorem on `Matrix (Fin 1 → Qubit) (Fin 1 → Qubit) ℂ`:**
    unconditional zero-axiom Clifford+T synthesis of any 1-qubit unitary to spectral error
    `≤ 2^(-p)` up to global phase in `≤ skSU2Const * p^4` gates (0 extra ancillas). -/
theorem sk_su2_synth (U : Matrix (Fin 1 → Qubit) (Fin 1 → Qubit) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 1 → Qubit) ℂ) (p : ℕ) (hp : 1 ≤ p) :
    ∃ (w : List (CliffordTGate 1)) (φ : ℝ),
      w.length ≤ skSU2Const * p ^ 4 ∧
      ‖Complex.exp (Complex.I * φ) • evalCliffordTWord w - U‖ ≤ (2 : ℝ) ^ (-(p : ℝ)) := by
  obtain ⟨w, φ, hlen, herr⟩ := sk_su2_synth_mat (unlift1QMat U) (unlift1QMat_mem_unitary hU) p hp
  refine ⟨w, φ, hlen, ?_⟩
  have hlift : Complex.exp (Complex.I * φ) • evalCliffordTWord w - U =
      lift1QMat (Complex.exp (Complex.I * φ) • eval1QWord w - unlift1QMat U) := by
    rw [lift1QMat_sub, lift1QMat_smul, lift1QMat_unlift1QMat, evalCliffordTWord_eq_lift1QMat]
  rw [hlift]
  exact (l2_opNorm_lift1QMat_le _).trans herr

end DawsonNielsen

end WUP.Foundations
