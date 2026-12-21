import WUP.Foundations
import WUP.GeneralTomography.GatesCore
import WUP.ADAPTGradients.ResidualAmp
import WUP.ADAPTGradients.Extensions

/-!
# Compiled Stage 1 QPE & Stage 2 Suffix-State Preparation (`WUP.ADAPTGradients.CompiledStage1`)

Concrete finite-precision & Solovay-Kitaev compilation infrastructure for Corollary L.1
(`app_extensions.tex:189–260`), with ZERO undischarged TV hypotheses:

1. **Binary register encoding & exact Clifford bit-reversal (`finTwoPowEquiv`, `bitRevWord`):**
   exact `3 * (m / 2)`-CNOT bit-reversal circuit on `QubitVec m` (0 extra ancillas).
2. **General wire embedding of Clifford+T words (`embedCliffordTWord`, `embedMat`):**
   exact `*`-homomorphism and L2-operator-norm contraction `‖embedMat f A‖ ≤ ‖A‖` for any
   wire injection `f : Fin q₁ ↪ Fin q₂`.
3. **Genuine Solovay-Kitaev Inverse QFT (`compiledInvQFTWord`):**
   exact recursive factorization of `invQFTMat m` into `m` Hadamards, `3 * (m / 2)` CNOTs,
   and `m * (m - 1) / 2` two-qubit controlled-phase gates `CR_k`, each compiled via
   `SolovayKitaevSpec` (`0` extra ancillas), proving:
   - `(compiledInvQFTWord sk m p hp).length ≤ 4 * m + m ^ 2 * sk.gateCount 2 p`,
   - `∃ φ, ‖exp(i φ) • evalCliffordTWord (compiledInvQFTWord sk m p hp) - invQFTMat m‖ ≤ m^2 * 2^(-p)`.
4. **Concrete Compiled Stage 1 QPE Calibration (`compiledQpeCalDist`):**
   actual Born-rule computational-basis measurement of `(evalCliffordTWord (compiledInvQFTWord ...) ⊗ I)`
   applied to the controlled-Grover state across `2 * k_med + 1` independent runs, proving the
   uniform TV bound `tvDist (compiledQpeCalDist ...) (qpeCalDist ...) ≤ (2 * k_med + 1) * m^2 * 2^(-p_qft)`
   for EVERY trial state `ψ : Ket (QubitVec n)`.
5. **Concrete Compiled Stage 2 Suffix-State Preparation (`compiledSuffixDist`, `compiledAmpSuffixState`):**
   `p_bits`-bit dyadic cumulative-probability rounding (`roundCumProbDist`) of the suffix
   distribution `p_suf`, proving the uniform adaptive-protocol TV perturbation bound
   `tvDist (P.transcriptLaw (iidSupply (compiledAmpSuffixState ...))) (P.transcriptLaw (iidSupply (ampSuffixState ...))) ≤ N_max * |ι| * 2^(-p_bits)`
   for EVERY `AdaptiveBatchProtocol` with copy cap `N_max` and EVERY trial state `ψ`.
-/

noncomputable section

namespace WUP.ADAPTGradients

open BigOperators Matrix WUP.Foundations
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

/-! ## Section 1: Binary Indexing & Exact Clifford Bit Reversal -/

section BinaryAndBitRev

/-- Little-endian natural-number value `∑_{i=0}^{m-1} 2^i v_i` of an `m`-qubit bitstring. -/
def bitVal : ∀ {m : ℕ}, QubitVec m → ℕ
  | 0, _ => 0
  | _ + 1, v => (v 0).val + 2 * bitVal (fun i => v i.succ)

lemma bitVal_lt : ∀ {m : ℕ} (v : QubitVec m), bitVal v < 2 ^ m
  | 0, _ => by simp [bitVal]
  | m + 1, v => by
      have h0 : (v 0).val < 2 := (v 0).isLt
      have ih := bitVal_lt (fun i : Fin m => v i.succ)
      change (v 0).val + 2 * bitVal (fun i : Fin m => v i.succ) < 2 ^ (m + 1)
      rw [pow_succ]
      omega

lemma bitVal_cons {m : ℕ} (b : Qubit) (v : QubitVec m) :
    bitVal (Fin.cons b v) = b.val + 2 * bitVal v := by
  simp [bitVal]

lemma bitVal_snoc : ∀ {m : ℕ} (v : QubitVec (m + 1)),
    bitVal v = bitVal (fun i : Fin m => v i.castSucc) + 2 ^ m * (v (Fin.last m)).val
  | 0, v => by
      change (v 0).val + 2 * 0 = 0 + 1 * (v 0).val
      omega
  | m + 1, v => by
      have ih := bitVal_snoc (fun i : Fin (m + 1) => v i.succ)
      have hlast : v (Fin.last m).succ = v (Fin.last (m + 1)) := rfl
      rw [hlast] at ih
      change (v 0).val + 2 * bitVal (fun i : Fin (m + 1) => v i.succ) =
        ((v 0).val + 2 * bitVal (fun i : Fin m => v i.castSucc.succ)) +
          2 ^ (m + 1) * (v (Fin.last (m + 1))).val
      rw [ih, pow_succ]
      ring

/-- Little-endian `m`-bit binary expansion of `x : ℕ`. -/
def ofBitVal : ∀ (m : ℕ), ℕ → QubitVec m
  | 0, _ => Fin.elim0
  | m + 1, x => Fin.cons ⟨x % 2, Nat.mod_lt x (by decide)⟩ (ofBitVal m (x / 2))

lemma ofBitVal_bitVal : ∀ {m : ℕ} (v : QubitVec m), ofBitVal m (bitVal v) = v
  | 0, v => by funext i; exact Fin.elim0 i
  | m + 1, v => by
      have h0 : (v 0).val < 2 := (v 0).isLt
      have hmod : bitVal v % 2 = (v 0).val := by
        change ((v 0).val + 2 * bitVal (fun i : Fin m => v i.succ)) % 2 = (v 0).val
        omega
      have hdiv : bitVal v / 2 = bitVal (fun i : Fin m => v i.succ) := by
        change ((v 0).val + 2 * bitVal (fun i : Fin m => v i.succ)) / 2 =
          bitVal (fun i : Fin m => v i.succ)
        omega
      funext i
      refine Fin.cases ?_ ?_ i
      · simp only [ofBitVal, Fin.cons_zero]
        exact Fin.ext hmod
      · intro j
        simp only [ofBitVal, Fin.cons_succ, hdiv]
        exact congrFun (ofBitVal_bitVal (fun k : Fin m => v k.succ)) j

lemma bitVal_ofBitVal : ∀ (m : ℕ) {x : ℕ}, x < 2 ^ m → bitVal (ofBitVal m x) = x
  | 0, x, hx => by simp only [pow_zero] at hx; simp [bitVal]; omega
  | m + 1, x, hx => by
      rw [ofBitVal, bitVal_cons]
      have hdiv_lt : x / 2 < 2 ^ m := by rw [pow_succ] at hx; omega
      rw [bitVal_ofBitVal m hdiv_lt]
      change x % 2 + 2 * (x / 2) = x
      omega

/-- Canonical binary-indexing equivalence `QubitVec m ≃ Fin (2 ^ m)`. -/
def finTwoPowEquiv (m : ℕ) : QubitVec m ≃ Fin (2 ^ m) where
  toFun v := ⟨bitVal v, bitVal_lt v⟩
  invFun x := ofBitVal m x.val
  left_inv v := ofBitVal_bitVal v
  right_inv x := Fin.ext (bitVal_ofBitVal m x.isLt)

/-- Big-endian bit-reversed value `bitVal (v ∘ Fin.rev)`. -/
def bitRevVal {m : ℕ} (v : QubitVec m) : ℕ :=
  bitVal (fun i : Fin m => v (Fin.rev i))

lemma bitRevVal_cons {m : ℕ} (c : Qubit) (y' : QubitVec m) :
    bitRevVal (Fin.cons c y') = bitRevVal y' + 2 ^ m * c.val := by
  unfold bitRevVal
  rw [bitVal_snoc]
  have h1 : (fun i : Fin m => Fin.cons (α := fun _ => Qubit) c y' (Fin.rev i.castSucc)) =
      fun i : Fin m => y' (Fin.rev i) := by
    funext i
    rw [Fin.rev_castSucc, Fin.cons_succ]
  have h2 : Fin.cons (α := fun _ => Qubit) c y' (Fin.rev (Fin.last m)) = c := by
    rw [Fin.rev_last, Fin.cons_zero]
  rw [h1, h2]

lemma bitRevVal_div_two_pow_succ : ∀ {m : ℕ} (y' : QubitVec m),
    (bitRevVal y' : ℝ) / (2 ^ (m + 1) : ℝ) =
      ∑ j : Fin m, ((y' j).val : ℝ) / (2 ^ (j.val + 2) : ℝ)
  | 0, _ => by simp [bitRevVal, bitVal]
  | m + 1, y' => by
      have hcons : y' = Fin.cons (y' 0) (fun j : Fin m => y' j.succ) := by
        funext i; refine Fin.cases ?_ ?_ i <;> simp
      conv_lhs => rw [hcons, bitRevVal_cons]
      rw [Fin.sum_univ_succ]
      have ih := bitRevVal_div_two_pow_succ (fun j : Fin m => y' j.succ)
      have hterm0 : ((2 ^ m * (y' 0).val : ℕ) : ℝ) / (2 ^ (m + 2) : ℝ) =
          ((y' 0).val : ℝ) / (2 ^ (0 + 2) : ℝ) := by
        push_cast; field_simp; ring
      have htail : (bitRevVal (fun j : Fin m => y' j.succ) : ℝ) / (2 ^ (m + 2) : ℝ) =
          ∑ x : Fin m, ((y' x.succ).val : ℝ) / (2 ^ (x.val + 1 + 2) : ℝ) := by
        have h1 : (bitRevVal (fun j : Fin m => y' j.succ) : ℝ) / (2 ^ (m + 2) : ℝ) =
            ((bitRevVal (fun j : Fin m => y' j.succ) : ℝ) / (2 ^ (m + 1) : ℝ)) / 2 := by
          field_simp; ring
        rw [h1, ih, Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [div_div, ← pow_succ]
      rw [Nat.cast_add, add_div, hterm0, htail, add_comm]
      rfl

/-- Permutation unitary matrix on `QubitVec m` induced by a wire permutation `σ : Equiv.Perm (Fin m)`. -/
def wirePermMat {m : ℕ} (σ : Equiv.Perm (Fin m)) : Matrix (QubitVec m) (QubitVec m) ℂ :=
  fun x y => if ∀ i : Fin m, x i = y (σ i) then 1 else 0

lemma wirePermMat_one {m : ℕ} : wirePermMat (1 : Equiv.Perm (Fin m)) = 1 := by
  ext x y
  simp only [wirePermMat, Equiv.Perm.one_apply, Matrix.one_apply]
  have hiff : (∀ i : Fin m, x i = y i) ↔ x = y := ⟨fun h => funext h, fun h i => congrFun h i⟩
  simp [hiff]

lemma wirePermMat_mul {m : ℕ} (σ τ : Equiv.Perm (Fin m)) :
    wirePermMat σ * wirePermMat τ = wirePermMat (τ * σ) := by
  ext x y
  simp only [Matrix.mul_apply, wirePermMat, Equiv.Perm.mul_apply]
  rw [Finset.sum_eq_single (fun i => y (τ i))]
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (fun _ => rfl)), mul_one]; rfl
  · intro z _ hz
    have hne : ¬ ∀ i : Fin m, z i = y (τ i) := fun h => hz (funext h)
    simp [hne]
  · simp

lemma evalCliffordTWord_append {q : ℕ} (w₁ w₂ : List (CliffordTGate q)) :
    evalCliffordTWord (w₁ ++ w₂) = evalCliffordTWord w₁ * evalCliffordTWord w₂ := by
  induction w₁ with
  | nil => simp [evalCliffordTWord]
  | cons g gs ih => simp [evalCliffordTWord, ih, Matrix.mul_assoc]

/-- Exact 3-CNOT SWAP circuit on distinct wires `i ≠ j`. -/
def swapWord {m : ℕ} (i j : Fin m) (hne : i ≠ j) : List (CliffordTGate m) :=
  [.CNOT i j hne, .CNOT j i hne.symm, .CNOT i j hne]

private lemma cnotQubitGate_apply_eq_perm {m : ℕ} (c t : Fin m) (x y : QubitVec m) :
    cnotQubitGate c t x y =
      if x = Function.update y t (if y c = 1 then 1 - y t else y t) then 1 else 0 := by
  unfold cnotQubitGate
  have hiff : ((∀ j : Fin m, j ≠ t → x j = y j) ∧
      x t = (if y c = 1 then 1 - y t else y t)) ↔
      x = Function.update y t (if y c = 1 then 1 - y t else y t) := by
    constructor
    · rintro ⟨hother, ht⟩
      funext k
      by_cases hk : k = t
      · subst hk; simp [ht]
      · simp [hk, hother k hk]
    · intro h; subst h
      exact ⟨fun j hj => by simp [hj], by simp⟩
  simp [hiff]

private lemma cnot_mul_cnot_apply {m : ℕ} (f₁ f₂ : QubitVec m → QubitVec m) :
    (Matrix.of fun x y : QubitVec m => if x = f₁ y then (1 : ℂ) else 0) *
      (Matrix.of fun x y : QubitVec m => if x = f₂ y then (1 : ℂ) else 0) =
    Matrix.of fun x y : QubitVec m => if x = f₁ (f₂ y) then (1 : ℂ) else 0 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (f₂ y)]
  · simp
  · intro z _ hz; simp [hz]
  · simp

private lemma qubit_xor_flip (a b : Qubit) :
    (if a = 1 then 1 - (if a = 1 then 1 - b else b) else (if a = 1 then 1 - b else b)) = b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma qubit_swap_step (a b : Qubit) :
    let b1 : Qubit := if a = 1 then 1 - b else b
    let a1 : Qubit := if b1 = 1 then 1 - a else a
    let b2 : Qubit := if a1 = 1 then 1 - b1 else b1
    a1 = b ∧ b2 = a := by
  fin_cases a <;> fin_cases b <;> decide

lemma evalCliffordTWord_swapWord {m : ℕ} (i j : Fin m) (hne : i ≠ j) :
    evalCliffordTWord (swapWord i j hne) = wirePermMat (Equiv.swap i j) := by
  let f1 : QubitVec m → QubitVec m := fun y => Function.update y j (if y i = 1 then 1 - y j else y j)
  let f2 : QubitVec m → QubitVec m := fun y => Function.update y i (if y j = 1 then 1 - y i else y i)
  have h1 : evalCliffordTGate (CliffordTGate.CNOT i j hne) =
      Matrix.of fun x y => if x = f1 y then (1 : ℂ) else 0 := by
    ext x y; exact cnotQubitGate_apply_eq_perm i j x y
  have h2 : evalCliffordTGate (CliffordTGate.CNOT j i hne.symm) =
      Matrix.of fun x y => if x = f2 y then (1 : ℂ) else 0 := by
    ext x y; exact cnotQubitGate_apply_eq_perm j i x y
  simp only [swapWord, evalCliffordTWord, Matrix.mul_one, h1, h2]
  rw [cnot_mul_cnot_apply, cnot_mul_cnot_apply]
  ext x y
  simp only [Matrix.of_apply, wirePermMat]
  have hf : f1 (f2 (f1 y)) = fun k => y (Equiv.swap i j k) := by
    funext k
    have hsw := qubit_swap_step (y i) (y j)
    dsimp only [f1, f2]
    by_cases hk_j : k = j
    · subst hk_j
      simp only [Function.update_self, Function.update_of_ne hne, Function.update_of_ne hne.symm,
        Equiv.swap_apply_right]
      exact hsw.2
    · by_cases hk_i : k = i
      · subst hk_i
        simp only [Function.update_of_ne hne, Function.update_self, Function.update_of_ne hne.symm,
          Equiv.swap_apply_left]
        exact hsw.1
      · simp [hk_j, hk_i, Equiv.swap_apply_of_ne_of_ne hk_i hk_j]
  rw [hf]
  have hiff : (x = fun k => y (Equiv.swap i j k)) ↔ (∀ k : Fin m, x k = y (Equiv.swap i j k)) :=
    ⟨fun h k => congrFun h k, fun h => funext h⟩
  simp [hiff]

/-- Exact bit-reversal permutation on `Fin m` (`Fin.rev`). -/
def bitRevPerm (m : ℕ) : Equiv.Perm (Fin m) where
  toFun := Fin.rev
  invFun := Fin.rev
  left_inv := Fin.rev_rev
  right_inv := Fin.rev_rev

/-- Bit-reversal permutation unitary `bitRevMat m` on `QubitVec m`. -/
def bitRevMat (m : ℕ) : Matrix (QubitVec m) (QubitVec m) ℂ :=
  wirePermMat (bitRevPerm m)

/-- Recursive prefix of `r` disjoint SWAPs `(k, m - 1 - k)` for `0 ≤ k < r ≤ m / 2`. -/
def bitRevWordAux (m : ℕ) : (r : ℕ) → r ≤ m / 2 → List (CliffordTGate m)
  | 0, _ => []
  | r + 1, hr =>
      swapWord ⟨r, by omega⟩ ⟨m - 1 - r, by omega⟩ (by intro h; have := Fin.mk.inj h; omega) ++
        bitRevWordAux m r (by omega)

lemma bitRevWordAux_length (m : ℕ) : ∀ (r : ℕ) (hr : r ≤ m / 2),
    (bitRevWordAux m r hr).length = 3 * r
  | 0, _ => rfl
  | r + 1, hr => by
      simp only [bitRevWordAux, List.length_append, swapWord, List.length_cons, List.length_nil]
      rw [bitRevWordAux_length m r (by omega)]
      omega

private def partialRevPerm (m r : ℕ) (_hr : r ≤ m / 2) : Equiv.Perm (Fin m) where
  toFun i := if i.val < r ∨ m - r ≤ i.val then Fin.rev i else i
  invFun i := if i.val < r ∨ m - r ≤ i.val then Fin.rev i else i
  left_inv i := by
    by_cases h : i.val < r ∨ m - r ≤ i.val
    · have hrev : (Fin.rev i).val < r ∨ m - r ≤ (Fin.rev i).val := by
        simp only [Fin.val_rev]; omega
      dsimp only
      simp only [h, hrev, ↓reduceIte, Fin.rev_rev]
    · dsimp only
      simp only [h, ↓reduceIte]
  right_inv i := by
    by_cases h : i.val < r ∨ m - r ≤ i.val
    · have hrev : (Fin.rev i).val < r ∨ m - r ≤ (Fin.rev i).val := by
        simp only [Fin.val_rev]; omega
      dsimp only
      simp only [h, hrev, ↓reduceIte, Fin.rev_rev]
    · dsimp only
      simp only [h, ↓reduceIte]

private lemma evalCliffordTWord_bitRevWordAux (m : ℕ) :
    ∀ (r : ℕ) (hr : r ≤ m / 2),
      evalCliffordTWord (bitRevWordAux m r hr) = wirePermMat (partialRevPerm m r hr)
  | 0, hr => by
      have hp : partialRevPerm m 0 hr = 1 := by
        ext i
        change (if i.val < 0 ∨ m - 0 ≤ i.val then Fin.rev i else i).val = i.val
        have hnot : ¬ (i.val < 0 ∨ m - 0 ≤ i.val) := by omega
        simp only [hnot, ↓reduceIte]
      rw [hp, wirePermMat_one]; rfl
  | r + 1, hr => by
      rw [bitRevWordAux, evalCliffordTWord_append, evalCliffordTWord_swapWord,
        evalCliffordTWord_bitRevWordAux m r (by omega), wirePermMat_mul]
      congr 1
      ext i
      simp only [Equiv.Perm.mul_apply, partialRevPerm, Equiv.coe_fn_mk]
      let a : Fin m := ⟨r, by omega⟩
      let b : Fin m := ⟨m - 1 - r, by omega⟩
      by_cases hi_a : i = a
      · subst hi_a
        have h2 : a.val < r + 1 ∨ m - (r + 1) ≤ a.val := by dsimp only [a]; omega
        have hsw : Equiv.swap a b a = b := Equiv.swap_apply_left a b
        have hnotb : ¬ (b.val < r ∨ m - r ≤ b.val) := by dsimp only [b]; omega
        rw [hsw]
        simp only [hnotb, h2, ↓reduceIte, a, b, Fin.val_rev]
        omega
      · by_cases hi_b : i = b
        · subst hi_b
          have h2 : b.val < r + 1 ∨ m - (r + 1) ≤ b.val := by dsimp only [b]; omega
          have hsw : Equiv.swap a b b = a := Equiv.swap_apply_right a b
          have hnota : ¬ (a.val < r ∨ m - r ≤ a.val) := by dsimp only [a]; omega
          rw [hsw]
          simp only [hnota, h2, ↓reduceIte, a, b, Fin.val_rev]
          omega
        · rw [Equiv.swap_apply_of_ne_of_ne hi_a hi_b]
          have hne_r : i.val ≠ r := fun h => hi_a (Fin.ext h)
          have hne_mr : i.val ≠ m - 1 - r := fun h => hi_b (Fin.ext h)
          have hiff : (i.val < r ∨ m - r ≤ i.val) ↔ (i.val < r + 1 ∨ m - (r + 1) ≤ i.val) := by omega
          by_cases h : i.val < r ∨ m - r ≤ i.val
          · have h' := hiff.mp h; simp only [h, h', ↓reduceIte]
          · have h' := mt hiff.mpr h; simp only [h, h', ↓reduceIte]

/-- Exact Clifford bit-reversal circuit on `QubitVec m` (`3 * (m / 2)` CNOTs, 0 extra ancillas). -/
def bitRevWord (m : ℕ) : List (CliffordTGate m) :=
  bitRevWordAux m (m / 2) le_rfl

lemma bitRevWord_length_le (m : ℕ) : (bitRevWord m).length ≤ 3 * m := by
  unfold bitRevWord
  rw [bitRevWordAux_length]
  omega

lemma evalCliffordTWord_bitRevWord (m : ℕ) :
    evalCliffordTWord (bitRevWord m) = bitRevMat m := by
  unfold bitRevWord bitRevMat
  rw [evalCliffordTWord_bitRevWordAux]
  congr 1
  ext i
  simp only [partialRevPerm, bitRevPerm, Equiv.coe_fn_mk]
  by_cases h : i.val < m / 2 ∨ m - m / 2 ≤ i.val
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte, Fin.val_rev]
    omega

end BinaryAndBitRev

/-! ## Section 2: General Wire Embedding of Clifford+T Words -/

section WireEmbedding

/-- Embed a `q₁`-qubit Clifford+T gate onto wires `f : Fin q₁ ↪ Fin q₂`. -/
def embedCliffordTGate {q₁ q₂ : ℕ} (f : Fin q₁ ↪ Fin q₂) : CliffordTGate q₁ → CliffordTGate q₂
  | .H i => .H (f i)
  | .T i => .T (f i)
  | .Tdag i => .Tdag (f i)
  | .CNOT c t hne => .CNOT (f c) (f t) (fun h => hne (f.injective h))

/-- Embed a `q₁`-qubit Clifford+T word onto wires `f : Fin q₁ ↪ Fin q₂`. -/
def embedCliffordTWord {q₁ q₂ : ℕ} (f : Fin q₁ ↪ Fin q₂) (w : List (CliffordTGate q₁)) :
    List (CliffordTGate q₂) :=
  w.map (embedCliffordTGate f)

lemma embedCliffordTWord_length {q₁ q₂ : ℕ} (f : Fin q₁ ↪ Fin q₂) (w : List (CliffordTGate q₁)) :
    (embedCliffordTWord f w).length = w.length :=
  List.length_map _

/-- Embed a `q₁`-qubit matrix `A` onto wires `f : Fin q₁ ↪ Fin q₂`, acting as identity on all
    wires outside `Set.range f`. -/
def embedMat {q₁ q₂ : ℕ} (f : Fin q₁ ↪ Fin q₂) (A : Matrix (QubitVec q₁) (QubitVec q₁) ℂ) :
    Matrix (QubitVec q₂) (QubitVec q₂) ℂ :=
  fun x y =>
    if ∀ j : Fin q₂, j ∉ Set.range f → x j = y j then
      A (fun i => x (f i)) (fun i => y (f i))
    else 0

lemma embedMat_one {q₁ q₂ : ℕ} (f : Fin q₁ ↪ Fin q₂) :
    embedMat f (1 : Matrix (QubitVec q₁) (QubitVec q₁) ℂ) = 1 := by
  ext x y
  simp only [embedMat, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [ite_eq_left_of_eq_true _ _ (eq_true (fun _ _ => rfl)), ite_eq_left_of_eq_true _ _ (eq_true rfl),
      ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hxy)]
    by_cases hout : ∀ j : Fin q₂, j ∉ Set.range f → x j = y j
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hout)]
      have hne : (fun i => x (f i)) ≠ (fun i => y (f i)) := by
        intro heq
        apply hxy; funext j
        by_cases hj : j ∈ Set.range f
        · rcases hj with ⟨i, rfl⟩; exact congrFun heq i
        · exact hout j hj
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hout)]

lemma embedMat_smul {q₁ q₂ : ℕ} (f : Fin q₁ ↪ Fin q₂) (c : ℂ)
    (A : Matrix (QubitVec q₁) (QubitVec q₁) ℂ) :
    embedMat f (c • A) = c • embedMat f A := by
  ext x y
  simp only [embedMat, Matrix.smul_apply, smul_eq_mul]
  by_cases h : ∀ j : Fin q₂, j ∉ Set.range f → x j = y j
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h), mul_zero]

lemma embedMat_sub {q₁ q₂ : ℕ} (f : Fin q₁ ↪ Fin q₂)
    (A B : Matrix (QubitVec q₁) (QubitVec q₁) ℂ) :
    embedMat f (A - B) = embedMat f A - embedMat f B := by
  ext x y
  simp only [embedMat, Matrix.sub_apply]
  by_cases h : ∀ j : Fin q₂, j ∉ Set.range f → x j = y j
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h),
      ite_eq_left_of_eq_true _ _ (eq_true h)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h),
      ite_eq_right_of_eq_false _ _ (eq_false h), sub_zero]

lemma embedMat_conjTranspose {q₁ q₂ : ℕ} (f : Fin q₁ ↪ Fin q₂)
    (A : Matrix (QubitVec q₁) (QubitVec q₁) ℂ) :
    (embedMat f A)ᴴ = embedMat f Aᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, embedMat]
  have hiff : (∀ j : Fin q₂, j ∉ Set.range f → y j = x j) ↔
      (∀ j : Fin q₂, j ∉ Set.range f → x j = y j) :=
    ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
  by_cases h : ∀ j : Fin q₂, j ∉ Set.range f → x j = y j
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr h)), ite_eq_left_of_eq_true _ _ (eq_true h)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt hiff.mp h)), ite_eq_right_of_eq_false _ _ (eq_false h),
      star_zero]

private def wireSplitEquiv {q₁ q₂ : ℕ} (f : Fin q₁ ↪ Fin q₂) :
    QubitVec q₂ ≃ QubitVec q₁ × ({j : Fin q₂ // j ∉ Set.range f} → Qubit) where
  toFun x := (fun i => x (f i), fun j => x j.1)
  invFun p j :=
    if h : j ∈ Set.range f then p.1 (Classical.choose h) else p.2 ⟨j, h⟩
  left_inv x := by
    funext j
    by_cases h : j ∈ Set.range f
    · simp only [h, ↓reduceDIte, Classical.choose_spec h]
    · simp only [h, ↓reduceDIte]
  right_inv p := by
    rcases p with ⟨a, b⟩
    apply Prod.ext
    · funext i
      have hi : f i ∈ Set.range f := ⟨i, rfl⟩
      simp only [hi, ↓reduceDIte]
      have hch : Classical.choose hi = i := f.injective (Classical.choose_spec hi)
      rw [hch]
    · funext ⟨j, hj⟩
      simp only [hj, ↓reduceDIte]

lemma embedMat_mul {q₁ q₂ : ℕ} (f : Fin q₁ ↪ Fin q₂)
    (A B : Matrix (QubitVec q₁) (QubitVec q₁) ℂ) :
    embedMat f (A * B) = embedMat f A * embedMat f B := by
  ext x y
  simp only [Matrix.mul_apply, embedMat]
  let e := wireSplitEquiv f
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have he_in : ∀ (a : QubitVec q₁) (b : {j : Fin q₂ // j ∉ Set.range f} → Qubit) (i : Fin q₁),
      e.symm (a, b) (f i) = a i := fun a b i => by
    have h := congrFun (congrArg Prod.fst (e.apply_symm_apply (a, b))) i
    exact h
  have he_out : ∀ (a : QubitVec q₁) (b : {j : Fin q₂ // j ∉ Set.range f} → Qubit)
      (j : Fin q₂) (hj : j ∉ Set.range f),
      e.symm (a, b) j = b ⟨j, hj⟩ := fun a b j hj => by
    have h := congrFun (congrArg Prod.snd (e.apply_symm_apply (a, b))) ⟨j, hj⟩
    exact h
  have hinner : ∀ a : QubitVec q₁,
      (∑ b : {j : Fin q₂ // j ∉ Set.range f} → Qubit,
        (if ∀ j, j ∉ Set.range f → x j = e.symm (a, b) j then A (fun i => x (f i)) (fun i => e.symm (a, b) (f i)) else 0) *
        (if ∀ j, j ∉ Set.range f → e.symm (a, b) j = y j then B (fun i => e.symm (a, b) (f i)) (fun i => y (f i)) else 0)) =
      if ∀ j, j ∉ Set.range f → x j = y j then A (fun i => x (f i)) a * B a (fun i => y (f i)) else 0 := by
    intro a
    let b0 : {j : Fin q₂ // j ∉ Set.range f} → Qubit := fun j => x j.1
    rw [Finset.sum_eq_single b0]
    · have h1 : ∀ j, j ∉ Set.range f → x j = e.symm (a, b0) j := fun j hj =>
        (he_out a b0 j hj).symm
      have h2_iff : (∀ j, j ∉ Set.range f → e.symm (a, b0) j = y j) ↔
          (∀ j, j ∉ Set.range f → x j = y j) := by
        constructor <;> intro h j hj
        · have hx : e.symm (a, b0) j = x j := he_out a b0 j hj
          rw [← hx]; exact h j hj
        · have hx : e.symm (a, b0) j = x j := he_out a b0 j hj
          rw [hx]; exact h j hj
      have ha_eq : (fun i => e.symm (a, b0) (f i)) = a := funext fun i => he_in a b0 i
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ha_eq]
      by_cases hxy : ∀ j, j ∉ Set.range f → x j = y j
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (h2_iff.mpr hxy)), ite_eq_left_of_eq_true _ _ (eq_true hxy)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt h2_iff.mp hxy)), ite_eq_right_of_eq_false _ _ (eq_false hxy), mul_zero]
    · intro b _ hb
      have hne : ¬ ∀ j, j ∉ Set.range f → x j = e.symm (a, b) j := by
        intro h; apply hb; funext ⟨j, hj⟩; rw [← he_out a b j hj]; exact (h j hj).symm
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne), zero_mul]
    · simp
  simp_rw [hinner]
  by_cases hxy : ∀ j, j ∉ Set.range f → x j = y j
  · simp_rw [ite_eq_left_of_eq_true _ _ (eq_true hxy)]
  · simp_rw [ite_eq_right_of_eq_false _ _ (eq_false hxy)]; simp

lemma embedMat_mem_unitary {q₁ q₂ : ℕ} (f : Fin q₁ ↪ Fin q₂)
    {A : Matrix (QubitVec q₁) (QubitVec q₁) ℂ} (hA : A ∈ Matrix.unitaryGroup (QubitVec q₁) ℂ) :
    embedMat f A ∈ Matrix.unitaryGroup (QubitVec q₂) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hA ⊢
  rw [embedMat_conjTranspose, ← embedMat_mul, hA, embedMat_one]

lemma embedMat_l2_opNorm_le {q₁ q₂ : ℕ} (f : Fin q₁ ↪ Fin q₂)
    (A : Matrix (QubitVec q₁) (QubitVec q₁) ℂ) :
    ‖embedMat f A‖ ≤ ‖A‖ := by
  change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (embedMat f A)‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  let e := wireSplitEquiv f
  have hmul : ∀ (a : QubitVec q₁) (b : {j : Fin q₂ // j ∉ Set.range f} → Qubit),
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (embedMat f A) v).ofLp (e.symm (a, b)) =
        (Matrix.toEuclideanCLM (𝕜 := ℂ) A (WithLp.toLp 2 (fun i => v.ofLp (e.symm (i, b))))).ofLp a := by
    intro a b
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, embedMat]
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have he_in : ∀ (a' : QubitVec q₁) (b' : {j : Fin q₂ // j ∉ Set.range f} → Qubit) (i : Fin q₁),
        e.symm (a', b') (f i) = a' i := fun a' b' i =>
      congrFun (congrArg Prod.fst (e.apply_symm_apply (a', b'))) i
    have he_out : ∀ (a' : QubitVec q₁) (b' : {j : Fin q₂ // j ∉ Set.range f} → Qubit)
        (j : Fin q₂) (hj : j ∉ Set.range f),
        e.symm (a', b') j = b' ⟨j, hj⟩ := fun a' b' j hj =>
      congrFun (congrArg Prod.snd (e.apply_symm_apply (a', b'))) ⟨j, hj⟩
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_eq_single b]
    · have h1 : ∀ j, j ∉ Set.range f → e.symm (a, b) j = e.symm (a', b) j := fun j hj => by
        rw [he_out a b j hj, he_out a' b j hj]
      have ha1 : (fun i => e.symm (a, b) (f i)) = a := funext fun i => he_in a b i
      have ha2 : (fun i => e.symm (a', b) (f i)) = a' := funext fun i => he_in a' b i
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ha1, ha2]
    · intro b' _ hb'
      have hne : ¬ ∀ j, j ∉ Set.range f → e.symm (a, b) j = e.symm (a', b') j := by
        intro h; apply hb'; funext ⟨j, hj⟩
        have hj' := h j hj; rw [he_out a b j hj, he_out a' b' j hj] at hj'; exact hj'.symm
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne), zero_mul]
    · simp
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (embedMat f A) v‖ ^ 2 ≤
      (‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm]
    have hslice : ∀ b : {j : Fin q₂ // j ∉ Set.range f} → Qubit,
        ∑ a : QubitVec q₁, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (embedMat f A) v).ofLp (e.symm (a, b))‖ ^ 2 ≤
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ^ 2 *
            ∑ a : QubitVec q₁, ‖v.ofLp (e.symm (a, b))‖ ^ 2 := by
      intro b
      simp_rw [hmul]
      let vb : EuclideanSpace ℂ (QubitVec q₁) := WithLp.toLp 2 (fun i => v.ofLp (e.symm (i, b)))
      have h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A vb‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ * ‖vb‖ :=
        ContinuousLinearMap.le_opNorm _ _
      have h2 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A vb‖ ^ 2 ≤
          (‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ * ‖vb‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq] at h2
      exact h2
    calc ∑ b, ∑ a, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (embedMat f A) v).ofLp (e.symm (a, b))‖ ^ 2
        ≤ ∑ b, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ^ 2 * ∑ a, ‖v.ofLp (e.symm (a, b))‖ ^ 2 :=
          Finset.sum_le_sum fun b _ => hslice b
      _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ^ 2 * ∑ b, ∑ a, ‖v.ofLp (e.symm (a, b))‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ^ 2 * ∑ x : QubitVec q₂, ‖v.ofLp x‖ ^ 2 := by
          congr 1
          rw [Finset.sum_comm]
          exact (Fintype.sum_prod_type (fun p : QubitVec q₁ × ({j : Fin q₂ // j ∉ Set.range f} → Qubit) =>
            ‖v.ofLp (e.symm p)‖ ^ 2)).symm.trans (Equiv.sum_comp e.symm (fun x => ‖v.ofLp x‖ ^ 2))
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (embedMat f A) v),
    mul_nonneg (norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) A)) (norm_nonneg v)]

private lemma embedMat_liftSingleQubitGate {q₁ q₂ : ℕ} (f : Fin q₁ ↪ Fin q₂) (i : Fin q₁)
    (G : Matrix Qubit Qubit ℂ) :
    embedMat f (liftSingleQubitGate i G) = liftSingleQubitGate (f i) G := by
  ext x y
  simp only [embedMat, liftSingleQubitGate]
  have hiff : ((∀ j : Fin q₂, j ∉ Set.range f → x j = y j) ∧
      (∀ k : Fin q₁, k ≠ i → x (f k) = y (f k))) ↔
      (∀ j : Fin q₂, j ≠ f i → x j = y j) := by
    constructor
    · rintro ⟨hout, hin⟩ j hj
      by_cases hmem : j ∈ Set.range f
      · rcases hmem with ⟨k, rfl⟩
        exact hin k (fun h => hj (congrArg f h))
      · exact hout j hmem
    · intro h
      exact ⟨fun j hj => h j (fun heq => hj ⟨i, heq.symm⟩),
        fun k hk => h (f k) (fun heq => hk (f.injective heq))⟩
  by_cases h1 : ∀ j : Fin q₂, j ∉ Set.range f → x j = y j
  · by_cases h2 : ∀ k : Fin q₁, k ≠ i → x (f k) = y (f k)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2),
        ite_eq_left_of_eq_true _ _ (eq_true (hiff.mp ⟨h1, h2⟩))]
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_right_of_eq_false _ _ (eq_false h2),
        ite_eq_right_of_eq_false _ _ (eq_false (fun hall => h2 (hiff.mpr hall).2))]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
      ite_eq_right_of_eq_false _ _ (eq_false (fun hall => h1 (hiff.mpr hall).1))]

lemma evalCliffordTGate_embed {q₁ q₂ : ℕ} (f : Fin q₁ ↪ Fin q₂) (g : CliffordTGate q₁) :
    evalCliffordTGate (embedCliffordTGate f g) = embedMat f (evalCliffordTGate g) := by
  cases g with
  | H i => exact (embedMat_liftSingleQubitGate f i hadamard1Mat).symm
  | T i => exact (embedMat_liftSingleQubitGate f i tGate1Mat).symm
  | Tdag i => exact (embedMat_liftSingleQubitGate f i tDagGate1Mat).symm
  | CNOT c t hne =>
      ext x y
      simp only [embedCliffordTGate, evalCliffordTGate, embedMat, cnotQubitGate]
      have hiff : ((∀ j : Fin q₂, j ∉ Set.range f → x j = y j) ∧
          ((∀ k : Fin q₁, k ≠ t → x (f k) = y (f k)) ∧
            x (f t) = (if y (f c) = 1 then 1 - y (f t) else y (f t)))) ↔
          ((∀ j : Fin q₂, j ∉ Set.range f → True) ∧
            ((∀ j : Fin q₂, j ≠ f t → x j = y j) ∧
              x (f t) = (if y (f c) = 1 then 1 - y (f t) else y (f t)))) := by
        constructor
        · rintro ⟨hout, hin, ht⟩
          refine ⟨fun _ _ => trivial, fun j hj => ?_, ht⟩
          by_cases hmem : j ∈ Set.range f
          · rcases hmem with ⟨k, rfl⟩; exact hin k (fun h => hj (congrArg f h))
          · exact hout j hmem
        · rintro ⟨_, hall, ht⟩
          exact ⟨fun j hj => hall j (fun heq => hj ⟨t, heq.symm⟩),
            fun k hk => hall (f k) (fun heq => hk (f.injective heq)), ht⟩
      by_cases h1 : ∀ j : Fin q₂, j ∉ Set.range f → x j = y j
      · by_cases h2 : (∀ k : Fin q₁, k ≠ t → x (f k) = y (f k)) ∧
            x (f t) = (if y (f c) = 1 then 1 - y (f t) else y (f t))
        · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mp ⟨h1, h2⟩).2),
            ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun hall => h2 (hiff.mpr ⟨fun _ _ => trivial, hall⟩).2)),
            ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun hall => h1 (hiff.mpr ⟨fun _ _ => trivial, hall⟩).1)),
          ite_eq_right_of_eq_false _ _ (eq_false h1)]

lemma evalCliffordTWord_embed {q₁ q₂ : ℕ} (f : Fin q₁ ↪ Fin q₂) (w : List (CliffordTGate q₁)) :
    evalCliffordTWord (embedCliffordTWord f w) = embedMat f (evalCliffordTWord w) := by
  induction w with
  | nil => simp [embedCliffordTWord, evalCliffordTWord, embedMat_one]
  | cons g gs ih =>
      simp only [embedCliffordTWord, List.map_cons, evalCliffordTWord, evalCliffordTGate_embed]
      change embedMat f (evalCliffordTGate g) * evalCliffordTWord (embedCliffordTWord f gs) = _
      rw [ih, ← embedMat_mul]

/-- Unitary product telescoping up to global phase:
    if `‖e^{i φ₁} A₁ - B₁‖ ≤ ε₁` and `‖e^{i φ₂} A₂ - B₂‖ ≤ ε₂` with `A₁, B₂` unitary,
    then `‖e^{i (φ₁ + φ₂)} (A₁ * A₂) - B₁ * B₂‖ ≤ ε₁ + ε₂`. -/
lemma unitary_mul_approx_up_to_phase {α : Type} [Fintype α] [DecidableEq α]
    {A₁ B₁ A₂ B₂ : Matrix α α ℂ} {φ₁ φ₂ ε₁ ε₂ : ℝ}
    (hA₁ : A₁ ∈ Matrix.unitaryGroup α ℂ) (hB₂ : B₂ ∈ Matrix.unitaryGroup α ℂ)
    (h1 : ‖Complex.exp (Complex.I * (φ₁ : ℂ)) • A₁ - B₁‖ ≤ ε₁)
    (h2 : ‖Complex.exp (Complex.I * (φ₂ : ℂ)) • A₂ - B₂‖ ≤ ε₂) :
    ‖Complex.exp (Complex.I * ((φ₁ + φ₂ : ℝ) : ℂ)) • (A₁ * A₂) - B₁ * B₂‖ ≤ ε₁ + ε₂ := by
  have hdecomp : Complex.exp (Complex.I * ((φ₁ + φ₂ : ℝ) : ℂ)) • (A₁ * A₂) - B₁ * B₂ =
      (Complex.exp (Complex.I * (φ₁ : ℂ)) • A₁) * (Complex.exp (Complex.I * (φ₂ : ℂ)) • A₂ - B₂) +
      (Complex.exp (Complex.I * (φ₁ : ℂ)) • A₁ - B₁) * B₂ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← Complex.exp_add]
    have hexp : Complex.I * (φ₁ : ℂ) + Complex.I * (φ₂ : ℂ) = Complex.I * ((φ₁ + φ₂ : ℝ) : ℂ) := by
      push_cast; ring
    rw [hexp]
    abel
  rw [hdecomp]
  have hnormA₁ : ‖Complex.exp (Complex.I * (φ₁ : ℂ)) • A₁‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_exp_I_mul_ofReal, one_mul]
    exact unitary_l2_opNorm_le_one hA₁
  have hnormB₂ : ‖B₂‖ ≤ 1 := unitary_l2_opNorm_le_one hB₂
  calc ‖(Complex.exp (Complex.I * (φ₁ : ℂ)) • A₁) * (Complex.exp (Complex.I * (φ₂ : ℂ)) • A₂ - B₂) +
        (Complex.exp (Complex.I * (φ₁ : ℂ)) • A₁ - B₁) * B₂‖
      ≤ ‖(Complex.exp (Complex.I * (φ₁ : ℂ)) • A₁) * (Complex.exp (Complex.I * (φ₂ : ℂ)) • A₂ - B₂)‖ +
        ‖(Complex.exp (Complex.I * (φ₁ : ℂ)) • A₁ - B₁) * B₂‖ := norm_add_le _ _
    _ ≤ ‖Complex.exp (Complex.I * (φ₁ : ℂ)) • A₁‖ * ‖Complex.exp (Complex.I * (φ₂ : ℂ)) • A₂ - B₂‖ +
        ‖Complex.exp (Complex.I * (φ₁ : ℂ)) • A₁ - B₁‖ * ‖B₂‖ :=
          add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
    _ ≤ 1 * ε₂ + ε₁ * 1 := by
          have hε₂_nn : 0 ≤ ε₂ := (norm_nonneg _).trans h2
          have hε₁_nn : 0 ≤ ε₁ := (norm_nonneg _).trans h1
          exact add_le_add (mul_le_mul hnormA₁ h2 (norm_nonneg _) zero_le_one)
            (mul_le_mul h1 hnormB₂ (norm_nonneg _) hε₁_nn)
    _ = ε₁ + ε₂ := by ring

end WireEmbedding

/-! ## Section 3: Exact Inverse QFT Factorization & Solovay-Kitaev Compilation -/

section CompiledInvQFT

/-- Two-qubit controlled-phase gate `CR_k = diag(1, 1, 1, exp(-2π i / 2^k))`. -/
def twoQubitCR (k : ℕ) : Matrix (QubitVec 2) (QubitVec 2) ℂ :=
  Matrix.diagonal fun x =>
    if x 0 = 1 ∧ x 1 = 1 then Complex.exp ((-(2 * Real.pi / (2 ^ k : ℝ)) : ℝ) * Complex.I) else 1

lemma twoQubitCR_unitary (k : ℕ) : twoQubitCR k ∈ Matrix.unitaryGroup (QubitVec 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, twoQubitCR,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext x y
  simp only [Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply]
  by_cases hxy : x = y
  · subst hxy; simp only [↓reduceIte]
    split_ifs
    · rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
        ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    · simp
  · simp [hxy]

/-- Solovay-Kitaev synthesized 2-qubit Clifford+T word for `CR_k` to precision `2^(-p)`. -/
def crSynthWord (sk : SolovayKitaevSpec) (k p : ℕ) (hp : 1 ≤ p) : List (CliffordTGate 2) :=
  Classical.choose (sk.synth_approx 2 p (twoQubitCR k) (twoQubitCR k) (twoQubitCR_unitary k) hp
    (fun _ _ => by simp))

lemma crSynthWord_spec (sk : SolovayKitaevSpec) (k p : ℕ) (hp : 1 ≤ p) :
    (crSynthWord sk k p hp).length ≤ sk.gateCount 2 p ∧
    ∃ φ : ℝ, ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord (crSynthWord sk k p hp) -
      twoQubitCR k‖ ≤ (2 : ℝ) ^ (-(p : ℝ)) := by
  have hs := Classical.choose_spec (sk.synth_approx 2 p (twoQubitCR k) (twoQubitCR k)
    (twoQubitCR_unitary k) hp (fun _ _ => by simp))
  rcases hs with ⟨φ, hlen, herr⟩
  exact ⟨hlen, φ, herr⟩

/-- Two-wire embedding `Fin 2 ↪ Fin m` sending `0 ↦ q₁`, `1 ↦ q₂`. -/
def twoWireEmb {m : ℕ} (q₁ q₂ : Fin m) (hq : q₁ ≠ q₂) : Fin 2 ↪ Fin m where
  toFun := ![q₁, q₂]
  inj' := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab hq
    · exact absurd hab.symm hq
    · rfl

/-- Exact diagonal controlled-phase layer for the `(m + 1)`-qubit inverse QFT recursion. -/
def phaseLayerIdeal (m : ℕ) : Matrix (QubitVec (m + 1)) (QubitVec (m + 1)) ℂ :=
  Matrix.diagonal fun x =>
    Complex.exp ((-(2 * Real.pi * ((x 0).val : ℝ) * (bitRevVal (fun j : Fin m => x j.succ) : ℝ) /
      (2 ^ (m + 1) : ℝ)) : ℝ) * Complex.I)

lemma phaseLayerIdeal_unitary (m : ℕ) :
    phaseLayerIdeal m ∈ Matrix.unitaryGroup (QubitVec (m + 1)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, phaseLayerIdeal,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext x y
  simp only [Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply]
  by_cases hxy : x = y
  · subst hxy; simp only [↓reduceIte]
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
      ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  · simp [hxy]

/-- Embedded two-qubit `CR_{j+2}` gate acting on wires `(0, j.succ)` of `QubitVec (m + 1)`. -/
def crStepMat {m : ℕ} (j : Fin m) : Matrix (QubitVec (m + 1)) (QubitVec (m + 1)) ℂ :=
  embedMat (twoWireEmb 0 j.succ (Fin.succ_ne_zero j).symm) (twoQubitCR (j.val + 2))

private lemma crStepMat_eq_diagonal {m : ℕ} (j : Fin m) :
    crStepMat j = Matrix.diagonal fun x : QubitVec (m + 1) =>
      Complex.exp ((-(2 * Real.pi * ((x 0).val : ℝ) * ((x j.succ).val : ℝ) /
        (2 ^ (j.val + 2) : ℝ)) : ℝ) * Complex.I) := by
  ext x y
  let emb := twoWireEmb 0 j.succ (Fin.succ_ne_zero j).symm
  change (if ∀ k : Fin (m + 1), k ∉ Set.range emb → x k = y k then
      twoQubitCR (j.val + 2) (fun i => x (emb i)) (fun i => y (emb i)) else 0) =
    Matrix.diagonal (fun x : QubitVec (m + 1) =>
      Complex.exp ((-(2 * Real.pi * ((x 0).val : ℝ) * ((x j.succ).val : ℝ) /
        (2 ^ (j.val + 2) : ℝ)) : ℝ) * Complex.I)) x y
  simp only [twoQubitCR, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [ite_eq_left_of_eq_true _ _ (eq_true (fun _ _ => rfl)), ite_eq_left_of_eq_true _ _ (eq_true rfl),
      ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    change (if x 0 = 1 ∧ x j.succ = 1 then
      Complex.exp ((-(2 * Real.pi / (2 ^ (j.val + 2) : ℝ)) : ℝ) * Complex.I) else 1) = _
    generalize x 0 = a; generalize x j.succ = b
    fin_cases a <;> fin_cases b <;> simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hxy)]
    by_cases hout : ∀ k : Fin (m + 1), k ∉ Set.range emb → x k = y k
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hout)]
      have hne : (fun i : Fin 2 => x (emb i)) ≠ (fun i : Fin 2 => y (emb i)) := by
        intro heq; apply hxy; funext k
        by_cases hk : k ∈ Set.range emb
        · rcases hk with ⟨i, rfl⟩; exact congrFun heq i
        · exact hout k hk
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hout)]

/-- Compiled Clifford+T word for the diagonal controlled-phase layer of `invQFTRevMat (m + 1)`. -/
def phaseLayerWordAux (sk : SolovayKitaevSpec) (m p : ℕ) (hp : 1 ≤ p) :
    (r : ℕ) → r ≤ m → List (CliffordTGate (m + 1))
  | 0, _ => []
  | r + 1, hr =>
      embedCliffordTWord (twoWireEmb 0 (⟨r, by omega⟩ : Fin m).succ (Fin.succ_ne_zero _).symm)
        (crSynthWord sk (r + 2) p hp) ++
      phaseLayerWordAux sk m p hp r (by omega)

private def phaseLayerIdealAux (m : ℕ) (r : ℕ) : Matrix (QubitVec (m + 1)) (QubitVec (m + 1)) ℂ :=
  Matrix.diagonal fun x =>
    Complex.exp ((-(2 * Real.pi * ((x 0).val : ℝ) *
      ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < r),
        ((x j.succ).val : ℝ) / (2 ^ (j.val + 2) : ℝ)) : ℝ) * Complex.I)

private lemma phaseLayerIdealAux_unitary (m r : ℕ) :
    phaseLayerIdealAux m r ∈ Matrix.unitaryGroup (QubitVec (m + 1)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, phaseLayerIdealAux,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext x y
  simp only [Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply]
  by_cases hxy : x = y
  · subst hxy; simp only [↓reduceIte]
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
      ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  · simp [hxy]

private lemma phaseLayerWordAux_spec (sk : SolovayKitaevSpec) (m p : ℕ) (hp : 1 ≤ p) :
    ∀ (r : ℕ) (hr : r ≤ m),
      (phaseLayerWordAux sk m p hp r hr).length ≤ r * sk.gateCount 2 p ∧
      ∃ φ : ℝ, ‖Complex.exp (Complex.I * (φ : ℂ)) •
        evalCliffordTWord (phaseLayerWordAux sk m p hp r hr) - phaseLayerIdealAux m r‖ ≤
        (r : ℝ) * (2 : ℝ) ^ (-(p : ℝ))
  | 0, _ => by
      refine ⟨by simp [phaseLayerWordAux], 0, ?_⟩
      have hid : phaseLayerIdealAux m 0 = 1 := by
        ext x y; simp [phaseLayerIdealAux, Matrix.diagonal_apply, Matrix.one_apply]
      rw [hid]; simp [phaseLayerWordAux, evalCliffordTWord]
  | r + 1, hr => by
      obtain ⟨hlen_ih, φ_ih, herr_ih⟩ := phaseLayerWordAux_spec sk m p hp r (by omega)
      obtain ⟨hlen_cr, φ_cr, herr_cr⟩ := crSynthWord_spec sk (r + 2) p hp
      let j : Fin m := ⟨r, by omega⟩
      let emb := twoWireEmb 0 j.succ (Fin.succ_ne_zero j).symm
      refine ⟨?_, φ_cr + φ_ih, ?_⟩
      · simp only [phaseLayerWordAux, List.length_append, embedCliffordTWord_length]
        have : (r + 1) * sk.gateCount 2 p = sk.gateCount 2 p + r * sk.gateCount 2 p := by ring
        omega
      · rw [phaseLayerWordAux, evalCliffordTWord_append, evalCliffordTWord_embed]
        have hstep : ‖Complex.exp (Complex.I * (φ_cr : ℂ)) •
              embedMat emb (evalCliffordTWord (crSynthWord sk (r + 2) p hp)) - crStepMat j‖ ≤
            (2 : ℝ) ^ (-(p : ℝ)) := by
          rw [crStepMat, ← embedMat_smul, ← embedMat_sub]
          exact (embedMat_l2_opNorm_le emb _).trans herr_cr
        have hprod_eq : crStepMat j * phaseLayerIdealAux m r = phaseLayerIdealAux m (r + 1) := by
          rw [crStepMat_eq_diagonal, phaseLayerIdealAux, phaseLayerIdealAux, Matrix.diagonal_mul_diagonal]
          congr 1; ext x
          rw [← Complex.exp_add]
          congr 1
          have hflt : Finset.univ.filter (fun k : Fin m => k.val < r + 1) =
              insert j (Finset.univ.filter (fun k : Fin m => k.val < r)) := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, j]; omega
          have hj_not : j ∉ Finset.univ.filter (fun k : Fin m => k.val < r) := by
            simp [j]
          rw [hflt, Finset.sum_insert hj_not]
          push_cast; ring
        rw [← hprod_eq]
        have hU1 : embedMat emb (evalCliffordTWord (crSynthWord sk (r + 2) p hp)) ∈
            Matrix.unitaryGroup (QubitVec (m + 1)) ℂ :=
          embedMat_mem_unitary emb (evalCliffordTWord_mem_unitary _)
        have htel := unitary_mul_approx_up_to_phase hU1 (phaseLayerIdealAux_unitary m r) hstep herr_ih
        refine htel.trans_eq ?_
        push_cast; ring

/-- Compiled Clifford+T word for `phaseLayerIdeal m` (`≤ m * sk.gateCount 2 p` gates). -/
def phaseLayerWord (sk : SolovayKitaevSpec) (m p : ℕ) (hp : 1 ≤ p) : List (CliffordTGate (m + 1)) :=
  phaseLayerWordAux sk m p hp m le_rfl

lemma phaseLayerWord_spec (sk : SolovayKitaevSpec) (m p : ℕ) (hp : 1 ≤ p) :
    (phaseLayerWord sk m p hp).length ≤ m * sk.gateCount 2 p ∧
    ∃ φ : ℝ, ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord (phaseLayerWord sk m p hp) -
      phaseLayerIdeal m‖ ≤ (m : ℝ) * (2 : ℝ) ^ (-(p : ℝ)) := by
  have h := phaseLayerWordAux_spec sk m p hp m le_rfl
  have heq : phaseLayerIdealAux m m = phaseLayerIdeal m := by
    ext x y
    simp only [phaseLayerIdealAux, phaseLayerIdeal, Matrix.diagonal_apply]
    by_cases hxy : x = y
    · subst hxy; simp only [↓reduceIte]
      have hflt : Finset.univ.filter (fun j : Fin m => j.val < m) = Finset.univ := by
        ext j; simp
      rw [hflt, ← bitRevVal_div_two_pow_succ (fun j : Fin m => x j.succ)]
      congr 1; push_cast; ring
    · simp [hxy]
  rw [heq] at h
  exact h

/-- Bit-reversed inverse QFT unitary `invQFTRevMat m` on `QubitVec m`. -/
def invQFTRevMat (m : ℕ) : Matrix (QubitVec m) (QubitVec m) ℂ :=
  fun y x =>
    (((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
      Complex.exp ((-(2 * Real.pi * (bitVal x : ℝ) * (bitRevVal y : ℝ) / (2 ^ m : ℝ)) : ℝ) * Complex.I)

/-- Standard inverse QFT unitary `invQFTMat m` on `QubitVec m`:
    `(invQFTMat m) y x = 2^(-m/2) exp(-2π i bitVal(x) bitVal(y) / 2^m)`. -/
def invQFTMat (m : ℕ) : Matrix (QubitVec m) (QubitVec m) ℂ :=
  fun y x =>
    (((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
      Complex.exp ((-(2 * Real.pi * (bitVal x : ℝ) * (bitVal y : ℝ) / (2 ^ m : ℝ)) : ℝ) * Complex.I)

lemma invQFTMat_eq_bitRev_mul (m : ℕ) :
    invQFTMat m = bitRevMat m * invQFTRevMat m := by
  ext y x
  simp only [Matrix.mul_apply, bitRevMat, wirePermMat, bitRevPerm, Equiv.coe_fn_mk]
  rw [Finset.sum_eq_single (fun i : Fin m => y (Fin.rev i))]
  · have htriv : ∀ i : Fin m, y i = y (Fin.rev (Fin.rev i)) := fun i => by rw [Fin.rev_rev]
    rw [ite_eq_left_of_eq_true _ _ (eq_true htriv), one_mul]
    simp only [invQFTMat, invQFTRevMat, bitRevVal]
    congr 2
    have hrev : (fun i : Fin m => y (Fin.rev (Fin.rev i))) = y := by funext i; rw [Fin.rev_rev]
    rw [hrev]
  · intro z _ hz
    have hne : ¬ ∀ i : Fin m, y i = z (Fin.rev i) := by
      intro h; apply hz; funext i; have hi := h (Fin.rev i); rw [Fin.rev_rev] at hi; exact hi.symm
    rw [ite_eq_right_of_eq_false _ _ (eq_false hne), zero_mul]
  · simp

private lemma hadamard1Mat_entry_eq_exp (c b : Qubit) :
    hadamard1Mat c b = (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) *
      Complex.exp ((-(2 * Real.pi * (b.val : ℝ) * (c.val : ℝ) / 2) : ℝ) * Complex.I) := by
  fin_cases c <;> fin_cases b <;> simp [hadamard1Mat]

lemma invQFTRevMat_succ (m : ℕ) :
    invQFTRevMat (m + 1) =
      liftSingleQubitGate (0 : Fin (m + 1)) hadamard1Mat *
        phaseLayerIdeal m *
        embedMat (Fin.succEmb m) (invQFTRevMat m) := by
  ext y x
  let c : Qubit := y 0
  let y' : QubitVec m := fun j => y j.succ
  let b : Qubit := x 0
  let x' : QubitVec m := fun j => x j.succ
  have hy_eq : y = Fin.cons c y' := by funext i; refine Fin.cases ?_ ?_ i <;> simp [c, y']
  have hx_eq : x = Fin.cons b x' := by funext i; refine Fin.cases ?_ ?_ i <;> simp [b, x']
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, liftSingleQubitGate, phaseLayerIdeal, Matrix.diagonal_apply, embedMat]
  -- Evaluate `(H_0 * (D * (I_0 ⊗ Q_m))) y x`: only `z = Fin.cons b y'` survives.
  let z0 : QubitVec (m + 1) := Fin.cons b y'
  rw [Finset.sum_eq_single z0]
  · have hother_yz : ∀ j : Fin (m + 1), j ≠ 0 → y j = z0 j := fun j hj => by
      cases j using Fin.cases with
      | zero => exact absurd rfl hj
      | succ k => rfl
    have hz_mul : (∑ w : QubitVec (m + 1),
        (if z0 = w then
          Complex.exp ((-(2 * Real.pi * ((z0 0).val : ℝ) * (bitRevVal (fun j : Fin m => z0 j.succ) : ℝ) /
            (2 ^ (m + 1) : ℝ)) : ℝ) * Complex.I) else 0) *
        (if ∀ j : Fin (m + 1), j ∉ Set.range (Fin.succEmb m) → w j = x j then
          invQFTRevMat m (fun i => w (Fin.succEmb m i)) (fun i => x (Fin.succEmb m i)) else 0)) =
        Complex.exp ((-(2 * Real.pi * (b.val : ℝ) * (bitRevVal y' : ℝ) /
          (2 ^ (m + 1) : ℝ)) : ℝ) * Complex.I) * invQFTRevMat m y' x' := by
      rw [Finset.sum_eq_single z0]
      · have hout_zx : ∀ j : Fin (m + 1), j ∉ Set.range (Fin.succEmb m) → z0 j = x j := fun j hj => by
          cases j using Fin.cases with
          | zero => rfl
          | succ k => exact absurd ⟨k, rfl⟩ hj
        rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true hout_zx)]
        rfl
      · intro w _ hw; rw [ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm hw)), zero_mul]
      · simp
    rw [ite_eq_left_of_eq_true _ _ (eq_true hother_yz), hz_mul]
    have hz00 : z0 0 = b := rfl
    rw [hz00, show y 0 = c from rfl, hadamard1Mat_entry_eq_exp c b]
    dsimp only [invQFTRevMat]
    rw [hy_eq, hx_eq, bitVal_cons, bitRevVal_cons]
    have hsqrt : (((Real.sqrt ((2 ^ (m + 1) : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) =
        (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← mul_inv, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 2; push_cast; rw [pow_succ']
    rw [hsqrt]
    have hexp_eq :
        Complex.exp ((-(2 * Real.pi * ((b.val + 2 * bitVal x' : ℕ) : ℝ) *
            ((bitRevVal y' + 2 ^ m * c.val : ℕ) : ℝ) / (2 ^ (m + 1) : ℝ)) : ℝ) * Complex.I) =
        Complex.exp ((-(2 * Real.pi * (b.val : ℝ) * (c.val : ℝ) / 2) : ℝ) * Complex.I) *
          (Complex.exp ((-(2 * Real.pi * (b.val : ℝ) * (bitRevVal y' : ℝ) / (2 ^ (m + 1) : ℝ)) : ℝ) * Complex.I) *
           Complex.exp ((-(2 * Real.pi * (bitVal x' : ℝ) * (bitRevVal y' : ℝ) / (2 ^ m : ℝ)) : ℝ) * Complex.I)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      have harg : ((-(2 * Real.pi * ((b.val + 2 * bitVal x' : ℕ) : ℝ) *
            ((bitRevVal y' + 2 ^ m * c.val : ℕ) : ℝ) / (2 ^ (m + 1) : ℝ)) : ℝ) * Complex.I) =
          ((-(2 * Real.pi * (b.val : ℝ) * (c.val : ℝ) / 2) : ℝ) * Complex.I +
            ((-(2 * Real.pi * (b.val : ℝ) * (bitRevVal y' : ℝ) / (2 ^ (m + 1) : ℝ)) : ℝ) * Complex.I +
             (-(2 * Real.pi * (bitVal x' : ℝ) * (bitRevVal y' : ℝ) / (2 ^ m : ℝ)) : ℝ) * Complex.I)) +
          ((-(bitVal x' * c.val : ℤ) : ℤ) * (2 * Real.pi * Complex.I)) := by
        push_cast
        have h2m : (2 : ℂ) ^ m ≠ 0 := by positivity
        field_simp [h2m]; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hexp_eq]
    ring
  · intro z _ hz
    by_cases hother : ∀ j : Fin (m + 1), j ≠ 0 → y j = z j
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hother)]
      have hz0_ne : z 0 ≠ b := by
        intro h0; apply hz; funext j
        cases j using Fin.cases with
        | zero => exact h0
        | succ k => exact (hother k.succ (Fin.succ_ne_zero k)).symm
      have hsum0 : ∑ w : QubitVec (m + 1),
          (if z = w then
            Complex.exp ((-(2 * Real.pi * ((z 0).val : ℝ) * (bitRevVal (fun j : Fin m => z j.succ) : ℝ) /
              (2 ^ (m + 1) : ℝ)) : ℝ) * Complex.I) else 0) *
          (if ∀ j : Fin (m + 1), j ∉ Set.range (Fin.succEmb m) → w j = x j then
            invQFTRevMat m (fun i => w (Fin.succEmb m i)) (fun i => x (Fin.succEmb m i)) else 0) = 0 := by
        refine Finset.sum_eq_zero fun w _ => ?_
        by_cases hzw : z = w
        · subst hzw
          have hnot : ¬ ∀ j : Fin (m + 1), j ∉ Set.range (Fin.succEmb m) → z j = x j := by
            intro h
            have h0 : (0 : Fin (m + 1)) ∉ Set.range (Fin.succEmb m) := by
              rintro ⟨k, hk⟩; exact Fin.succ_ne_zero k hk
            exact hz0_ne (h 0 h0)
          rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), mul_zero]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hzw), zero_mul]
      rw [hsum0, mul_zero]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hother), zero_mul]
  · simp

lemma invQFTRevMat_unitary : ∀ m : ℕ, invQFTRevMat m ∈ Matrix.unitaryGroup (QubitVec m) ℂ
  | 0 => by
      have h1 : invQFTRevMat 0 = 1 := by
        ext y x
        have hyx : y = x := funext fun i => Fin.elim0 i
        subst hyx; simp [invQFTRevMat, bitVal, bitRevVal]
      rw [h1]; exact Submonoid.one_mem _
  | m + 1 => by
      rw [invQFTRevMat_succ]
      have hH : liftSingleQubitGate (0 : Fin (m + 1)) hadamard1Mat ∈
          Matrix.unitaryGroup (QubitVec (m + 1)) ℂ :=
        evalCliffordTGate_mem_unitary (CliffordTGate.H 0)
      exact Submonoid.mul_mem _
        (Submonoid.mul_mem _ hH (phaseLayerIdeal_unitary m))
        (embedMat_mem_unitary (Fin.succEmb m) (invQFTRevMat_unitary m))

lemma invQFTMat_unitary (m : ℕ) : invQFTMat m ∈ Matrix.unitaryGroup (QubitVec m) ℂ := by
  rw [invQFTMat_eq_bitRev_mul, ← evalCliffordTWord_bitRevWord]
  exact Submonoid.mul_mem _ (evalCliffordTWord_mem_unitary _) (invQFTRevMat_unitary m)

/-- Recursive compiled Clifford+T word for `invQFTRevMat m` (0 extra ancillas). -/
def invQFTRevWord (sk : SolovayKitaevSpec) : (m p : ℕ) → (hp : 1 ≤ p) → List (CliffordTGate m)
  | 0, _, _ => []
  | m + 1, p, hp =>
      [.H 0] ++ phaseLayerWord sk m p hp ++ embedCliffordTWord (Fin.succEmb m) (invQFTRevWord sk m p hp)

private lemma invQFTRevWord_spec (sk : SolovayKitaevSpec) :
    ∀ (m p : ℕ) (hp : 1 ≤ p),
      (invQFTRevWord sk m p hp).length ≤ m + m ^ 2 * sk.gateCount 2 p ∧
      ∃ φ : ℝ, ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord (invQFTRevWord sk m p hp) -
        invQFTRevMat m‖ ≤ (m ^ 2 : ℝ) * (2 : ℝ) ^ (-(p : ℝ))
  | 0, p, _ => by
      refine ⟨by simp [invQFTRevWord], 0, ?_⟩
      have h1 : invQFTRevMat 0 = 1 := by
        ext y x
        have hyx : y = x := funext fun i => Fin.elim0 i
        subst hyx; simp [invQFTRevMat, bitVal, bitRevVal]
      rw [h1]; simp [invQFTRevWord, evalCliffordTWord]
  | m + 1, p, hp => by
      obtain ⟨hlen_ih, φ_ih, herr_ih⟩ := invQFTRevWord_spec sk m p hp
      obtain ⟨hlen_ph, φ_ph, herr_ph⟩ := phaseLayerWord_spec sk m p hp
      refine ⟨?_, φ_ph + φ_ih, ?_⟩
      · simp only [invQFTRevWord, List.length_append, List.length_cons, List.length_nil,
          embedCliffordTWord_length]
        have hsq : m * sk.gateCount 2 p + m ^ 2 * sk.gateCount 2 p ≤ (m + 1) ^ 2 * sk.gateCount 2 p := by
          have : m + m ^ 2 ≤ (m + 1) ^ 2 := by nlinarith
          nlinarith
        omega
      · rw [invQFTRevWord, evalCliffordTWord_append, evalCliffordTWord_append, evalCliffordTWord_embed,
          invQFTRevMat_succ, Matrix.mul_assoc, Matrix.mul_assoc]
        have hH_eval : evalCliffordTWord ([CliffordTGate.H (0 : Fin (m + 1))]) =
            liftSingleQubitGate (0 : Fin (m + 1)) hadamard1Mat := by
          simp [evalCliffordTWord, evalCliffordTGate]
        rw [hH_eval]
        have hH_u : liftSingleQubitGate (0 : Fin (m + 1)) hadamard1Mat ∈
            Matrix.unitaryGroup (QubitVec (m + 1)) ℂ :=
          evalCliffordTGate_mem_unitary (CliffordTGate.H 0)
        have hsub : ‖Complex.exp (Complex.I * (φ_ih : ℂ)) •
              embedMat (Fin.succEmb m) (evalCliffordTWord (invQFTRevWord sk m p hp)) -
              embedMat (Fin.succEmb m) (invQFTRevMat m)‖ ≤ (m ^ 2 : ℝ) * (2 : ℝ) ^ (-(p : ℝ)) := by
          rw [← embedMat_smul, ← embedMat_sub]
          exact (embedMat_l2_opNorm_le (Fin.succEmb m) _).trans herr_ih
        have htail := unitary_mul_approx_up_to_phase
          (evalCliffordTWord_mem_unitary (phaseLayerWord sk m p hp))
          (embedMat_mem_unitary (Fin.succEmb m) (invQFTRevMat_unitary m))
          herr_ph hsub
        have hsmul_mul : Complex.exp (Complex.I * ((φ_ph + φ_ih : ℝ) : ℂ)) •
              (liftSingleQubitGate (0 : Fin (m + 1)) hadamard1Mat *
                (evalCliffordTWord (phaseLayerWord sk m p hp) *
                  embedMat (Fin.succEmb m) (evalCliffordTWord (invQFTRevWord sk m p hp)))) -
            liftSingleQubitGate (0 : Fin (m + 1)) hadamard1Mat *
              (phaseLayerIdeal m * embedMat (Fin.succEmb m) (invQFTRevMat m)) =
            liftSingleQubitGate (0 : Fin (m + 1)) hadamard1Mat *
              (Complex.exp (Complex.I * ((φ_ph + φ_ih : ℝ) : ℂ)) •
                (evalCliffordTWord (phaseLayerWord sk m p hp) *
                  embedMat (Fin.succEmb m) (evalCliffordTWord (invQFTRevWord sk m p hp))) -
               phaseLayerIdeal m * embedMat (Fin.succEmb m) (invQFTRevMat m)) := by
          rw [Matrix.mul_sub, Matrix.mul_smul]
        rw [hsmul_mul]
        calc ‖liftSingleQubitGate (0 : Fin (m + 1)) hadamard1Mat * _‖
            ≤ ‖liftSingleQubitGate (0 : Fin (m + 1)) hadamard1Mat‖ * _ := Matrix.l2_opNorm_mul _ _
          _ ≤ 1 * ((m : ℝ) * (2 : ℝ) ^ (-(p : ℝ)) + (m ^ 2 : ℝ) * (2 : ℝ) ^ (-(p : ℝ))) :=
              mul_le_mul (unitary_l2_opNorm_le_one hH_u) htail (norm_nonneg _) zero_le_one
          _ ≤ (((m + 1 : ℕ) : ℝ) ^ 2) * (2 : ℝ) ^ (-(p : ℝ)) := by
              have h2p : 0 ≤ (2 : ℝ) ^ (-(p : ℝ)) := by positivity
              have hm_le : (m : ℝ) + (m : ℝ) ^ 2 ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
                push_cast; nlinarith
              nlinarith

/-- **Genuine Solovay-Kitaev Compiled Inverse QFT Word (`compiledInvQFTWord`):**
    exact Clifford bit-reversal + recursive Hadamard & SK-synthesized 2-qubit `CR_k` gates on
    `QubitVec m` (ZERO extra ancillas!). -/
def compiledInvQFTWord (sk : SolovayKitaevSpec) (m p : ℕ) (hp : 1 ≤ p) : List (CliffordTGate m) :=
  bitRevWord m ++ invQFTRevWord sk m p hp

/-- **Exact gate-count & spectral-error theorem for `compiledInvQFTWord`:**
    - `(compiledInvQFTWord sk m p hp).length ≤ 4 * m + m ^ 2 * sk.gateCount 2 p` (0 ancillas),
    - `∃ φ, ‖e^{i φ} • evalCliffordTWord (compiledInvQFTWord sk m p hp) - invQFTMat m‖ ≤ m^2 * 2^(-p)`. -/
theorem compiledInvQFTWord_spec (sk : SolovayKitaevSpec) (m p : ℕ) (hp : 1 ≤ p) :
    (compiledInvQFTWord sk m p hp).length ≤ 4 * m + m ^ 2 * sk.gateCount 2 p ∧
    ∃ φ : ℝ, ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord (compiledInvQFTWord sk m p hp) -
      invQFTMat m‖ ≤ (m ^ 2 : ℝ) * (2 : ℝ) ^ (-(p : ℝ)) := by
  obtain ⟨hlen_rev, φ, herr_rev⟩ := invQFTRevWord_spec sk m p hp
  refine ⟨?_, φ, ?_⟩
  · simp only [compiledInvQFTWord, List.length_append]
    have hbr := bitRevWord_length_le m
    omega
  · rw [compiledInvQFTWord, evalCliffordTWord_append, evalCliffordTWord_bitRevWord,
      invQFTMat_eq_bitRev_mul]
    have hfact : Complex.exp (Complex.I * (φ : ℂ)) • (bitRevMat m * evalCliffordTWord (invQFTRevWord sk m p hp)) -
          bitRevMat m * invQFTRevMat m =
        bitRevMat m * (Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord (invQFTRevWord sk m p hp) -
          invQFTRevMat m) := by
      rw [Matrix.mul_sub, Matrix.mul_smul]
    rw [hfact]
    have hbr_u : bitRevMat m ∈ Matrix.unitaryGroup (QubitVec m) ℂ := by
      rw [← evalCliffordTWord_bitRevWord]; exact evalCliffordTWord_mem_unitary _
    calc ‖bitRevMat m * _‖
        ≤ ‖bitRevMat m‖ * _ := Matrix.l2_opNorm_mul _ _
      _ ≤ 1 * ((m ^ 2 : ℝ) * (2 : ℝ) ^ (-(p : ℝ))) :=
          mul_le_mul (unitary_l2_opNorm_le_one hbr_u) herr_rev (norm_nonneg _) zero_le_one
      _ = (m ^ 2 : ℝ) * (2 : ℝ) ^ (-(p : ℝ)) := one_mul _

end CompiledInvQFT

/-! ## Section 4: Concrete Compiled Stage 1 QPE Calibration & Uniform TV Bound -/

section CompiledStage1QPE

/-- Pre-QFT controlled-Grover state `(2^m)^{-1/2} ∑_x |x⟩ ⊗ G^{bitVal x} |w⟩` on
    `QubitVec m × (QubitVec a_H × QubitVec n)`. -/
def qpeCtrlGState {a_H n : ℕ}
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (m : ℕ) (ψ : Ket (QubitVec n)) :
    Ket (QubitVec m × (QubitVec a_H × QubitVec n)) :=
  let G := groverResidualOp U_H ψ
  let hG := groverResidualOp_unitary hU_H ψ
  let w := U_H *ᵥ cleanStateVec (a := QubitVec a_H) ψ
  ⟨fun p => (((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) * ((G ^ bitVal p.1) *ᵥ w) p.2, by
    rw [Fintype.sum_prod_type]
    have hnorm_c : ‖(((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)‖ ^ 2 = ((2 ^ m : ℕ) : ℝ)⁻¹ := by
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
        Real.sq_sqrt (Nat.cast_nonneg _)]
    have hinner : ∀ x : QubitVec m,
        ∑ z : QubitVec a_H × QubitVec n,
          ‖(((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) * ((G ^ bitVal x) *ᵥ w) z‖ ^ 2 =
        ((2 ^ m : ℕ) : ℝ)⁻¹ := by
      intro x
      simp_rw [norm_mul, mul_pow, hnorm_c, ← Finset.mul_sum]
      have hw : vecNormSq w = 1 := by rw [vecNormSq_unitary_mulVec hU_H, cleanStateVec_normSq]
      have hGx : vecNormSq ((G ^ bitVal x) *ᵥ w) = 1 := by
        rw [vecNormSq_unitary_mulVec (Submonoid.pow_mem _ hG _), hw]
      change ((2 ^ m : ℕ) : ℝ)⁻¹ * vecNormSq ((G ^ bitVal x) *ᵥ w) = _
      rw [hGx, mul_one]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpos : ((2 ^ m : ℕ) : ℝ) ≠ 0 := by positivity
    exact mul_inv_cancel₀ hpos⟩

private def qpeQubitProj (m : ℕ) (α : Type) [DecidableEq α] (y : Fin (2 ^ m)) :
    HermitianMat (QubitVec m × α) ℂ :=
  ⟨Matrix.diagonal (fun p : QubitVec m × α => if finTwoPowEquiv m p.1 = y then (1 : ℂ) else 0), by
    rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
    ext a b
    rw [Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab; rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]; split_ifs <;> simp
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm hab)),
        ite_eq_right_of_eq_false _ _ (eq_false hab), star_zero]⟩

private lemma qpeQubitProj_mat (m : ℕ) (α : Type) [DecidableEq α] (y : Fin (2 ^ m)) :
    (qpeQubitProj m α y).mat =
      Matrix.diagonal (fun p : QubitVec m × α => if finTwoPowEquiv m p.1 = y then (1 : ℂ) else 0) := rfl

/-- Computational-basis measurement POVM on the `m`-qubit phase register of
    `QubitVec m × (QubitVec a_H × QubitVec n)`, outputting `Fin (2 ^ m)` directly via `finTwoPowEquiv`. -/
def qpeQubitPhasePOVM (m : ℕ) (α : Type) [Fintype α] [DecidableEq α] :
    POVM (Fin (2 ^ m)) (QubitVec m × α) where
  mats y := qpeQubitProj m α y
  nonneg y := by
    rw [HermitianMat.zero_le_iff, qpeQubitProj_mat, Matrix.posSemidef_diagonal_iff]
    intro p; split_ifs <;> norm_num
  normalized := by
    apply HermitianMat.ext_iff.mpr
    rw [HermitianMat.mat_finset_sum]
    ext p q
    simp only [Matrix.sum_apply, qpeQubitProj_mat, Matrix.diagonal_apply]
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single (finTwoPowEquiv m p.1)]
      · simp
      · intro y _ hy; simp [Ne.symm hy]
      · simp
    · simp [hpq]

/-- **Concrete Compiled Single-Run Stage 1 QPE Distribution (`compiledSingleQpeDist`):**
    exact Born-rule measurement of `(evalCliffordTWord (compiledInvQFTWord sk m p_qft hp_qft) ⊗ I)`
    applied to `qpeCtrlGState U_H hU_H m ψ`. -/
def compiledSingleQpeDist (sk : SolovayKitaevSpec) {a_H n : ℕ}
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (m p_qft : ℕ) (hp_qft : 1 ≤ p_qft) (ψ : Ket (QubitVec n)) :
    ProbDistribution (Fin (2 ^ m)) :=
  let U_qft := evalCliffordTWord (compiledInvQFTWord sk m p_qft hp_qft) ⊗ₖ
    (1 : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
  have hU_qft : U_qft ∈ Matrix.unitaryGroup (QubitVec m × (QubitVec a_H × QubitVec n)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul]
    have h1 : evalCliffordTWord (compiledInvQFTWord sk m p_qft hp_qft) *
        (evalCliffordTWord (compiledInvQFTWord sk m p_qft hp_qft))ᴴ = 1 :=
      (Matrix.mem_unitaryGroup_iff).mp (evalCliffordTWord_mem_unitary _)
    rw [h1, Matrix.one_kronecker_one]
  (qpeQubitPhasePOVM m (QubitVec a_H × QubitVec n)).measure
    (WUP.WeakMeasurement.mstateConj U_qft hU_qft (MState.pure (qpeCtrlGState U_H hU_H m ψ)))

/-- **Concrete Compiled Stage 1 Calibration Distribution (`compiledQpeCalDist`):**
    `2 * k_med + 1` independent runs of `compiledSingleQpeDist`. -/
def compiledQpeCalDist (sk : SolovayKitaevSpec) {a_H n : ℕ}
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (m k_med p_qft : ℕ) (hp_qft : 1 ≤ p_qft) (ψ : Ket (QubitVec n)) :
    ProbDistribution (Fin (2 * k_med + 1) → Fin (2 ^ m)) :=
  probProdPi (fun _ : Fin (2 * k_med + 1) =>
    compiledSingleQpeDist sk U_H hU_H m p_qft hp_qft ψ)

/-- Product-distribution TV triangle inequality:
    `tvDist (probProdPi p) (probProdPi q) ≤ ∑ i, tvDist (p i) (q i)`. -/
theorem tvDist_probProdPi_le {k : ℕ} {α : Fin k → Type} [∀ i, Fintype (α i)]
    (p q : (i : Fin k) → ProbDistribution (α i)) :
    tvDist (probProdPi p) (probProdPi q) ≤ ∑ i : Fin k, tvDist (p i) (q i) := by
  induction k with
  | zero =>
      unfold tvDist
      have h : ∀ x : (i : Fin 0) → α i, (probProdPi p x : ℝ) = (probProdPi q x : ℝ) := fun x => by
        simp [probProdPi_apply]
      simp_rw [h, sub_self, abs_zero, Finset.sum_const_zero, mul_zero]
      simp
  | succ m ih =>
      let eSplit : ((i : Fin (m + 1)) → α i) ≃ α 0 × ((i : Fin m) → α i.succ) :=
        { toFun := fun f => (f 0, fun i => f i.succ)
          invFun := fun ⟨a, rest⟩ => Fin.cases a rest
          left_inv := fun f => by funext i; refine Fin.cases rfl (fun _ => rfl) i
          right_inv := fun ⟨a, rest⟩ => by apply Prod.ext <;> simp }
      let pRest : (i : Fin m) → ProbDistribution (α i.succ) := fun i => p i.succ
      let qRest : (i : Fin m) → ProbDistribution (α i.succ) := fun i => q i.succ
      have hterm : ∀ x : α 0 × ((i : Fin m) → α i.succ),
          |(probProdPi p (eSplit.symm x) : ℝ) - (probProdPi q (eSplit.symm x) : ℝ)| ≤
            |(p 0 x.1 : ℝ) - (q 0 x.1 : ℝ)| * (probProdPi pRest x.2 : ℝ) +
            (q 0 x.1 : ℝ) * |(probProdPi pRest x.2 : ℝ) - (probProdPi qRest x.2 : ℝ)| := by
        intro ⟨a, r⟩
        have hp_eq : (probProdPi p (eSplit.symm (a, r)) : ℝ) = (p 0 a : ℝ) * (probProdPi pRest r : ℝ) := by
          simp only [probProdPi_apply, Fin.prod_univ_succ]; rfl
        have hq_eq : (probProdPi q (eSplit.symm (a, r)) : ℝ) = (q 0 a : ℝ) * (probProdPi qRest r : ℝ) := by
          simp only [probProdPi_apply, Fin.prod_univ_succ]; rfl
        rw [hp_eq, hq_eq]
        have hrew : (p 0 a : ℝ) * (probProdPi pRest r : ℝ) - (q 0 a : ℝ) * (probProdPi qRest r : ℝ) =
            ((p 0 a : ℝ) - (q 0 a : ℝ)) * (probProdPi pRest r : ℝ) +
            (q 0 a : ℝ) * ((probProdPi pRest r : ℝ) - (probProdPi qRest r : ℝ)) := by ring
        rw [hrew]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (prob_nonneg (probProdPi pRest) r),
          abs_of_nonneg (prob_nonneg (q 0) a)]
      rw [Fin.sum_univ_succ]
      unfold tvDist
      rw [← Equiv.sum_comp eSplit.symm]
      calc (1 / 2 : ℝ) * ∑ x, |(probProdPi p (eSplit.symm x) : ℝ) - (probProdPi q (eSplit.symm x) : ℝ)|
          ≤ (1 / 2 : ℝ) * ∑ x, (|(p 0 x.1 : ℝ) - (q 0 x.1 : ℝ)| * (probProdPi pRest x.2 : ℝ) +
              (q 0 x.1 : ℝ) * |(probProdPi pRest x.2 : ℝ) - (probProdPi qRest x.2 : ℝ)|) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hterm x) (by norm_num)
        _ = (1 / 2 : ℝ) * ∑ a : α 0, |(p 0 a : ℝ) - (q 0 a : ℝ)| +
            (1 / 2 : ℝ) * ∑ r : (i : Fin m) → α i.succ, |(probProdPi pRest r : ℝ) - (probProdPi qRest r : ℝ)| := by
            rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
            have hs1 : ∑ a : α 0, ∑ r, |(p 0 a : ℝ) - (q 0 a : ℝ)| * (probProdPi pRest r : ℝ) =
                ∑ a : α 0, |(p 0 a : ℝ) - (q 0 a : ℝ)| := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [← Finset.mul_sum, (probProdPi pRest).normalized, mul_one]
            have hs2 : ∑ a : α 0, ∑ r, (q 0 a : ℝ) * |(probProdPi pRest r : ℝ) - (probProdPi qRest r : ℝ)| =
                ∑ r, |(probProdPi pRest r : ℝ) - (probProdPi qRest r : ℝ)| := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [← Finset.sum_mul, (q 0).normalized, one_mul]
            rw [hs1, hs2, mul_add]
        _ ≤ tvDist (p 0) (q 0) + ∑ i : Fin m, tvDist (p i.succ) (q i.succ) :=
            add_le_add le_rfl (ih pRest qRest)

private lemma ideal_qpe_measure_eq {a_H n : ℕ}
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (m : ℕ) (ψ : Ket (QubitVec n)) :
    let U_ideal := invQFTMat m ⊗ₖ
      (1 : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    have hU_ideal : U_ideal ∈ Matrix.unitaryGroup (QubitVec m × (QubitVec a_H × QubitVec n)) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul]
      have h1 : invQFTMat m * (invQFTMat m)ᴴ = 1 := by
        have h := (Matrix.mem_unitaryGroup_iff).mp (invQFTMat_unitary m)
        rwa [Matrix.star_eq_conjTranspose] at h
      rw [h1, Matrix.one_kronecker_one]
    let G := groverResidualOp U_H ψ
    let hG := groverResidualOp_unitary hU_H ψ
    let w := U_H *ᵥ cleanStateVec (a := QubitVec a_H) ψ
    have hw : vecNormSq w = 1 := by rw [vecNormSq_unitary_mulVec hU_H, cleanStateVec_normSq]
    (qpeQubitPhasePOVM m (QubitVec a_H × QubitVec n)).measure
      (WUP.WeakMeasurement.mstateConj U_ideal hU_ideal (MState.pure (qpeCtrlGState U_H hU_H m ψ))) =
    (qpePhasePOVM (2 ^ m) (QubitVec a_H × QubitVec n)).measure
      (MState.pure (qpeState G hG w hw (2 ^ m) (Nat.pos_of_ne_zero (by positivity)))) := by
  intro U_ideal hU_ideal G hG w hw
  -- Compute the action of `U_ideal` on `(qpeCtrlGState U_H hU_H m ψ).vec`.
  have hvec : ∀ (x : QubitVec m) (z : QubitVec a_H × QubitVec n),
      (U_ideal *ᵥ (qpeCtrlGState U_H hU_H m ψ).vec) (x, z) =
      (qpeState G hG w hw (2 ^ m) (Nat.pos_of_ne_zero (by positivity))).vec (finTwoPowEquiv m x, z) := by
    intro x z
    change ∑ p : QubitVec m × (QubitVec a_H × QubitVec n),
        (invQFTMat m x p.1 * (if z = p.2 then (1 : ℂ) else 0)) *
          (qpeCtrlGState U_H hU_H m ψ).vec p = _
    rw [Fintype.sum_prod_type]
    have hinner : ∀ x' : QubitVec m,
        (∑ z' : QubitVec a_H × QubitVec n,
          (invQFTMat m x x' * if z = z' then (1 : ℂ) else 0) *
            (qpeCtrlGState U_H hU_H m ψ).vec (x', z')) =
        invQFTMat m x x' * (qpeCtrlGState U_H hU_H m ψ).vec (x', z) := fun x' => by
      rw [Finset.sum_eq_single z]
      · simp
      · intro z' _ hz'; simp [Ne.symm hz']
      · simp
    simp_rw [hinner]
    unfold invQFTMat qpeCtrlGState qpeState
    dsimp only [finTwoPowEquiv, Equiv.coe_fn_mk]
    have hsqrt2 : (((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) = ((((2 ^ m : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    rw [← Equiv.sum_comp (finTwoPowEquiv m), Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ => ?_
    dsimp only [finTwoPowEquiv, Equiv.coe_fn_mk]
    have h2m : ((2 ^ m : ℕ) : ℝ) = (2 ^ m : ℝ) := by push_cast; rfl
    rw [h2m] at hsqrt2 ⊢
    calc (((Real.sqrt (2 ^ m : ℝ))⁻¹ : ℝ) : ℂ) *
          Complex.exp ((-(2 * Real.pi * (bitVal x' : ℝ) * (bitVal x : ℝ) / (2 ^ m : ℝ)) : ℝ) * Complex.I) *
          ((((Real.sqrt (2 ^ m : ℝ))⁻¹ : ℝ) : ℂ) * ((G ^ bitVal x') *ᵥ w) z)
        = ((((Real.sqrt (2 ^ m : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ m : ℝ))⁻¹ : ℝ) : ℂ)) *
            (Complex.exp ((-(2 * Real.pi * (bitVal x' : ℝ) * (bitVal x : ℝ) / (2 ^ m : ℝ)) : ℝ) * Complex.I) *
              ((G ^ bitVal x') *ᵥ w) z) := by ring
      _ = (((2 ^ m : ℝ)⁻¹ : ℝ) : ℂ) *
            (Complex.exp ((-(2 * Real.pi * (bitVal x' : ℝ) * (bitVal x : ℝ) / (2 ^ m : ℝ)) : ℝ) * Complex.I) *
              ((G ^ bitVal x') *ᵥ w) z) := by rw [hsqrt2]
  ext y
  change (⟪(qpeQubitPhasePOVM m (QubitVec a_H × QubitVec n)).mats y,
      (WUP.WeakMeasurement.mstateConj U_ideal hU_ideal (MState.pure (qpeCtrlGState U_H hU_H m ψ))).M⟫ : ℝ) =
    ⟪(qpePhasePOVM (2 ^ m) (QubitVec a_H × QubitVec n)).mats y,
      (MState.pure (qpeState G hG w hw (2 ^ m) (Nat.pos_of_ne_zero (by positivity)))).M⟫
  rw [HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex,
    RCLike.re_to_complex]
  congr 1
  -- Both traces equal `∑ z, ‖(qpeState ...).vec (y, z)‖^2`.
  have hL : ((qpeQubitPhasePOVM m (QubitVec a_H × QubitVec n)).mats y).mat *
      (WUP.WeakMeasurement.mstateConj U_ideal hU_ideal (MState.pure (qpeCtrlGState U_H hU_H m ψ))).m =
      Matrix.of fun p q =>
        (if finTwoPowEquiv m p.1 = y then (1 : ℂ) else 0) *
          ((U_ideal *ᵥ (qpeCtrlGState U_H hU_H m ψ).vec) p *
            star ((U_ideal *ᵥ (qpeCtrlGState U_H hU_H m ψ).vec) q)) := by
    ext p q
    simp only [Matrix.mul_apply, qpeQubitPhasePOVM, qpeQubitProj_mat, Matrix.of_apply]
    rw [Finset.sum_eq_single p]
    · simp only [Matrix.diagonal_apply, ↓reduceIte]; congr 1
      change (U_ideal * (MState.pure (qpeCtrlGState U_H hU_H m ψ)).m * U_idealᴴ) p q = _
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, MState.pure_apply, Matrix.mulVec,
        dotProduct, Finset.sum_mul, Finset.mul_sum, star_sum, star_mul', Complex.star_def]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      change U_ideal p s * ((qpeCtrlGState U_H hU_H m ψ).vec s *
          (starRingEnd ℂ) ((qpeCtrlGState U_H hU_H m ψ).vec r)) * (starRingEnd ℂ) (U_ideal q r) =
        U_ideal p s * (qpeCtrlGState U_H hU_H m ψ).vec s *
          ((starRingEnd ℂ) (U_ideal q r) * (starRingEnd ℂ) ((qpeCtrlGState U_H hU_H m ψ).vec r))
      ring
    · intro r _ hr
      simp [Ne.symm hr]
    · simp
  have htrL : (((qpeQubitPhasePOVM m (QubitVec a_H × QubitVec n)).mats y).mat *
      (WUP.WeakMeasurement.mstateConj U_ideal hU_ideal (MState.pure (qpeCtrlGState U_H hU_H m ψ))).m).trace =
      ∑ z : QubitVec a_H × QubitVec n,
        (qpeState G hG w hw (2 ^ m) (Nat.pos_of_ne_zero (by positivity))).vec (y, z) *
        star ((qpeState G hG w hw (2 ^ m) (Nat.pos_of_ne_zero (by positivity))).vec (y, z)) := by
    rw [hL, Matrix.trace, Fintype.sum_prod_type]
    simp only [Matrix.diag_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single ((finTwoPowEquiv m).symm y)]
    · refine Finset.sum_congr rfl fun z _ => ?_
      rw [Equiv.apply_symm_apply]
      simp only [↓reduceIte, one_mul, hvec, Equiv.apply_symm_apply]
    · intro x _ hx
      have hne : finTwoPowEquiv m x ≠ y := fun h => hx (by rw [← h, Equiv.symm_apply_apply])
      refine Finset.sum_eq_zero fun z _ => by simp [hne]
    · simp
  have htrR : (((qpePhasePOVM (2 ^ m) (QubitVec a_H × QubitVec n)).mats y).mat *
      (MState.pure (qpeState G hG w hw (2 ^ m) (Nat.pos_of_ne_zero (by positivity)))).m).trace =
      ∑ z : QubitVec a_H × QubitVec n,
        (qpeState G hG w hw (2 ^ m) (Nat.pos_of_ne_zero (by positivity))).vec (y, z) *
        star ((qpeState G hG w hw (2 ^ m) (Nat.pos_of_ne_zero (by positivity))).vec (y, z)) := by
    rw [Matrix.trace, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single y]
    · refine Finset.sum_congr rfl fun z _ => ?_
      simp only [Matrix.diag_apply, Matrix.mul_apply, MState.pure_apply]
      rw [Finset.sum_eq_single (y, z)]
      · have h1 : ((qpePhasePOVM (2 ^ m) (QubitVec a_H × QubitVec n)).mats y).mat (y, z) (y, z) = 1 := by
          change (if (y, z).1 = y ∧ (y, z).1 = y ∧ (y, z).2 = (y, z).2 then (1 : ℂ) else 0) = 1
          simp
        rw [h1, one_mul]; rfl
      · intro r _ hr
        have h0 : ((qpePhasePOVM (2 ^ m) (QubitVec a_H × QubitVec n)).mats y).mat (y, z) r = 0 := by
          change (if (y, z).1 = y ∧ r.1 = y ∧ (y, z).2 = r.2 then (1 : ℂ) else 0) = 0
          split_ifs with h
          · exact absurd (Prod.ext h.2.1 h.2.2.symm) hr
          · rfl
        rw [h0, zero_mul]
      · simp
    · intro y' _ hy'
      refine Finset.sum_eq_zero fun z _ => ?_
      simp only [Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun r _ => ?_
      have h0 : ((qpePhasePOVM (2 ^ m) (QubitVec a_H × QubitVec n)).mats y).mat (y', z) r = 0 := by
        change (if (y', z).1 = y ∧ r.1 = y ∧ (y', z).2 = r.2 then (1 : ℂ) else 0) = 0
        simp [hy']
      rw [h0, zero_mul]
    · simp
  rw [MState.mat_M, MState.mat_M, htrL, htrR]

/-- Operator norm bound for `A ⊗ₖ 1`: `‖A ⊗ₖ 1‖ ≤ ‖A‖`. -/
lemma kronecker_one_l2_opNorm_le {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (A : Matrix α α ℂ) :
    ‖A ⊗ₖ (1 : Matrix β β ℂ)‖ ≤ ‖A‖ := by
  change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A ⊗ₖ (1 : Matrix β β ℂ))‖ ≤
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  have hmul : ∀ (a : α) (b : β),
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (A ⊗ₖ (1 : Matrix β β ℂ)) v).ofLp (a, b) =
        (Matrix.toEuclideanCLM (𝕜 := ℂ) A (WithLp.toLp 2 (fun a' => v.ofLp (a', b)))).ofLp a := by
    intro a b
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'; simp [Ne.symm hb']
    · simp
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A ⊗ₖ (1 : Matrix β β ℂ)) v‖ ^ 2 ≤
      (‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
      Finset.sum_comm, Fintype.sum_prod_type]
    have hslice : ∀ b : β,
        ∑ a : α, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (A ⊗ₖ (1 : Matrix β β ℂ)) v).ofLp (a, b)‖ ^ 2 ≤
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ^ 2 * ∑ a : α, ‖v.ofLp (a, b)‖ ^ 2 := by
      intro b
      simp_rw [hmul]
      let vb : EuclideanSpace ℂ α := WithLp.toLp 2 (fun a' => v.ofLp (a', b))
      have h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A vb‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ * ‖vb‖ :=
        ContinuousLinearMap.le_opNorm _ _
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq] at h2
      exact h2
    calc ∑ b : β, ∑ a : α, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (A ⊗ₖ (1 : Matrix β β ℂ)) v).ofLp (a, b)‖ ^ 2
        ≤ ∑ b : β, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ^ 2 * ∑ a : α, ‖v.ofLp (a, b)‖ ^ 2 :=
          Finset.sum_le_sum fun b _ => hslice b
      _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ^ 2 * ∑ b : β, ∑ a : α, ‖v.ofLp (a, b)‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ^ 2 * ∑ a : α, ∑ b : β, ‖v.ofLp (a, b)‖ ^ 2 := by
          rw [Finset.sum_comm]
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (A ⊗ₖ (1 : Matrix β β ℂ)) v),
    mul_nonneg (norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) A)) (norm_nonneg v)]

/-- **Uniform Compiled Stage 1 TV Bound (`tvDist_compiledQpeCalDist_le`):**
    For EVERY pure trial state `ψ : Ket (QubitVec n)`, the actual Born-rule distribution of the
    Solovay-Kitaev compiled Stage 1 QPE calibration `compiledQpeCalDist` lies within TV distance
    `(2 * k_med + 1) * m^2 * 2^(-p_qft)` of the ideal Stage 1 calibration `qpeCalDist`! -/
theorem tvDist_compiledQpeCalDist_le (sk : SolovayKitaevSpec) {a_H n : ℕ}
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (m k_med p_qft : ℕ) (hp_qft : 1 ≤ p_qft) (ψ : Ket (QubitVec n)) :
    tvDist (compiledQpeCalDist sk U_H hU_H m k_med p_qft hp_qft ψ)
           (qpeCalDist U_H hU_H m k_med ψ) ≤
      (((2 * k_med + 1) * m ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_qft : ℝ)) := by
  have hsingle :
      tvDist (compiledSingleQpeDist sk U_H hU_H m p_qft hp_qft ψ)
        ((qpePhasePOVM (2 ^ m) (QubitVec a_H × QubitVec n)).measure
          (MState.pure (qpeState (groverResidualOp U_H ψ) (groverResidualOp_unitary hU_H ψ)
            (U_H *ᵥ cleanStateVec (a := QubitVec a_H) ψ)
            (by rw [vecNormSq_unitary_mulVec hU_H, cleanStateVec_normSq])
            (2 ^ m) (Nat.pos_of_ne_zero (by positivity))))) ≤
      (m ^ 2 : ℝ) * (2 : ℝ) ^ (-(p_qft : ℝ)) := by
    rw [← ideal_qpe_measure_eq U_H hU_H m ψ]
    obtain ⟨_, φ, herr⟩ := compiledInvQFTWord_spec sk m p_qft hp_qft
    let U_c := evalCliffordTWord (compiledInvQFTWord sk m p_qft hp_qft) ⊗ₖ
      (1 : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    let U_i := invQFTMat m ⊗ₖ
      (1 : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    have hUc : U_c ∈ Matrix.unitaryGroup (QubitVec m × (QubitVec a_H × QubitVec n)) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      have h1 : evalCliffordTWord (compiledInvQFTWord sk m p_qft hp_qft) *
          (evalCliffordTWord (compiledInvQFTWord sk m p_qft hp_qft))ᴴ = 1 := by
        have h := (Matrix.mem_unitaryGroup_iff).mp (evalCliffordTWord_mem_unitary (compiledInvQFTWord sk m p_qft hp_qft))
        rwa [Matrix.star_eq_conjTranspose] at h
      rw [h1, Matrix.one_kronecker_one]
    have hUi : U_i ∈ Matrix.unitaryGroup (QubitVec m × (QubitVec a_H × QubitVec n)) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      have h1 : invQFTMat m * (invQFTMat m)ᴴ = 1 := by
        have h := (Matrix.mem_unitaryGroup_iff).mp (invQFTMat_unitary m)
        rwa [Matrix.star_eq_conjTranspose] at h
      rw [h1, Matrix.one_kronecker_one]
    have htv := WUP.GeneralTomography.povm_tvDist_le_opNorm_up_to_phase
      (qpeQubitPhasePOVM m (QubitVec a_H × QubitVec n)) hUc hUi φ
      (MState.pure (qpeCtrlGState U_H hU_H m ψ))
    have hdiff : Complex.exp (Complex.I * (φ : ℂ)) • U_c - U_i =
        (Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord (compiledInvQFTWord sk m p_qft hp_qft) -
          invQFTMat m) ⊗ₖ (1 : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ) := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [U_c, U_i, Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
        smul_eq_mul]
      ring
    refine htv.trans ?_
    rw [hdiff]
    exact (kronecker_one_l2_opNorm_le _).trans herr
  unfold compiledQpeCalDist qpeCalDist
  refine (tvDist_probProdPi_le _ _).trans ?_
  calc ∑ _i : Fin (2 * k_med + 1), tvDist (compiledSingleQpeDist sk U_H hU_H m p_qft hp_qft ψ) _
      ≤ ∑ _i : Fin (2 * k_med + 1), ((m ^ 2 : ℝ) * (2 : ℝ) ^ (-(p_qft : ℝ))) :=
        Finset.sum_le_sum fun _ _ => hsingle
    _ = (((2 * k_med + 1) * m ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_qft : ℝ)) := by
        simp [Finset.sum_const, Finset.card_univ]; ring

end CompiledStage1QPE

/-! ## Section 5: Concrete Compiled Stage 2 Suffix-State Prep & Adaptive Protocol TV Bound -/

section CompiledStage2StatePrep

/-- Concrete `p_bits`-bit dyadic-rounded cumulative-probability sampler for any finite
    suffix distribution `p_suf : ProbDistribution ι` (`app_extensions.tex:255–260`). -/
def compiledSuffixDist {ι : Type} [Fintype ι] [DecidableEq ι]
    (p_suf : ProbDistribution ι) (p_bits : ℕ) : ProbDistribution ι :=
  let e := Fintype.equivFin ι
  ProbDistribution.congr e.symm (WUP.GeneralTomography.roundCumProbDist (ProbDistribution.congr e p_suf) p_bits)

theorem tvDist_compiledSuffixDist_le {ι : Type} [Fintype ι] [DecidableEq ι]
    (p_suf : ProbDistribution ι) (p_bits : ℕ) :
    tvDist (compiledSuffixDist p_suf p_bits) p_suf ≤
      (Fintype.card ι : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)) := by
  let e := Fintype.equivFin ι
  have heq : p_suf = ProbDistribution.congr e.symm (ProbDistribution.congr e p_suf) := by
    ext x
    change (p_suf x : ℝ) = (p_suf (e.symm (e x)) : ℝ)
    rw [Equiv.symm_apply_apply]
  have htv : tvDist (compiledSuffixDist p_suf p_bits) p_suf =
      tvDist (WUP.GeneralTomography.roundCumProbDist (ProbDistribution.congr e p_suf) p_bits)
             (ProbDistribution.congr e p_suf) := by
    have h2 : tvDist (ProbDistribution.congr e.symm (WUP.GeneralTomography.roundCumProbDist (ProbDistribution.congr e p_suf) p_bits))
        (ProbDistribution.congr e.symm (ProbDistribution.congr e p_suf)) =
        tvDist (WUP.GeneralTomography.roundCumProbDist (ProbDistribution.congr e p_suf) p_bits)
               (ProbDistribution.congr e p_suf) :=
      WUP.GeneralTomography.tvDist_congr e.symm _ _
    rw [← h2, ← heq]; rfl
  rw [htv]
  exact WUP.GeneralTomography.roundCumProbDist_tvDist_le (ProbDistribution.congr e p_suf) p_bits

/-- Concrete compiled Stage 2 amplified-suffix state using the `p_bits`-bit dyadic-rounded
    suffix sampler `compiledSuffixDist p_suf p_bits`. -/
def compiledAmpSuffixState {a_H n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (p_suf : ProbDistribution ι) (p_bits : ℕ)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (r : ℕ) (ψ : Ket (QubitVec n)) : MState (QubitVec (n + 1)) :=
  ampSuffixState U_H hU_H (compiledSuffixDist p_suf p_bits) V_suf hV_suf r ψ

private lemma liftFlagState_mixMState {n : ℕ} {ι : Type} [Fintype ι]
    (p : ProbDistribution ι) (f : ι → MState (Qubit × QubitVec n)) :
    liftFlagState (mixMState p f) = mixMState p (fun s => liftFlagState (f s)) := by
  apply MState.ext_m
  ext x y
  dsimp only [liftFlagState]
  rw [MState.relabel_m, Matrix.submatrix_apply]
  simp only [mixMState, MState.m, HermitianMat.mat_finset_sum, HermitianMat.mat_smul,
    Matrix.sum_apply, Matrix.smul_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1

private lemma mixMState_npow_m {d ι : Type} [Fintype d] [DecidableEq d] [Fintype ι]
    (p : ProbDistribution ι) (f : ι → MState d) (k : ℕ) :
    ((mixMState p f) ⊗ᴹ^ k).m =
      ∑ s : Fin k → ι, ((probProdPi (fun _ : Fin k => p) s : ℝ) : ℂ) •
        (MState.piProd (fun j => f (s j))).m := by
  ext x y
  rw [show ((mixMState p f) ⊗ᴹ^ k).m x y = ∏ j : Fin k, (mixMState p f).m (x j) (y j) from rfl]
  simp only [mixMState, MState.m, HermitianMat.mat_finset_sum, HermitianMat.mat_smul,
    Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.prod_mul_distrib]
  have hp : ∏ j : Fin k, ((p (s j) : ℝ) : ℂ) = ((probProdPi (fun _ : Fin k => p) s : ℝ) : ℂ) := by
    simp only [probProdPi_apply, Complex.ofReal_prod]
  rw [hp]
  rfl

private lemma povm_measure_mixMState_npow_apply {d Y ι : Type} [Fintype d] [DecidableEq d]
    [Fintype Y] [Fintype ι] {k : ℕ}
    (Λ : POVM Y (Fin k → d)) (p : ProbDistribution ι) (f : ι → MState d) (y : Y) :
    ((Λ.measure ((mixMState p f) ⊗ᴹ^ k)) y : ℝ) =
      ∑ s : Fin k → ι, (probProdPi (fun _ : Fin k => p) s : ℝ) *
        ((Λ.measure (MState.piProd (fun j => f (s j)))) y : ℝ) := by
  change (⟪Λ.mats y, ((mixMState p f) ⊗ᴹ^ k).M⟫ : ℝ) =
    ∑ s : Fin k → ι, (probProdPi (fun _ : Fin k => p) s : ℝ) *
      (⟪Λ.mats y, (MState.piProd (fun j => f (s j))).M⟫ : ℝ)
  simp only [HermitianMat.inner_eq_re_trace, RCLike.re_to_complex, MState.mat_M]
  rw [mixMState_npow_m, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

/-- **Per-batch POVM TV perturbation under mixture-weight rounding:**
    `tvDist (Λ.measure ((mixMState p₁ f) ⊗ᴹ^ k)) (Λ.measure ((mixMState p₂ f) ⊗ᴹ^ k)) ≤ k * tvDist p₁ p₂`. -/
theorem povm_measure_mixMState_npow_tvDist_le {d Y ι : Type} [Fintype d] [DecidableEq d]
    [Fintype Y] [Fintype ι] {k : ℕ}
    (Λ : POVM Y (Fin k → d)) (p₁ p₂ : ProbDistribution ι) (f : ι → MState d) :
    tvDist (Λ.measure ((mixMState p₁ f) ⊗ᴹ^ k)) (Λ.measure ((mixMState p₂ f) ⊗ᴹ^ k)) ≤
      (k : ℝ) * tvDist p₁ p₂ := by
  let q₁ := probProdPi (fun _ : Fin k => p₁)
  let q₂ := probProdPi (fun _ : Fin k => p₂)
  have htv_q : tvDist (Λ.measure ((mixMState p₁ f) ⊗ᴹ^ k)) (Λ.measure ((mixMState p₂ f) ⊗ᴹ^ k)) ≤
      tvDist q₁ q₂ := by
    unfold tvDist
    have hpt : ∀ y : Y,
        |((Λ.measure ((mixMState p₁ f) ⊗ᴹ^ k)) y : ℝ) - ((Λ.measure ((mixMState p₂ f) ⊗ᴹ^ k)) y : ℝ)| ≤
          ∑ s : Fin k → ι, |(q₁ s : ℝ) - (q₂ s : ℝ)| * ((Λ.measure (MState.piProd (fun j => f (s j)))) y : ℝ) := by
      intro y
      rw [povm_measure_mixMState_npow_apply, povm_measure_mixMState_npow_apply, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun s _ => ?_
      rw [← sub_mul, abs_mul, abs_of_nonneg (prob_nonneg _ y)]
    calc (1 / 2 : ℝ) * ∑ y : Y,
          |((Λ.measure ((mixMState p₁ f) ⊗ᴹ^ k)) y : ℝ) - ((Λ.measure ((mixMState p₂ f) ⊗ᴹ^ k)) y : ℝ)|
        ≤ (1 / 2 : ℝ) * ∑ y : Y, ∑ s : Fin k → ι,
            |(q₁ s : ℝ) - (q₂ s : ℝ)| * ((Λ.measure (MState.piProd (fun j => f (s j)))) y : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hpt y) (by norm_num)
      _ = (1 / 2 : ℝ) * ∑ s : Fin k → ι, |(q₁ s : ℝ) - (q₂ s : ℝ)| := by
          rw [Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← Finset.mul_sum, (Λ.measure _).normalized, mul_one]
  refine htv_q.trans ?_
  refine (tvDist_probProdPi_le _ _).trans_eq ?_
  simp [Finset.sum_const, Finset.card_univ]

/-- **Two-stage sigma-bind TV chain rule (`probBindSigma_tvDist_le`):**
    `tvDist (probBindSigma p₁ K₁) (probBindSigma p₂ K₂) ≤ tvDist p₁ p₂ + E_{x ~ p₂}[tvDist (K₁ x) (K₂ x)]`. -/
theorem probBindSigma_tvDist_le {α : Type} [Fintype α] {β : α → Type} [∀ a, Fintype (β a)]
    (p₁ p₂ : ProbDistribution α) (K₁ K₂ : (a : α) → ProbDistribution (β a)) :
    tvDist (probBindSigma p₁ K₁) (probBindSigma p₂ K₂) ≤
      tvDist p₁ p₂ + probExpect p₂ (fun a => tvDist (K₁ a) (K₂ a)) := by
  unfold tvDist probExpect
  rw [Fintype.sum_sigma]
  have hpt : ∀ (a : α) (b : β a),
      |(probBindSigma p₁ K₁ ⟨a, b⟩ : ℝ) - (probBindSigma p₂ K₂ ⟨a, b⟩ : ℝ)| ≤
        |(p₁ a : ℝ) - (p₂ a : ℝ)| * (K₁ a b : ℝ) +
        (p₂ a : ℝ) * |(K₁ a b : ℝ) - (K₂ a b : ℝ)| := by
    intro a b
    change |(p₁ a : ℝ) * (K₁ a b : ℝ) - (p₂ a : ℝ) * (K₂ a b : ℝ)| ≤ _
    have hrew : (p₁ a : ℝ) * (K₁ a b : ℝ) - (p₂ a : ℝ) * (K₂ a b : ℝ) =
        ((p₁ a : ℝ) - (p₂ a : ℝ)) * (K₁ a b : ℝ) +
        (p₂ a : ℝ) * ((K₁ a b : ℝ) - (K₂ a b : ℝ)) := by ring
    rw [hrew]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (prob_nonneg (K₁ a) b), abs_of_nonneg (prob_nonneg p₂ a)]
  calc (1 / 2 : ℝ) * ∑ a : α, ∑ b : β a,
        |(probBindSigma p₁ K₁ ⟨a, b⟩ : ℝ) - (probBindSigma p₂ K₂ ⟨a, b⟩ : ℝ)|
      ≤ (1 / 2 : ℝ) * ∑ a : α, ∑ b : β a,
          (|(p₁ a : ℝ) - (p₂ a : ℝ)| * (K₁ a b : ℝ) +
            (p₂ a : ℝ) * |(K₁ a b : ℝ) - (K₂ a b : ℝ)|) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpt a b) (by norm_num)
    _ = (1 / 2 : ℝ) * ∑ a : α, |(p₁ a : ℝ) - (p₂ a : ℝ)| +
        ∑ a : α, (p₂ a : ℝ) * ((1 / 2 : ℝ) * ∑ b : β a, |(K₁ a b : ℝ) - (K₂ a b : ℝ)|) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, (K₁ _).normalized, mul_one]
        rw [mul_add]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring

/-- **Adaptive Protocol Mixture-State TV Perturbation (`protocol_transcriptLaw_mixMState_tvDist_le`):**
    For ANY `AdaptiveBatchProtocol` `P` whose transcripts all consume at most `N_max` copies,
    replacing the mixture weights `p₁` by `p₂` distorts the full transcript distribution by at most
    `N_max * tvDist p₁ p₂` in total variation! -/
theorem protocol_transcriptLaw_mixMState_tvDist_le {d Out ι : Type}
    [Fintype d] [DecidableEq d] [Fintype ι] {B : ℕ}
    (P : AdaptiveBatchProtocol d Out B) (p₁ p₂ : ProbDistribution ι) (f : ι → MState d) :
    ∀ {N_max : ℕ}, (∀ τ : P.Transcript, AdaptiveBatchProtocol.transcriptCopies τ ≤ N_max) →
      tvDist (P.transcriptLaw (AdaptiveBatchProtocol.iidSupply (mixMState p₁ f)))
             (P.transcriptLaw (AdaptiveBatchProtocol.iidSupply (mixMState p₂ f))) ≤
        (N_max : ℝ) * tvDist p₁ p₂ := by
  induction P with
  | halt out =>
      intro N_max _
      have h0 : tvDist (ProbDistribution.constant PUnit.unit) (ProbDistribution.constant PUnit.unit) = 0 := by
        unfold tvDist; simp
      change tvDist (ProbDistribution.constant PUnit.unit) (ProbDistribution.constant PUnit.unit) ≤ _
      rw [h0]
      exact mul_nonneg (Nat.cast_nonneg N_max) (tvDist_nonneg p₁ p₂)
  | step k hk m hm Λ next ih =>
      intro N_max hcap
      have hstep_eq : ∀ s : AdaptiveBatchProtocol.BatchSupply d B,
          (AdaptiveBatchProtocol.step k hk m hm Λ next).transcriptLaw s =
            probBindSigma (Λ.measure (s k hk)) (fun y => (next y).transcriptLaw s) := by
        intro s; ext ⟨y, t⟩; rfl
      rw [hstep_eq, hstep_eq]
      have hk_le : k ≤ N_max := by
        obtain ⟨t₀⟩ := protocol_transcript_nonempty (next ⟨0, hm⟩)
        have h := hcap ⟨⟨0, hm⟩, t₀⟩
        change k + AdaptiveBatchProtocol.transcriptCopies t₀ ≤ N_max at h
        omega
      have hcap_next : ∀ y : Fin m, ∀ t : (next y).Transcript,
          AdaptiveBatchProtocol.transcriptCopies t ≤ N_max - k := by
        intro y t
        have h := hcap ⟨y, t⟩
        change k + AdaptiveBatchProtocol.transcriptCopies t ≤ N_max at h
        omega
      refine (probBindSigma_tvDist_le _ _ _ _).trans ?_
      have h1 : tvDist (Λ.measure ((mixMState p₁ f) ⊗ᴹ^ k)) (Λ.measure ((mixMState p₂ f) ⊗ᴹ^ k)) ≤
          (k : ℝ) * tvDist p₁ p₂ := povm_measure_mixMState_npow_tvDist_le Λ p₁ p₂ f
      have h2 : probExpect (Λ.measure ((mixMState p₂ f) ⊗ᴹ^ k)) (fun y =>
            tvDist ((next y).transcriptLaw (AdaptiveBatchProtocol.iidSupply (mixMState p₁ f)))
                   ((next y).transcriptLaw (AdaptiveBatchProtocol.iidSupply (mixMState p₂ f)))) ≤
          ((N_max - k : ℕ) : ℝ) * tvDist p₁ p₂ := by
        refine (probExpect_mono _ fun y => ih y (hcap_next y)).trans_eq ?_
        exact probExpect_const _ _
      calc tvDist (Λ.measure ((mixMState p₁ f) ⊗ᴹ^ k)) (Λ.measure ((mixMState p₂ f) ⊗ᴹ^ k)) +
            probExpect _ _
          ≤ (k : ℝ) * tvDist p₁ p₂ + ((N_max - k : ℕ) : ℝ) * tvDist p₁ p₂ := add_le_add h1 h2
        _ = (N_max : ℝ) * tvDist p₁ p₂ := by
            rw [← add_mul, ← Nat.cast_add, Nat.add_sub_of_le hk_le]

/-- **Uniform Compiled Stage 2 Suffix-State TV Bound (`compiledAmpSuffixState_protocol_tvDist_le`):**
    For EVERY `AdaptiveBatchProtocol` `P` with worst-case copy cap `N_max` and EVERY pure state `ψ`,
    running `P` on the finite-precision compiled suffix state `compiledAmpSuffixState` distorts the
    transcript law by at most `N_max * |ι| * 2^(-p_bits)` in total variation! -/
theorem compiledAmpSuffixState_protocol_tvDist_le {a_H n B N_max : ℕ} {Out ι : Type}
    [Fintype ι] [DecidableEq ι]
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (p_suf : ProbDistribution ι) (p_bits : ℕ)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (r : ℕ) (ψ : Ket (QubitVec n))
    (P : AdaptiveBatchProtocol (QubitVec (n + 1)) Out B)
    (hcap : ∀ τ : P.Transcript, AdaptiveBatchProtocol.transcriptCopies τ ≤ N_max) :
    tvDist (P.transcriptLaw (AdaptiveBatchProtocol.iidSupply
              (compiledAmpSuffixState U_H hU_H p_suf p_bits V_suf hV_suf r ψ)))
           (P.transcriptLaw (AdaptiveBatchProtocol.iidSupply
              (ampSuffixState U_H hU_H p_suf V_suf hV_suf r ψ))) ≤
      (N_max : ℝ) * (Fintype.card ι : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)) := by
  unfold compiledAmpSuffixState ampSuffixState
  rw [liftFlagState_mixMState, liftFlagState_mixMState]
  refine (protocol_transcriptLaw_mixMState_tvDist_le P _ _ _ hcap).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (tvDist_compiledSuffixDist_le p_suf p_bits) (Nat.cast_nonneg N_max)

end CompiledStage2StatePrep

end WUP.ADAPTGradients
