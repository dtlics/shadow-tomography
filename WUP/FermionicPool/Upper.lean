import WUP.FermionicPool.UpperSelection

/-!
# Fermionic Pool Upper Bounds & Spin-Parity Qubit Pool Bounds (WUP.FermionicPool.Upper)

Imports WUP.FermionicPool.UpperSelection (transitively re-exporting UpperFullList and
UpperCore for Appendix K.1–K.4) and formalizes Appendix J.4 (app_qubits.tex):
1. qubit_pool_local_shadows_ub: O(L^2 paperLog(n/δ)) single copies via random local X/Y bases
2. qubit_pool_unrestricted_lb: Ω(L^2 paperLog(n/δ)) even for unrestricted batch size B and selection
3. qubit_pool_complete_group_ub & qubit_pool_complete_group_lb: Θ(n L^2 paperLog(n/δ)) under
   complete-commuting-group restriction (symmetry + stopped χ² = ((1 + 4α²)^t - 1) / r)
-/

noncomputable section

namespace WUP.FermionicPool

open BigOperators Finset Matrix WUP.Foundations
open scoped ComplexOrder Kronecker RealInnerProductSpace

/-! ## Section 6: Spin-Parity Qubit Pool Bounds (`app_qubits.tex`, Appendix J.4) -/

section QubitPoolBounds

private lemma probEvent_congr_iff {α : Type*} [Fintype α] (p : ProbDistribution α)
    {E F : α → Prop} [DecidablePred E] [DecidablePred F] (h : ∀ x, E x ↔ F x) :
    probEvent p E = probEvent p F := by
  unfold probEvent
  congr 1
  ext x
  simp [h]

/-! ### 6.1 Product Single-Qubit Matrices, Pauli Objectives & Local Shadows UB -/

/-- Tensor product of `n` single-qubit `2 × 2` matrices on `QubitVec n`. -/
def prodSingleQubitMat {n : ℕ} (M : Fin n → Matrix Qubit Qubit ℂ) :
    Matrix (QubitVec n) (QubitVec n) ℂ :=
  fun x y => ∏ q : Fin n, M q (x q) (y q)

lemma prodSingleQubitMat_mul {n : ℕ} (M N : Fin n → Matrix Qubit Qubit ℂ) :
    prodSingleQubitMat M * prodSingleQubitMat N = prodSingleQubitMat (fun q => M q * N q) := by
  ext x y
  simp only [Matrix.mul_apply, prodSingleQubitMat]
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun q b => M q (x q) b * N q b (y q))).symm

lemma prodSingleQubitMat_conjTranspose {n : ℕ} (M : Fin n → Matrix Qubit Qubit ℂ) :
    (prodSingleQubitMat M)ᴴ = prodSingleQubitMat (fun q => (M q)ᴴ) := by
  ext x y
  simp [prodSingleQubitMat, Matrix.conjTranspose_apply]

lemma prodSingleQubitMat_one (n : ℕ) :
    prodSingleQubitMat (fun _ : Fin n => (1 : Matrix Qubit Qubit ℂ)) = 1 := by
  ext x y
  simp only [prodSingleQubitMat, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ q : Fin n, x q ≠ y q := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    rcases hex with ⟨q, hq⟩
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq])

lemma prodSingleQubitMat_diagonal {n : ℕ} (d : Fin n → Qubit → ℂ) :
    prodSingleQubitMat (fun q => Matrix.diagonal (d q)) =
      Matrix.diagonal (fun x : QubitVec n => ∏ q : Fin n, d q (x q)) := by
  ext x y
  simp only [prodSingleQubitMat, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ q : Fin n, x q ≠ y q := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    rcases hex with ⟨q, hq⟩
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq])

lemma prodSingleQubitMat_mem_unitary {n : ℕ} (U : Fin n → Matrix Qubit Qubit ℂ)
    (hU : ∀ q : Fin n, U q ∈ Matrix.unitaryGroup Qubit ℂ) :
    prodSingleQubitMat U ∈ Matrix.unitaryGroup (QubitVec n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change (prodSingleQubitMat U)ᴴ * prodSingleQubitMat U = 1
  rw [prodSingleQubitMat_conjTranspose, prodSingleQubitMat_mul]
  have h1 : (fun q => (U q)ᴴ * U q) = (fun _ => (1 : Matrix Qubit Qubit ℂ)) := by
    funext q; exact (Matrix.mem_unitaryGroup_iff').mp (hU q)
  rw [h1, prodSingleQubitMat_one]

lemma pauliMat_eq_prodSingleQubitMat {n : ℕ} (P : PauliString n) :
    pauliMat P = prodSingleQubitMat (fun q => pauli1Mat (P q)) := by
  ext x y; exact pauliMat_apply P x y

lemma matListProd_singleQubit {n : ℕ} (A : Fin n → Matrix Qubit Qubit ℂ) :
    ∀ l : List (Fin n), l.Nodup →
      matListProd (l.map fun r => prodSingleQubitMat (fun q => if q = r then A r else 1)) =
        prodSingleQubitMat (fun q => if q ∈ l then A q else 1)
  | [], _ => by simp [matListProd, prodSingleQubitMat_one]
  | r :: rs, hnd => by
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, matListProd, matListProd_singleQubit A rs hnd.2,
        prodSingleQubitMat_mul]
      congr 1; funext q
      by_cases hqr : q = r
      · subst hqr; simp [hnd.1]
      · simp [hqr]

/-- Support of a Pauli string `P`: sites where `P q ≠ I`. -/
def pauliSupport {n : ℕ} (P : PauliString n) : Finset (Fin n) :=
  Finset.univ.filter (fun q => P q ≠ .I)

/-- Single-qubit Pauli string placing `p` at site `q` and `I` elsewhere. -/
def singleQubitPauli {n : ℕ} (q : Fin n) (p : Pauli1) : PauliString n :=
  fun r => if r = q then p else .I

/-- Single-qubit `X`/`Y` Pauli string at site `q` (`isY = false` → `X`, `true` → `Y`). -/
def singleQubitXY {n : ℕ} (q : Fin n) (isY : Bool) : PauliString n :=
  singleQubitPauli q (if isY then .Y else .X)

lemma pauliMat_singleQubitPauli {n : ℕ} (q : Fin n) (p : Pauli1) :
    pauliMat (singleQubitPauli q p) = prodSingleQubitMat (fun r => if r = q then pauli1Mat p else 1) := by
  rw [pauliMat_eq_prodSingleQubitMat]
  congr 1; funext r; unfold singleQubitPauli
  split_ifs <;> simp [pauli1Mat]

lemma singleQubitXY_comm {n : ℕ} (b : Fin n → Bool) (r s : Fin n) :
    pauliMat (singleQubitXY r (b r)) * pauliMat (singleQubitXY s (b s)) =
      pauliMat (singleQubitXY s (b s)) * pauliMat (singleQubitXY r (b r)) := by
  by_cases hrs : r = s
  · subst hrs; rfl
  · have hsymp : pauliSymplectic (singleQubitXY r (b r)) (singleQubitXY s (b s)) = 0 := by
      unfold pauliSymplectic
      refine Finset.sum_eq_zero fun q _ => ?_
      unfold singleQubitXY singleQubitPauli
      by_cases hqr : q = r
      · subst hqr; simp [hrs, pauli1Symplectic, pauli1X, pauli1Z]
      · simp [hqr, pauli1Symplectic, pauli1X, pauli1Z]
    have h := pauliMat_comm_or_anticomm (singleQubitXY r (b r)) (singleQubitXY s (b s))
    rw [hsymp] at h; simpa using h

lemma pauliMat_anticomm_of_symp_one {n : ℕ} (P Q : PauliString n)
    (hanti : pauliSymplectic P Q = 1) :
    pauliMat P * pauliMat Q = -(pauliMat Q * pauliMat P) := by
  have h := pauliMat_comm_or_anticomm P Q
  rw [hanti, ZMod.val_one] at h
  simpa using h

/-- General Pauli-sum Hamiltonian `H = ∑ a, c_a P_a` on `n` qubits (`app_qubits.tex`). -/
structure PauliObjective (n : ℕ) where
  ι : Type
  instFintype : Fintype ι
  instDecidableEq : DecidableEq ι
  coeff : ι → ℝ
  pauli : ι → PauliString n

attribute [instance] PauliObjective.instFintype PauliObjective.instDecidableEq

namespace PauliObjective

variable {n : ℕ}

/-- L1 norm `λ_H = ∑_a |c_a|`. -/
def lambdaH (H : PauliObjective n) : ℝ :=
  ∑ a : H.ι, |H.coeff a|

lemma lambdaH_nonneg (H : PauliObjective n) : 0 ≤ H.lambdaH :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Hermitian Hamiltonian matrix `H = ∑_a c_a P_a`. -/
def mat (H : PauliObjective n) : HermitianMat (QubitVec n) ℂ :=
  ∑ a : H.ι, H.coeff a • pauliHerm (H.pauli a)

/-- Exact gradient `g_H(ρ, Q) = (i/2) Tr(ρ [Q, H])` for a Pauli generator `Q`. -/
def grad (H : PauliObjective n) (ρ : MState (QubitVec n)) (Q : PauliString n) : ℝ :=
  gradVal H.mat ρ (pauliHerm Q)

lemma grad_eq_sum (H : PauliObjective n) (ρ : MState (QubitVec n)) (Q : PauliString n) :
    H.grad ρ Q = ∑ a : H.ι, H.coeff a * gradVal (pauliHerm (H.pauli a)) ρ (pauliHerm Q) := by
  unfold grad gradVal mat
  have hmat : (∑ a : H.ι, H.coeff a • pauliHerm (H.pauli a)).mat =
      ∑ a : H.ι, (H.coeff a : ℂ) • pauliMat (H.pauli a) := by
    simp [HermitianMat.mat_finset_sum]
  rw [hmat, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.smul_sum, Matrix.trace_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, Matrix.mul_smul, smul_smul,
    mul_comm (Complex.I / 2 : ℂ) (H.coeff a : ℂ), ← smul_smul, Matrix.trace_smul]
  simp

/-- Probability distribution `|c_a| / λ_H` over Hamiltonian Pauli terms. -/
def termDist (H : PauliObjective n) (hlam : 0 < H.lambdaH) : ProbDistribution H.ι :=
  ProbDistribution.mk' (fun a => |H.coeff a| / H.lambdaH)
    (fun a => div_nonneg (abs_nonneg _) hlam.le)
    (by rw [← Finset.sum_div]; exact div_self hlam.ne')

lemma nonempty_of_lambdaH_pos (H : PauliObjective n) (hlam : 0 < H.lambdaH) : Nonempty H.ι := by
  by_contra h
  rw [not_nonempty_iff] at h
  have : H.lambdaH = 0 := by unfold lambdaH; simp
  linarith

end PauliObjective

/-- Spin-parity-preserving qubit pool word (`app_qubits.tex:3–8`, `[Anastasiou23]`):
    entries in `{I, X, Y}`, even number of sites of each spin class, and either weight 2
    (`XY`/`YX`) or weight 4 (`YXXX`/`XYYY` up to permutation). -/
def IsQubitPoolWord {n : ℕ} (spin : Fin n → Bool) (Q : PauliString n) : Prop :=
  (∀ q : Fin n, Q q = .I ∨ Q q = .X ∨ Q q = .Y) ∧
  Even ((pauliSupport Q).filter (fun q => spin q = true)).card ∧
  Even ((pauliSupport Q).filter (fun q => spin q = false)).card ∧
  (((pauliSupport Q).card = 2 ∧
     (Finset.univ.filter (fun q => Q q = .X)).card = 1 ∧
     (Finset.univ.filter (fun q => Q q = .Y)).card = 1) ∨
   ((pauliSupport Q).card = 4 ∧
     (((Finset.univ.filter (fun q => Q q = .Y)).card = 1 ∧
       (Finset.univ.filter (fun q => Q q = .X)).card = 3) ∨
      ((Finset.univ.filter (fun q => Q q = .X)).card = 1 ∧
       (Finset.univ.filter (fun q => Q q = .Y)).card = 3))))

instance {n : ℕ} (spin : Fin n → Bool) : DecidablePred (IsQubitPoolWord spin) := fun Q => by
  unfold IsQubitPoolWord; infer_instance

/-- Finite set of all spin-parity-preserving qubit pool Pauli words on `n` qubits. -/
def qubitPoolSet {n : ℕ} (spin : Fin n → Bool) : Finset (PauliString n) :=
  Finset.univ.filter (IsQubitPoolWord spin)

lemma card_qubitPoolSet_le {n : ℕ} (hn : 1 ≤ n) (spin : Fin n → Bool) :
    (qubitPoolSet spin).card ≤ 32 * n ^ 4 := by
  classical
  let supps : Finset (Finset (Fin n)) :=
    Finset.univ.powersetCard 2 ∪ Finset.univ.powersetCard 4
  have hmap : ∀ Q ∈ qubitPoolSet spin, pauliSupport Q ∈ supps := by
    intro Q hQ
    rcases (Finset.mem_filter.mp hQ).2.2.2.2 with ⟨h2, _, _⟩ | ⟨h4, _⟩
    · exact Finset.mem_union_left _ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h4⟩)
  have hfib : ∀ S ∈ supps, ((qubitPoolSet spin).filter (fun Q => pauliSupport Q = S)).card ≤ 16 := by
    intro S hS
    have hScard : S.card ≤ 4 := by
      rcases Finset.mem_union.mp hS with h2 | h4
      · rw [(Finset.mem_powersetCard.mp h2).2]; omega
      · rw [(Finset.mem_powersetCard.mp h4).2]
    have hinj : ((qubitPoolSet spin).filter (fun Q => pauliSupport Q = S)).card ≤
        (Finset.univ : Finset (S → Bool)).card := by
      refine Finset.card_le_card_of_injOn (fun Q q => decide (Q q.1 = .Y))
        (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
      intro Q₁ h1 Q₂ h2 heq
      have h1' := Finset.mem_coe.mp h1
      have h2' := Finset.mem_coe.mp h2
      have hQ1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1').1).2.1
      have hQ2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2').1).2.1
      have hS1 : pauliSupport Q₁ = S := (Finset.mem_filter.mp h1').2
      have hS2 : pauliSupport Q₂ = S := (Finset.mem_filter.mp h2').2
      funext q
      by_cases hqS : q ∈ S
      · have hq1m : q ∈ pauliSupport Q₁ := by rwa [hS1]
        have hq2m : q ∈ pauliSupport Q₂ := by rwa [hS2]
        have hq1 : Q₁ q ≠ .I := (Finset.mem_filter.mp hq1m).2
        have hq2 : Q₂ q ≠ .I := (Finset.mem_filter.mp hq2m).2
        have hdec : decide (Q₁ q = .Y) = decide (Q₂ q = .Y) := congrFun heq ⟨q, hqS⟩
        rcases hQ1 q with h | h | h
        · exact False.elim (hq1 h)
        · rcases hQ2 q with h' | h' | h'
          · exact False.elim (hq2 h')
          · rw [h, h']
          · rw [h, h'] at hdec; simp at hdec
        · rcases hQ2 q with h' | h' | h'
          · exact False.elim (hq2 h')
          · rw [h, h'] at hdec; simp at hdec
          · rw [h, h']
      · have hq1 : Q₁ q = .I := by
          by_contra hne; exact hqS (hS1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        have hq2 : Q₂ q = .I := by
          by_contra hne; exact hqS (hS2 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        rw [hq1, hq2]
    calc ((qubitPoolSet spin).filter (fun Q => pauliSupport Q = S)).card
        ≤ Fintype.card (S → Bool) := hinj
      _ = 2 ^ S.card := by simp
      _ ≤ 2 ^ 4 := Nat.pow_le_pow_right (by omega) hScard
      _ = 16 := by norm_num
  have hsupps : supps.card ≤ 2 * n ^ 4 := by
    have h1 : (Finset.univ.powersetCard 2 : Finset (Finset (Fin n))).card ≤ n ^ 2 := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      calc n.choose 2 ≤ n.descFactorial 2 := by
            have := Nat.descFactorial_eq_factorial_mul_choose n 2
            have : 1 ≤ Nat.factorial 2 := by decide
            nlinarith
        _ ≤ n ^ 2 := Nat.descFactorial_le_pow n 2
    have h2 : (Finset.univ.powersetCard 4 : Finset (Finset (Fin n))).card ≤ n ^ 4 := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      calc n.choose 4 ≤ n.descFactorial 4 := by
            have := Nat.descFactorial_eq_factorial_mul_choose n 4
            have : 1 ≤ Nat.factorial 4 := by decide
            nlinarith
        _ ≤ n ^ 4 := Nat.descFactorial_le_pow n 4
    have hn24 : n ^ 2 ≤ n ^ 4 := by
      have : 1 ≤ n ^ 2 := by nlinarith
      nlinarith
    exact (Finset.card_union_le _ _).trans (by omega)
  calc (qubitPoolSet spin).card
      = ∑ S ∈ supps, ((qubitPoolSet spin).filter (fun Q => pauliSupport Q = S)).card :=
        Finset.card_eq_sum_card_fiberwise hmap
    _ ≤ ∑ _S ∈ supps, 16 := Finset.sum_le_sum hfib
    _ = supps.card * 16 := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (2 * n ^ 4) * 16 := Nat.mul_le_mul_right 16 hsupps
    _ = 32 * n ^ 4 := by ring

/-- Uniform distribution over local `X`/`Y` basis choices `b : Fin n → Bool`. -/
def uniformBasisDist (n : ℕ) : ProbDistribution (Fin n → Bool) :=
  probProdPi (fun _ : Fin n => fairBoolDist)

/-- Local basis `b : Fin n → Bool` (`false` = `X`, `true` = `Y`) matches Pauli word `Q`
    whenever every site `q ∈ pauliSupport Q` has `Q q = (if b q then Y else X)`. -/
def basisMatches {n : ℕ} (b : Fin n → Bool) (Q : PauliString n) : Prop :=
  ∀ q ∈ pauliSupport Q, Q q = (if b q then .Y else .X)

instance {n : ℕ} (b : Fin n → Bool) (Q : PauliString n) : Decidable (basisMatches b Q) := by
  unfold basisMatches; infer_instance

lemma uniformBasis_matches_prob {n : ℕ} (Q : PauliString n)
    (hXY : ∀ q : Fin n, Q q = .I ∨ Q q = .X ∨ Q q = .Y) :
    probEvent (uniformBasisDist n) (fun b => basisMatches b Q) =
      (1 / 2 : ℝ) ^ (pauliSupport Q).card := by
  classical
  have hiff : ∀ b : Fin n → Bool,
      basisMatches b Q ↔ ∀ q : Fin n, q ∈ pauliSupport Q → b q = decide (Q q = .Y) := by
    intro b; constructor
    · intro hm q hq
      have := hm q hq
      cases hbq : b q <;> simp [hbq] at this <;> simp [this]
    · intro h q hq
      have hne : Q q ≠ .I := (Finset.mem_filter.mp hq).2
      have hb := h q hq
      rcases hXY q with h0 | hX | hY
      · exact False.elim (hne h0)
      · rw [hX] at hb ⊢; simp at hb; simp [hb]
      · rw [hY] at hb ⊢; simp at hb; simp [hb]
  rw [probEvent_eq_expect]
  unfold probExpect uniformBasisDist
  have hind : ∀ b : Fin n → Bool,
      (if basisMatches b Q then (1 : ℝ) else 0) =
      ∏ q : Fin n, if q ∈ pauliSupport Q then (if b q = decide (Q q = .Y) then (1 : ℝ) else 0) else 1 := by
    intro b
    by_cases hm : basisMatches b Q
    · simp only [hm, ↓reduceIte]
      symm; refine Finset.prod_eq_one fun q _ => ?_
      split_ifs with hq hdec
      · rfl
      · exact False.elim (hdec ((hiff b).mp hm q hq))
      · rfl
    · simp only [hm, ↓reduceIte]
      have hex : ∃ q ∈ pauliSupport Q, b q ≠ decide (Q q = .Y) := by
        by_contra hall; push Not at hall; exact hm ((hiff b).mpr hall)
      rcases hex with ⟨q, hq, hne⟩
      symm; exact Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq, hne])
  simp_rw [hind, probProdPi_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun q (x : Bool) => (fairBoolDist x : ℝ) *
    if q ∈ pauliSupport Q then (if x = decide (Q q = .Y) then (1 : ℝ) else 0) else 1)]
  have hsite : ∀ q : Fin n,
      (∑ x : Bool, (fairBoolDist x : ℝ) *
        if q ∈ pauliSupport Q then (if x = decide (Q q = .Y) then (1 : ℝ) else 0) else 1) =
      if q ∈ pauliSupport Q then (1 / 2 : ℝ) else 1 := by
    intro q
    have ht : (fairBoolDist true : ℝ) = 1 / 2 := rfl
    have hf : (fairBoolDist false : ℝ) = 1 / 2 := rfl
    split_ifs with hq
    · cases decide (Q q = .Y) <;> simp [ht, hf]
    · simp [ht, hf]; norm_num
  simp_rw [hsite]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  congr 1; congr 1; ext q; simp

/-- Commuting local `X`/`Y` single-qubit measurement POVM in basis `b : Fin n → Bool`. -/
def localXYPOVM {n : ℕ} (b : Fin n → Bool) : POVM (Fin n → Bool) (QubitVec n) :=
  commutingInvolutionPOVM (fun q => pauliHerm (singleQubitXY q (b q)))
    (fun q => show (pauliHerm (singleQubitXY q (b q))).mat * (pauliHerm (singleQubitXY q (b q))).mat = 1 by
      simp [pauliHerm_mat])
    (fun r s => show (pauliHerm (singleQubitXY r (b r))).mat * (pauliHerm (singleQubitXY s (b s))).mat =
        (pauliHerm (singleQubitXY s (b s))).mat * (pauliHerm (singleQubitXY r (b r))).mat by
      simp only [pauliHerm_mat]; exact singleQubitXY_comm b r s)

lemma localXYPOVM_exp_of_matches {n : ℕ} (b : Fin n → Bool) (Q : PauliString n)
    (hm : basisMatches b Q) (ρ : MState (QubitVec n)) :
    probExpect ((localXYPOVM b).measure ρ)
      (fun σ => ∏ q ∈ pauliSupport Q, if σ q then (1 : ℝ) else -1) =
      ρ.exp_val (pauliHerm Q) := by
  unfold localXYPOVM
  rw [commutingInvolutionPOVM_exp_prod]
  have hmat : matListProd ((List.finRange n).map
      fun r => if r ∈ pauliSupport Q then (pauliHerm (singleQubitXY r (b r))).mat else 1) =
      pauliMat Q := by
    have hfun : ((List.finRange n).map
        fun r => if r ∈ pauliSupport Q then (pauliHerm (singleQubitXY r (b r))).mat else 1) =
        ((List.finRange n).map fun r => prodSingleQubitMat
          (fun q => if q = r then (if r ∈ pauliSupport Q then pauli1Mat (if b r then .Y else .X) else 1) else 1)) := by
      refine List.map_congr_left fun r _ => ?_
      by_cases hr : r ∈ pauliSupport Q
      · simp only [hr, ↓reduceIte, pauliHerm_mat, singleQubitXY, pauliMat_singleQubitPauli]
      · simp only [hr, ↓reduceIte, ite_self, prodSingleQubitMat_one]
    rw [hfun, matListProd_singleQubit _ (List.finRange n) (List.nodup_finRange n),
      pauliMat_eq_prodSingleQubitMat]
    congr 1; funext q
    simp only [List.mem_finRange, ↓reduceIte]
    by_cases hq : q ∈ pauliSupport Q
    · simp only [hq, ↓reduceIte, hm q hq]
    · have hI : Q q = .I := by
        by_contra hne; exact hq (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      simp [hq, hI, pauli1Mat]
  rw [hmat]; rfl

/-- Single-copy local-shadows randomized POVM (`app_qubits.tex:22–26`):
    draws local `X`/`Y` basis `b`, Hamiltonian term `a ~ termDist`, shift sign `sSign ~ fairBoolDist`,
    applies the reversed shift `R_{P_a, ±sgn(c_a)}`, and measures all `n` qubits in basis `b`. -/
def localShadowsPOVM {n : ℕ} (H : PauliObjective n) (hlam : 0 < H.lambdaH) :
    POVM (Fin (Fintype.card (((Fin n → Bool) × (H.ι × Bool)) × (Fin n → Bool))))
      (Fin 1 → QubitVec n) :=
  randomizedSinglePOVM
    (probBind (uniformBasisDist n) fun _ => probBind (H.termDist hlam) fun _ => fairBoolDist)
    (fun cfg => ⟨reversedShiftUnitary (pauliHerm (H.pauli cfg.2.1))
      (if cfg.2.2 then FermionicObjective.coeffSign (H.coeff cfg.2.1)
       else -FermionicObjective.coeffSign (H.coeff cfg.2.1)), unitaryEvol_unitary _ _⟩)
    (fun cfg => localXYPOVM cfg.1)

/-- Single-copy local-shadows estimation protocol (`B = 1`, `N` fresh copies) outputting
    estimates for every `Q : PauliString n`. -/
def localShadowsProtocol {n : ℕ} (H : PauliObjective n) (hlam : 0 < H.lambdaH) (N : ℕ) :
    AdaptiveBatchProtocol (QubitVec n) (PauliString n → ℝ) 1 :=
  let m := Fintype.card (((Fin n → Bool) × (H.ι × Bool)) × (Fin n → Bool))
  let hm : 0 < m := by
    have : Nonempty H.ι := H.nonempty_of_lambdaH_pos hlam
    exact Fintype.card_pos
  let eOut : Fin m ≃ ((Fin n → Bool) × (H.ι × Bool)) × (Fin n → Bool) := (Fintype.equivFin _).symm
  protocolMap
    (fun outcomes Q =>
      let hits := Finset.univ.filter (fun t : Fin N => basisMatches (eOut (outcomes t)).1.1 Q)
      if hits.card = 0 then 0
      else H.lambdaH * (hits.card : ℝ)⁻¹ *
        ∑ t ∈ hits, (if (eOut (outcomes t)).1.2.2 then (1 : ℝ) else -1) *
          (∏ q ∈ pauliSupport Q, if (eOut (outcomes t)).2 q then (1 : ℝ) else -1))
    (protocolSeqSteps (B := 1) 1 le_rfl (T := N)
      (fun _ => m) (fun _ => hm) (fun _ => localShadowsPOVM H hlam))

/-- **Local-shadows single-copy upper bound for the spin-parity qubit pool (`app_qubits.tex:16–29`):**
    For any `n ≥ 2`, any spin assignment `spin`, any Pauli Hamiltonian `H` with `λ_H > 0`,
    `L = λ_H / ε ≥ 1`, `0 < δ < 1`, there is a single-copy (`B = 1`) local-shadows protocol
    using `N ≤ 2600 * L^2 * paperLog(n / δ)` copies that estimates ALL gradients `H.grad ρ Q`
    across the spin-parity qubit pool simultaneously to additive error `≤ ε / 2` with probability
    at least `1 - δ` (and hence also achieves `ε`-optimal gate selection when the pool is nonempty). -/
theorem qubit_pool_local_shadows_ub {n : ℕ} (hn : 2 ≤ n) (spin : Fin n → Bool)
    (H : PauliObjective n) (hlam : 0 < H.lambdaH)
    {ε δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let L := H.lambdaH / ε
    ∃ (N : ℕ) (P : AdaptiveBatchProtocol (QubitVec n) (PauliString n → ℝ) 1),
      (N : ℝ) ≤ 2600 * L ^ 2 * paperLog ((n : ℝ) / δ) ∧
      (∀ t : AdaptiveBatchProtocol.Transcript P, AdaptiveBatchProtocol.transcriptCopies t ≤ N) ∧
      (∀ ρ : MState (QubitVec n),
        probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ∀ Q ∈ qubitPoolSet spin,
            |(AdaptiveBatchProtocol.transcriptOut t) Q - H.grad ρ Q| ≤ ε / 2) ≥ 1 - δ) ∧
      ((qubitPoolSet spin).Nonempty →
        ∃ P_sel : AdaptiveBatchProtocol (QubitVec n) (PauliString n) 1,
          (∀ t : AdaptiveBatchProtocol.Transcript P_sel, AdaptiveBatchProtocol.transcriptCopies t ≤ N) ∧
          ∀ ρ : MState (QubitVec n),
            probEvent (AdaptiveBatchProtocol.transcriptLaw P_sel (AdaptiveBatchProtocol.iidSupply ρ))
              (fun t => AdaptiveBatchProtocol.transcriptOut t ∈ qubitPoolSet spin ∧
                ∀ Q ∈ qubitPoolSet spin,
                  |H.grad ρ Q| ≤ |H.grad ρ (AdaptiveBatchProtocol.transcriptOut t)| + ε) ≥ 1 - δ) := by
  classical
  intro L
  have hLpos : 0 < L := div_pos hlam hε
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpl_ge : 1 ≤ paperLog ((n : ℝ) / δ) := paperLog_ge_one _
  let N : ℕ := Nat.ceil (2500 * L ^ 2 * paperLog ((n : ℝ) / δ))
  have hN_ge : 2500 * L ^ 2 * paperLog ((n : ℝ) / δ) ≤ (N : ℝ) := Nat.le_ceil _
  have hN_le : (N : ℝ) ≤ 2600 * L ^ 2 * paperLog ((n : ℝ) / δ) := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ 2500 * L ^ 2 * paperLog ((n : ℝ) / δ) from
      mul_nonneg (by positivity) (paperLog_pos _).le)
    have h1 : (1 : ℝ) ≤ L ^ 2 * paperLog ((n : ℝ) / δ) := by
      have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
      nlinarith
    linarith
  let P := localShadowsProtocol H hlam N
  have hcap : ∀ t : AdaptiveBatchProtocol.Transcript P, AdaptiveBatchProtocol.transcriptCopies t ≤ N := by
    intro t
    exact (transcriptCopies_map_le _ _ (N := N * 1)
      (fun t' => transcriptCopies_seqSteps_le (B := 1) 1 le_rfl (T := N) _ _ _ t') t).trans (by omega)
  have hfull : ∀ ρ : MState (QubitVec n),
      probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => ∀ Q ∈ qubitPoolSet spin,
          |(AdaptiveBatchProtocol.transcriptOut t) Q - H.grad ρ Q| ≤ ε / 2) ≥ 1 - δ := by
    intro ρ
    rw [ge_iff_le]
    have hcompl : 1 - probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => ∀ Q ∈ qubitPoolSet spin,
          |(AdaptiveBatchProtocol.transcriptOut t) Q - H.grad ρ Q| ≤ ε / 2) =
        probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ∃ Q ∈ qubitPoolSet spin,
            ε / 2 < |(AdaptiveBatchProtocol.transcriptOut t) Q - H.grad ρ Q|) := by
      rw [← probEvent_compl]
      refine probEvent_congr_iff _ fun t => ?_
      simp only [not_forall, not_le]
      exact exists_congr fun Q => ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩
    suffices hbad : probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => ∃ Q ∈ qubitPoolSet spin,
          ε / 2 < |(AdaptiveBatchProtocol.transcriptOut t) Q - H.grad ρ Q|) ≤ δ by linarith
    refine (probEvent_biUnion_le _ (qubitPoolSet spin) _).trans ?_
    have hperQ : ∀ Q ∈ qubitPoolSet spin,
        probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ε / 2 < |(AdaptiveBatchProtocol.transcriptOut t) Q - H.grad ρ Q|) ≤
          δ / (32 * (n : ℝ) ^ 4) := by
      intro Q hQ
      have hQspec := (Finset.mem_filter.mp hQ).2
      have hQxy : ∀ q : Fin n, Q q = .I ∨ Q q = .X ∨ Q q = .Y := hQspec.1
      have hQcard_le4 : (pauliSupport Q).card ≤ 4 := by
        rcases hQspec.2.2.2 with ⟨h2, _, _⟩ | ⟨h4, _⟩ <;> omega
      let m := Fintype.card (((Fin n → Bool) × (H.ι × Bool)) × (Fin n → Bool))
      let eOut : Fin m ≃ ((Fin n → Bool) × (H.ι × Bool)) × (Fin n → Bool) := (Fintype.equivFin _).symm
      let fEst : (Fin N → Fin m) → (PauliString n → ℝ) := fun outcomes Q' =>
        let hits := Finset.univ.filter (fun t : Fin N => basisMatches (eOut (outcomes t)).1.1 Q')
        if hits.card = 0 then 0
        else H.lambdaH * (hits.card : ℝ)⁻¹ *
          ∑ t ∈ hits, (if (eOut (outcomes t)).1.2.2 then (1 : ℝ) else -1) *
            (∏ q ∈ pauliSupport Q', if (eOut (outcomes t)).2 q then (1 : ℝ) else -1)
      have hm : 0 < m := by
        have : Nonempty H.ι := H.nonempty_of_lambdaH_pos hlam
        exact Fintype.card_pos
      have hmap_ev : probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ))
            (fun t => ε / 2 < |(AdaptiveBatchProtocol.transcriptOut t) Q - H.grad ρ Q|) =
          probEvent (probProdPi (fun _ : Fin N => (localShadowsPOVM H hlam).measure (ρ ⊗ᴹ^ 1)))
            (fun outcomes => ε / 2 < |fEst outcomes Q - H.grad ρ Q|) := by
        have h1 := probEvent_protocolMap fEst
          (protocolSeqSteps (B := 1) 1 le_rfl (T := N)
            (fun _ => m) (fun _ => hm) (fun _ => localShadowsPOVM H hlam))
          (AdaptiveBatchProtocol.iidSupply ρ)
          (fun est : PauliString n → ℝ => ε / 2 < |est Q - H.grad ρ Q|)
        have h2 := probEvent_protocolSeqSteps (B := 1) 1 le_rfl (AdaptiveBatchProtocol.iidSupply ρ) (T := N)
          (fun _ => m) (fun _ => hm) (fun _ => localShadowsPOVM H hlam)
          (fun outcomes : Fin N → Fin m => ε / 2 < |fEst outcomes Q - H.grad ρ Q|)
        exact (probEvent_congr_iff _ (fun _ => Iff.rfl)).trans (h1.trans ((probEvent_congr_iff _ (fun _ => Iff.rfl)).trans h2))
      rw [hmap_ev]
      dsimp only [fEst]
      let stepCondDist (b : Fin n → Bool) : ProbDistribution ((H.ι × Bool) × (Fin n → Bool)) :=
        probBind (probBind (H.termDist hlam) fun _ => fairBoolDist)
          (fun ab => (localXYPOVM b).measure
            (reversedShiftState (pauliHerm (H.pauli ab.1))
              (if ab.2 then FermionicObjective.coeffSign (H.coeff ab.1)
               else -FermionicObjective.coeffSign (H.coeff ab.1)) ρ))
      -- Conditional expectation on a matching basis equals `H.grad ρ Q / H.lambdaH`
      have hcond_mean : ∀ b : Fin n → Bool, basisMatches b Q →
          probExpect (stepCondDist b)
            (fun r => (if r.1.2 then (1 : ℝ) else -1) *
              (∏ q ∈ pauliSupport Q, if r.2 q then (1 : ℝ) else -1)) =
            H.grad ρ Q / H.lambdaH := by
        intro b hbm
        dsimp only [stepCondDist]
        rw [probExpect_bind]
        have hinner : ∀ ab : H.ι × Bool,
            probExpect ((localXYPOVM b).measure
              (reversedShiftState (pauliHerm (H.pauli ab.1))
                (if ab.2 then FermionicObjective.coeffSign (H.coeff ab.1)
                 else -FermionicObjective.coeffSign (H.coeff ab.1)) ρ))
              (fun σ => (if ab.2 then (1 : ℝ) else -1) *
                (∏ q ∈ pauliSupport Q, if σ q then (1 : ℝ) else -1)) =
            (if ab.2 then (1 : ℝ) else -1) *
              (reversedShiftState (pauliHerm (H.pauli ab.1))
                (if ab.2 then FermionicObjective.coeffSign (H.coeff ab.1)
                 else -FermionicObjective.coeffSign (H.coeff ab.1)) ρ).exp_val (pauliHerm Q) := by
          intro ab
          rw [probExpect_smul, localXYPOVM_exp_of_matches b Q hbm]
        simp_rw [hinner]
        rw [probExpect_bind]
        have hfair : ∀ a : H.ι,
            probExpect fairBoolDist (fun s =>
              (if s then (1 : ℝ) else -1) *
                (reversedShiftState (pauliHerm (H.pauli a))
                  (if s then FermionicObjective.coeffSign (H.coeff a)
                   else -FermionicObjective.coeffSign (H.coeff a)) ρ).exp_val (pauliHerm Q)) =
            FermionicObjective.coeffSign (H.coeff a) *
              gradVal (pauliHerm (H.pauli a)) ρ (pauliHerm Q) := by
          intro a
          have ht : (fairBoolDist true : ℝ) = 1 / 2 := rfl
          have hf : (fairBoolDist false : ℝ) = 1 / 2 := rfl
          simp only [probExpect, Fintype.sum_bool, ht, hf, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul]
          have hca : (pauliHerm (H.pauli a)).mat * (pauliHerm Q).mat =
              (pauliHerm Q).mat * (pauliHerm (H.pauli a)).mat ∨
              (pauliHerm (H.pauli a)).mat * (pauliHerm Q).mat =
              -((pauliHerm Q).mat * (pauliHerm (H.pauli a)).mat) := by
            have h := pauliMat_comm_or_anticomm (H.pauli a) Q
            have hlt : (pauliSymplectic (H.pauli a) Q).val < 2 := ZMod.val_lt _
            interval_cases hv : (pauliSymplectic (H.pauli a) Q).val
            · left; simpa using h
            · right; simpa using h
          have hshift := gradVal_single_involution_shift (pauliHerm (H.pauli a)) (pauliHerm Q)
            (pauliMat_sq_one _) (FermionicObjective.coeffSign_cases (H.coeff a)) ρ hca
          linarith
        simp_rw [hfair]
        have hobj : ∀ a : H.ι, (H.termDist hlam a : ℝ) = |H.coeff a| / H.lambdaH := fun _ => rfl
        simp only [probExpect, hobj, H.grad_eq_sum]
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => ?_
        have habs := FermionicObjective.abs_mul_coeffSign (H.coeff a)
        calc |H.coeff a| / H.lambdaH * (FermionicObjective.coeffSign (H.coeff a) *
              gradVal (pauliHerm (H.pauli a)) ρ (pauliHerm Q))
            = (|H.coeff a| * FermionicObjective.coeffSign (H.coeff a)) *
              gradVal (pauliHerm (H.pauli a)) ρ (pauliHerm Q) / H.lambdaH := by ring
          _ = H.coeff a * gradVal (pauliHerm (H.pauli a)) ρ (pauliHerm Q) / H.lambdaH := by rw [habs]
      -- Re-index `probProdPi` via `eOut` to `(bs : Fin N → Fin n → Bool) × (rs : Fin N → ...)`
      let eProd : (Fin N → Fin m) ≃
          (Fin N → (Fin n → Bool)) × (Fin N → (H.ι × Bool) × (Fin n → Bool)) :=
        { toFun := fun x => (fun t => (eOut (x t)).1.1, fun t => ((eOut (x t)).1.2, (eOut (x t)).2))
          invFun := fun pr t => eOut.symm ((pr.1 t, (pr.2 t).1), (pr.2 t).2)
          left_inv := fun x => by funext t; simp
          right_inv := fun ⟨bs, rs⟩ => by ext t <;> simp }
      let pBasis : ProbDistribution (Fin N → (Fin n → Bool)) :=
        probProdPi (fun _ : Fin N => uniformBasisDist n)
      let pJointN : ProbDistribution ((Fin N → (Fin n → Bool)) ×
          (Fin N → (H.ι × Bool) × (Fin n → Bool))) :=
        probBind pBasis (fun bs => probProdPi (fun t : Fin N => stepCondDist (bs t)))
      have hlaw_eq : ∀ x : Fin N → Fin m,
          (probProdPi (fun _ : Fin N => (localShadowsPOVM H hlam).measure (ρ ⊗ᴹ^ 1)) x : ℝ) =
          (pJointN (eProd x) : ℝ) := by
        intro x
        have hpair : eProd x = ((eProd x).1, (eProd x).2) := rfl
        have hb : (pJointN (eProd x) : ℝ) =
            (pBasis (eProd x).1 : ℝ) * (probProdPi (fun t : Fin N => stepCondDist ((eProd x).1 t)) (eProd x).2 : ℝ) := by
          rw [hpair]; exact probBind_apply pBasis (fun bs => probProdPi fun t => stepCondDist (bs t)) _ _
        rw [hb, probProdPi_apply, probProdPi_apply, probProdPi_apply, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun t _ => ?_
        have hm1 := randomizedSinglePOVM_measure_eq
          (probBind (uniformBasisDist n) fun _ => probBind (H.termDist hlam) fun _ => fairBoolDist)
          (fun cfg => ⟨reversedShiftUnitary (pauliHerm (H.pauli cfg.2.1))
            (if cfg.2.2 then FermionicObjective.coeffSign (H.coeff cfg.2.1)
             else -FermionicObjective.coeffSign (H.coeff cfg.2.1)), unitaryEvol_unitary _ _⟩)
          (fun cfg => localXYPOVM cfg.1) ρ (x t)
        change ((localShadowsPOVM H hlam).measure (ρ ⊗ᴹ^ 1) (x t) : ℝ) = _
        rw [localShadowsPOVM, hm1]
        set z := eOut (x t)
        have hLHS : ((probBind (probBind (uniformBasisDist n) fun _ =>
            probBind (H.termDist hlam) fun _ => fairBoolDist)
            (fun a => (localXYPOVM a.1).measure
              (ρ.uConj ⟨reversedShiftUnitary (pauliHerm (H.pauli a.2.1))
                (if a.2.2 then FermionicObjective.coeffSign (H.coeff a.2.1)
                 else -FermionicObjective.coeffSign (H.coeff a.2.1)), unitaryEvol_unitary _ _⟩))) z : ℝ) =
            (uniformBasisDist n z.1.1 : ℝ) *
              ((probBind (H.termDist hlam) fun _ => fairBoolDist) z.1.2 : ℝ) *
              ((localXYPOVM z.1.1).measure
                (reversedShiftState (pauliHerm (H.pauli z.1.2.1))
                  (if z.1.2.2 then FermionicObjective.coeffSign (H.coeff z.1.2.1)
                   else -FermionicObjective.coeffSign (H.coeff z.1.2.1)) ρ) z.2 : ℝ) := by
          have h1 : (z : ((Fin n → Bool) × H.ι × Bool) × (Fin n → Bool)) = (z.1, z.2) := rfl
          have h2 : z.1 = (z.1.1, z.1.2) := rfl
          conv_lhs => rw [h1, probBind_apply, h2, probBind_apply]
          rfl
        have hRHS : (uniformBasisDist n ((eProd x).1 t) : ℝ) * (stepCondDist ((eProd x).1 t) ((eProd x).2 t) : ℝ) =
            (uniformBasisDist n z.1.1 : ℝ) *
              (((probBind (H.termDist hlam) fun _ => fairBoolDist) z.1.2 : ℝ) *
              ((localXYPOVM z.1.1).measure
                (reversedShiftState (pauliHerm (H.pauli z.1.2.1))
                  (if z.1.2.2 then FermionicObjective.coeffSign (H.coeff z.1.2.1)
                   else -FermionicObjective.coeffSign (H.coeff z.1.2.1)) ρ) z.2 : ℝ)) := by
          dsimp only [eProd, Equiv.coe_fn_mk, stepCondDist]
          change (uniformBasisDist n z.1.1 : ℝ) * ((probBind _ _) (z.1.2, z.2) : ℝ) = _
          rw [probBind_apply]
        rw [hLHS, hRHS]; ring
      have hev_eq : probEvent (probProdPi (fun _ : Fin N => (localShadowsPOVM H hlam).measure (ρ ⊗ᴹ^ 1)))
          (fun outcomes => ε / 2 <
            |(let hits := Finset.univ.filter (fun t : Fin N => basisMatches (eOut (outcomes t)).1.1 Q)
              if hits.card = 0 then 0
              else H.lambdaH * (hits.card : ℝ)⁻¹ *
                ∑ t ∈ hits, (if (eOut (outcomes t)).1.2.2 then (1 : ℝ) else -1) *
                  (∏ q ∈ pauliSupport Q, if (eOut (outcomes t)).2 q then (1 : ℝ) else -1)) -
              H.grad ρ Q|) =
          probExpect pBasis (fun bs =>
            let hits := Finset.univ.filter (fun t : Fin N => basisMatches (bs t) Q)
            probEvent (probProdPi (fun t : Fin N => stepCondDist (bs t)))
              (fun rs => ε / 2 <
                |(if hits.card = 0 then 0
                  else H.lambdaH * (hits.card : ℝ)⁻¹ *
                    ∑ t ∈ hits, (if (rs t).1.2 then (1 : ℝ) else -1) *
                      (∏ q ∈ pauliSupport Q, if (rs t).2 q then (1 : ℝ) else -1)) -
                  H.grad ρ Q|)) := by
        rw [probEvent_eq_expect]; unfold probExpect
        simp_rw [hlaw_eq]
        let gJoint : ((Fin N → (Fin n → Bool)) × (Fin N → (H.ι × Bool) × (Fin n → Bool))) → ℝ :=
          fun pr =>
            (pJointN pr : ℝ) *
              (if ε / 2 <
                |(let hits := Finset.univ.filter (fun t : Fin N => basisMatches (pr.1 t) Q)
                  if hits.card = 0 then 0
                  else H.lambdaH * (hits.card : ℝ)⁻¹ *
                    ∑ t ∈ hits, (if (pr.2 t).1.2 then (1 : ℝ) else -1) *
                      (∏ q ∈ pauliSupport Q, if (pr.2 t).2 q then (1 : ℝ) else -1)) -
                  H.grad ρ Q| then (1 : ℝ) else 0)
        have hcomp : (∑ x : Fin N → Fin m, gJoint (eProd x)) = ∑ pr, gJoint pr :=
          Equiv.sum_comp eProd gJoint
        change (∑ x : Fin N → Fin m, gJoint (eProd x)) = _
        rw [hcomp]
        change probExpect pJointN _ = _
        rw [probExpect_bind]
        refine congrArg _ (funext fun bs => ?_)
        rw [probEvent_eq_expect]
      change probEvent (probProdPi (fun _ : Fin N => (localShadowsPOVM H hlam).measure (ρ ⊗ᴹ^ 1))) _ ≤ _
      rw [hev_eq]
      -- Matching probability `pQ = (1/2)^|supp Q| ≥ 1/16`
      set pQ := probEvent (uniformBasisDist n) (fun b => basisMatches b Q)
      have hpQ_ge : (1 / 16 : ℝ) ≤ pQ := by
        rw [show pQ = (1 / 2 : ℝ) ^ (pauliSupport Q).card from uniformBasis_matches_prob Q hQxy]
        calc (1 / 16 : ℝ) = (1 / 2 : ℝ) ^ 4 := by norm_num
          _ ≤ (1 / 2 : ℝ) ^ (pauliSupport Q).card :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hQcard_le4
      set μhits : ℝ := (N : ℝ) * pQ
      have hμ_ge : 156 * L ^ 2 * paperLog ((n : ℝ) / δ) ≤ μhits := by
        have hnn : 0 ≤ L ^ 2 * paperLog ((n : ℝ) / δ) := mul_nonneg (sq_nonneg L) (paperLog_pos _).le
        have h1 : (2500 * L ^ 2 * paperLog ((n : ℝ) / δ)) * (1 / 16 : ℝ) ≤ (N : ℝ) * pQ :=
          mul_le_mul hN_ge hpQ_ge (by norm_num) (by linarith)
        linarith
      have hlog_bound : Real.log (128 * (n : ℝ) ^ 4 / δ) ≤ 8 * paperLog ((n : ℝ) / δ) := by
        have h1 : 128 * (n : ℝ) ^ 4 / δ ≤ ((n : ℝ) / δ) ^ 11 := by
          have hnd : (2 : ℝ) ≤ (n : ℝ) / δ := by rw [le_div_iff₀ hδ0]; nlinarith
          have h128 : (128 : ℝ) ≤ ((n : ℝ) / δ) ^ 7 := by
            calc (128 : ℝ) = 2 ^ 7 := by norm_num
              _ ≤ ((n : ℝ) / δ) ^ 7 := pow_le_pow_left₀ (by norm_num) hnd 7
          have h4 : (n : ℝ) ^ 4 / δ ≤ ((n : ℝ) / δ) ^ 4 := by
            rw [div_pow]
            apply div_le_div_of_nonneg_left (pow_nonneg hn_pos.le 4) (pow_pos hδ0 4)
            have hle1 : δ ^ 3 ≤ 1 := pow_le_one₀ hδ0.le hδ1.le
            calc δ ^ 4 = δ ^ 3 * δ := by ring
              _ ≤ 1 * δ := mul_le_mul_of_nonneg_right hle1 hδ0.le
              _ = δ := one_mul δ
          calc 128 * (n : ℝ) ^ 4 / δ = 128 * ((n : ℝ) ^ 4 / δ) := by ring
            _ ≤ ((n : ℝ) / δ) ^ 7 * ((n : ℝ) / δ) ^ 4 :=
                mul_le_mul h128 h4 (by positivity) (by positivity)
            _ = ((n : ℝ) / δ) ^ 11 := by ring
        have hln2 : Real.log 2 ≤ 7 / 10 := log_two_le_seven_tenths
        calc Real.log (128 * (n : ℝ) ^ 4 / δ)
            ≤ Real.log (((n : ℝ) / δ) ^ 11) := Real.log_le_log (by positivity) h1
          _ = 11 * Real.log ((n : ℝ) / δ) := Real.log_pow _ 11
          _ ≤ 11 * (paperLog ((n : ℝ) / δ) * Real.log 2) :=
              mul_le_mul_of_nonneg_left log_le_paperLog_mul_log_two (by norm_num)
          _ ≤ 8 * paperLog ((n : ℝ) / δ) := by nlinarith [paperLog_pos ((n : ℝ) / δ)]
      -- Conditional Hoeffding when `hits.card > (1 / 2) * μhits`
      have hhoeff_good : ∀ bs : Fin N → (Fin n → Bool),
          (1 / 2 : ℝ) * μhits < ((Finset.univ.filter (fun t : Fin N => basisMatches (bs t) Q)).card : ℝ) →
          probEvent (probProdPi (fun t : Fin N => stepCondDist (bs t)))
            (fun rs => ε / 2 <
              |(if (Finset.univ.filter (fun t : Fin N => basisMatches (bs t) Q)).card = 0 then 0
                else H.lambdaH * ((Finset.univ.filter (fun t : Fin N => basisMatches (bs t) Q)).card : ℝ)⁻¹ *
                  ∑ t ∈ Finset.univ.filter (fun t : Fin N => basisMatches (bs t) Q),
                    (if (rs t).1.2 then (1 : ℝ) else -1) *
                      (∏ q ∈ pauliSupport Q, if (rs t).2 q then (1 : ℝ) else -1)) -
                H.grad ρ Q|) ≤ δ / (64 * (n : ℝ) ^ 4) := by
        intro bs hhits
        set hits := Finset.univ.filter (fun t : Fin N => basisMatches (bs t) Q)
        have hhits_pos_real : (0 : ℝ) < hits.card := by
          have : 0 < (1 / 2 : ℝ) * μhits := by nlinarith [hμ_ge, one_le_pow₀ (n := 2) hL, hpl_ge]
          linarith
        have hhits_pos : 0 < hits.card := Nat.cast_pos.mp hhits_pos_real
        have hne0 : hits.card ≠ 0 := hhits_pos.ne'
        have hmono : probEvent (probProdPi (fun t : Fin N => stepCondDist (bs t)))
            (fun rs => ε / 2 <
              |(if hits.card = 0 then 0
                else H.lambdaH * (hits.card : ℝ)⁻¹ *
                  ∑ t ∈ hits, (if (rs t).1.2 then (1 : ℝ) else -1) *
                    (∏ q ∈ pauliSupport Q, if (rs t).2 q then (1 : ℝ) else -1)) -
                H.grad ρ Q|) ≤
            probEvent (probProdPi (fun t : Fin N => stepCondDist (bs t)))
              (fun rs => 1 / (2 * L) ≤
                |(hits.card : ℝ)⁻¹ *
                  (∑ t ∈ hits, (if (rs t).1.2 then (1 : ℝ) else -1) *
                    (∏ q ∈ pauliSupport Q, if (rs t).2 q then (1 : ℝ) else -1)) -
                  H.grad ρ Q / H.lambdaH|) := by
          apply probEvent_mono
          intro rs hrs
          simp only [hne0, ↓reduceIte] at hrs
          have hfac : H.lambdaH * (hits.card : ℝ)⁻¹ *
              (∑ t ∈ hits, (if (rs t).1.2 then (1 : ℝ) else -1) *
                (∏ q ∈ pauliSupport Q, if (rs t).2 q then (1 : ℝ) else -1)) -
              H.grad ρ Q =
              H.lambdaH * ((hits.card : ℝ)⁻¹ *
                (∑ t ∈ hits, (if (rs t).1.2 then (1 : ℝ) else -1) *
                  (∏ q ∈ pauliSupport Q, if (rs t).2 q then (1 : ℝ) else -1)) -
                H.grad ρ Q / H.lambdaH) := by
            field_simp [hlam.ne']
          rw [hfac, abs_mul, abs_of_pos hlam] at hrs
          have hdiv : (ε / 2) / H.lambdaH = 1 / (2 * L) := by dsimp [L]; field_simp [hlam.ne', hε.ne']
          rw [← hdiv, div_le_iff₀' hlam]; linarith
        refine hmono.trans ?_
        have hbound : ∀ t ∈ hits, ∀ r : (H.ι × Bool) × (Fin n → Bool),
            -1 ≤ (if r.1.2 then (1 : ℝ) else -1) * (∏ q ∈ pauliSupport Q, if r.2 q then (1 : ℝ) else -1) ∧
            (if r.1.2 then (1 : ℝ) else -1) * (∏ q ∈ pauliSupport Q, if r.2 q then (1 : ℝ) else -1) ≤ 1 := by
          intro _ _ r
          have hp : (∏ q ∈ pauliSupport Q, if r.2 q then (1 : ℝ) else -1) = 1 ∨
              (∏ q ∈ pauliSupport Q, if r.2 q then (1 : ℝ) else -1) = -1 := by
            refine Finset.induction_on (pauliSupport Q) (Or.inl (by simp)) fun q s hq ih => ?_
            rw [Finset.prod_insert hq]
            cases r.2 q <;> rcases ih with h | h <;> simp [h]
          cases r.1.2 <;> rcases hp with h | h <;> simp [h]
        have hmean : ∀ t ∈ hits, probExpect (stepCondDist (bs t))
            (fun r => (if r.1.2 then (1 : ℝ) else -1) *
              (∏ q ∈ pauliSupport Q, if r.2 q then (1 : ℝ) else -1)) =
            H.grad ρ Q / H.lambdaH :=
          fun t ht => hcond_mean (bs t) (Finset.mem_filter.mp ht).2
        have hhf := hoeffding_subset_avg (fun t => stepCondDist (bs t))
          (fun _ r => (if r.1.2 then (1 : ℝ) else -1) *
            (∏ q ∈ pauliSupport Q, if r.2 q then (1 : ℝ) else -1))
          hits hhits_pos hbound hmean (by positivity : (0 : ℝ) ≤ 1 / (2 * L))
        refine hhf.trans ?_
        have hexp_le : -(hits.card : ℝ) * (1 / (2 * L)) ^ 2 / 2 ≤ -Real.log (128 * (n : ℝ) ^ 4 / δ) := by
          have h1 : (hits.card : ℝ) * (1 / (2 * L)) ^ 2 / 2 = (hits.card : ℝ) / (8 * L ^ 2) := by
            field_simp [hLpos.ne']; ring
          rw [neg_mul, neg_div, h1, neg_le_neg_iff]
          have h2 : 8 * paperLog ((n : ℝ) / δ) ≤ (hits.card : ℝ) / (8 * L ^ 2) := by
            rw [le_div_iff₀ (by positivity)]
            have h3 : 78 * L ^ 2 * paperLog ((n : ℝ) / δ) ≤ (hits.card : ℝ) := by linarith
            have hnn : 0 ≤ L ^ 2 * paperLog ((n : ℝ) / δ) := mul_nonneg (sq_nonneg L) (paperLog_pos _).le
            linarith
          linarith [hlog_bound, h2]
        calc 2 * Real.exp (-(hits.card : ℝ) * (1 / (2 * L)) ^ 2 / 2)
            ≤ 2 * Real.exp (-Real.log (128 * (n : ℝ) ^ 4 / δ)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) zero_le_two
          _ = 2 * (128 * (n : ℝ) ^ 4 / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
          _ = δ / (64 * (n : ℝ) ^ 4) := by field_simp [hδ0.ne', hn_pos.ne']; ring
      -- Chernoff lower tail for `hits.card ≤ (1 / 2) * μhits`
      have hchern : probEvent pBasis
          (fun bs => ((Finset.univ.filter (fun t : Fin N => basisMatches (bs t) Q)).card : ℝ) ≤ (1 / 2 : ℝ) * μhits) ≤
          δ / (64 * (n : ℝ) ^ 4) := by
        let X : Fin N → (Fin n → Bool) → ℝ := fun _ b => if basisMatches b Q then 1 else 0
        have hch := chernoff_lower_tail (fun _ : Fin N => uniformBasisDist n) X
          (fun _ b => by dsimp [X]; split_ifs <;> norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        have hμ_eq : ∑ t : Fin N, probExpect (uniformBasisDist n) (X t) = μhits := by
          have h1 : ∀ t : Fin N, probExpect (uniformBasisDist n) (X t) = pQ := fun _ =>
            (probEvent_eq_expect _ _).symm
          simp_rw [h1]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hsum_eq : ∀ bs : Fin N → (Fin n → Bool),
            ∑ t : Fin N, X t (bs t) = ((Finset.univ.filter (fun t : Fin N => basisMatches (bs t) Q)).card : ℝ) := by
          intro bs
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun t _ => by dsimp [X]; split_ifs <;> simp
        have hev_ch : probEvent pBasis
            (fun bs => ((Finset.univ.filter (fun t : Fin N => basisMatches (bs t) Q)).card : ℝ) ≤ (1 / 2 : ℝ) * μhits) =
            probEvent (probProdPi (fun _ : Fin N => uniformBasisDist n))
              (fun bs => ∑ t : Fin N, X t (bs t) ≤ (1 - 1 / 2) * ∑ t : Fin N, probExpect (uniformBasisDist n) (X t)) := by
          refine probEvent_congr_iff _ fun bs => ?_
          rw [hsum_eq, hμ_eq]; norm_num
        rw [hev_ch]
        refine hch.trans ?_
        rw [hμ_eq]
        have hexp_le : -((1 / 2 : ℝ) ^ 2) * μhits / 2 ≤ -Real.log (128 * (n : ℝ) ^ 4 / δ) := by
          have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
          have h1 : 8 * paperLog ((n : ℝ) / δ) ≤ (1 / 8 : ℝ) * μhits := by nlinarith [hμ_ge, hpl_ge]
          linarith [hlog_bound, h1]
        calc Real.exp (-((1 / 2 : ℝ) ^ 2) * μhits / 2)
            ≤ Real.exp (-Real.log (128 * (n : ℝ) ^ 4 / δ)) := Real.exp_le_exp.mpr hexp_le
          _ = (128 * (n : ℝ) ^ 4 / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
          _ = δ / (128 * (n : ℝ) ^ 4) := by field_simp [hδ0.ne', hn_pos.ne']
          _ ≤ δ / (64 * (n : ℝ) ^ 4) := by
              apply div_le_div_of_nonneg_left hδ0.le (by positivity)
              have : 0 ≤ (n : ℝ) ^ 4 := by positivity
              linarith
      -- Combine Chernoff + conditional Hoeffding
      have hper_nn : (0 : ℝ) ≤ δ / (64 * (n : ℝ) ^ 4) := by positivity
      calc probExpect pBasis (fun bs => _)
          ≤ probExpect pBasis (fun bs =>
              (if ((Finset.univ.filter (fun t : Fin N => basisMatches (bs t) Q)).card : ℝ) ≤ (1 / 2 : ℝ) * μhits
                then (1 : ℝ) else 0) + δ / (64 * (n : ℝ) ^ 4)) := by
            apply probExpect_mono; intro bs
            split_ifs with hlow
            · exact (probEvent_le_one _ _).trans (by linarith)
            · push Not at hlow; linarith [hhoeff_good bs hlow]
        _ = probEvent pBasis (fun bs =>
              ((Finset.univ.filter (fun t : Fin N => basisMatches (bs t) Q)).card : ℝ) ≤ (1 / 2 : ℝ) * μhits) +
              δ / (64 * (n : ℝ) ^ 4) := by
            rw [probExpect_add, probExpect_const, ← probEvent_eq_expect]
        _ ≤ δ / (64 * (n : ℝ) ^ 4) + δ / (64 * (n : ℝ) ^ 4) := by linarith [hchern]
        _ = δ / (32 * (n : ℝ) ^ 4) := by ring
    have hcard_pool : ((qubitPoolSet spin).card : ℝ) ≤ 32 * (n : ℝ) ^ 4 := by
      exact_mod_cast card_qubitPoolSet_le (by omega) spin
    calc ∑ Q ∈ qubitPoolSet spin, probEvent _ _
        ≤ ∑ _Q ∈ qubitPoolSet spin, δ / (32 * (n : ℝ) ^ 4) := Finset.sum_le_sum hperQ
      _ = ((qubitPoolSet spin).card : ℝ) * (δ / (32 * (n : ℝ) ^ 4)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (32 * (n : ℝ) ^ 4) * (δ / (32 * (n : ℝ) ^ 4)) := mul_le_mul_of_nonneg_right hcard_pool (by positivity)
      _ = δ := mul_div_cancel₀ δ (by positivity)
  refine ⟨N, P, hN_le, hcap, hfull, ?_⟩
  intro hne
  let pickMax : (PauliString n → ℝ) → PauliString n := fun est =>
    Classical.choose (Finset.exists_max_image (qubitPoolSet spin) (fun Q => |est Q|) hne)
  refine ⟨protocolMap pickMax P, fun t => transcriptCopies_map_le _ _ hcap t, fun ρ => ?_⟩
  rw [ge_iff_le, probEvent_protocolMap (E := fun out : PauliString n =>
    out ∈ qubitPoolSet spin ∧ ∀ Q ∈ qubitPoolSet spin, |H.grad ρ Q| ≤ |H.grad ρ out| + ε)]
  refine (hfull ρ).trans (probEvent_mono _ fun t hok => ?_)
  set est := AdaptiveBatchProtocol.transcriptOut t
  have hspec := Classical.choose_spec (Finset.exists_max_image (qubitPoolSet spin) (fun Q => |est Q|) hne)
  refine ⟨hspec.1, fun Q hQ => ?_⟩
  have hmax := hspec.2 Q hQ
  have h1 := abs_sub_abs_le_abs_sub (H.grad ρ Q) (est Q)
  have h2 := abs_sub_abs_le_abs_sub (est (pickMax est)) (H.grad ρ (pickMax est))
  have he1 : |H.grad ρ Q - est Q| ≤ ε / 2 := by rw [abs_sub_comm]; exact hok Q hQ
  have he2 : |est (pickMax est) - H.grad ρ (pickMax est)| ≤ ε / 2 := hok (pickMax est) hspec.1
  linarith

/-! ### 6.2 Hard Commuting-State Family & Unrestricted-Batch Lower Bound (`app_qubits.tex:31–68`) -/

/-- Classical Markov-kernel pushforward `q(y) = ∑_x p(x) K(x, y)`. -/
def probMix {α β : Type*} [Fintype α] [Fintype β]
    (p : ProbDistribution α) (K : α → ProbDistribution β) : ProbDistribution β :=
  ProbDistribution.mk' (fun y => ∑ x : α, (p x : ℝ) * (K x y : ℝ))
    (fun y => Finset.sum_nonneg fun x _ => mul_nonneg (prob_nonneg p x) (prob_nonneg (K x) y))
    (by
      rw [Finset.sum_comm]
      have h : ∀ x : α, ∑ y : β, (p x : ℝ) * (K x y : ℝ) = (p x : ℝ) := fun x => by
        rw [← Finset.mul_sum, (K x).normalized, mul_one]
      simp_rw [h, p.normalized])

lemma probMix_apply {α β : Type*} [Fintype α] [Fintype β]
    (p : ProbDistribution α) (K : α → ProbDistribution β) (y : β) :
    (probMix p K y : ℝ) = ∑ x : α, (p x : ℝ) * (K x y : ℝ) := rfl

lemma probMix_absCont {α β : Type*} [Fintype α] [Fintype β]
    {p q : ProbDistribution α} (hac : AbsCont p q) (K : α → ProbDistribution β) :
    AbsCont (probMix p K) (probMix q K) := by
  intro y hy
  rw [probMix_apply] at hy ⊢
  have h0 : ∀ x ∈ (Finset.univ : Finset α), (q x : ℝ) * (K x y : ℝ) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
      mul_nonneg (prob_nonneg q x) (prob_nonneg (K x) y)).mp hy
  refine Finset.sum_eq_zero fun x hx => ?_
  rcases mul_eq_zero.mp (h0 x hx) with hq | hk
  · rw [hac x hq, zero_mul]
  · rw [hk, mul_zero]

/-- Classical Markov-kernel data-processing inequality for KL divergence. -/
lemma klDiv_probMix_le {α β : Type*} [Fintype α] [Fintype β]
    {p q : ProbDistribution α} (hac : AbsCont p q) (K : α → ProbDistribution β) :
    klDiv (probMix p K) (probMix q K) ≤ klDiv p q := by
  unfold klDiv
  simp_rw [probMix_apply]
  have hperY : ∀ y : β,
      (if (∑ x : α, (p x : ℝ) * (K x y : ℝ)) = 0 then (0 : ℝ) else
        (∑ x : α, (p x : ℝ) * (K x y : ℝ)) *
          Real.log ((∑ x : α, (p x : ℝ) * (K x y : ℝ)) /
            (∑ x : α, (q x : ℝ) * (K x y : ℝ)))) ≤
      ∑ x : α, (K x y : ℝ) *
        (if (p x : ℝ) = 0 then (0 : ℝ) else (p x : ℝ) * Real.log ((p x : ℝ) / (q x : ℝ))) := by
    intro y
    have hls := log_sum_ineq (Finset.univ : Finset α)
      (fun x => (p x : ℝ) * (K x y : ℝ)) (fun x => (q x : ℝ) * (K x y : ℝ))
      (fun x _ => mul_nonneg (prob_nonneg p x) (prob_nonneg (K x) y))
      (fun x _ => mul_nonneg (prob_nonneg q x) (prob_nonneg (K x) y))
      (fun x _ hq0 => by
        rcases mul_eq_zero.mp hq0 with hq | hk
        · rw [hac x hq, zero_mul]
        · rw [hk, mul_zero])
    refine hls.trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_))
    by_cases hpx : (p x : ℝ) = 0
    · simp [hpx]
    · by_cases hky : (K x y : ℝ) = 0
      · simp [hky]
      · have hne : (p x : ℝ) * (K x y : ℝ) ≠ 0 := mul_ne_zero hpx hky
        simp only [hne, hpx, ↓reduceIte]
        rw [mul_div_mul_right _ _ hky]; ring
  calc ∑ y : β, _
      ≤ ∑ y : β, ∑ x : α, (K x y : ℝ) *
          (if (p x : ℝ) = 0 then (0 : ℝ) else (p x : ℝ) * Real.log ((p x : ℝ) / (q x : ℝ))) :=
        Finset.sum_le_sum fun y _ => hperY y
    _ = ∑ x : α, (∑ y : β, (K x y : ℝ)) *
          (if (p x : ℝ) = 0 then (0 : ℝ) else (p x : ℝ) * Real.log ((p x : ℝ) / (q x : ℝ))) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ x : α, if (p x : ℝ) = 0 then (0 : ℝ) else (p x : ℝ) * Real.log ((p x : ℝ) / (q x : ℝ)) := by
        refine Finset.sum_congr rfl fun x _ => by rw [(K x).normalized, one_mul]

/-- KL additivity for `k`-fold i.i.d. product distributions. -/
lemma klDiv_probProdPi_const {α : Type*} [Fintype α]
    {p q : ProbDistribution α} (hac : AbsCont p q) (k : ℕ) :
    klDiv (probProdPi (fun _ : Fin k => p)) (probProdPi (fun _ : Fin k => q)) =
      (k : ℝ) * klDiv p q := by
  induction k with
  | zero =>
      simp only [Nat.cast_zero, zero_mul, klDiv]
      have h1 : ∀ x : Fin 0 → α, (probProdPi (fun _ : Fin 0 => p) x : ℝ) = 1 := fun x => by
        rw [probProdPi_apply]; simp
      have h2 : ∀ x : Fin 0 → α, (probProdPi (fun _ : Fin 0 => q) x : ℝ) = 1 := fun x => by
        rw [probProdPi_apply]; simp
      simp [h1, h2]
  | succ k ih =>
      let e : (Fin (k + 1) → α) ≃ α × (Fin k → α) :=
        { toFun := fun x => (x 0, fun c => x c.succ)
          invFun := fun pr => Fin.cons (α := fun _ => α) pr.1 pr.2
          left_inv := fun x => by funext i; refine Fin.cases ?_ ?_ i <;> simp
          right_inv := fun ⟨a, f⟩ => Prod.ext (by simp) (funext fun c => by simp) }
      have hsplit : ∀ (r : ProbDistribution α) (a : α) (f : Fin k → α),
          (probProdPi (fun _ : Fin (k + 1) => r) (e.symm (a, f)) : ℝ) =
            (r a : ℝ) * (probProdPi (fun _ : Fin k => r) f : ℝ) := by
        intro r a f
        rw [probProdPi_apply, Fin.prod_univ_succ, probProdPi_apply]
        rfl
      have hac_k : AbsCont (probProdPi (fun _ : Fin k => p)) (probProdPi (fun _ : Fin k => q)) := by
        intro f hf0
        rw [probProdPi_apply] at hf0 ⊢
        rcases Finset.prod_eq_zero_iff.mp hf0 with ⟨c, hc, hqc⟩
        exact Finset.prod_eq_zero hc (hac (f c) hqc)
      unfold klDiv
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      simp_rw [hsplit]
      have hpt : ∀ (a : α) (f : Fin k → α),
          (if (p a : ℝ) * (probProdPi (fun _ : Fin k => p) f : ℝ) = 0 then (0 : ℝ) else
            (p a : ℝ) * (probProdPi (fun _ : Fin k => p) f : ℝ) *
              Real.log (((p a : ℝ) * (probProdPi (fun _ : Fin k => p) f : ℝ)) /
                ((q a : ℝ) * (probProdPi (fun _ : Fin k => q) f : ℝ)))) =
          (probProdPi (fun _ : Fin k => p) f : ℝ) *
            (if (p a : ℝ) = 0 then 0 else (p a : ℝ) * Real.log ((p a : ℝ) / (q a : ℝ))) +
          (p a : ℝ) *
            (if (probProdPi (fun _ : Fin k => p) f : ℝ) = 0 then 0 else
              (probProdPi (fun _ : Fin k => p) f : ℝ) *
                Real.log ((probProdPi (fun _ : Fin k => p) f : ℝ) /
                  (probProdPi (fun _ : Fin k => q) f : ℝ))) := by
        intro a f
        by_cases hpa : (p a : ℝ) = 0
        · simp [hpa]
        · by_cases hpf : (probProdPi (fun _ : Fin k => p) f : ℝ) = 0
          · simp [hpf]
          · have hpa_pos : 0 < (p a : ℝ) := lt_of_le_of_ne (prob_nonneg p a) (Ne.symm hpa)
            have hqa_pos : 0 < (q a : ℝ) :=
              lt_of_le_of_ne (prob_nonneg q a) (Ne.symm fun h => hpa (hac a h))
            have hpf_pos : 0 < (probProdPi (fun _ : Fin k => p) f : ℝ) :=
              lt_of_le_of_ne (prob_nonneg _ f) (Ne.symm hpf)
            have hqf_pos : 0 < (probProdPi (fun _ : Fin k => q) f : ℝ) :=
              lt_of_le_of_ne (prob_nonneg _ f) (Ne.symm fun h => hpf (hac_k f h))
            have hmul_ne : (p a : ℝ) * (probProdPi (fun _ : Fin k => p) f : ℝ) ≠ 0 :=
              mul_ne_zero hpa hpf
            simp only [hmul_ne, hpa, hpf, ↓reduceIte]
            rw [mul_div_mul_comm, Real.log_mul (div_pos hpa_pos hqa_pos).ne' (div_pos hpf_pos hqf_pos).ne']
            ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        (probProdPi (fun _ : Fin k => p)).normalized, one_mul]
      rw [← Finset.sum_mul, p.normalized, one_mul]
      change klDiv p q + klDiv (probProdPi (fun _ : Fin k => p)) (probProdPi (fun _ : Fin k => q)) =
        ((k + 1 : ℕ) : ℝ) * klDiv p q
      rw [ih, Nat.cast_succ]; ring

/-- Single-qubit `S * H` Clifford unitary: `(S H)† Y (S H) = Z`. -/
def sh1Mat : Matrix Qubit Qubit ℂ :=
  ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • !![(1 : ℂ), 1; Complex.I, -Complex.I]

lemma hadamard1Mat_mem_unitary : hadamard1Mat ∈ Matrix.unitaryGroup Qubit ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [hadamard1Mat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;>
    ring_nf
  · norm_cast; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  · norm_cast; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num

lemma sh1Mat_mem_unitary : sh1Mat ∈ Matrix.unitaryGroup Qubit ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [sh1Mat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;>
    ring_nf
  · rw [Complex.I_sq]; norm_cast; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  · rw [Complex.I_sq]; ring
  · rw [Complex.I_sq]; ring
  · rw [Complex.I_sq]; norm_cast; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num

lemma hadamard1Mat_conj_I :
    hadamard1Matᴴ * pauli1Mat .I * hadamard1Mat = Matrix.diagonal (fun _ : Qubit => (1 : ℂ)) := by
  have h1 : pauli1Mat .I = (1 : Matrix Qubit Qubit ℂ) := rfl
  rw [h1, Matrix.mul_one, Matrix.diagonal_one]
  exact (Matrix.mem_unitaryGroup_iff').mp hadamard1Mat_mem_unitary

lemma sh1Mat_conj_I :
    sh1Matᴴ * pauli1Mat .I * sh1Mat = Matrix.diagonal (fun _ : Qubit => (1 : ℂ)) := by
  have h1 : pauli1Mat .I = (1 : Matrix Qubit Qubit ℂ) := rfl
  rw [h1, Matrix.mul_one, Matrix.diagonal_one]
  exact (Matrix.mem_unitaryGroup_iff').mp sh1Mat_mem_unitary

lemma hadamard1Mat_conj_X :
    hadamard1Matᴴ * pauli1Mat .X * hadamard1Mat =
      Matrix.diagonal (fun b : Qubit => if b = 0 then (1 : ℂ) else -1) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [hadamard1Mat, pauli1Mat, Qubit.X, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two] <;>
    ring_nf
  · norm_cast; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  · norm_cast; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num

lemma sh1Mat_conj_Y :
    sh1Matᴴ * pauli1Mat .Y * sh1Mat =
      Matrix.diagonal (fun b : Qubit => if b = 0 then (1 : ℂ) else -1) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [sh1Mat, pauli1Mat, Qubit.Y, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two] <;>
    ring_nf
  · norm_cast; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  · norm_cast; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- Z-character eigenvalue `∏_{q ∈ supp P} (-1)^{x_q} ∈ {±1}` of a Pauli string `P`. -/
def pauliZChar {n : ℕ} (P : PauliString n) (x : QubitVec n) : ℝ :=
  ∏ q ∈ pauliSupport P, if x q = 0 then (1 : ℝ) else -1

lemma pauliZChar_sq {n : ℕ} (P : PauliString n) (x : QubitVec n) :
    (pauliZChar P x) ^ 2 = 1 := by
  unfold pauliZChar
  rw [← Finset.prod_pow]
  refine Finset.prod_eq_one fun q _ => ?_
  split_ifs <;> norm_num

lemma pauliZChar_abs_le_one {n : ℕ} (P : PauliString n) (x : QubitVec n) :
    |pauliZChar P x| ≤ 1 := by
  have h := pauliZChar_sq P x
  rw [← sq_abs] at h
  nlinarith [abs_nonneg (pauliZChar P x)]

lemma pauliZChar_eq_prod_ite {n : ℕ} (P : PauliString n) (x : QubitVec n) :
    pauliZChar P x =
      ∏ q : Fin n, if P q = .I then (1 : ℝ) else (if x q = 0 then 1 else -1) := by
  unfold pauliZChar pauliSupport
  rw [Finset.prod_filter]
  refine Finset.prod_congr rfl fun q _ => ?_
  by_cases h : P q = .I <;> simp [h]

/-- Character orthogonality: for any nonempty `S ⊆ Fin n`, `∑_{x ∈ {0,1}^n} ∏_{q ∈ S} (-1)^{x_q} = 0`. -/
lemma sum_zChar_eq_zero {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty) :
    ∑ x : QubitVec n, (∏ q ∈ S, if x q = 0 then (1 : ℝ) else -1) = 0 := by
  have hrew : ∀ x : QubitVec n,
      (∏ q ∈ S, if x q = 0 then (1 : ℝ) else -1) =
      ∏ q : Fin n, if q ∈ S then (if x q = 0 then (1 : ℝ) else -1) else 1 := by
    intro x
    symm
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    congr 1; ext q; simp
  simp_rw [hrew]
  rw [← Fintype.prod_sum (fun q (b : Qubit) => if q ∈ S then (if b = 0 then (1 : ℝ) else -1) else 1)]
  rcases hS with ⟨q₀, hq₀⟩
  refine Finset.prod_eq_zero (Finset.mem_univ q₀) ?_
  simp [hq₀, Fin.sum_univ_two]

/-- Sites where the hard commuting family uses `Y` (`0`, `2`, and `8 + 6j`). -/
def isHardYSite {n : ℕ} (q : Fin n) : Bool :=
  decide (q.val = 0 ∨ q.val = 2 ∨ (8 ≤ q.val ∧ q.val % 6 = 2))

/-- Product Clifford unitary simultaneously diagonalizing all commuting Paulis in the Appendix J.4
    hard family (`SH` on `Y`-sites, `H` elsewhere). -/
def hardBasisU (n : ℕ) : Matrix (QubitVec n) (QubitVec n) ℂ :=
  prodSingleQubitMat (fun q => if isHardYSite q then sh1Mat else hadamard1Mat)

lemma hardBasisU_mem_unitary (n : ℕ) :
    hardBasisU n ∈ Matrix.unitaryGroup (QubitVec n) ℂ :=
  prodSingleQubitMat_mem_unitary _ fun q => by
    split_ifs <;> [exact sh1Mat_mem_unitary; exact hadamard1Mat_mem_unitary]

/-- Predicate that a Pauli string `P` is diagonalized by `hardBasisU n`. -/
def IsHardBasisCompat {n : ℕ} (P : PauliString n) : Prop :=
  ∀ q : Fin n, P q = .I ∨ (isHardYSite q = true ∧ P q = .Y) ∨ (isHardYSite q = false ∧ P q = .X)

lemma hardBasisU_diag_pauli {n : ℕ} (P : PauliString n) (hP : IsHardBasisCompat P) :
    (hardBasisU n)ᴴ * pauliMat P * hardBasisU n =
      Matrix.diagonal (fun x : QubitVec n => (pauliZChar P x : ℂ)) := by
  unfold hardBasisU
  rw [pauliMat_eq_prodSingleQubitMat, prodSingleQubitMat_conjTranspose,
    prodSingleQubitMat_mul, prodSingleQubitMat_mul]
  have hsite : (fun q : Fin n =>
      (if isHardYSite q then sh1Mat else hadamard1Mat)ᴴ * pauli1Mat (P q) *
        (if isHardYSite q then sh1Mat else hadamard1Mat)) =
      (fun q : Fin n => Matrix.diagonal
        (fun b : Qubit => if q ∈ pauliSupport P then (if b = 0 then (1 : ℂ) else -1) else 1)) := by
    funext q
    rcases hP q with hI | ⟨hY, hPQ⟩ | ⟨hX, hPQ⟩
    · have hnm : q ∉ pauliSupport P := by simp [pauliSupport, hI]
      simp only [hI, hnm, ↓reduceIte]
      split_ifs
      · exact sh1Mat_conj_I
      · exact hadamard1Mat_conj_I
    · have hm : q ∈ pauliSupport P := by simp [pauliSupport, hPQ]
      simp only [hY, hPQ, hm, ↓reduceIte]
      exact sh1Mat_conj_Y
    · have hm : q ∈ pauliSupport P := by simp [pauliSupport, hPQ]
      simp only [hX, hPQ, hm, Bool.false_eq_true, ↓reduceIte]
      exact hadamard1Mat_conj_X
  rw [hsite, prodSingleQubitMat_diagonal]
  congr 1; funext x
  unfold pauliZChar
  push_cast
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  refine Finset.prod_congr (by ext q; simp) fun q _ => by split_ifs <;> simp

lemma pauliMat_eq_hardBasisU_diag {n : ℕ} (P : PauliString n) (hP : IsHardBasisCompat P) :
    pauliMat P =
      hardBasisU n * Matrix.diagonal (fun x : QubitVec n => (pauliZChar P x : ℂ)) * (hardBasisU n)ᴴ := by
  have hU1 : hardBasisU n * (hardBasisU n)ᴴ = 1 :=
    (Matrix.mem_unitaryGroup_iff).mp (hardBasisU_mem_unitary n)
  calc pauliMat P
      = 1 * pauliMat P * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
    _ = (hardBasisU n * (hardBasisU n)ᴴ) * pauliMat P * (hardBasisU n * (hardBasisU n)ᴴ) := by
          rw [hU1]
    _ = hardBasisU n * ((hardBasisU n)ᴴ * pauliMat P * hardBasisU n) * (hardBasisU n)ᴴ := by
          simp only [Matrix.mul_assoc]
    _ = hardBasisU n * Matrix.diagonal (fun x : QubitVec n => (pauliZChar P x : ℂ)) * (hardBasisU n)ᴴ := by
          rw [hardBasisU_diag_pauli P hP]

/-- Mixed state diagonal in unitary basis `U` with classical spectrum `p : ProbDistribution (QubitVec n)`. -/
def diagBasisState {n : ℕ} (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ) (p : ProbDistribution (QubitVec n)) :
    MState (QubitVec n) :=
  let D : Matrix (QubitVec n) (QubitVec n) ℂ := Matrix.diagonal (fun x => (p x : ℂ))
  have hD_psd : D.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun x =>
    by exact_mod_cast prob_nonneg p x
  have hM_psd : (U * D * Uᴴ).PosSemidef := hD_psd.mul_mul_conjTranspose_same U
  { M := ⟨U * D * Uᴴ, hM_psd.isHermitian⟩
    nonneg := HermitianMat.zero_le_iff.mpr hM_psd
    tr := by
      have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
      have htr : (U * D * Uᴴ).trace = 1 := by
        calc (U * D * Uᴴ).trace = (Uᴴ * (U * D)).trace := Matrix.trace_mul_comm _ _
          _ = ((Uᴴ * U) * D).trace := by rw [Matrix.mul_assoc]
          _ = D.trace := by rw [hUU, Matrix.one_mul]
          _ = ∑ x : QubitVec n, (p x : ℂ) := by simp [D, Matrix.trace]
          _ = 1 := by rw [← Complex.ofReal_sum, p.normalized, Complex.ofReal_one]
      change RCLike.re (U * D * Uᴴ).trace = 1
      rw [htr]; simp }

lemma diagBasisState_m {n : ℕ} (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ) (p : ProbDistribution (QubitVec n)) :
    (diagBasisState U hU p).m = U * Matrix.diagonal (fun x => (p x : ℂ)) * Uᴴ := rfl

/-- `k`-fold tensor power of a unitary `U` on `Fin k → QubitVec n`. -/
def tensorPowUnitary {n k : ℕ} (U : Matrix (QubitVec n) (QubitVec n) ℂ) :
    Matrix (Fin k → QubitVec n) (Fin k → QubitVec n) ℂ :=
  fun x y => ∏ c : Fin k, U (x c) (y c)

lemma tensorPowUnitary_mem_unitary {n k : ℕ} {U : Matrix (QubitVec n) (QubitVec n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    tensorPowUnitary (k := k) U ∈ Matrix.unitaryGroup (Fin k → QubitVec n) ℂ := by
  have hU' : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  rw [Matrix.mem_unitaryGroup_iff']
  change (tensorPowUnitary (k := k) U)ᴴ * tensorPowUnitary (k := k) U = 1
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, tensorPowUnitary, star_prod]
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun c (z : QubitVec n) => star (U z (x c)) * U z (y c))]
  have hsite : ∀ c : Fin k, ∑ z : QubitVec n, star (U z (x c)) * U z (y c) =
      (1 : Matrix (QubitVec n) (QubitVec n) ℂ) (x c) (y c) := fun c => by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun₂ hU' (x c) (y c)
  simp_rw [hsite, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ c : Fin k, x c ≠ y c := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    rcases hex with ⟨c, hc⟩
    exact Finset.prod_eq_zero (Finset.mem_univ c) (by simp [hc])

lemma diagBasisState_npow_m {n k : ℕ} (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ) (p : ProbDistribution (QubitVec n)) :
    ((diagBasisState U hU p) ⊗ᴹ^ k).m =
      tensorPowUnitary (k := k) U *
        Matrix.diagonal (fun x : Fin k → QubitVec n => ((probProdPi (fun _ : Fin k => p) x : ℝ) : ℂ)) *
        (tensorPowUnitary (k := k) U)ᴴ := by
  ext x y
  change (∏ c : Fin k, (U * Matrix.diagonal (fun z => (p z : ℂ)) * Uᴴ) (x c) (y c)) =
    (tensorPowUnitary (k := k) U *
      Matrix.diagonal (fun x : Fin k → QubitVec n => ((probProdPi (fun _ : Fin k => p) x : ℝ) : ℂ)) *
      (tensorPowUnitary (k := k) U)ᴴ) x y
  have hEntry : ∀ c : Fin k,
      (U * Matrix.diagonal (fun z => (p z : ℂ)) * Uᴴ) (x c) (y c) =
        ∑ z : QubitVec n, U (x c) z * (p z : ℂ) * star (U (y c) z) := by
    intro c
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  simp_rw [hEntry]
  rw [Fintype.prod_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  simp only [tensorPowUnitary, probProdPi_apply, Complex.ofReal_prod, star_prod,
    ← Finset.prod_mul_distrib]

/-- Classical Born-rule Markov kernel simulating any `k`-copy POVM `Λ` on states diagonal in `U`. -/
def povmDiagKernel {n k m : ℕ} (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (Λ : POVM (Fin m) (Fin k → QubitVec n)) (x : Fin k → QubitVec n) :
    ProbDistribution (Fin m) :=
  let Uk := tensorPowUnitary (k := k) U
  have hUk : Ukᴴ * Uk = 1 := (Matrix.mem_unitaryGroup_iff').mp (tensorPowUnitary_mem_unitary hU)
  ProbDistribution.mk'
    (fun y => RCLike.re ((Ukᴴ * (Λ.mats y).mat * Uk) x x))
    (fun y => by
      have hpsd : (Ukᴴ * (Λ.mats y).mat * Uk).PosSemidef :=
        (HermitianMat.zero_le_iff.mp (Λ.nonneg y)).conjTranspose_mul_mul_same Uk
      have h0 := hpsd.dotProduct_mulVec_nonneg (Pi.single x 1)
      have hval : star (Pi.single x (1 : ℂ)) ⬝ᵥ (Ukᴴ * (Λ.mats y).mat * Uk) *ᵥ Pi.single x 1 =
          (Ukᴴ * (Λ.mats y).mat * Uk) x x := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      rw [hval] at h0
      simpa using (Complex.le_def.mp h0).1)
    (by
      rw [← map_sum]
      have hsum : ∑ y : Fin m, (Ukᴴ * (Λ.mats y).mat * Uk) x x = 1 := by
        have hmat : ∑ y : Fin m, Ukᴴ * (Λ.mats y).mat * Uk = 1 := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, ← HermitianMat.mat_finset_sum,
            Λ.normalized, HermitianMat.mat_one, Matrix.mul_one, hUk]
        simpa [Matrix.sum_apply] using congrFun₂ hmat x x
      rw [hsum]; simp)

/-- Exact Born-rule simulation identity: any `k`-copy POVM `Λ` acting on `(diagBasisState U hU p) ⊗ᴹ^ k`
    has the EXACT same output distribution as pushing `p^{⊗ k}` through `povmDiagKernel U hU Λ`! -/
lemma povm_measure_diagBasisState_pow {n k m : ℕ}
    (U : Matrix (QubitVec n) (QubitVec n) ℂ) (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (p : ProbDistribution (QubitVec n)) (Λ : POVM (Fin m) (Fin k → QubitVec n)) :
    Λ.measure ((diagBasisState U hU p) ⊗ᴹ^ k) =
      probMix (probProdPi (fun _ : Fin k => p)) (povmDiagKernel U hU Λ) := by
  ext y
  change RCLike.re (((Λ.mats y).mat * ((diagBasisState U hU p) ⊗ᴹ^ k).m).trace) =
    ∑ x : Fin k → QubitVec n, (probProdPi (fun _ : Fin k => p) x : ℝ) *
      RCLike.re (((tensorPowUnitary (k := k) U)ᴴ * (Λ.mats y).mat * tensorPowUnitary (k := k) U) x x)
  rw [diagBasisState_npow_m]
  set Uk := tensorPowUnitary (k := k) U
  set D := Matrix.diagonal (fun x : Fin k → QubitVec n => ((probProdPi (fun _ : Fin k => p) x : ℝ) : ℂ))
  have htr : ((Λ.mats y).mat * (Uk * D * Ukᴴ)).trace = ((Ukᴴ * (Λ.mats y).mat * Uk) * D).trace := by
    calc ((Λ.mats y).mat * (Uk * D * Ukᴴ)).trace
        = (((Λ.mats y).mat * Uk * D) * Ukᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (Ukᴴ * ((Λ.mats y).mat * Uk * D)).trace := Matrix.trace_mul_comm _ _
      _ = ((Ukᴴ * (Λ.mats y).mat * Uk) * D).trace := by simp only [Matrix.mul_assoc]
  rw [htr]
  simp only [Matrix.trace, Matrix.diag_apply, D, Matrix.mul_diagonal, map_sum,
    RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  refine Finset.sum_congr rfl fun x _ => by ring

/-- Even-odd spin assignment on `n` qubits (both spin classes have linear size `≥ ⌊n / 2⌋`). -/
def evenSpin (n : ℕ) : Fin n → Bool :=
  fun q => decide (q.val % 2 = 0)

/-- Single-term objective `H = λ_H Z_0` (`app_qubits.tex:39`). -/
def hardZ0Obj {n : ℕ} (hn : 1 ≤ n) (lamH : ℝ) : PauliObjective n where
  ι := Unit
  instFintype := inferInstance
  instDecidableEq := inferInstance
  coeff := fun _ => lamH
  pauli := fun _ => singleQubitPauli ⟨0, by omega⟩ .Z

lemma hardZ0Obj_lambdaH {n : ℕ} (hn : 1 ≤ n) {lamH : ℝ} (hlamH : 0 < lamH) :
    (hardZ0Obj hn lamH).lambdaH = lamH := by
  unfold PauliObjective.lambdaH hardZ0Obj
  simp [abs_of_pos hlamH]

/-- Number of disjoint pairs / labels `r = (n - 7) / 6` in Appendix J.4 (`n ≥ 20 → r ≥ 2, n ≤ 12 r`). -/
def hardR (n : ℕ) : ℕ := (n - 7) / 6

lemma hardR_ge_two {n : ℕ} (hn : 20 ≤ n) : 2 ≤ hardR n := by
  unfold hardR; omega

lemma n_le_twelve_hardR {n : ℕ} (hn : 20 ≤ n) : n ≤ 12 * hardR n := by
  unfold hardR; omega

def hardSite0 {n : ℕ} (hn : 20 ≤ n) : Fin n := ⟨0, by omega⟩
def hardSpare1 {n : ℕ} (hn : 20 ≤ n) : Fin n := ⟨2, by omega⟩
def hardSpare2 {n : ℕ} (hn : 20 ≤ n) : Fin n := ⟨4, by omega⟩
def hardSpare3 {n : ℕ} (hn : 20 ≤ n) : Fin n := ⟨6, by omega⟩
def hardPairA {n : ℕ} (hn : 20 ≤ n) (j : Fin (hardR n)) : Fin n :=
  ⟨8 + 6 * j.val, by have := j.isLt; unfold hardR at this; omega⟩
def hardPairB {n : ℕ} (hn : 20 ≤ n) (j : Fin (hardR n)) : Fin n :=
  ⟨10 + 6 * j.val, by have := j.isLt; unfold hardR at this; omega⟩
def hardLabelV {n : ℕ} (hn : 20 ≤ n) (l : Fin (hardR n)) : Fin n :=
  ⟨12 + 6 * l.val, by have := l.isLt; unfold hardR at this; omega⟩

/-- Reference pool word `Q_* = X_0 Y_2 X_4 X_6` (`app_qubits.tex:46`). -/
def hardRefQ {n : ℕ} (hn : 20 ≤ n) : PauliString n :=
  fun q =>
    if q = hardSite0 hn then .X
    else if q = hardSpare1 hn then .Y
    else if q = hardSpare2 hn then .X
    else if q = hardSpare3 hn then .X
    else .I

/-- Alternative pool word `Q_{jl} = X_0 Y_{a_j} X_{b_j} X_{v_l}` (`app_qubits.tex:42`). -/
def hardAltQ {n : ℕ} (hn : 20 ≤ n) (j l : Fin (hardR n)) : PauliString n :=
  fun q =>
    if q = hardSite0 hn then .X
    else if q = hardPairA hn j then .Y
    else if q = hardPairB hn j then .X
    else if q = hardLabelV hn l then .X
    else .I

/-- Reference commuting Pauli `T_* = Y_0 Y_2 X_4 X_6 = i Q_* Z_0`. -/
def hardRefT {n : ℕ} (hn : 20 ≤ n) : PauliString n :=
  fun q =>
    if q = hardSite0 hn then .Y
    else if q = hardSpare1 hn then .Y
    else if q = hardSpare2 hn then .X
    else if q = hardSpare3 hn then .X
    else .I

/-- Alternative commuting Pauli `T_{jl} = Y_0 Y_{a_j} X_{b_j} X_{v_l} = i Q_{jl} Z_0`. -/
def hardAltT {n : ℕ} (hn : 20 ≤ n) (j l : Fin (hardR n)) : PauliString n :=
  fun q =>
    if q = hardSite0 hn then .Y
    else if q = hardPairA hn j then .Y
    else if q = hardPairB hn j then .X
    else if q = hardLabelV hn l then .X
    else .I

/-- Cross-product Pauli string `T_* T_{jl}` (misses site `0`, weight 6). -/
def hardRefAltProd {n : ℕ} (hn : 20 ≤ n) (j l : Fin (hardR n)) : PauliString n :=
  fun q =>
    if q = hardSpare1 hn then .Y
    else if q = hardSpare2 hn then .X
    else if q = hardSpare3 hn then .X
    else if q = hardPairA hn j then .Y
    else if q = hardPairB hn j then .X
    else if q = hardLabelV hn l then .X
    else .I

/-- Helper: any 4 pairwise distinct even sites with `Y` at `q1` and `X` at `q0, q2, q3` form a
    valid spin-parity qubit pool word. -/
private lemma four_even_YXXX_mem_qubitPool {n : ℕ} (q0 q1 q2 q3 : Fin n)
    (he0 : q0.val % 2 = 0) (he1 : q1.val % 2 = 0) (he2 : q2.val % 2 = 0) (he3 : q3.val % 2 = 0)
    (h01 : q0 ≠ q1) (h02 : q0 ≠ q2) (h03 : q0 ≠ q3)
    (h12 : q1 ≠ q2) (h13 : q1 ≠ q3) (h23 : q2 ≠ q3) :
    (fun q => if q = q0 then Pauli1.X else if q = q1 then .Y else if q = q2 then .X else if q = q3 then .X else .I) ∈
      qubitPoolSet (evenSpin n) := by
  let Q : PauliString n :=
    fun q => if q = q0 then .X else if q = q1 then .Y else if q = q2 then .X else if q = q3 then .X else .I
  have hsupp : pauliSupport Q = {q0, q1, q2, q3} := by
    ext q; simp only [pauliSupport, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Q]
    split_ifs <;> simp_all
  have hcard4 : (pauliSupport Q).card = 4 := by
    rw [hsupp, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [h01, h02, h03, h12, h13, h23]
  have hYset : Finset.univ.filter (fun q => Q q = .Y) = {q1} := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Q]
    by_cases h0 : q = q0
    · subst h0; simp [h01]
    · by_cases h1 : q = q1
      · subst h1; simp [h0]
      · simp [h0, h1]; split_ifs <;> simp
  have hXset : Finset.univ.filter (fun q => Q q = .X) = {q0, q2, q3} := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Q]
    by_cases h0 : q = q0
    · subst h0; simp
    · by_cases h1 : q = q1
      · subst h1; simp [h12, h13, h0]
      · by_cases h2 : q = q2
        · subst h2; simp [h0, h1]
        · by_cases h3 : q = q3
          · subst h3; simp [h0, h1, h2]
          · simp [h0, h1, h2, h3]
  have hXcard : (Finset.univ.filter (fun q => Q q = .X)).card = 3 := by
    rw [hXset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp [h02, h03, h23]
  have htrue : (pauliSupport Q).filter (fun q => evenSpin n q = true) = pauliSupport Q := by
    refine Finset.filter_true_of_mem fun q hq => ?_
    rw [hsupp] at hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · simp [evenSpin, he0]
    · rcases Finset.mem_insert.mp hq with rfl | hq
      · simp [evenSpin, he1]
      · rcases Finset.mem_insert.mp hq with rfl | hq
        · simp [evenSpin, he2]
        · rw [Finset.mem_singleton.mp hq]; simp [evenSpin, he3]
  have hfalse : (pauliSupport Q).filter (fun q => evenSpin n q = false) = ∅ := by
    ext q; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hq
    have hq' : q ∈ (pauliSupport Q).filter (fun q => evenSpin n q = true) := by rwa [htrue]
    have ht : evenSpin n q = true := (Finset.mem_filter.mp hq').2
    simp [ht]
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, Or.inr ⟨hcard4, Or.inl ⟨?_, hXcard⟩⟩⟩
  · intro q; dsimp [Q]; split_ifs <;> simp
  · rw [htrue, hcard4]; exact ⟨2, rfl⟩
  · rw [hfalse, Finset.card_empty]; exact ⟨0, rfl⟩
  · rw [hYset, Finset.card_singleton]

lemma hardRefQ_mem_qubitPool {n : ℕ} (hn : 20 ≤ n) :
    hardRefQ hn ∈ qubitPoolSet (evenSpin n) :=
  four_even_YXXX_mem_qubitPool (hardSite0 hn) (hardSpare1 hn) (hardSpare2 hn) (hardSpare3 hn)
    (by simp [hardSite0]) (by simp [hardSpare1]) (by simp [hardSpare2]) (by simp [hardSpare3])
    (by intro h; have := congrArg Fin.val h; simp [hardSite0, hardSpare1] at this)
    (by intro h; have := congrArg Fin.val h; simp [hardSite0, hardSpare2] at this)
    (by intro h; have := congrArg Fin.val h; simp [hardSite0, hardSpare3] at this)
    (by intro h; have := congrArg Fin.val h; simp [hardSpare1, hardSpare2] at this)
    (by intro h; have := congrArg Fin.val h; simp [hardSpare1, hardSpare3] at this)
    (by intro h; have := congrArg Fin.val h; simp [hardSpare2, hardSpare3] at this)

lemma hardAltQ_mem_qubitPool {n : ℕ} (hn : 20 ≤ n) (j l : Fin (hardR n)) :
    hardAltQ hn j l ∈ qubitPoolSet (evenSpin n) :=
  four_even_YXXX_mem_qubitPool (hardSite0 hn) (hardPairA hn j) (hardPairB hn j) (hardLabelV hn l)
    (by simp [hardSite0]) (by dsimp [hardPairA]; omega) (by dsimp [hardPairB]; omega)
    (by dsimp [hardLabelV]; omega)
    (by intro h; have := congrArg Fin.val h; dsimp [hardSite0, hardPairA] at this; omega)
    (by intro h; have := congrArg Fin.val h; dsimp [hardSite0, hardPairB] at this; omega)
    (by intro h; have := congrArg Fin.val h; dsimp [hardSite0, hardLabelV] at this; omega)
    (by intro h; have := congrArg Fin.val h; dsimp [hardPairA, hardPairB] at this; omega)
    (by intro h; have := congrArg Fin.val h; dsimp [hardPairA, hardLabelV] at this; omega)
    (by intro h; have := congrArg Fin.val h; dsimp [hardPairB, hardLabelV] at this; omega)

lemma hardRefQ_ne_hardAltQ {n : ℕ} (hn : 20 ≤ n) (j l : Fin (hardR n)) :
    hardRefQ hn ≠ hardAltQ hn j l := by
  intro heq
  have h2 := congrFun heq (hardSpare1 hn)
  have ha : hardSpare1 hn ≠ hardSite0 hn := by intro h; have := congrArg Fin.val h; simp [hardSpare1, hardSite0] at this
  have hb : hardSpare1 hn ≠ hardPairA hn j := by intro h; have := congrArg Fin.val h; dsimp [hardSpare1, hardPairA] at this; omega
  have hc : hardSpare1 hn ≠ hardPairB hn j := by intro h; have := congrArg Fin.val h; dsimp [hardSpare1, hardPairB] at this; omega
  have hd : hardSpare1 hn ≠ hardLabelV hn l := by intro h; have := congrArg Fin.val h; dsimp [hardSpare1, hardLabelV] at this; omega
  simp [hardRefQ, hardAltQ, ha, hb, hc, hd] at h2

lemma hardAltQ_injective {n : ℕ} (hn : 20 ≤ n) {j₁ l₁ j₂ l₂ : Fin (hardR n)}
    (heq : hardAltQ hn j₁ l₁ = hardAltQ hn j₂ l₂) : j₁ = j₂ ∧ l₁ = l₂ := by
  have hj : j₁ = j₂ := by
    by_contra hne
    have hval := congrFun heq (hardPairA hn j₁)
    have h1 : hardPairA hn j₁ ≠ hardSite0 hn := by intro h; have := congrArg Fin.val h; dsimp [hardPairA, hardSite0] at this; omega
    have h2 : hardPairA hn j₁ ≠ hardPairA hn j₂ := fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp [hardPairA] at this; omega))
    have h3 : hardPairA hn j₁ ≠ hardPairB hn j₂ := by intro h; have := congrArg Fin.val h; dsimp [hardPairA, hardPairB] at this; omega
    have h4 : hardPairA hn j₁ ≠ hardLabelV hn l₂ := by intro h; have := congrArg Fin.val h; dsimp [hardPairA, hardLabelV] at this; omega
    simp [hardAltQ, h1, h2, h3, h4] at hval
  subst hj
  refine ⟨rfl, ?_⟩
  by_contra hne
  have hval := congrFun heq (hardLabelV hn l₁)
  have h1 : hardLabelV hn l₁ ≠ hardSite0 hn := by intro h; have := congrArg Fin.val h; dsimp [hardLabelV, hardSite0] at this; omega
  have h2 : hardLabelV hn l₁ ≠ hardPairA hn j₁ := by intro h; have := congrArg Fin.val h; dsimp [hardLabelV, hardPairA] at this; omega
  have h3 : hardLabelV hn l₁ ≠ hardPairB hn j₁ := by intro h; have := congrArg Fin.val h; dsimp [hardLabelV, hardPairB] at this; omega
  have h4 : hardLabelV hn l₁ ≠ hardLabelV hn l₂ := fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp [hardLabelV] at this; omega))
  simp [hardAltQ, h1, h2, h3, h4] at hval

lemma hardRefT_compat {n : ℕ} (hn : 20 ≤ n) : IsHardBasisCompat (hardRefT hn) := by
  intro q; unfold hardRefT
  split_ifs with h0 h1 h2 h3
  · subst h0; exact Or.inr (Or.inl ⟨by simp [isHardYSite, hardSite0], rfl⟩)
  · subst h1; exact Or.inr (Or.inl ⟨by simp [isHardYSite, hardSpare1], rfl⟩)
  · subst h2; exact Or.inr (Or.inr ⟨by simp [isHardYSite, hardSpare2], rfl⟩)
  · subst h3; exact Or.inr (Or.inr ⟨by simp [isHardYSite, hardSpare3], rfl⟩)
  · exact Or.inl rfl

lemma hardAltT_compat {n : ℕ} (hn : 20 ≤ n) (j l : Fin (hardR n)) :
    IsHardBasisCompat (hardAltT hn j l) := by
  intro q; unfold hardAltT
  split_ifs with h0 ha hb hv
  · subst h0; exact Or.inr (Or.inl ⟨by simp [isHardYSite, hardSite0], rfl⟩)
  · subst ha; exact Or.inr (Or.inl ⟨by simp [isHardYSite, hardPairA], rfl⟩)
  · subst hb; exact Or.inr (Or.inr ⟨by simp [isHardYSite, hardPairB]; omega, rfl⟩)
  · subst hv; exact Or.inr (Or.inr ⟨by simp [isHardYSite, hardLabelV]; omega, rfl⟩)
  · exact Or.inl rfl

lemma hardRefAltProd_compat {n : ℕ} (hn : 20 ≤ n) (j l : Fin (hardR n)) :
    IsHardBasisCompat (hardRefAltProd hn j l) := by
  intro q; unfold hardRefAltProd
  split_ifs with h1 h2 h3 ha hb hv
  · subst h1; exact Or.inr (Or.inl ⟨by simp [isHardYSite, hardSpare1], rfl⟩)
  · subst h2; exact Or.inr (Or.inr ⟨by simp [isHardYSite, hardSpare2], rfl⟩)
  · subst h3; exact Or.inr (Or.inr ⟨by simp [isHardYSite, hardSpare3], rfl⟩)
  · subst ha; exact Or.inr (Or.inl ⟨by simp [isHardYSite, hardPairA], rfl⟩)
  · subst hb; exact Or.inr (Or.inr ⟨by simp [isHardYSite, hardPairB]; omega, rfl⟩)
  · subst hv; exact Or.inr (Or.inr ⟨by simp [isHardYSite, hardLabelV]; omega, rfl⟩)
  · exact Or.inl rfl

lemma pauliZChar_hardRefAltProd {n : ℕ} (hn : 20 ≤ n) (j l : Fin (hardR n)) (x : QubitVec n) :
    pauliZChar (hardRefT hn) x * pauliZChar (hardAltT hn j l) x =
      pauliZChar (hardRefAltProd hn j l) x := by
  rw [pauliZChar_eq_prod_ite, pauliZChar_eq_prod_ite, pauliZChar_eq_prod_ite, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q _ => ?_
  by_cases h0 : q = hardSite0 hn
  · subst h0
    have h01 : hardSite0 hn ≠ hardSpare1 hn := by intro h; have := congrArg Fin.val h; simp [hardSite0, hardSpare1] at this
    have h02 : hardSite0 hn ≠ hardSpare2 hn := by intro h; have := congrArg Fin.val h; simp [hardSite0, hardSpare2] at this
    have h03 : hardSite0 hn ≠ hardSpare3 hn := by intro h; have := congrArg Fin.val h; simp [hardSite0, hardSpare3] at this
    have h0a : hardSite0 hn ≠ hardPairA hn j := by intro h; have := congrArg Fin.val h; dsimp [hardSite0, hardPairA] at this; omega
    have h0b : hardSite0 hn ≠ hardPairB hn j := by intro h; have := congrArg Fin.val h; dsimp [hardSite0, hardPairB] at this; omega
    have h0v : hardSite0 hn ≠ hardLabelV hn l := by intro h; have := congrArg Fin.val h; dsimp [hardSite0, hardLabelV] at this; omega
    simp [hardRefT, hardAltT, hardRefAltProd, h01, h02, h03, h0a, h0b, h0v]
    split_ifs <;> norm_num
  · by_cases hs : q = hardSpare1 hn ∨ q = hardSpare2 hn ∨ q = hardSpare3 hn
    · have hqa : q ≠ hardPairA hn j := by rintro rfl; rcases hs with h | h | h <;> (have := congrArg Fin.val h; dsimp [hardSpare1, hardSpare2, hardSpare3, hardPairA] at this; omega)
      have hqb : q ≠ hardPairB hn j := by rintro rfl; rcases hs with h | h | h <;> (have := congrArg Fin.val h; dsimp [hardSpare1, hardSpare2, hardSpare3, hardPairB] at this; omega)
      have hqv : q ≠ hardLabelV hn l := by rintro rfl; rcases hs with h | h | h <;> (have := congrArg Fin.val h; dsimp [hardSpare1, hardSpare2, hardSpare3, hardLabelV] at this; omega)
      rcases hs with rfl | rfl | rfl <;>
        simp [hardRefT, hardAltT, hardRefAltProd, h0, hqa, hqb, hqv]
    · push Not at hs
      rcases hs with ⟨h1', h2', h3'⟩
      simp [hardRefT, hardAltT, hardRefAltProd, h0, h1', h2', h3']

lemma sum_pauliZChar_hardRefT {n : ℕ} (hn : 20 ≤ n) :
    ∑ x : QubitVec n, pauliZChar (hardRefT hn) x = 0 :=
  sum_zChar_eq_zero ⟨hardSite0 hn, by rw [pauliSupport, Finset.mem_filter]; simp [hardRefT]⟩

lemma sum_pauliZChar_hardAltT {n : ℕ} (hn : 20 ≤ n) (j l : Fin (hardR n)) :
    ∑ x : QubitVec n, pauliZChar (hardAltT hn j l) x = 0 :=
  sum_zChar_eq_zero ⟨hardSite0 hn, by rw [pauliSupport, Finset.mem_filter]; simp [hardAltT]⟩

lemma sum_pauliZChar_hardRefAltProd {n : ℕ} (hn : 20 ≤ n) (j l : Fin (hardR n)) :
    ∑ x : QubitVec n, pauliZChar (hardRefAltProd hn j l) x = 0 :=
  sum_zChar_eq_zero ⟨hardSpare1 hn, by rw [pauliSupport, Finset.mem_filter]; simp [hardRefAltProd]⟩

/-- Classical reference distribution `p_*(x) = 2^{-n}(1 + α χ_{T_*}(x))` for `0 ≤ α ≤ 3/8`. -/
def hardRefDist {n : ℕ} (hn : 20 ≤ n) {α : ℝ} (hα0 : 0 ≤ α) (hα : 2 * α ≤ 3 / 4) :
    ProbDistribution (QubitVec n) :=
  ProbDistribution.mk' (fun x => (2 : ℝ) ^ (-(n : ℤ)) * (1 + α * pauliZChar (hardRefT hn) x))
    (fun x => by
      have h1 := (abs_le.mp (pauliZChar_abs_le_one (hardRefT hn) x)).1
      exact mul_nonneg (by positivity) (by nlinarith))
    (by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_pauliZChar_hardRefT hn, mul_zero, add_zero, Finset.sum_const, Finset.card_univ,
        Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      simp only [nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat, Fintype.card_fin,
        _root_.zpow_neg, zpow_natCast]
      exact inv_mul_cancel₀ (pow_ne_zero n (by norm_num : (2 : ℝ) ≠ 0)))

/-- Classical alternative distribution `p_{jl}(x) = p_*(x) (1 + 2α χ_{T_{jl}}(x))`. -/
def hardAltDist {n : ℕ} (hn : 20 ≤ n) {α : ℝ} (hα0 : 0 ≤ α) (hα : 2 * α ≤ 3 / 4)
    (j l : Fin (hardR n)) : ProbDistribution (QubitVec n) :=
  ProbDistribution.mk'
    (fun x => (hardRefDist hn hα0 hα x : ℝ) * (1 + 2 * α * pauliZChar (hardAltT hn j l) x))
    (fun x => by
      have h1 := (abs_le.mp (pauliZChar_abs_le_one (hardAltT hn j l) x)).1
      exact mul_nonneg (prob_nonneg _ x) (by nlinarith))
    (by
      have hexp : ∀ x : QubitVec n,
          (hardRefDist hn hα0 hα x : ℝ) * (1 + 2 * α * pauliZChar (hardAltT hn j l) x) =
            (hardRefDist hn hα0 hα x : ℝ) +
            (2 : ℝ) ^ (-(n : ℤ)) * (2 * α) * pauliZChar (hardAltT hn j l) x +
            (2 : ℝ) ^ (-(n : ℤ)) * (2 * α ^ 2) * pauliZChar (hardRefAltProd hn j l) x := by
        intro x
        rw [← pauliZChar_hardRefAltProd hn j l x]
        change (2 : ℝ) ^ (-(n : ℤ)) * (1 + α * pauliZChar (hardRefT hn) x) *
            (1 + 2 * α * pauliZChar (hardAltT hn j l) x) =
          (2 : ℝ) ^ (-(n : ℤ)) * (1 + α * pauliZChar (hardRefT hn) x) +
            (2 : ℝ) ^ (-(n : ℤ)) * (2 * α) * pauliZChar (hardAltT hn j l) x +
            (2 : ℝ) ^ (-(n : ℤ)) * (2 * α ^ 2) * (pauliZChar (hardRefT hn) x * pauliZChar (hardAltT hn j l) x)
        ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_pauliZChar_hardAltT hn j l, sum_pauliZChar_hardRefAltProd hn j l,
        mul_zero, add_zero, (hardRefDist hn hα0 hα).normalized])

lemma hardRefDist_pos {n : ℕ} (hn : 20 ≤ n) {α : ℝ} (hα0 : 0 ≤ α) (hα : 2 * α ≤ 3 / 4)
    (x : QubitVec n) : 0 < (hardRefDist hn hα0 hα x : ℝ) := by
  have h1 := (abs_le.mp (pauliZChar_abs_le_one (hardRefT hn) x)).1
  exact mul_pos (by positivity) (by nlinarith)

lemma hardAltDist_pos {n : ℕ} (hn : 20 ≤ n) {α : ℝ} (hα0 : 0 ≤ α) (hα : 2 * α ≤ 3 / 4)
    (j l : Fin (hardR n)) (x : QubitVec n) : 0 < (hardAltDist hn hα0 hα j l x : ℝ) := by
  have h1 := (abs_le.mp (pauliZChar_abs_le_one (hardAltT hn j l) x)).1
  exact mul_pos (hardRefDist_pos hn hα0 hα x) (by nlinarith)

lemma klDiv_hardAlt_hardRef_le {n : ℕ} (hn : 20 ≤ n) {α : ℝ} (hα0 : 0 ≤ α) (hα : 2 * α ≤ 3 / 4)
    (j l : Fin (hardR n)) :
    klDiv (hardAltDist hn hα0 hα j l) (hardRefDist hn hα0 hα) ≤ 4 * α ^ 2 := by
  have hac : AbsCont (hardAltDist hn hα0 hα j l) (hardRefDist hn hα0 hα) :=
    fun x h0 => False.elim ((hardRefDist_pos hn hα0 hα x).ne' h0)
  refine (kl_le_chiSq hac).trans (le_of_eq ?_)
  unfold chiSqDiv
  have hterm : ∀ x : QubitVec n,
      (if (hardRefDist hn hα0 hα x : ℝ) = 0 then (0 : ℝ) else
        ((hardAltDist hn hα0 hα j l x : ℝ) - (hardRefDist hn hα0 hα x : ℝ)) ^ 2 /
          (hardRefDist hn hα0 hα x : ℝ)) =
      4 * α ^ 2 * (hardRefDist hn hα0 hα x : ℝ) := by
    intro x
    have hpos := hardRefDist_pos hn hα0 hα x
    simp only [hpos.ne', ↓reduceIte]
    have hsq := pauliZChar_sq (hardAltT hn j l) x
    change ((hardRefDist hn hα0 hα x : ℝ) * (1 + 2 * α * pauliZChar (hardAltT hn j l) x) -
        (hardRefDist hn hα0 hα x : ℝ)) ^ 2 / (hardRefDist hn hα0 hα x : ℝ) = _
    have h1 : (hardRefDist hn hα0 hα x : ℝ) * (1 + 2 * α * pauliZChar (hardAltT hn j l) x) -
        (hardRefDist hn hα0 hα x : ℝ) =
        (hardRefDist hn hα0 hα x : ℝ) * (2 * α * pauliZChar (hardAltT hn j l) x) := by ring
    rw [h1]
    field_simp [hpos.ne']
    nlinarith [hsq]
  simp_rw [hterm, ← Finset.mul_sum, (hardRefDist hn hα0 hα).normalized, mul_one]

lemma klDiv_hardRef_hardAlt_le {n : ℕ} (hn : 20 ≤ n) {α : ℝ} (hα0 : 0 ≤ α) (hα : 2 * α ≤ 3 / 4)
    (j l : Fin (hardR n)) :
    klDiv (hardRefDist hn hα0 hα) (hardAltDist hn hα0 hα j l) ≤ 16 * α ^ 2 := by
  have hac : AbsCont (hardRefDist hn hα0 hα) (hardAltDist hn hα0 hα j l) :=
    fun x h0 => False.elim ((hardAltDist_pos hn hα0 hα j l x).ne' h0)
  refine (kl_le_chiSq hac).trans ?_
  unfold chiSqDiv
  have hterm : ∀ x : QubitVec n,
      (if (hardAltDist hn hα0 hα j l x : ℝ) = 0 then (0 : ℝ) else
        ((hardRefDist hn hα0 hα x : ℝ) - (hardAltDist hn hα0 hα j l x : ℝ)) ^ 2 /
          (hardAltDist hn hα0 hα j l x : ℝ)) ≤
      16 * α ^ 2 * (hardRefDist hn hα0 hα x : ℝ) := by
    intro x
    have hpos_r := hardRefDist_pos hn hα0 hα x
    have hpos_a := hardAltDist_pos hn hα0 hα j l x
    simp only [hpos_a.ne', ↓reduceIte]
    have hsq := pauliZChar_sq (hardAltT hn j l) x
    have hchi_ge := (abs_le.mp (pauliZChar_abs_le_one (hardAltT hn j l) x)).1
    have hden_ge : (1 / 4 : ℝ) ≤ 1 + 2 * α * pauliZChar (hardAltT hn j l) x := by nlinarith
    have hEq : ((hardRefDist hn hα0 hα x : ℝ) - (hardAltDist hn hα0 hα j l x : ℝ)) ^ 2 /
        (hardAltDist hn hα0 hα j l x : ℝ) =
        4 * α ^ 2 * (hardRefDist hn hα0 hα x : ℝ) / (1 + 2 * α * pauliZChar (hardAltT hn j l) x) := by
      change ((hardRefDist hn hα0 hα x : ℝ) -
          (hardRefDist hn hα0 hα x : ℝ) * (1 + 2 * α * pauliZChar (hardAltT hn j l) x)) ^ 2 /
        ((hardRefDist hn hα0 hα x : ℝ) * (1 + 2 * α * pauliZChar (hardAltT hn j l) x)) = _
      have hden_pos : 0 < 1 + 2 * α * pauliZChar (hardAltT hn j l) x := by linarith
      field_simp [hpos_r.ne', hden_pos.ne']
      nlinarith [hsq]
    rw [hEq, div_le_iff₀ (by linarith : 0 < 1 + 2 * α * pauliZChar (hardAltT hn j l) x)]
    have hnn : 0 ≤ α ^ 2 * (hardRefDist hn hα0 hα x : ℝ) :=
      mul_nonneg (sq_nonneg α) (prob_nonneg _ x)
    nlinarith
  calc ∑ x : QubitVec n, _
      ≤ ∑ x : QubitVec n, 16 * α ^ 2 * (hardRefDist hn hα0 hα x : ℝ) :=
        Finset.sum_le_sum fun x _ => hterm x
    _ = 16 * α ^ 2 := by rw [← Finset.mul_sum, (hardRefDist hn hα0 hα).normalized, mul_one]

/-- Genuine reference density matrix `ρ_* = 2^{-n}(I + α T_*)`. -/
def hardRefState {n : ℕ} (hn : 20 ≤ n) {α : ℝ} (hα0 : 0 ≤ α) (hα : 2 * α ≤ 3 / 4) :
    MState (QubitVec n) :=
  diagBasisState (hardBasisU n) (hardBasisU_mem_unitary n) (hardRefDist hn hα0 hα)

/-- Genuine alternative density matrix `ρ_{jl} = ρ_*(I + 2α T_{jl})`. -/
def hardAltState {n : ℕ} (hn : 20 ≤ n) {α : ℝ} (hα0 : 0 ≤ α) (hα : 2 * α ≤ 3 / 4)
    (j l : Fin (hardR n)) : MState (QubitVec n) :=
  diagBasisState (hardBasisU n) (hardBasisU_mem_unitary n) (hardAltDist hn hα0 hα j l)

private lemma conj_diag_smul {n : ℕ} (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (c : ℂ) (d : QubitVec n → ℂ) :
    c • (U * Matrix.diagonal d * Uᴴ) = U * Matrix.diagonal (fun x => c * d x) * Uᴴ := by
  rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2; ext x y; by_cases h : x = y <;> simp [h]

private lemma conj_diag_add {n : ℕ} (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (d₁ d₂ : QubitVec n → ℂ) :
    U * Matrix.diagonal d₁ * Uᴴ + U * Matrix.diagonal d₂ * Uᴴ =
      U * Matrix.diagonal (fun x => d₁ x + d₂ x) * Uᴴ := by
  rw [← Matrix.add_mul, ← Matrix.mul_add]
  congr 2; ext x y; by_cases h : x = y <;> simp [h]

lemma hardRefState_m_eq {n : ℕ} (hn : 20 ≤ n) {α : ℝ} (hα0 : 0 ≤ α) (hα : 2 * α ≤ 3 / 4) :
    (hardRefState hn hα0 hα).m =
      (((2 : ℝ) ^ (-(n : ℤ)) : ℝ) : ℂ) • (1 + (α : ℂ) • pauliMat (hardRefT hn)) := by
  have hU1 : hardBasisU n * (hardBasisU n)ᴴ = 1 :=
    (Matrix.mem_unitaryGroup_iff).mp (hardBasisU_mem_unitary n)
  rw [hardRefState, diagBasisState_m, pauliMat_eq_hardBasisU_diag _ (hardRefT_compat hn)]
  have hI : (1 : Matrix (QubitVec n) (QubitVec n) ℂ) =
      hardBasisU n * Matrix.diagonal (fun _ : QubitVec n => (1 : ℂ)) * (hardBasisU n)ᴴ := by
    rw [Matrix.diagonal_one, Matrix.mul_one, hU1]
  conv_rhs => rw [hI, conj_diag_smul, conj_diag_add, conj_diag_smul]
  congr 2; ext x y
  by_cases hxy : x = y
  · subst hxy
    simp only [Matrix.diagonal_apply_eq]
    change (((2 : ℝ) ^ (-(n : ℤ)) * (1 + α * pauliZChar (hardRefT hn) x) : ℝ) : ℂ) = _
    push_cast; ring
  · simp [Matrix.diagonal_apply_ne _ hxy]

lemma hardAltState_m_eq_mul {n : ℕ} (hn : 20 ≤ n) {α : ℝ} (hα0 : 0 ≤ α) (hα : 2 * α ≤ 3 / 4)
    (j l : Fin (hardR n)) :
    (hardAltState hn hα0 hα j l).m =
      (hardRefState hn hα0 hα).m * (1 + ((2 * α : ℝ) : ℂ) • pauliMat (hardAltT hn j l)) := by
  have hU1 : hardBasisU n * (hardBasisU n)ᴴ = 1 :=
    (Matrix.mem_unitaryGroup_iff).mp (hardBasisU_mem_unitary n)
  have hU2 : (hardBasisU n)ᴴ * hardBasisU n = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp (hardBasisU_mem_unitary n)
  rw [hardAltState, hardRefState, diagBasisState_m, diagBasisState_m,
    pauliMat_eq_hardBasisU_diag _ (hardAltT_compat hn j l)]
  have hI : (1 : Matrix (QubitVec n) (QubitVec n) ℂ) =
      hardBasisU n * Matrix.diagonal (fun _ : QubitVec n => (1 : ℂ)) * (hardBasisU n)ᴴ := by
    rw [Matrix.diagonal_one, Matrix.mul_one, hU1]
  conv_rhs => rw [hI, conj_diag_smul, conj_diag_add]
  have hcollapse : ∀ d₁ d₂ : QubitVec n → ℂ,
      (hardBasisU n * Matrix.diagonal d₁ * (hardBasisU n)ᴴ) *
      (hardBasisU n * Matrix.diagonal d₂ * (hardBasisU n)ᴴ) =
      hardBasisU n * Matrix.diagonal (fun x => d₁ x * d₂ x) * (hardBasisU n)ᴴ := by
    intro d₁ d₂
    calc _ = hardBasisU n * Matrix.diagonal d₁ * ((hardBasisU n)ᴴ * hardBasisU n) *
          Matrix.diagonal d₂ * (hardBasisU n)ᴴ := by simp only [Matrix.mul_assoc]
      _ = hardBasisU n * (Matrix.diagonal d₁ * Matrix.diagonal d₂) * (hardBasisU n)ᴴ := by
          rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.diagonal_mul_diagonal]
  rw [hcollapse]
  congr 2; ext x y
  by_cases hxy : x = y
  · subst hxy
    simp only [Matrix.diagonal_apply_eq]
    change (((hardRefDist hn hα0 hα x : ℝ) * (1 + 2 * α * pauliZChar (hardAltT hn j l) x) : ℝ) : ℂ) = _
    push_cast; ring
  · simp [Matrix.diagonal_apply_ne _ hxy]

lemma hardAltState_m_eq_expand {n : ℕ} (hn : 20 ≤ n) {α : ℝ} (hα0 : 0 ≤ α) (hα : 2 * α ≤ 3 / 4)
    (j l : Fin (hardR n)) :
    (hardAltState hn hα0 hα j l).m =
      (((2 : ℝ) ^ (-(n : ℤ)) : ℝ) : ℂ) •
        (1 + (α : ℂ) • pauliMat (hardRefT hn) +
         ((2 * α : ℝ) : ℂ) • pauliMat (hardAltT hn j l) +
         ((2 * α ^ 2 : ℝ) : ℂ) • pauliMat (hardRefAltProd hn j l)) := by
  have hU1 : hardBasisU n * (hardBasisU n)ᴴ = 1 :=
    (Matrix.mem_unitaryGroup_iff).mp (hardBasisU_mem_unitary n)
  rw [hardAltState, diagBasisState_m,
    pauliMat_eq_hardBasisU_diag _ (hardRefT_compat hn),
    pauliMat_eq_hardBasisU_diag _ (hardAltT_compat hn j l),
    pauliMat_eq_hardBasisU_diag _ (hardRefAltProd_compat hn j l)]
  have hI : (1 : Matrix (QubitVec n) (QubitVec n) ℂ) =
      hardBasisU n * Matrix.diagonal (fun _ : QubitVec n => (1 : ℂ)) * (hardBasisU n)ᴴ := by
    rw [Matrix.diagonal_one, Matrix.mul_one, hU1]
  conv_rhs => rw [hI, conj_diag_smul, conj_diag_smul, conj_diag_smul,
    conj_diag_add, conj_diag_add, conj_diag_add, conj_diag_smul]
  congr 2; ext x y
  by_cases hxy : x = y
  · subst hxy
    simp only [Matrix.diagonal_apply_eq, ← pauliZChar_hardRefAltProd hn j l x]
    change ((((2 : ℝ) ^ (-(n : ℤ)) * (1 + α * pauliZChar (hardRefT hn) x)) *
      (1 + 2 * α * pauliZChar (hardAltT hn j l) x) : ℝ) : ℂ) = _
    push_cast; ring
  · simp [Matrix.diagonal_apply_ne _ hxy]

/-- Pauli trace orthogonality on `n` qubits: `Tr(P₁ P₂) = 2^n` if `P₁ = P₂` else `0`. -/
lemma pauliMat_trace_mul {n : ℕ} (P₁ P₂ : PauliString n) :
    (pauliMat P₁ * pauliMat P₂).trace = if P₁ = P₂ then (2 : ℂ) ^ n else 0 := by
  rw [pauliMat_eq_prodSingleQubitMat, pauliMat_eq_prodSingleQubitMat, prodSingleQubitMat_mul]
  have htr : ∀ M : Fin n → Matrix Qubit Qubit ℂ,
      (prodSingleQubitMat M).trace = ∏ q : Fin n, (M q).trace := by
    intro M
    simp only [Matrix.trace, Matrix.diag_apply, prodSingleQubitMat]
    exact (Fintype.prod_sum fun q b => M q b b).symm
  rw [htr]
  have h1 : ∀ a b : Pauli1, (pauli1Mat a * pauli1Mat b).trace = if a = b then (2 : ℂ) else 0 := by
    intro a b
    cases a <;> cases b <;>
      simp [pauli1Mat, Qubit.X, Qubit.Y, Qubit.Z, Matrix.trace, Fin.sum_univ_two] <;>
      norm_num
  simp_rw [h1]
  by_cases h : P₁ = P₂
  · subst h; simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ q : Fin n, P₁ q ≠ P₂ q := by
      by_contra hall; push Not at hall; exact h (funext hall)
    rcases hex with ⟨q, hq⟩
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq])

/-- Exact gradient formula for `H = λ_H Z_0` on any `X/Y/I` Pauli string `Q`. -/
lemma hardZ0Obj_grad_eq {n : ℕ} (hn : 20 ≤ n) (lamH : ℝ) (ρ : MState (QubitVec n))
    (Q : PauliString n) (hXY : ∀ q : Fin n, Q q = .I ∨ Q q = .X ∨ Q q = .Y) :
    (hardZ0Obj (by omega) lamH).grad ρ Q =
      if Q (hardSite0 hn) = .X then lamH * ρ.exp_val (pauliHerm (Function.update Q (hardSite0 hn) .Y))
      else if Q (hardSite0 hn) = .Y then -lamH * ρ.exp_val (pauliHerm (Function.update Q (hardSite0 hn) .X))
      else 0 := by
  have h1 : (hardZ0Obj (by omega) lamH).grad ρ Q =
      lamH * gradVal (pauliHerm (singleQubitPauli (hardSite0 hn) .Z)) ρ (pauliHerm Q) := by
    rw [PauliObjective.grad_eq_sum]
    change ∑ _ : Unit, lamH * gradVal (pauliHerm (singleQubitPauli (hardSite0 hn) .Z)) ρ (pauliHerm Q) = _
    rw [Fintype.sum_unique]
  rw [h1]
  set Z0 := singleQubitPauli (hardSite0 hn) .Z
  have hmul1 : ∀ (a : Pauli1) (b : Pauli1),
      (a = .X → b = .Z → pauli1Mat a * pauli1Mat b = (-Complex.I) • pauli1Mat .Y) ∧
      (a = .Y → b = .Z → pauli1Mat a * pauli1Mat b = Complex.I • pauli1Mat .X) := by
    intro a b; constructor <;> (rintro rfl rfl; ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauli1Mat, Qubit.X, Qubit.Y, Qubit.Z, Matrix.mul_apply, Fin.sum_univ_two])
  have hprod_eq : ∀ (p q' : Pauli1) (c : ℂ),
      Q (hardSite0 hn) = p →
      pauli1Mat p * pauli1Mat .Z = c • pauli1Mat q' →
      pauliMat Q * pauliMat Z0 = c • pauliMat (Function.update Q (hardSite0 hn) q') := by
    intro p q' c hQp h1c
    rw [pauliMat_eq_prodSingleQubitMat, pauliMat_eq_prodSingleQubitMat, prodSingleQubitMat_mul,
      pauliMat_eq_prodSingleQubitMat]
    ext x y
    simp only [prodSingleQubitMat, Matrix.smul_apply, smul_eq_mul]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (hardSite0 hn)),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ (hardSite0 hn)), ← mul_assoc]
    congr 1
    · have hz0 : Z0 (hardSite0 hn) = .Z := by simp [Z0, singleQubitPauli]
      simp only [hz0, hQp, h1c, Function.update_self, Matrix.smul_apply, smul_eq_mul]
    · refine Finset.prod_congr rfl fun r hr => ?_
      have hne : r ≠ hardSite0 hn := (Finset.mem_erase.mp hr).1
      have hI : pauli1Mat .I = 1 := rfl
      simp [Z0, singleQubitPauli, hne, hI]
  have hanti_of : Q (hardSite0 hn) = .X ∨ Q (hardSite0 hn) = .Y →
      pauliMat Z0 * pauliMat Q = -(pauliMat Q * pauliMat Z0) := by
    intro h0
    have hsymp : pauliSymplectic Z0 Q = 1 := by
      unfold pauliSymplectic
      rw [Finset.sum_eq_single (hardSite0 hn)]
      · rcases h0 with h | h <;> simp [Z0, singleQubitPauli, h, pauli1Symplectic, pauli1X, pauli1Z]
      · intro r _ hr; simp [Z0, singleQubitPauli, hr, pauli1Symplectic, pauli1X, pauli1Z]
      · simp
    exact pauliMat_anticomm_of_symp_one Z0 Q hsymp
  rcases hXY (hardSite0 hn) with hI | hX | hY
  · simp only [hI, reduceCtorEq, ↓reduceIte]
    have hsymp : pauliSymplectic Z0 Q = 0 := by
      unfold pauliSymplectic
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hr : r = hardSite0 hn
      · subst hr; simp [Z0, singleQubitPauli, hI, pauli1Symplectic, pauli1X, pauli1Z]
      · simp [Z0, singleQubitPauli, hr, pauli1Symplectic, pauli1X, pauli1Z]
    have hcomm : pauliMat Z0 * pauliMat Q = pauliMat Q * pauliMat Z0 := by
      have h := pauliMat_comm_or_anticomm Z0 Q; rw [hsymp] at h; simpa using h
    unfold gradVal; simp [pauliHerm_mat, hcomm]
  · simp only [hX, ↓reduceIte]
    have hQZ := hprod_eq .X .Y (-Complex.I) hX ((hmul1 .X .Z).1 rfl rfl)
    have hZQ := hanti_of (Or.inl hX)
    unfold gradVal
    simp only [pauliHerm_mat]
    rw [hZQ, sub_neg_eq_add, ← two_smul ℂ, hQZ, smul_smul, Matrix.mul_smul, smul_smul]
    have hc : (Complex.I / 2 : ℂ) * ((2 : ℂ) * -Complex.I) = 1 := by
      have := Complex.I_mul_I; linear_combination -this
    rw [hc, one_smul]; rfl
  · simp only [hY, reduceCtorEq, ↓reduceIte]
    have hQZ := hprod_eq .Y .X Complex.I hY ((hmul1 .Y .Z).2 rfl rfl)
    have hZQ := hanti_of (Or.inr hY)
    unfold gradVal
    simp only [pauliHerm_mat]
    rw [hZQ, sub_neg_eq_add, ← two_smul ℂ, hQZ, smul_smul, Matrix.mul_smul, smul_smul]
    have hc : (Complex.I / 2 : ℂ) * ((2 : ℂ) * Complex.I) = -1 := by
      have := Complex.I_mul_I; linear_combination this
    rw [hc, neg_one_smul, Matrix.trace_neg, map_neg]
    change lamH * -ρ.exp_val (pauliHerm (Function.update Q (hardSite0 hn) .X)) = _
    ring

lemma hardRefState_grad_abs {n : ℕ} (hn : 20 ≤ n) {lamH ε : ℝ} (hlamH : 0 < lamH) (hε : 0 < ε)
    (hL : 4 ≤ lamH / ε) {Q : PauliString n} (hQ : Q ∈ qubitPoolSet (evenSpin n)) :
    let α := 3 / (2 * (lamH / ε))
    have hα0 : 0 ≤ α := by positivity
    have hα : 2 * α ≤ 3 / 4 := by
      dsimp [α]; have hLp : 0 < lamH / ε := div_pos hlamH hε
      rw [show 2 * (3 / (2 * (lamH / ε))) = 3 / (lamH / ε) by field_simp [hLp.ne'], div_le_iff₀ hLp]; linarith
    |(hardZ0Obj (by omega) lamH).grad (hardRefState hn hα0 hα) Q| =
      if Q = hardRefQ hn then (3 / 2 : ℝ) * ε else 0 := by
  intro α hα0 hα
  have hXY := (Finset.mem_filter.mp hQ).2.1
  rw [hardZ0Obj_grad_eq hn lamH _ Q hXY]
  have hexp : ∀ P : PauliString n, P (hardSite0 hn) ≠ .I →
      (hardRefState hn hα0 hα).exp_val (pauliHerm P) = if P = hardRefT hn then α else 0 := by
    intro P hP0
    change RCLike.re (((hardRefState hn hα0 hα).m * pauliMat P).trace) = _
    rw [hardRefState_m_eq, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,
      Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul]
    have htr1 : (pauliMat P).trace = 0 := by
      have := pauliMat_trace_mul (fun _ => .I) P
      have hne : (fun _ : Fin n => Pauli1.I) ≠ P := fun heq => hP0 (congrFun heq (hardSite0 hn)).symm
      have h1 : pauliMat (fun _ : Fin n => Pauli1.I) = 1 := by
        rw [pauliMat_eq_prodSingleQubitMat]; exact prodSingleQubitMat_one n
      rw [h1, Matrix.one_mul] at this; simp only [hne, ↓reduceIte] at this; exact this
    have htr2 := pauliMat_trace_mul (hardRefT hn) P
    rw [htr1, zero_add, htr2]
    by_cases hPT : P = hardRefT hn
    · subst hPT
      simp only [↓reduceIte, smul_eq_mul, _root_.zpow_neg, zpow_natCast, Complex.ofReal_inv, Complex.ofReal_pow,
        Complex.ofReal_ofNat]
      have h2ne : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
      have hsimp : ((2 : ℂ) ^ n)⁻¹ * ((α : ℂ) * (2 : ℂ) ^ n) = (α : ℂ) := by
        field_simp [h2ne]
      rw [hsimp]; simp
    · have hne' : hardRefT hn ≠ P := Ne.symm hPT
      simp [hPT, hne']
  have hlamα : lamH * α = (3 / 2 : ℝ) * ε := by
    dsimp [α]; field_simp [hlamH.ne', hε.ne']
  by_cases hX : Q (hardSite0 hn) = .X
  · simp only [hX, ↓reduceIte]
    rw [hexp _ (by simp), abs_mul, abs_of_pos hlamH]
    have hiff : Function.update Q (hardSite0 hn) .Y = hardRefT hn ↔ Q = hardRefQ hn := by
      constructor
      · intro hu; funext q
        by_cases hq : q = hardSite0 hn
        · subst hq; simp [hX, hardRefQ]
        · have := congrFun hu q
          rw [Function.update_of_ne hq] at this
          rw [this]; unfold hardRefT hardRefQ; simp [hq]
      · rintro rfl; funext q
        by_cases hq : q = hardSite0 hn
        · subst hq; simp [hardRefT]
        · rw [Function.update_of_ne hq]; unfold hardRefQ hardRefT; simp [hq]
    simp only [hiff]
    by_cases hQref : Q = hardRefQ hn
    · simp [hQref, abs_of_nonneg hα0, hlamα]
    · simp [hQref]
  · by_cases hY : Q (hardSite0 hn) = .Y
    · simp only [hX, ↓reduceIte]
      simp only [hY, ↓reduceIte]
      rw [hexp _ (by simp)]
      have hneT : Function.update Q (hardSite0 hn) .X ≠ hardRefT hn := by
        intro hu; have := congrFun hu (hardSite0 hn); simp [hardRefT] at this
      have hneQ : Q ≠ hardRefQ hn := by
        intro hq; have := congrFun hq (hardSite0 hn); simp [hardRefQ, hY] at this
      simp [hneT, hneQ]
    · simp only [hX, hY, ↓reduceIte, abs_zero]
      have hneQ : Q ≠ hardRefQ hn := by
        intro hq; have := congrFun hq (hardSite0 hn); simp [hardRefQ] at this; exact hX this
      simp only [hneQ, ↓reduceIte]

lemma hardAltState_grad_abs {n : ℕ} (hn : 20 ≤ n) {lamH ε : ℝ} (hlamH : 0 < lamH) (hε : 0 < ε)
    (hL : 4 ≤ lamH / ε) (j l : Fin (hardR n)) {Q : PauliString n} (hQ : Q ∈ qubitPoolSet (evenSpin n)) :
    let α := 3 / (2 * (lamH / ε))
    have hα0 : 0 ≤ α := by positivity
    have hα : 2 * α ≤ 3 / 4 := by
      dsimp [α]; have hLp : 0 < lamH / ε := div_pos hlamH hε
      rw [show 2 * (3 / (2 * (lamH / ε))) = 3 / (lamH / ε) by field_simp [hLp.ne'], div_le_iff₀ hLp]; linarith
    |(hardZ0Obj (by omega) lamH).grad (hardAltState hn hα0 hα j l) Q| =
      if Q = hardAltQ hn j l then 3 * ε
      else if Q = hardRefQ hn then (3 / 2 : ℝ) * ε
      else 0 := by
  intro α hα0 hα
  have hXY := (Finset.mem_filter.mp hQ).2.1
  rw [hardZ0Obj_grad_eq hn lamH _ Q hXY]
  have hexp : ∀ P : PauliString n, P (hardSite0 hn) ≠ .I →
      (hardAltState hn hα0 hα j l).exp_val (pauliHerm P) =
        if P = hardAltT hn j l then 2 * α else if P = hardRefT hn then α else 0 := by
    intro P hP0
    change RCLike.re (((hardAltState hn hα0 hα j l).m * pauliMat P).trace) = _
    rw [hardAltState_m_eq_expand, Matrix.smul_mul, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul,
      Matrix.one_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.trace_smul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul]
    have htr1 : (pauliMat P).trace = 0 := by
      have := pauliMat_trace_mul (fun _ => .I) P
      have hne : (fun _ : Fin n => Pauli1.I) ≠ P := fun heq => hP0 (congrFun heq (hardSite0 hn)).symm
      have h1 : pauliMat (fun _ : Fin n => Pauli1.I) = 1 := by
        rw [pauliMat_eq_prodSingleQubitMat]; exact prodSingleQubitMat_one n
      rw [h1, Matrix.one_mul] at this; simp only [hne, ↓reduceIte] at this; exact this
    have hneProd : hardRefAltProd hn j l ≠ P := by
      intro heq; apply hP0; rw [← heq]
      have h01 : hardSite0 hn ≠ hardSpare1 hn := by intro h; have := congrArg Fin.val h; simp [hardSite0, hardSpare1] at this
      have h02 : hardSite0 hn ≠ hardSpare2 hn := by intro h; have := congrArg Fin.val h; simp [hardSite0, hardSpare2] at this
      have h03 : hardSite0 hn ≠ hardSpare3 hn := by intro h; have := congrArg Fin.val h; simp [hardSite0, hardSpare3] at this
      have h0a : hardSite0 hn ≠ hardPairA hn j := by intro h; have := congrArg Fin.val h; dsimp [hardSite0, hardPairA] at this; omega
      have h0b : hardSite0 hn ≠ hardPairB hn j := by intro h; have := congrArg Fin.val h; dsimp [hardSite0, hardPairB] at this; omega
      have h0v : hardSite0 hn ≠ hardLabelV hn l := by intro h; have := congrArg Fin.val h; dsimp [hardSite0, hardLabelV] at this; omega
      simp [hardRefAltProd, h01, h02, h03, h0a, h0b, h0v]
    have hneRT : hardRefT hn ≠ hardAltT hn j l := by
      intro heq; have h2 := congrFun heq (hardSpare1 hn)
      have ha : hardSpare1 hn ≠ hardSite0 hn := by intro h; have := congrArg Fin.val h; simp [hardSpare1, hardSite0] at this
      have hb : hardSpare1 hn ≠ hardPairA hn j := by intro h; have := congrArg Fin.val h; dsimp [hardSpare1, hardPairA] at this; omega
      have hc : hardSpare1 hn ≠ hardPairB hn j := by intro h; have := congrArg Fin.val h; dsimp [hardSpare1, hardPairB] at this; omega
      have hd : hardSpare1 hn ≠ hardLabelV hn l := by intro h; have := congrArg Fin.val h; dsimp [hardSpare1, hardLabelV] at this; omega
      simp [hardRefT, hardAltT, ha, hb, hc, hd] at h2
    rw [htr1, pauliMat_trace_mul, pauliMat_trace_mul, pauliMat_trace_mul]
    simp only [hneProd, ↓reduceIte]
    have h2ne : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
    by_cases hPA : P = hardAltT hn j l
    · subst hPA
      simp only [hneRT, ↓reduceIte, smul_eq_mul, mul_zero, add_zero, zero_add,
        _root_.zpow_neg, zpow_natCast, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat,
        Complex.ofReal_mul]
      have hsimp : ((2 : ℂ) ^ n)⁻¹ * (2 * (α : ℂ) * (2 : ℂ) ^ n) = ((2 * α : ℝ) : ℂ) := by
        push_cast; field_simp [h2ne]
      rw [hsimp]; simp
    · by_cases hPR : P = hardRefT hn
      · subst hPR
        simp only [hPA, Ne.symm hPA, ↓reduceIte, smul_eq_mul, mul_zero, add_zero, zero_add,
          _root_.zpow_neg, zpow_natCast, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat]
        have hsimp : ((2 : ℂ) ^ n)⁻¹ * ((α : ℂ) * (2 : ℂ) ^ n) = (α : ℂ) := by field_simp [h2ne]
        rw [hsimp]; simp
      · simp [hPA, hPR, Ne.symm hPA, Ne.symm hPR]
  have hlamα : lamH * α = (3 / 2 : ℝ) * ε := by dsimp [α]; field_simp [hlamH.ne', hε.ne']
  by_cases hX : Q (hardSite0 hn) = .X
  · simp only [hX, ↓reduceIte]
    rw [hexp _ (by simp), abs_mul, abs_of_pos hlamH]
    have hiffA : Function.update Q (hardSite0 hn) .Y = hardAltT hn j l ↔ Q = hardAltQ hn j l := by
      constructor
      · intro hu; funext q
        by_cases hq : q = hardSite0 hn
        · subst hq; simp [hX, hardAltQ]
        · have := congrFun hu q; rw [Function.update_of_ne hq] at this
          rw [this]; unfold hardAltT hardAltQ; simp [hq]
      · rintro rfl; funext q
        by_cases hq : q = hardSite0 hn
        · subst hq; simp [hardAltT]
        · rw [Function.update_of_ne hq]; unfold hardAltQ hardAltT; simp [hq]
    have hiffR : Function.update Q (hardSite0 hn) .Y = hardRefT hn ↔ Q = hardRefQ hn := by
      constructor
      · intro hu; funext q
        by_cases hq : q = hardSite0 hn
        · subst hq; simp [hX, hardRefQ]
        · have := congrFun hu q; rw [Function.update_of_ne hq] at this
          rw [this]; unfold hardRefT hardRefQ; simp [hq]
      · rintro rfl; funext q
        by_cases hq : q = hardSite0 hn
        · subst hq; simp [hardRefT]
        · rw [Function.update_of_ne hq]; unfold hardRefQ hardRefT; simp [hq]
    simp only [hiffA, hiffR]
    by_cases hQA : Q = hardAltQ hn j l
    · simp only [hQA, ↓reduceIte, abs_of_nonneg (by positivity : 0 ≤ 2 * α)]
      rw [show lamH * (2 * α) = 2 * (lamH * α) by ring]; linarith
    · by_cases hQR : Q = hardRefQ hn
      · simp only [hQA, ↓reduceIte]
        simp [hQR, abs_of_nonneg hα0, hlamα]
      · simp [hQA, hQR]
  · by_cases hY : Q (hardSite0 hn) = .Y
    · simp only [hX, ↓reduceIte]
      simp only [hY, ↓reduceIte]
      rw [hexp _ (by simp)]
      have hneA : Function.update Q (hardSite0 hn) .X ≠ hardAltT hn j l := by
        intro hu; have := congrFun hu (hardSite0 hn); simp [hardAltT] at this
      have hneR : Function.update Q (hardSite0 hn) .X ≠ hardRefT hn := by
        intro hu; have := congrFun hu (hardSite0 hn); simp [hardRefT] at this
      have hneQA : Q ≠ hardAltQ hn j l := by
        intro hq; have := congrFun hq (hardSite0 hn); simp [hardAltQ, hY] at this
      have hneQR : Q ≠ hardRefQ hn := by
        intro hq; have := congrFun hq (hardSite0 hn); simp [hardRefQ, hY] at this
      simp [hneA, hneR, hneQA, hneQR]
    · simp only [hX, hY, ↓reduceIte, abs_zero]
      have hneQA : Q ≠ hardAltQ hn j l := by
        intro hq; have := congrFun hq (hardSite0 hn); simp [hardAltQ] at this; exact hX this
      have hneQR : Q ≠ hardRefQ hn := by
        intro hq; have := congrFun hq (hardSite0 hn); simp [hardRefQ] at this; exact hX this
      simp only [hneQA, hneQR, ↓reduceIte]

/-- Helper: `ε`-optimal selection on `hardRefState` uniquely identifies `hardRefQ`. -/
lemma hardRef_selection_unique {n : ℕ} (hn : 20 ≤ n) {lamH ε : ℝ} (hlamH : 0 < lamH) (hε : 0 < ε)
    (hL : 4 ≤ lamH / ε) {out : PauliString n} (hout : out ∈ qubitPoolSet (evenSpin n))
    (hopt : ∀ Q ∈ qubitPoolSet (evenSpin n),
      let α := 3 / (2 * (lamH / ε))
      have hα0 : 0 ≤ α := by positivity
      have hα : 2 * α ≤ 3 / 4 := by
        dsimp [α]; have hLp : 0 < lamH / ε := div_pos hlamH hε
        rw [show 2 * (3 / (2 * (lamH / ε))) = 3 / (lamH / ε) by field_simp [hLp.ne'], div_le_iff₀ hLp]; linarith
      |(hardZ0Obj (by omega) lamH).grad (hardRefState hn hα0 hα) Q| ≤
        |(hardZ0Obj (by omega) lamH).grad (hardRefState hn hα0 hα) out| + ε) :
    out = hardRefQ hn := by
  by_contra hne
  have h1 := hopt (hardRefQ hn) (hardRefQ_mem_qubitPool hn)
  dsimp only at h1
  have hg1 := hardRefState_grad_abs hn hlamH hε hL (hardRefQ_mem_qubitPool hn)
  have hg2 := hardRefState_grad_abs hn hlamH hε hL hout
  dsimp only at hg1 hg2
  rw [hg1, hg2] at h1
  simp only [↓reduceIte, hne] at h1
  linarith

/-- Helper: `ε`-optimal selection on `hardAltState j l` uniquely identifies `hardAltQ j l`. -/
lemma hardAlt_selection_unique {n : ℕ} (hn : 20 ≤ n) {lamH ε : ℝ} (hlamH : 0 < lamH) (hε : 0 < ε)
    (hL : 4 ≤ lamH / ε) (j l : Fin (hardR n)) {out : PauliString n}
    (hout : out ∈ qubitPoolSet (evenSpin n))
    (hopt : ∀ Q ∈ qubitPoolSet (evenSpin n),
      let α := 3 / (2 * (lamH / ε))
      have hα0 : 0 ≤ α := by positivity
      have hα : 2 * α ≤ 3 / 4 := by
        dsimp [α]; have hLp : 0 < lamH / ε := div_pos hlamH hε
        rw [show 2 * (3 / (2 * (lamH / ε))) = 3 / (lamH / ε) by field_simp [hLp.ne'], div_le_iff₀ hLp]; linarith
      |(hardZ0Obj (by omega) lamH).grad (hardAltState hn hα0 hα j l) Q| ≤
        |(hardZ0Obj (by omega) lamH).grad (hardAltState hn hα0 hα j l) out| + ε) :
    out = hardAltQ hn j l := by
  by_contra hne
  have h1 := hopt (hardAltQ hn j l) (hardAltQ_mem_qubitPool hn j l)
  dsimp only at h1
  have hg1 := hardAltState_grad_abs hn hlamH hε hL j l (hardAltQ_mem_qubitPool hn j l)
  have hg2 := hardAltState_grad_abs hn hlamH hε hL j l hout
  dsimp only at hg1 hg2
  rw [hg1, hg2] at h1
  simp only [↓reduceIte, hne] at h1
  split_ifs at h1 <;> linarith

/-- **Unrestricted-batch lower bound for the spin-parity qubit pool (`app_qubits.tex:31–68`):**
    For `n ≥ 20`, `L = λ_H / ε ≥ 4`, `0 < δ ≤ 1/3`, `H = λ_H Z_0`, `spin = evenSpin n`,
    and ANY batch size `B : ℕ`, EVERY adaptive `B`-copy protocol solving `ε`-optimal qubit-pool
    selection (or full-list estimation to error `≤ ε / 2`) with probability at least `1 - δ` on
    all unknown `n`-qubit states requires `Ω(L^2 * paperLog(n / δ))` expected copies. -/
theorem qubit_pool_unrestricted_lb {n : ℕ} (hn : 20 ≤ n) {lamH ε δ : ℝ}
    (hlamH : 0 < lamH) (hε : 0 < ε) (hL : 4 ≤ lamH / ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 3) (B : ℕ) :
    let H := hardZ0Obj (by omega) lamH
    let L := lamH / ε
    (∀ (P : AdaptiveBatchProtocol (QubitVec n) (PauliString n) B),
      (∀ ρ : MState (QubitVec n),
        probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => AdaptiveBatchProtocol.transcriptOut t ∈ qubitPoolSet (evenSpin n) ∧
            ∀ Q ∈ qubitPoolSet (evenSpin n),
              |H.grad ρ Q| ≤ |H.grad ρ (AdaptiveBatchProtocol.transcriptOut t)| + ε) ≥ 1 - δ) →
      ∃ ρ : MState (QubitVec n),
        (1 / 200 : ℝ) * L ^ 2 * paperLog ((n : ℝ) / δ) ≤
          AdaptiveBatchProtocol.expectedCopies P ρ) ∧
    (∀ (P : AdaptiveBatchProtocol (QubitVec n) (PauliString n → ℝ) B),
      (∀ ρ : MState (QubitVec n),
        probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ∀ Q ∈ qubitPoolSet (evenSpin n),
            |(AdaptiveBatchProtocol.transcriptOut t) Q - H.grad ρ Q| ≤ ε / 2) ≥ 1 - δ) →
      ∃ ρ : MState (QubitVec n),
        (1 / 200 : ℝ) * L ^ 2 * paperLog ((n : ℝ) / δ) ≤
          AdaptiveBatchProtocol.expectedCopies P ρ) := by
  classical
  intro H L
  have hLpos : 0 < L := div_pos hlamH hε
  let α : ℝ := 3 / (2 * L)
  have hα0 : 0 ≤ α := by positivity
  have hα : 2 * α ≤ 3 / 4 := by
    dsimp [α]; rw [show 2 * (3 / (2 * L)) = 3 / L by field_simp [hLpos.ne'], div_le_iff₀ hLpos]; linarith
  let ρRef := hardRefState hn hα0 hα
  let ρAlt (j l : Fin (hardR n)) := hardAltState hn hα0 hα j l
  have hr2 : 2 ≤ hardR n := hardR_ge_two hn
  have hr_pos : (0 : ℝ) < (hardR n : ℝ) := by exact_mod_cast (by omega : 0 < hardR n)
  have hsel : ∀ (P : AdaptiveBatchProtocol (QubitVec n) (PauliString n) B),
      (∀ ρ : MState (QubitVec n),
        probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => AdaptiveBatchProtocol.transcriptOut t ∈ qubitPoolSet (evenSpin n) ∧
            ∀ Q ∈ qubitPoolSet (evenSpin n),
              |H.grad ρ Q| ≤ |H.grad ρ (AdaptiveBatchProtocol.transcriptOut t)| + ε) ≥ 1 - δ) →
      ∃ ρ : MState (QubitVec n),
        (1 / 200 : ℝ) * L ^ 2 * paperLog ((n : ℝ) / δ) ≤
          AdaptiveBatchProtocol.expectedCopies P ρ := by
    intro P hP
    let lawRef := AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρRef)
    -- Under `ρRef`, `out = hardRefQ` with prob ≥ `1 - δ`, so `∑_{j,l} Pr_*(out = hardAltQ j l) ≤ δ`
    have href_hit : 1 - δ ≤ probEvent lawRef (fun t => AdaptiveBatchProtocol.transcriptOut t = hardRefQ hn) :=
      (hP ρRef).trans (probEvent_mono _ fun t ht => hardRef_selection_unique hn hlamH hε hL ht.1 ht.2)
    have hsum_alt : ∑ jl : Fin (hardR n) × Fin (hardR n),
        probEvent lawRef (fun t => AdaptiveBatchProtocol.transcriptOut t = hardAltQ hn jl.1 jl.2) ≤ δ := by
      have hdisj : ∀ jl : Fin (hardR n) × Fin (hardR n),
          ∀ t : AdaptiveBatchProtocol.Transcript P, AdaptiveBatchProtocol.transcriptOut t = hardAltQ hn jl.1 jl.2 →
            AdaptiveBatchProtocol.transcriptOut t ≠ hardRefQ hn := fun jl t ht => by
        rw [ht]; exact (hardRefQ_ne_hardAltQ hn jl.1 jl.2).symm
      have hsum_eq : ∑ jl : Fin (hardR n) × Fin (hardR n),
          probEvent lawRef (fun t => AdaptiveBatchProtocol.transcriptOut t = hardAltQ hn jl.1 jl.2) =
          probEvent lawRef (fun t => ∃ jl : Fin (hardR n) × Fin (hardR n),
            AdaptiveBatchProtocol.transcriptOut t = hardAltQ hn jl.1 jl.2) := by
        rw [probEvent_eq_expect]
        simp_rw [probEvent_eq_expect]
        unfold probExpect
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Finset.mul_sum]
        congr 1
        by_cases hex : ∃ jl : Fin (hardR n) × Fin (hardR n),
            AdaptiveBatchProtocol.transcriptOut t = hardAltQ hn jl.1 jl.2
        · rcases hex with ⟨jl₀, hjl₀⟩
          simp only [show ∃ jl : Fin (hardR n) × Fin (hardR n),
            AdaptiveBatchProtocol.transcriptOut t = hardAltQ hn jl.1 jl.2 from ⟨jl₀, hjl₀⟩, ↓reduceIte]
          rw [Finset.sum_eq_single jl₀]
          · simp [hjl₀]
          · intro jl _ hne
            have hne' : AdaptiveBatchProtocol.transcriptOut t ≠ hardAltQ hn jl.1 jl.2 := by
              intro h; exact hne (Prod.ext (hardAltQ_injective hn (h.symm.trans hjl₀)).1
                (hardAltQ_injective hn (h.symm.trans hjl₀)).2)
            simp [hne']
          · simp
        · simp only [hex, ↓reduceIte]
          refine Finset.sum_eq_zero fun jl _ => ?_
          have hne : AdaptiveBatchProtocol.transcriptOut t ≠ hardAltQ hn jl.1 jl.2 :=
            fun h => hex ⟨jl, h⟩
          simp [hne]
      rw [hsum_eq]
      have hsub : probEvent lawRef (fun t => ∃ jl : Fin (hardR n) × Fin (hardR n),
            AdaptiveBatchProtocol.transcriptOut t = hardAltQ hn jl.1 jl.2) ≤
          probEvent lawRef (fun t => ¬ (AdaptiveBatchProtocol.transcriptOut t = hardRefQ hn)) :=
        probEvent_mono _ fun t ⟨jl, hjl⟩ => hdisj jl t hjl
      rw [probEvent_compl] at hsub
      linarith
    -- Pigeonhole: pick `(j, l)` with `Pr_*(out = hardAltQ j l) ≤ δ / r^2`
    have hex_jl : ∃ jl : Fin (hardR n) × Fin (hardR n),
        probEvent lawRef (fun t => AdaptiveBatchProtocol.transcriptOut t = hardAltQ hn jl.1 jl.2) ≤
          δ / (hardR n : ℝ) ^ 2 := by
      by_contra hall; push Not at hall
      have hgt : (Finset.univ : Finset (Fin (hardR n) × Fin (hardR n))).Nonempty :=
        ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
      have hlt := Finset.sum_lt_sum_of_nonempty hgt fun jl _ => hall jl
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_mul, ← sq, mul_div_cancel₀ _ (pow_ne_zero 2 hr_pos.ne')] at hlt
      linarith
    rcases hex_jl with ⟨⟨j, l⟩, hb_le⟩
    refine ⟨ρAlt j l, ?_⟩
    let lawAlt := AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply (ρAlt j l))
    -- Single-step AbsCont & KL ≤ 4 α^2 k via classical simulation + Markov DPI + product KL
    have hac_step : ∀ (k : ℕ) (hk : k ≤ B) (m : ℕ) (Λ : POVM (Fin m) (Fin k → QubitVec n)),
        AbsCont (Λ.measure (AdaptiveBatchProtocol.iidSupply (ρAlt j l) k hk))
                (Λ.measure (AdaptiveBatchProtocol.iidSupply ρRef k hk)) := by
      intro k _ m Λ
      change AbsCont (Λ.measure ((hardAltState hn hα0 hα j l) ⊗ᴹ^ k))
        (Λ.measure ((hardRefState hn hα0 hα) ⊗ᴹ^ k))
      unfold hardAltState hardRefState
      rw [povm_measure_diagBasisState_pow, povm_measure_diagBasisState_pow]
      refine probMix_absCont (fun x hx0 => ?_) _
      rw [probProdPi_apply] at hx0
      rcases Finset.prod_eq_zero_iff.mp hx0 with ⟨c, _, hc0⟩
      exact False.elim ((hardRefDist_pos hn hα0 hα (x c)).ne' hc0)
    have hkl_step : ∀ (k : ℕ) (hk : k ≤ B) (m : ℕ) (Λ : POVM (Fin m) (Fin k → QubitVec n)),
        klDiv (Λ.measure (AdaptiveBatchProtocol.iidSupply (ρAlt j l) k hk))
              (Λ.measure (AdaptiveBatchProtocol.iidSupply ρRef k hk)) ≤ (4 * α ^ 2) * (k : ℝ) := by
      intro k _ m Λ
      change klDiv (Λ.measure ((hardAltState hn hα0 hα j l) ⊗ᴹ^ k))
        (Λ.measure ((hardRefState hn hα0 hα) ⊗ᴹ^ k)) ≤ _
      unfold hardAltState hardRefState
      rw [povm_measure_diagBasisState_pow, povm_measure_diagBasisState_pow]
      have hac1 : AbsCont (hardAltDist hn hα0 hα j l) (hardRefDist hn hα0 hα) :=
        fun x h0 => False.elim ((hardRefDist_pos hn hα0 hα x).ne' h0)
      have hac_k : AbsCont (probProdPi (fun _ : Fin k => hardAltDist hn hα0 hα j l))
          (probProdPi (fun _ : Fin k => hardRefDist hn hα0 hα)) := by
        intro x hx0; rw [probProdPi_apply] at hx0
        rcases Finset.prod_eq_zero_iff.mp hx0 with ⟨c, _, hc0⟩
        exact False.elim ((hardRefDist_pos hn hα0 hα (x c)).ne' hc0)
      calc klDiv _ _ ≤ klDiv (probProdPi (fun _ : Fin k => hardAltDist hn hα0 hα j l))
            (probProdPi (fun _ : Fin k => hardRefDist hn hα0 hα)) := klDiv_probMix_le hac_k _
        _ = (k : ℝ) * klDiv (hardAltDist hn hα0 hα j l) (hardRefDist hn hα0 hα) :=
            klDiv_probProdPi_const hac1 k
        _ ≤ (k : ℝ) * (4 * α ^ 2) := mul_le_mul_of_nonneg_left (klDiv_hardAlt_hardRef_le hn hα0 hα j l) (Nat.cast_nonneg k)
        _ = (4 * α ^ 2) * (k : ℝ) := mul_comm _ _
    have hchain := AdaptiveBatchProtocol.adaptive_kl_chain_rule P
      (AdaptiveBatchProtocol.iidSupply (ρAlt j l)) (AdaptiveBatchProtocol.iidSupply ρRef)
      (4 * α ^ 2) hac_step hkl_step
    have hac_full := AdaptiveBatchProtocol.transcriptLaw_absCont P
      (AdaptiveBatchProtocol.iidSupply (ρAlt j l)) (AdaptiveBatchProtocol.iidSupply ρRef) hac_step
    let E : AdaptiveBatchProtocol.Transcript P → Prop :=
      fun t => AdaptiveBatchProtocol.transcriptOut t = hardAltQ hn j l
    have hdpi := binary_dpi_kl hac_full E
    set a := probEvent lawAlt E
    set b := probEvent lawRef E
    have ha_ge : (2 / 3 : ℝ) ≤ a := by
      have h1 : 1 - δ ≤ a :=
        (hP (ρAlt j l)).trans (probEvent_mono _ fun t ht => hardAlt_selection_unique hn hlamH hε hL j l ht.1 ht.2)
      linarith
    have ha_le1 : a ≤ 1 := probEvent_le_one _ _
    have hb_pos : 0 < b := by
      have hb_nn : 0 ≤ b := probEvent_nonneg _ _
      apply lt_of_le_of_ne hb_nn
      intro h0
      have hq0 : ∀ t ∈ Finset.univ.filter E, (lawRef t : ℝ) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => prob_nonneg _ _).mp h0.symm
      have ha0 : a = 0 := Finset.sum_eq_zero fun t ht => hac_full t (hq0 t ht)
      linarith
    have hr2_ge4 : (4 : ℝ) ≤ (hardR n : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (hardR n : ℝ) := by exact_mod_cast hr2
      nlinarith
    have hb_lt1 : b < 1 := by
      have : δ / (hardR n : ℝ) ^ 2 ≤ (1 / 3) / 4 := div_le_div₀ (by norm_num) hδ1 (by norm_num) hr2_ge4
      linarith
    have hbin := binaryKL_ge_mul_log_inv (by linarith) ha_le1 hb_pos hb_lt1
    have hinv_ge : (hardR n : ℝ) ^ 2 / δ ≤ 1 / b := by
      rw [div_le_div_iff₀ hδ0 hb_pos, one_mul, ← le_div_iff₀' (pow_pos hr_pos 2)]
      exact hb_le
    have hlog_b : Real.log ((hardR n : ℝ) ^ 2 / δ) ≤ Real.log (1 / b) :=
      Real.log_le_log (by positivity) hinv_ge
    -- Since `r ≥ 2` and `δ ≤ 1/3`, `8 ≤ r^2 / δ` and `n / δ ≤ (r^2 / δ)^2`, so `binaryKL a b ≥ (1/12) paperLog(n/δ)`
    have h8_le : (8 : ℝ) ≤ (hardR n : ℝ) ^ 2 / δ := by
      rw [le_div_iff₀ hδ0]; nlinarith
    have hlog2_le : Real.log 2 ≤ (1 / 3 : ℝ) * Real.log ((hardR n : ℝ) ^ 2 / δ) := by
      have h := Real.log_le_log (by norm_num) h8_le
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at h
      push_cast at h; linarith
    have hnd_sq : (n : ℝ) / δ ≤ ((hardR n : ℝ) ^ 2 / δ) ^ 2 := by
      have hn12 : (n : ℝ) ≤ 12 * (hardR n : ℝ) := by exact_mod_cast n_le_twelve_hardR hn
      have hr2' : (2 : ℝ) ≤ (hardR n : ℝ) := by exact_mod_cast hr2
      rw [div_pow, div_le_div_iff₀ hδ0 (pow_pos hδ0 2)]
      have h12 : 12 * δ ≤ (hardR n : ℝ) ^ 3 := by nlinarith [sq_nonneg ((hardR n : ℝ) - 2)]
      nlinarith [mul_le_mul_of_nonneg_left h12 hr_pos.le, mul_le_mul_of_nonneg_right hn12 (sq_nonneg δ)]
    have hlog_nd : Real.log ((n : ℝ) / δ) ≤ 2 * Real.log ((hardR n : ℝ) ^ 2 / δ) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have h := Real.log_le_log (div_pos hn_pos hδ0) hnd_sq
      rw [Real.log_pow] at h; push_cast at h; linarith
    have hpl_le : paperLog ((n : ℝ) / δ) ≤ 2 * Real.log ((n : ℝ) / δ) := by
      have hnd_ge2 : (2 : ℝ) ≤ (n : ℝ) / δ := by
        have : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        rw [le_div_iff₀ hδ0]; nlinarith
      have hlogb_ge1 : (1 : ℝ) ≤ Real.logb 2 ((n : ℝ) / δ) := by
        rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
        exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hnd_ge2
      unfold paperLog
      rw [max_eq_right hlogb_ge1, Real.logb]
      have hln2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have he4 : Real.exp 1 ≤ (2 : ℝ) ^ 2 := by
          have := real_exp_one_le_four; linarith
        have hlog := Real.log_le_log (Real.exp_pos 1) he4
        rw [Real.log_exp, Real.log_pow] at hlog; push_cast at hlog; linarith
      rw [div_le_iff₀ (Real.log_pos one_lt_two)]
      have hlog_nn : 0 ≤ Real.log ((n : ℝ) / δ) := Real.log_nonneg (by linarith)
      nlinarith
    have hlow : (1 / 12 : ℝ) * paperLog ((n : ℝ) / δ) ≤ binaryKL a b := by
      have hlog_nn : 0 ≤ Real.log ((hardR n : ℝ) ^ 2 / δ) := Real.log_nonneg (by linarith)
      have ha_mul : (2 / 3 : ℝ) * Real.log ((hardR n : ℝ) ^ 2 / δ) ≤ a * Real.log (1 / b) :=
        mul_le_mul ha_ge hlog_b hlog_nn (by linarith)
      linarith [hbin, ha_mul, hlog2_le, hlog_nd, hpl_le]
    have hrate : 4 * α ^ 2 = 9 / L ^ 2 := by dsimp [α]; field_simp [hLpos.ne']; ring
    rw [hrate] at hchain
    have hcomb : (1 / 12 : ℝ) * paperLog ((n : ℝ) / δ) ≤
        (9 / L ^ 2) * AdaptiveBatchProtocol.expectedCopies P (ρAlt j l) :=
      hlow.trans (hdpi.trans hchain)
    have hmul := mul_le_mul_of_nonneg_left hcomb (sq_nonneg L)
    have hsimp : L ^ 2 * ((9 / L ^ 2) * AdaptiveBatchProtocol.expectedCopies P (ρAlt j l)) =
        9 * AdaptiveBatchProtocol.expectedCopies P (ρAlt j l) := by
      field_simp [hLpos.ne']
    rw [hsimp] at hmul
    have hnn : 0 ≤ L ^ 2 * paperLog ((n : ℝ) / δ) := mul_nonneg (sq_nonneg L) (paperLog_pos _).le
    linarith
  refine ⟨hsel, ?_⟩
  intro P hP
  have hne : (qubitPoolSet (evenSpin n)).Nonempty := ⟨hardRefQ hn, hardRefQ_mem_qubitPool hn⟩
  let pickMax : (PauliString n → ℝ) → PauliString n := fun est =>
    Classical.choose (Finset.exists_max_image (qubitPoolSet (evenSpin n)) (fun Q => |est Q|) hne)
  have hselP := hsel (protocolMap pickMax P) fun ρ => by
    rw [ge_iff_le, probEvent_protocolMap (E := fun out : PauliString n =>
      out ∈ qubitPoolSet (evenSpin n) ∧
        ∀ Q ∈ qubitPoolSet (evenSpin n), |H.grad ρ Q| ≤ |H.grad ρ out| + ε)]
    refine (hP ρ).trans (probEvent_mono _ fun t hok => ?_)
    set est := AdaptiveBatchProtocol.transcriptOut t
    have hspec := Classical.choose_spec (Finset.exists_max_image (qubitPoolSet (evenSpin n)) (fun Q => |est Q|) hne)
    refine ⟨hspec.1, fun Q hQ => ?_⟩
    have hmax := hspec.2 Q hQ
    have h1 := abs_sub_abs_le_abs_sub (H.grad ρ Q) (est Q)
    have h2 := abs_sub_abs_le_abs_sub (est (pickMax est)) (H.grad ρ (pickMax est))
    have he1 : |H.grad ρ Q - est Q| ≤ ε / 2 := by rw [abs_sub_comm]; exact hok Q hQ
    have he2 : |est (pickMax est) - H.grad ρ (pickMax est)| ≤ ε / 2 := hok (pickMax est) hspec.1
    linarith
  rcases hselP with ⟨ρ, hρ⟩
  refine ⟨ρ, hρ.trans (le_of_eq ?_)⟩
  -- `protocolMap` uses the exact same expected copies as `P`
  have hmap_exp : ∀ (Q : AdaptiveBatchProtocol (QubitVec n) (PauliString n → ℝ) B),
      AdaptiveBatchProtocol.expectedCopies (protocolMap pickMax Q) ρ =
        AdaptiveBatchProtocol.expectedCopies Q ρ := by
    intro Q
    induction Q with
    | halt o =>
        simp [protocolMap, protocolBind, AdaptiveBatchProtocol.expectedCopies,
          AdaptiveBatchProtocol.expectedCopiesSupply_halt]
    | step k hk m hm Λ next ih =>
        simp only [protocolMap, protocolBind, AdaptiveBatchProtocol.expectedCopies,
          AdaptiveBatchProtocol.expectedCopiesSupply_step]
        congr 1; congr 1; funext y; exact ih y
  exact hmap_exp P

/-! ### 6.3 Complete-Commuting-Group Restriction: Matching `Θ(n L^2 log(n/δ))` UB & LB (`app_qubits.tex:70–108`) -/

/-- A qubit pool word belonging to commuting group `(qEx, isY)`:
    has the exceptional letter (`Y` if `isY = true`, `X` if `isY = false`) at site `qEx`
    and the opposite letter on all other sites in its support. -/
def IsQubitGroupWord {n : ℕ} (spin : Fin n → Bool) (qEx : Fin n) (isY : Bool)
    (Q : PauliString n) : Prop :=
  IsQubitPoolWord spin Q ∧
  Q qEx = (if isY then .Y else .X) ∧
  ∀ q ∈ pauliSupport Q, q ≠ qEx → Q q = (if isY then .X else .Y)

instance {n : ℕ} (spin : Fin n → Bool) (qEx : Fin n) (isY : Bool) (Q : PauliString n) :
    Decidable (IsQubitGroupWord spin qEx isY Q) := by
  unfold IsQubitGroupWord; infer_instance

/-- Weight-four qubit pool word belonging to commuting group `(qEx, isY)`. -/
def IsWeight4GroupWord {n : ℕ} (spin : Fin n → Bool) (qEx : Fin n) (isY : Bool)
    (Q : PauliString n) : Prop :=
  IsQubitGroupWord spin qEx isY Q ∧ (pauliSupport Q).card = 4

/-- Classical 0-copy coin-flip POVM on `Fin 0 → d` realizing `p : ProbDistribution (Fin m)`. -/
def classicalCoinPOVM {d : Type} [Fintype d] [DecidableEq d] {m : ℕ}
    (p : ProbDistribution (Fin m)) : POVM (Fin m) (Fin 0 → d) where
  mats := fun y => (p y : ℝ) • (1 : HermitianMat (Fin 0 → d) ℂ)
  nonneg := fun y => smul_nonneg (prob_nonneg p y) (HermitianMat.zero_le_iff.mpr Matrix.PosSemidef.one)
  normalized := by rw [← Finset.sum_smul, p.normalized, one_smul]

lemma classicalCoinPOVM_measure {d : Type} [Fintype d] [DecidableEq d] {m : ℕ}
    (p : ProbDistribution (Fin m)) (σ : MState (Fin 0 → d)) :
    (classicalCoinPOVM p).measure σ = p := by
  ext y
  change ⟪(p y : ℝ) • (1 : HermitianMat (Fin 0 → d) ℂ), σ.M⟫ = (p y : ℝ)
  rw [real_inner_smul_left, real_inner_comm]
  change (p y : ℝ) * σ.exp_val 1 = (p y : ℝ)
  rw [σ.exp_val_one, mul_one]

/-- Complete-commuting-group compatibility for a 1-copy POVM `Λ` at pivot term `a` and group
    `(qEx, isY)` (`app_qubits.tex:70–77`): `a` is a nonidentity term with nonzero coefficient,
    and every effect of `Λ` commutes with every nonzero commutator `Q P_a` for all permitted
    weight-four words `Q` in group `(qEx, isY)` (equivalently, `Λ` resolves the joint eigenspaces
    of all nonzero commutators in the group, allowing arbitrary refinements inside each eigenspace). -/
def CompleteGroupCompatible {n : ℕ} (spin : Fin n → Bool) (H : PauliObjective n)
    (a : H.ι) (qEx : Fin n) (isY : Bool) {m : ℕ}
    (Λ : POVM (Fin m) (Fin 1 → QubitVec n)) : Prop :=
  H.coeff a ≠ 0 ∧ H.pauli a ≠ (fun _ => .I) ∧
  ∀ (Q : PauliString n), IsWeight4GroupWord spin qEx isY Q →
    pauliSymplectic Q (H.pauli a) = 1 →
    ∀ y : Fin m,
      let E := (Λ.mats y).mat.submatrix (equivFin1 (QubitVec n)).symm (equivFin1 (QubitVec n)).symm
      let C := pauliMat Q * pauliMat (H.pauli a)
      E * C = C * E

/-- Adaptive single-copy protocol restricted to resolving complete commuting groups on every
    quantum shot, with arbitrary adaptive classical randomization (`coin` steps cost 0 copies)
    (`app_qubits.tex:70–77`). -/
inductive CompleteGroupProtocol (n : ℕ) (spin : Fin n → Bool) (H : PauliObjective n) (Out : Type) : Type
  | halt (out : Out) : CompleteGroupProtocol n spin H Out
  | coin (m : ℕ) (hm : 0 < m) (p : ProbDistribution (Fin m))
      (next : Fin m → CompleteGroupProtocol n spin H Out) : CompleteGroupProtocol n spin H Out
  | step (a : H.ι) (qEx : Fin n) (isY : Bool) (m : ℕ) (hm : 0 < m)
      (Λ : POVM (Fin m) (Fin 1 → QubitVec n))
      (hcompat : CompleteGroupCompatible spin H a qEx isY Λ)
      (next : Fin m → CompleteGroupProtocol n spin H Out) : CompleteGroupProtocol n spin H Out

/-- Embedding of `CompleteGroupProtocol` into `AdaptiveBatchProtocol _ Out 1`. -/
def CompleteGroupProtocol.toAdaptiveBatch {n : ℕ} {spin : Fin n → Bool} {H : PauliObjective n}
    {Out : Type} : CompleteGroupProtocol n spin H Out → AdaptiveBatchProtocol (QubitVec n) Out 1
  | .halt out => .halt out
  | .coin m hm p next =>
      .step 0 (by omega) m hm (classicalCoinPOVM p) (fun y => (next y).toAdaptiveBatch)
  | .step _ _ _ m hm Λ _ next =>
      .step 1 le_rfl m hm Λ (fun y => (next y).toAdaptiveBatch)

/-- Monadic bind on `CompleteGroupProtocol`. -/
def CompleteGroupProtocol.bind {n : ℕ} {spin : Fin n → Bool} {H : PauliObjective n}
    {O₁ O₂ : Type} :
    CompleteGroupProtocol n spin H O₁ → (O₁ → CompleteGroupProtocol n spin H O₂) →
      CompleteGroupProtocol n spin H O₂
  | .halt o, f => f o
  | .coin m hm p next, f => .coin m hm p (fun y => (next y).bind f)
  | .step a qEx isY m hm Λ hc next, f => .step a qEx isY m hm Λ hc (fun y => (next y).bind f)

/-- Output postprocessing map on `CompleteGroupProtocol`. -/
def CompleteGroupProtocol.map {n : ℕ} {spin : Fin n → Bool} {H : PauliObjective n}
    {O₁ O₂ : Type} (g : O₁ → O₂) :
    CompleteGroupProtocol n spin H O₁ → CompleteGroupProtocol n spin H O₂
  | .halt o => .halt (g o)
  | .coin m hm p next => .coin m hm p (fun y => (next y).map g)
  | .step a qEx isY m hm Λ hc next => .step a qEx isY m hm Λ hc (fun y => (next y).map g)

lemma CompleteGroupProtocol.bind_toAdaptiveBatch {n : ℕ} {spin : Fin n → Bool} {H : PauliObjective n}
    {O₁ O₂ : Type} (P : CompleteGroupProtocol n spin H O₁)
    (f : O₁ → CompleteGroupProtocol n spin H O₂) :
    (P.bind f).toAdaptiveBatch = protocolBind P.toAdaptiveBatch (fun o => (f o).toAdaptiveBatch) := by
  induction P with
  | halt o => rfl
  | coin m hm p next ih => simp only [bind, toAdaptiveBatch, protocolBind]; congr 1; funext y; exact ih y
  | step a qEx isY m hm Λ hc next ih =>
      simp only [bind, toAdaptiveBatch, protocolBind]; congr 1; funext y; exact ih y

lemma CompleteGroupProtocol.map_toAdaptiveBatch {n : ℕ} {spin : Fin n → Bool} {H : PauliObjective n}
    {O₁ O₂ : Type} (g : O₁ → O₂) (P : CompleteGroupProtocol n spin H O₁) :
    (P.map g).toAdaptiveBatch = protocolMap g P.toAdaptiveBatch := by
  induction P with
  | halt o => rfl
  | coin m hm p next ih => simp only [map, toAdaptiveBatch, protocolMap]; congr 1; funext y; exact ih y
  | step a qEx isY m hm Λ hc next ih =>
      simp only [map, toAdaptiveBatch, protocolMap]; congr 1; funext y; exact ih y

/-- Sequential composition of `r` `CompleteGroupProtocol`s. -/
def CompleteGroupProtocol.seqFin {n : ℕ} {spin : Fin n → Bool} {H : PauliObjective n} {Out : Type} :
    ∀ {r : ℕ}, (Fin r → CompleteGroupProtocol n spin H Out) →
      CompleteGroupProtocol n spin H (Fin r → Out)
  | 0, _ => .halt (fun i => Fin.elim0 i)
  | _ + 1, P =>
      (P 0).bind fun o0 =>
        (CompleteGroupProtocol.seqFin (fun k => P k.succ)).map (Fin.cons (α := fun _ => Out) o0)

lemma CompleteGroupProtocol.seqFin_toAdaptiveBatch {n : ℕ} {spin : Fin n → Bool}
    {H : PauliObjective n} {Out : Type} :
    ∀ {r : ℕ} (P : Fin r → CompleteGroupProtocol n spin H Out),
      (CompleteGroupProtocol.seqFin P).toAdaptiveBatch =
        protocolSeqFin (fun i => (P i).toAdaptiveBatch)
  | 0, _ => rfl
  | _ + 1, P => by
      simp only [seqFin, bind_toAdaptiveBatch, map_toAdaptiveBatch, protocolSeqFin]
      congr 1; funext o0; congr 1
      exact seqFin_toAdaptiveBatch (fun k => P k.succ)

/-- Every word in `qubitPoolSet spin` belongs to at least one of the `2n` commuting groups. -/
lemma exists_qubitGroup_of_mem {n : ℕ} {spin : Fin n → Bool} {Q : PauliString n}
    (hQ : Q ∈ qubitPoolSet spin) :
    ∃ (qEx : Fin n) (isY : Bool), IsQubitGroupWord spin qEx isY Q := by
  have hspec := (Finset.mem_filter.mp hQ).2
  have hXY := hspec.1
  rcases hspec.2.2.2 with ⟨_, _, hY1⟩ | ⟨_, ⟨hY1, _⟩ | ⟨hX1, _⟩⟩
  · rcases Finset.card_eq_one.mp hY1 with ⟨q0, hq0⟩
    refine ⟨q0, true, hspec, ?_, ?_⟩
    · have hm : q0 ∈ Finset.univ.filter (fun q => Q q = .Y) := by rw [hq0]; exact Finset.mem_singleton_self q0
      exact (Finset.mem_filter.mp hm).2
    · intro q hq hne
      have hqI : Q q ≠ .I := (Finset.mem_filter.mp hq).2
      have hqY : Q q ≠ .Y := fun hY => hne (Finset.mem_singleton.mp (hq0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hY⟩))
      rcases hXY q with h | h | h
      · exact False.elim (hqI h)
      · simpa using h
      · exact False.elim (hqY h)
  · rcases Finset.card_eq_one.mp hY1 with ⟨q0, hq0⟩
    refine ⟨q0, true, hspec, ?_, ?_⟩
    · have hm : q0 ∈ Finset.univ.filter (fun q => Q q = .Y) := by rw [hq0]; exact Finset.mem_singleton_self q0
      exact (Finset.mem_filter.mp hm).2
    · intro q hq hne
      have hqI : Q q ≠ .I := (Finset.mem_filter.mp hq).2
      have hqY : Q q ≠ .Y := fun hY => hne (Finset.mem_singleton.mp (hq0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hY⟩))
      rcases hXY q with h | h | h
      · exact False.elim (hqI h)
      · simpa using h
      · exact False.elim (hqY h)
  · rcases Finset.card_eq_one.mp hX1 with ⟨q0, hq0⟩
    refine ⟨q0, false, hspec, ?_, ?_⟩
    · have hm : q0 ∈ Finset.univ.filter (fun q => Q q = .X) := by rw [hq0]; exact Finset.mem_singleton_self q0
      exact (Finset.mem_filter.mp hm).2
    · intro q hq hne
      have hqI : Q q ≠ .I := (Finset.mem_filter.mp hq).2
      have hqX : Q q ≠ .X := fun hX => hne (Finset.mem_singleton.mp (hq0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX⟩))
      rcases hXY q with h | h | h
      · exact False.elim (hqI h)
      · exact False.elim (hqX h)
      · simpa using h

/-- All pool words within the same commuting group `(qEx, isY)` pairwise commute. -/
lemma qubitGroupWord_comm {n : ℕ} {spin : Fin n → Bool} {qEx : Fin n} {isY : Bool}
    {Q₁ Q₂ : PauliString n} (h1 : IsQubitGroupWord spin qEx isY Q₁)
    (h2 : IsQubitGroupWord spin qEx isY Q₂) :
    pauliSymplectic Q₁ Q₂ = 0 := by
  unfold pauliSymplectic
  refine Finset.sum_eq_zero fun q _ => ?_
  by_cases hq : q = qEx
  · subst hq; rw [h1.2.1, h2.2.1]; cases isY <;> decide
  · by_cases hq1 : q ∈ pauliSupport Q₁
    · by_cases hq2 : q ∈ pauliSupport Q₂
      · rw [h1.2.2 q hq1 hq, h2.2.2 q hq2 hq]; cases isY <;> decide
      · have hI : Q₂ q = .I := by by_contra hne; exact hq2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        rw [hI]; simp [pauli1Symplectic, pauli1X, pauli1Z]
    · have hI : Q₁ q = .I := by by_contra hne; exact hq1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      rw [hI]; simp [pauli1Symplectic, pauli1X, pauli1Z]

/-- Hermitian involution `i Q P` for anticommuting Pauli strings `Q, P`. -/
def pauliCommutatorHerm {n : ℕ} (Q P : PauliString n) (hanti : pauliSymplectic Q P = 1) :
    HermitianMat (QubitVec n) ℂ :=
  ⟨Complex.I • (pauliMat Q * pauliMat P), by
    have hQP : pauliMat Q * pauliMat P = -(pauliMat P * pauliMat Q) :=
      pauliMat_anticomm_of_symp_one Q P hanti
    change (Complex.I • (pauliMat Q * pauliMat P))ᴴ = Complex.I • (pauliMat Q * pauliMat P)
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      show (pauliMat Q)ᴴ = pauliMat Q from pauliMat_hermitian Q,
      show (pauliMat P)ᴴ = pauliMat P from pauliMat_hermitian P,
      Complex.star_def, Complex.conj_I, neg_smul, hQP, smul_neg]⟩

lemma pauliCommutatorHerm_sq_one {n : ℕ} (Q P : PauliString n) (hanti : pauliSymplectic Q P = 1) :
    (pauliCommutatorHerm Q P hanti).mat * (pauliCommutatorHerm Q P hanti).mat = 1 := by
  have hQP : pauliMat P * pauliMat Q = -(pauliMat Q * pauliMat P) :=
    pauliMat_anticomm_of_symp_one P Q (by rw [pauliSymplectic_symm]; exact hanti)
  change (Complex.I • (pauliMat Q * pauliMat P)) * (Complex.I • (pauliMat Q * pauliMat P)) = 1
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, Matrix.mul_assoc,
    ← Matrix.mul_assoc (pauliMat P), hQP, Matrix.neg_mul, Matrix.mul_neg,
    ← Matrix.mul_assoc (pauliMat Q), ← Matrix.mul_assoc (pauliMat Q),
    pauliMat_sq_one, Matrix.one_mul, pauliMat_sq_one, smul_neg, neg_one_smul, neg_neg]

lemma pauliCommutatorHerm_comm {n : ℕ} {Q₁ Q₂ P : PauliString n}
    (h12 : pauliSymplectic Q₁ Q₂ = 0)
    (h1 : pauliSymplectic Q₁ P = 1) (h2 : pauliSymplectic Q₂ P = 1) :
    (pauliCommutatorHerm Q₁ P h1).mat * (pauliCommutatorHerm Q₂ P h2).mat =
      (pauliCommutatorHerm Q₂ P h2).mat * (pauliCommutatorHerm Q₁ P h1).mat := by
  have hc12 : pauliMat Q₁ * pauliMat Q₂ = pauliMat Q₂ * pauliMat Q₁ := by
    have h := pauliMat_comm_or_anticomm Q₁ Q₂; rw [h12] at h; simpa using h
  have ha1 : pauliMat P * pauliMat Q₁ = -(pauliMat Q₁ * pauliMat P) :=
    pauliMat_anticomm_of_symp_one P Q₁ (by rw [pauliSymplectic_symm]; exact h1)
  have ha2 : pauliMat P * pauliMat Q₂ = -(pauliMat Q₂ * pauliMat P) :=
    pauliMat_anticomm_of_symp_one P Q₂ (by rw [pauliSymplectic_symm]; exact h2)
  change (Complex.I • (pauliMat Q₁ * pauliMat P)) * (Complex.I • (pauliMat Q₂ * pauliMat P)) =
    (Complex.I • (pauliMat Q₂ * pauliMat P)) * (Complex.I • (pauliMat Q₁ * pauliMat P))
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  calc pauliMat Q₁ * pauliMat P * (pauliMat Q₂ * pauliMat P)
      = pauliMat Q₁ * (pauliMat P * pauliMat Q₂) * pauliMat P := by simp only [Matrix.mul_assoc]
    _ = -(pauliMat Q₁ * pauliMat Q₂ * (pauliMat P * pauliMat P)) := by
        rw [ha2, Matrix.mul_neg, Matrix.neg_mul]; simp only [Matrix.mul_assoc]
    _ = -(pauliMat Q₂ * pauliMat Q₁ * (pauliMat P * pauliMat P)) := by rw [hc12]
    _ = pauliMat Q₂ * (pauliMat P * pauliMat Q₁) * pauliMat P := by
        rw [ha1, Matrix.mul_neg, Matrix.neg_mul]; simp only [Matrix.mul_assoc]
    _ = pauliMat Q₂ * pauliMat P * (pauliMat Q₁ * pauliMat P) := by simp only [Matrix.mul_assoc]

lemma gradVal_pauli_eq_commutator_exp {n : ℕ} (P Q : PauliString n)
    (hanti : pauliSymplectic Q P = 1) (ρ : MState (QubitVec n)) :
    gradVal (pauliHerm P) ρ (pauliHerm Q) = ρ.exp_val (pauliCommutatorHerm Q P hanti) := by
  have ha : pauliMat P * pauliMat Q = -(pauliMat Q * pauliMat P) :=
    pauliMat_anticomm_of_symp_one P Q (by rw [pauliSymplectic_symm]; exact hanti)
  unfold gradVal
  simp only [pauliHerm_mat, ha, sub_neg_eq_add, ← two_smul ℂ, Matrix.mul_smul, smul_smul]
  have h1 : (Complex.I / 2 : ℂ) * 2 = Complex.I := by ring
  rw [h1, ← Matrix.mul_smul]
  rfl

/-- Helper: every effect of `commutingInvolutionPOVM A` commutes with every `A r₀`. -/
lemma commutingInvolutionEffectMat_comm {d : Type} [Fintype d] [DecidableEq d] {k : ℕ}
    (A : Fin k → HermitianMat d ℂ)
    (hcomm : ∀ r s : Fin k, (A r).mat * (A s).mat = (A s).mat * (A r).mat)
    (σ : Fin k → Bool) (r₀ : Fin k) :
    commutingInvolutionEffectMat A σ * (A r₀).mat =
      (A r₀).mat * commutingInvolutionEffectMat A σ := by
  unfold commutingInvolutionEffectMat
  have hgen : ∀ l : List (Fin k),
      matListProd (l.map fun r => ((1 / 2 : ℂ) • (1 + (if σ r then (1 : ℂ) else -1) • (A r).mat))) * (A r₀).mat =
      (A r₀).mat * matListProd (l.map fun r => ((1 / 2 : ℂ) • (1 + (if σ r then (1 : ℂ) else -1) • (A r).mat))) := by
    intro l
    induction l with
    | nil => simp [matListProd]
    | cons r rs ih =>
        simp only [List.map_cons, matListProd, Matrix.mul_assoc, ih]
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
        congr 1
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
          Matrix.one_mul, Matrix.mul_one, hcomm r r₀]
  exact hgen (List.finRange k)

/-- Genuine 1-copy complete-group POVM resolving ALL nonzero commutators `i Q P_a` in group
    `(qEx, isY)` simultaneously (`app_qubits.tex:16–21, 70–75`). -/
def completeGroupStepPOVM {n : ℕ} (spin : Fin n → Bool) (H : PauliObjective n)
    (a : H.ι) (qEx : Fin n) (isY : Bool) :
    let G := (qubitPoolSet spin).filter (fun Q => IsQubitGroupWord spin qEx isY Q ∧ pauliSymplectic Q (H.pauli a) = 1)
    POVM (Fin (Fintype.card (Fin G.card → Bool))) (Fin 1 → QubitVec n) :=
  let G := (qubitPoolSet spin).filter (fun Q => IsQubitGroupWord spin qEx isY Q ∧ pauliSymplectic Q (H.pauli a) = 1)
  let eG : Fin G.card ≃ G := (Fintype.equivFinOfCardEq (Fintype.card_coe G)).symm
  let A : Fin G.card → HermitianMat (QubitVec n) ℂ :=
    fun r => pauliCommutatorHerm (eG r).1 (H.pauli a) (Finset.mem_filter.mp (eG r).2).2.2
  let Λ0 : POVM (Fin G.card → Bool) (QubitVec n) :=
    commutingInvolutionPOVM A
      (fun r => pauliCommutatorHerm_sq_one _ _ _)
      (fun r s => pauliCommutatorHerm_comm
        (qubitGroupWord_comm (Finset.mem_filter.mp (eG r).2).2.1 (Finset.mem_filter.mp (eG s).2).2.1)
        _ _)
  let eOut : Fin (Fintype.card (Fin G.card → Bool)) ≃ (Fin G.card → Bool) := (Fintype.equivFin _).symm
  { mats := fun y => reindexHerm (equivFin1 (QubitVec n)) (Λ0.mats (eOut y))
    nonneg := fun y => reindexHerm_nonneg _ (Λ0.nonneg (eOut y))
    normalized := by
      ext f g
      have h1 : (∑ y : Fin (Fintype.card (Fin G.card → Bool)),
          reindexHerm (equivFin1 (QubitVec n)) (Λ0.mats (eOut y))).mat f g =
          (∑ σ : Fin G.card → Bool, (Λ0.mats σ).mat) (f 0) (g 0) := by
        rw [HermitianMat.mat_finset_sum, Matrix.sum_apply, Matrix.sum_apply]
        exact Equiv.sum_comp eOut (fun σ => (Λ0.mats σ).mat (f 0) (g 0))
      change (∑ y, reindexHerm (equivFin1 (QubitVec n)) (Λ0.mats (eOut y))).mat f g =
        (1 : Matrix (Fin 1 → QubitVec n) (Fin 1 → QubitVec n) ℂ) f g
      rw [h1, ← HermitianMat.mat_finset_sum, Λ0.normalized, HermitianMat.mat_one,
        Matrix.one_apply, Matrix.one_apply]
      by_cases hfg : f = g
      · subst hfg; simp
      · have h0 : f 0 ≠ g 0 := fun h => hfg (funext fun i => by fin_cases i; exact h)
        simp [hfg, h0] }

lemma completeGroupStepPOVM_compat {n : ℕ} (spin : Fin n → Bool) (H : PauliObjective n)
    (a : H.ι) (hca : H.coeff a ≠ 0) (hpa : H.pauli a ≠ fun _ => .I)
    (qEx : Fin n) (isY : Bool) :
    CompleteGroupCompatible spin H a qEx isY (completeGroupStepPOVM spin H a qEx isY) := by
  refine ⟨hca, hpa, fun Q hQ4 hanti y => ?_⟩
  let G := (qubitPoolSet spin).filter (fun Q => IsQubitGroupWord spin qEx isY Q ∧ pauliSymplectic Q (H.pauli a) = 1)
  let eG : Fin G.card ≃ G := (Fintype.equivFinOfCardEq (Fintype.card_coe G)).symm
  let A : Fin G.card → HermitianMat (QubitVec n) ℂ :=
    fun r => pauliCommutatorHerm (eG r).1 (H.pauli a) (Finset.mem_filter.mp (eG r).2).2.2
  have hQG : Q ∈ G := Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ4.1.1⟩, hQ4.1, hanti⟩
  let r₀ : Fin G.card := eG.symm ⟨Q, hQG⟩
  have hAr₀ : (A r₀).mat = Complex.I • (pauliMat Q * pauliMat (H.pauli a)) := by
    change Complex.I • (pauliMat (eG (eG.symm ⟨Q, hQG⟩)).1 * pauliMat (H.pauli a)) = _
    rw [Equiv.apply_symm_apply]
  have hE : ((completeGroupStepPOVM spin H a qEx isY).mats y).mat.submatrix
      (equivFin1 (QubitVec n)).symm (equivFin1 (QubitVec n)).symm =
      commutingInvolutionEffectMat A ((Fintype.equivFin (Fin G.card → Bool)).symm y) := by
    ext u v; rfl
  rw [hE]
  have hcomm := commutingInvolutionEffectMat_comm A
    (fun r s => pauliCommutatorHerm_comm
      (qubitGroupWord_comm (Finset.mem_filter.mp (eG r).2).2.1 (Finset.mem_filter.mp (eG s).2).2.1)
      _ _)
    ((Fintype.equivFin (Fin G.card → Bool)).symm y) r₀
  rw [hAr₀, Matrix.mul_smul, Matrix.smul_mul] at hcomm
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  exact smul_right_injective _ hI hcomm

/-- Single shot of the complete-group estimator for group `(qEx, isY)`:
    flips a classical coin `a ~ H.termDist hlam` (0 copies); if `c_a ≠ 0 ∧ P_a ≠ I`, performs
    1-copy `completeGroupStepPOVM` and outputs `sgn(c_a) * (±1)` on anticommuting group words
    (and `0` on commuting words); otherwise halts with `0` (0 copies). -/
def completeGroupShotProtocol {n : ℕ} (spin : Fin n → Bool) (H : PauliObjective n)
    (hlam : 0 < H.lambdaH) (qEx : Fin n) (isY : Bool) :
    CompleteGroupProtocol n spin H (PauliString n → ℝ) :=
  let mI := Fintype.card H.ι
  have hmI : 0 < mI := by
    have : Nonempty H.ι := H.nonempty_of_lambdaH_pos hlam
    exact Fintype.card_pos
  let eI : Fin mI ≃ H.ι := (Fintype.equivFin H.ι).symm
  let pI : ProbDistribution (Fin mI) := probMap eI.symm (H.termDist hlam)
  .coin mI hmI pI fun idx =>
    let a := eI idx
    if h : H.coeff a ≠ 0 ∧ H.pauli a ≠ (fun _ => .I) then
      let G := (qubitPoolSet spin).filter (fun Q => IsQubitGroupWord spin qEx isY Q ∧ pauliSymplectic Q (H.pauli a) = 1)
      let eG : Fin G.card ≃ G := (Fintype.equivFinOfCardEq (Fintype.card_coe G)).symm
      let eOut : Fin (Fintype.card (Fin G.card → Bool)) ≃ (Fin G.card → Bool) := (Fintype.equivFin _).symm
      .step a qEx isY (Fintype.card (Fin G.card → Bool)) Fintype.card_pos
        (completeGroupStepPOVM spin H a qEx isY)
        (completeGroupStepPOVM_compat spin H a h.1 h.2 qEx isY)
        (fun y => .halt fun Q =>
          if hQG : Q ∈ G then
            FermionicObjective.coeffSign (H.coeff a) *
              (if eOut y (eG.symm ⟨Q, hQG⟩) then (1 : ℝ) else -1)
          else 0)
    else .halt (fun _ => 0)

lemma completeGroupShot_copies_le {n : ℕ} (spin : Fin n → Bool) (H : PauliObjective n)
    (hlam : 0 < H.lambdaH) (qEx : Fin n) (isY : Bool)
    (t : AdaptiveBatchProtocol.Transcript (completeGroupShotProtocol spin H hlam qEx isY).toAdaptiveBatch) :
    AdaptiveBatchProtocol.transcriptCopies t ≤ 1 := by
  classical
  dsimp only [completeGroupShotProtocol, CompleteGroupProtocol.toAdaptiveBatch] at t ⊢
  rcases t with ⟨idx, t'⟩
  change 0 + AdaptiveBatchProtocol.transcriptCopies t' ≤ 1
  let a := (Fintype.equivFin H.ι).symm idx
  have hle : ∀ (P : CompleteGroupProtocol n spin H (PauliString n → ℝ))
      (he : P = if h : H.coeff a ≠ 0 ∧ H.pauli a ≠ (fun _ => .I) then
        let G := (qubitPoolSet spin).filter (fun Q => IsQubitGroupWord spin qEx isY Q ∧ pauliSymplectic Q (H.pauli a) = 1)
        let eG : Fin G.card ≃ G := (Fintype.equivFinOfCardEq (Fintype.card_coe G)).symm
        let eOut : Fin (Fintype.card (Fin G.card → Bool)) ≃ (Fin G.card → Bool) := (Fintype.equivFin _).symm
        .step a qEx isY (Fintype.card (Fin G.card → Bool)) Fintype.card_pos
          (completeGroupStepPOVM spin H a qEx isY)
          (completeGroupStepPOVM_compat spin H a h.1 h.2 qEx isY)
          (fun y => .halt fun Q =>
            if hQG : Q ∈ G then
              FermionicObjective.coeffSign (H.coeff a) *
                (if eOut y (eG.symm ⟨Q, hQG⟩) then (1 : ℝ) else -1)
            else 0)
        else .halt (fun _ => 0))
      (tq : AdaptiveBatchProtocol.Transcript P.toAdaptiveBatch),
      AdaptiveBatchProtocol.transcriptCopies tq ≤ 1 := by
    intro P he tq
    by_cases h : H.coeff a ≠ 0 ∧ H.pauli a ≠ (fun _ => .I)
    · simp only [eq_true h, ↓reduceDIte] at he; subst he
      rcases tq with ⟨y, _⟩; simp [CompleteGroupProtocol.toAdaptiveBatch, AdaptiveBatchProtocol.transcriptCopies]
    · simp only [h, ↓reduceDIte] at he; subst he
      simp [CompleteGroupProtocol.toAdaptiveBatch, AdaptiveBatchProtocol.transcriptCopies]
  have := hle _ rfl t'
  omega

lemma completeGroupShot_bound_and_mean {n : ℕ} (spin : Fin n → Bool) (H : PauliObjective n)
    (hlam : 0 < H.lambdaH) (qEx : Fin n) (isY : Bool)
    {Q : PauliString n} (hQ : IsQubitGroupWord spin qEx isY Q) (ρ : MState (QubitVec n)) :
    (∀ t : AdaptiveBatchProtocol.Transcript (completeGroupShotProtocol spin H hlam qEx isY).toAdaptiveBatch,
      -1 ≤ (AdaptiveBatchProtocol.transcriptOut t) Q ∧ (AdaptiveBatchProtocol.transcriptOut t) Q ≤ 1) ∧
    probExpect (AdaptiveBatchProtocol.transcriptLaw
      (completeGroupShotProtocol spin H hlam qEx isY).toAdaptiveBatch (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => (AdaptiveBatchProtocol.transcriptOut t) Q) = H.grad ρ Q / H.lambdaH := by
  classical
  have hQmem : Q ∈ qubitPoolSet spin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ.1⟩
  constructor
  · intro t
    dsimp only [completeGroupShotProtocol, CompleteGroupProtocol.toAdaptiveBatch] at t ⊢
    rcases t with ⟨idx, t'⟩
    let a := (Fintype.equivFin H.ι).symm idx
    have hbd : ∀ (P : CompleteGroupProtocol n spin H (PauliString n → ℝ))
        (he : P = if h : H.coeff a ≠ 0 ∧ H.pauli a ≠ (fun _ => .I) then
          let G := (qubitPoolSet spin).filter (fun Q' => IsQubitGroupWord spin qEx isY Q' ∧ pauliSymplectic Q' (H.pauli a) = 1)
          let eG : Fin G.card ≃ G := (Fintype.equivFinOfCardEq (Fintype.card_coe G)).symm
          let eOut : Fin (Fintype.card (Fin G.card → Bool)) ≃ (Fin G.card → Bool) := (Fintype.equivFin _).symm
          .step a qEx isY (Fintype.card (Fin G.card → Bool)) Fintype.card_pos
            (completeGroupStepPOVM spin H a qEx isY)
            (completeGroupStepPOVM_compat spin H a h.1 h.2 qEx isY)
            (fun y => .halt fun Q' =>
              if hQG : Q' ∈ G then
                FermionicObjective.coeffSign (H.coeff a) *
                  (if eOut y (eG.symm ⟨Q', hQG⟩) then (1 : ℝ) else -1)
              else 0)
          else .halt (fun _ => 0))
        (tq : AdaptiveBatchProtocol.Transcript P.toAdaptiveBatch),
        -1 ≤ (AdaptiveBatchProtocol.transcriptOut tq) Q ∧ (AdaptiveBatchProtocol.transcriptOut tq) Q ≤ 1 := by
      intro P he tq
      by_cases h : H.coeff a ≠ 0 ∧ H.pauli a ≠ (fun _ => .I)
      · simp only [eq_true h, ↓reduceDIte] at he; subst he
        rcases tq with ⟨y, _⟩
        dsimp only [CompleteGroupProtocol.toAdaptiveBatch, AdaptiveBatchProtocol.transcriptOut]
        split_ifs
        · rcases FermionicObjective.coeffSign_cases (H.coeff a) with hs | hs <;> (rw [hs]; norm_num)
        · rcases FermionicObjective.coeffSign_cases (H.coeff a) with hs | hs <;> (rw [hs]; norm_num)
        · norm_num
      · simp only [h, ↓reduceDIte] at he; subst he
        dsimp only [CompleteGroupProtocol.toAdaptiveBatch, AdaptiveBatchProtocol.transcriptOut]
        norm_num
    exact hbd _ rfl t'
  · dsimp only [completeGroupShotProtocol, CompleteGroupProtocol.toAdaptiveBatch]
    let mI := Fintype.card H.ι
    let eI : Fin mI ≃ H.ι := (Fintype.equivFin H.ι).symm
    let pI : ProbDistribution (Fin mI) := probMap eI.symm (H.termDist hlam)
    -- Expand 1 step of `probExpect` on the coin node
    have hexp_step : ∀ (f : Fin mI → AdaptiveBatchProtocol (QubitVec n) (PauliString n → ℝ) 1),
        probExpect (AdaptiveBatchProtocol.transcriptLaw
          (.step 0 (by omega) mI (by have : Nonempty H.ι := H.nonempty_of_lambdaH_pos hlam; exact Fintype.card_pos)
            (classicalCoinPOVM pI) f) (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => (AdaptiveBatchProtocol.transcriptOut t) Q) =
        ∑ idx : Fin mI, (pI idx : ℝ) *
          probExpect (AdaptiveBatchProtocol.transcriptLaw (f idx) (AdaptiveBatchProtocol.iidSupply ρ))
            (fun t => (AdaptiveBatchProtocol.transcriptOut t) Q) := by
      intro f
      unfold probExpect
      rw [AdaptiveBatchProtocol.sum_transcript_step]
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hc : ((classicalCoinPOVM pI).measure (AdaptiveBatchProtocol.iidSupply (B := 1) ρ 0 (by omega)) idx : ℝ) = (pI idx : ℝ) :=
        congrArg (fun d => (d idx : ℝ)) (classicalCoinPOVM_measure pI (AdaptiveBatchProtocol.iidSupply (B := 1) ρ 0 (by omega)))
      change ((classicalCoinPOVM pI).measure (AdaptiveBatchProtocol.iidSupply (B := 1) ρ 0 (by omega)) idx : ℝ) *
          (AdaptiveBatchProtocol.transcriptLaw (f idx) (AdaptiveBatchProtocol.iidSupply ρ) t : ℝ) * _ = _
      rw [hc, mul_assoc]; rfl
    let fBranch : Fin mI → AdaptiveBatchProtocol (QubitVec n) (PauliString n → ℝ) 1 := fun idx =>
      let a := eI idx
      (if h : H.coeff a ≠ 0 ∧ H.pauli a ≠ (fun _ => .I) then
        let G := (qubitPoolSet spin).filter (fun Q' => IsQubitGroupWord spin qEx isY Q' ∧ pauliSymplectic Q' (H.pauli a) = 1)
        let eG : Fin G.card ≃ G := (Fintype.equivFinOfCardEq (Fintype.card_coe G)).symm
        let eOut : Fin (Fintype.card (Fin G.card → Bool)) ≃ (Fin G.card → Bool) := (Fintype.equivFin _).symm
        CompleteGroupProtocol.step a qEx isY (Fintype.card (Fin G.card → Bool)) Fintype.card_pos
          (completeGroupStepPOVM spin H a qEx isY)
          (completeGroupStepPOVM_compat spin H a h.1 h.2 qEx isY)
          (fun y => .halt fun Q' =>
            if hQG : Q' ∈ G then
              FermionicObjective.coeffSign (H.coeff a) *
                (if eOut y (eG.symm ⟨Q', hQG⟩) then (1 : ℝ) else -1)
            else 0)
      else .halt (fun _ => 0)).toAdaptiveBatch
    change probExpect (AdaptiveBatchProtocol.transcriptLaw
      (.step 0 (by omega) mI (by have : Nonempty H.ι := H.nonempty_of_lambdaH_pos hlam; exact Fintype.card_pos)
        (classicalCoinPOVM pI) fBranch) (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => (AdaptiveBatchProtocol.transcriptOut t) Q) = _
    rw [hexp_step fBranch]
    have hexp_eq : ∀ {P1 P2 : AdaptiveBatchProtocol (QubitVec n) (PauliString n → ℝ) 1}, P1 = P2 →
        probExpect (AdaptiveBatchProtocol.transcriptLaw P1 (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => (AdaptiveBatchProtocol.transcriptOut t) Q) =
        probExpect (AdaptiveBatchProtocol.transcriptLaw P2 (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => (AdaptiveBatchProtocol.transcriptOut t) Q) := by
      rintro P1 P2 rfl; rfl
    have hpI : ∀ idx : Fin mI, (pI idx : ℝ) = |H.coeff (eI idx)| / H.lambdaH := by
      intro idx
      dsimp only [pI]; rw [probMap_apply]
      rw [Finset.sum_eq_single (eI idx)]
      · rfl
      · intro a _ ha; exact False.elim (ha (by have := eI.symm_apply_apply idx; exact (eI.symm.injective (by simp_all)).symm))
      · intro hm; exact False.elim (hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, eI.symm_apply_apply idx⟩))
    calc ∑ idx : Fin mI, _
        = ∑ idx : Fin mI, H.coeff (eI idx) * gradVal (pauliHerm (H.pauli (eI idx))) ρ (pauliHerm Q) / H.lambdaH := by
          refine Finset.sum_congr rfl fun idx _ => ?_
          set a := eI idx
          rw [hpI idx]
          by_cases ha : H.coeff a ≠ 0 ∧ H.pauli a ≠ (fun _ => .I)
          · let G := (qubitPoolSet spin).filter (fun Q' => IsQubitGroupWord spin qEx isY Q' ∧ pauliSymplectic Q' (H.pauli a) = 1)
            let eG : Fin G.card ≃ G := (Fintype.equivFinOfCardEq (Fintype.card_coe G)).symm
            let eOut : Fin (Fintype.card (Fin G.card → Bool)) ≃ (Fin G.card → Bool) := (Fintype.equivFin _).symm
            have hP : fBranch idx =
                .step 1 le_rfl (Fintype.card (Fin G.card → Bool)) Fintype.card_pos
                  (completeGroupStepPOVM spin H a qEx isY)
                  (fun y => .halt fun Q' =>
                    if hQG : Q' ∈ G then
                      FermionicObjective.coeffSign (H.coeff a) *
                        (if eOut y (eG.symm ⟨Q', hQG⟩) then (1 : ℝ) else -1)
                    else 0) := by
              have ha' : H.coeff (eI idx) ≠ 0 ∧ H.pauli (eI idx) ≠ (fun _ => .I) := ha
              dsimp only [fBranch, a, G, eG, eOut]
              simp only [eq_true ha', ↓reduceDIte, CompleteGroupProtocol.toAdaptiveBatch]
            rw [hexp_eq hP]
            let A : Fin G.card → HermitianMat (QubitVec n) ℂ :=
              fun r => pauliCommutatorHerm (eG r).1 (H.pauli a) (Finset.mem_filter.mp (eG r).2).2.2
            let Λ0 : POVM (Fin G.card → Bool) (QubitVec n) :=
              commutingInvolutionPOVM A
                (fun r => pauliCommutatorHerm_sq_one _ _ _)
                (fun r s => pauliCommutatorHerm_comm
                  (qubitGroupWord_comm (Finset.mem_filter.mp (eG r).2).2.1 (Finset.mem_filter.mp (eG s).2).2.1)
                  _ _)
            have hstep_exp : probExpect (AdaptiveBatchProtocol.transcriptLaw
                (.step 1 le_rfl (Fintype.card (Fin G.card → Bool)) Fintype.card_pos
                  (completeGroupStepPOVM spin H a qEx isY)
                  (fun y => .halt fun Q' =>
                    if hQG : Q' ∈ G then
                      FermionicObjective.coeffSign (H.coeff a) *
                        (if eOut y (eG.symm ⟨Q', hQG⟩) then (1 : ℝ) else -1)
                    else 0)) (AdaptiveBatchProtocol.iidSupply ρ))
                (fun t => (AdaptiveBatchProtocol.transcriptOut t) Q) =
                if hQG : Q ∈ G then
                  FermionicObjective.coeffSign (H.coeff a) *
                    probExpect (Λ0.measure ρ) (fun σ => if σ (eG.symm ⟨Q, hQG⟩) then (1 : ℝ) else -1)
                else 0 := by
              unfold probExpect
              rw [AdaptiveBatchProtocol.sum_transcript_step]
              have hmeas : ∀ y, ((completeGroupStepPOVM spin H a qEx isY).measure
                  (AdaptiveBatchProtocol.iidSupply ρ 1 le_rfl) y : ℝ) = (Λ0.measure ρ (eOut y) : ℝ) := by
                intro y
                change ⟪reindexHerm (equivFin1 (QubitVec n)) (Λ0.mats (eOut y)), (ρ ⊗ᴹ^ 1).M⟫ =
                  ⟪Λ0.mats (eOut y), ρ.M⟫
                rw [real_inner_comm (ρ ⊗ᴹ^ 1).M _, real_inner_comm ρ.M _]
                change RCLike.re (((ρ ⊗ᴹ^ 1).m * (Λ0.mats (eOut y)).mat.submatrix (equivFin1 _) (equivFin1 _)).trace) =
                  RCLike.re ((ρ.m * (Λ0.mats (eOut y)).mat).trace)
                have h1 : (ρ ⊗ᴹ^ 1).m = ρ.m.submatrix (equivFin1 (QubitVec n)) (equivFin1 (QubitVec n)) := by
                  ext f g; simp [MState.npow, MState.piProd, Matrix.piProd, equivFin1]; rfl
                rw [h1, trace_mul_reindex (equivFin1 (QubitVec n)) _ _ (fun i j => by simp)]
                have h2 : (ρ.m.submatrix (equivFin1 (QubitVec n)) (equivFin1 (QubitVec n))).submatrix
                    (equivFin1 (QubitVec n)).symm (equivFin1 (QubitVec n)).symm = ρ.m := by ext i j; simp
                rw [h2]
              have hhalt1 : ∀ (y : Fin (Fintype.card (Fin G.card → Bool))) (o : PauliString n → ℝ),
                  ∑ t : AdaptiveBatchProtocol.Transcript (.halt o : AdaptiveBatchProtocol (QubitVec n) (PauliString n → ℝ) 1),
                    ((completeGroupStepPOVM spin H a qEx isY).measure (AdaptiveBatchProtocol.iidSupply ρ 1 le_rfl) y : ℝ) *
                      (AdaptiveBatchProtocol.transcriptLaw (.halt o) (AdaptiveBatchProtocol.iidSupply ρ) t : ℝ) *
                      (AdaptiveBatchProtocol.transcriptOut t) Q =
                  (Λ0.measure ρ (eOut y) : ℝ) * o Q := by
                intro y o
                change ∑ t : PUnit, ((completeGroupStepPOVM spin H a qEx isY).measure (AdaptiveBatchProtocol.iidSupply ρ 1 le_rfl) y : ℝ) *
                  (ProbDistribution.constant PUnit.unit t : ℝ) * o Q = _
                rw [Fintype.sum_unique, hmeas y, ProbDistribution.constant_eq]; simp
              trans ∑ y : Fin (Fintype.card (Fin G.card → Bool)),
                (Λ0.measure ρ (eOut y) : ℝ) *
                  (if hQG : Q ∈ G then FermionicObjective.coeffSign (H.coeff a) *
                    (if eOut y (eG.symm ⟨Q, hQG⟩) then (1 : ℝ) else -1) else 0)
              · refine Finset.sum_congr rfl fun y _ => ?_
                exact (Finset.sum_congr rfl fun t _ => rfl).trans
                  (hhalt1 y (fun Q' => if hQG : Q' ∈ G then
                    FermionicObjective.coeffSign (H.coeff a) *
                      (if eOut y (eG.symm ⟨Q', hQG⟩) then (1 : ℝ) else -1) else 0))
              · rw [Equiv.sum_comp eOut (fun σ => (Λ0.measure ρ σ : ℝ) *
                  (if hQG : Q ∈ G then FermionicObjective.coeffSign (H.coeff a) *
                    (if σ (eG.symm ⟨Q, hQG⟩) then (1 : ℝ) else -1) else 0))]
                split_ifs with hQG
                · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => by ring
                · simp
            rw [hstep_exp]
            by_cases hanti : pauliSymplectic Q (H.pauli a) = 1
            · have hQG : Q ∈ G := Finset.mem_filter.mpr ⟨hQmem, hQ, hanti⟩
              simp only [hQG, ↓reduceDIte]
              rw [commutingInvolutionPOVM_exp_single]
              have hA_eq : A (eG.symm ⟨Q, hQG⟩) = pauliCommutatorHerm Q (H.pauli a) hanti := by
                ext u v; simp only [A, pauliCommutatorHerm, Equiv.apply_symm_apply]
              rw [hA_eq, ← gradVal_pauli_eq_commutator_exp (H.pauli a) Q hanti ρ]
              have habs := FermionicObjective.abs_mul_coeffSign (H.coeff a)
              calc |H.coeff a| / H.lambdaH * (FermionicObjective.coeffSign (H.coeff a) *
                    gradVal (pauliHerm (H.pauli a)) ρ (pauliHerm Q))
                  = (|H.coeff a| * FermionicObjective.coeffSign (H.coeff a)) *
                    gradVal (pauliHerm (H.pauli a)) ρ (pauliHerm Q) / H.lambdaH := by ring
                _ = H.coeff a * gradVal (pauliHerm (H.pauli a)) ρ (pauliHerm Q) / H.lambdaH := by rw [habs]
            · have hnotG : Q ∉ G := fun hmem => hanti (Finset.mem_filter.mp hmem).2.2
              simp only [hnotG, ↓reduceDIte, mul_zero]
              have hsymp0 : pauliSymplectic Q (H.pauli a) = 0 := by
                have hlt : (pauliSymplectic Q (H.pauli a)).val < 2 := ZMod.val_lt _
                interval_cases hv : (pauliSymplectic Q (H.pauli a)).val
                · exact (ZMod.natCast_zmod_val _).symm.trans (by rw [hv]; rfl)
                · exfalso; apply hanti
                  exact (ZMod.natCast_zmod_val _).symm.trans (by rw [hv]; rfl)
              have hcomm : pauliMat Q * pauliMat (H.pauli a) = pauliMat (H.pauli a) * pauliMat Q := by
                have h := pauliMat_comm_or_anticomm Q (H.pauli a); rw [hsymp0] at h; simpa using h
              have hg0 : gradVal (pauliHerm (H.pauli a)) ρ (pauliHerm Q) = 0 := by
                unfold gradVal; simp [pauliHerm_mat, hcomm]
              rw [hg0]; ring
          · have hP : fBranch idx = .halt (fun _ => (0 : ℝ)) := by
              have ha' : ¬ (H.coeff (eI idx) ≠ 0 ∧ H.pauli (eI idx) ≠ (fun _ => .I)) := ha
              dsimp only [fBranch]
              simp only [ha', ↓reduceDIte, CompleteGroupProtocol.toAdaptiveBatch]
            rw [hexp_eq hP]
            have h0 : probExpect (AdaptiveBatchProtocol.transcriptLaw
                (.halt (fun _ => (0 : ℝ)) : AdaptiveBatchProtocol (QubitVec n) (PauliString n → ℝ) 1)
                (AdaptiveBatchProtocol.iidSupply ρ)) (fun t => (AdaptiveBatchProtocol.transcriptOut t) Q) = 0 := by
              simp [probExpect, AdaptiveBatchProtocol.transcriptLaw, AdaptiveBatchProtocol.transcriptOut]
            rw [h0, mul_zero]
            rw [not_and_or, not_not, not_not] at ha
            rcases ha with hc0 | hpI
            · rw [hc0]; ring
            · have h1 : pauliMat (H.pauli a) = 1 := by
                rw [hpI, pauliMat_eq_prodSingleQubitMat]; exact prodSingleQubitMat_one n
              have hg0 : gradVal (pauliHerm (H.pauli a)) ρ (pauliHerm Q) = 0 := by
                unfold gradVal; simp [pauliHerm_mat, h1]
              rw [hg0]; ring
      _ = H.grad ρ Q / H.lambdaH := by
          rw [Equiv.sum_comp eI (fun a => H.coeff a * gradVal (pauliHerm (H.pauli a)) ρ (pauliHerm Q) / H.lambdaH),
            ← Finset.sum_div, ← H.grad_eq_sum]

/-- Matching `O(n L^2 log(n/δ))` complete-commuting-group upper bound (`app_qubits.tex:16–21`). -/
theorem qubit_pool_complete_group_ub {n : ℕ} (hn : 2 ≤ n) (spin : Fin n → Bool)
    (H : PauliObjective n) (hlam : 0 < H.lambdaH)
    {ε δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let L := H.lambdaH / ε
    ∃ (N : ℕ) (P : CompleteGroupProtocol n spin H (PauliString n → ℝ)),
      (N : ℝ) ≤ 300 * (n : ℝ) * L ^ 2 * paperLog ((n : ℝ) / δ) ∧
      (∀ t : AdaptiveBatchProtocol.Transcript P.toAdaptiveBatch,
        AdaptiveBatchProtocol.transcriptCopies t ≤ N) ∧
      ∀ ρ : MState (QubitVec n),
        probEvent (AdaptiveBatchProtocol.transcriptLaw P.toAdaptiveBatch (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ∀ Q ∈ qubitPoolSet spin,
            |(AdaptiveBatchProtocol.transcriptOut t) Q - H.grad ρ Q| ≤ ε / 2) ≥ 1 - δ := by
  classical
  intro L
  have hLpos : 0 < L := div_pos hlam hε
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpl_ge : 1 ≤ paperLog ((n : ℝ) / δ) := paperLog_ge_one _
  let Mg : ℕ := Nat.ceil (100 * L ^ 2 * paperLog ((n : ℝ) / δ))
  have hMg_pos : 0 < Mg := Nat.ceil_pos.mpr (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hLpos)) (paperLog_pos _))
  have hMg_ge : 100 * L ^ 2 * paperLog ((n : ℝ) / δ) ≤ (Mg : ℝ) := Nat.le_ceil _
  have hMg_le : (Mg : ℝ) ≤ 150 * L ^ 2 * paperLog ((n : ℝ) / δ) := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ 100 * L ^ 2 * paperLog ((n : ℝ) / δ) from
      mul_nonneg (by positivity) (paperLog_pos _).le)
    have h1 : (1 : ℝ) ≤ L ^ 2 * paperLog ((n : ℝ) / δ) := by nlinarith [one_le_pow₀ (n := 2) hL]
    linarith
  let eGrp : Fin (2 * n) ≃ Fin n × Bool :=
    (Fintype.equivFinOfCardEq (by simp [mul_comm])).symm
  let grpProt (g : Fin (2 * n)) : CompleteGroupProtocol n spin H (PauliString n → ℝ) :=
    (CompleteGroupProtocol.seqFin (fun _ : Fin Mg =>
      completeGroupShotProtocol spin H hlam (eGrp g).1 (eGrp g).2)).map
      (fun outs Q => H.lambdaH * (Mg : ℝ)⁻¹ * ∑ t : Fin Mg, outs t Q)
  -- Assign each `Q ∈ qubitPoolSet spin` to a canonical group index
  let grpOf (Q : PauliString n) : Fin (2 * n) :=
    if h : Q ∈ qubitPoolSet spin then
      eGrp.symm (Classical.choose (exists_qubitGroup_of_mem h),
        Classical.choose (Classical.choose_spec (exists_qubitGroup_of_mem h)))
    else ⟨0, by omega⟩
  let P : CompleteGroupProtocol n spin H (PauliString n → ℝ) :=
    (CompleteGroupProtocol.seqFin grpProt).map (fun allEst Q => allEst (grpOf Q) Q)
  refine ⟨2 * n * Mg, P, ?_, ?_, ?_⟩
  · push_cast
    have hm := mul_le_mul_of_nonneg_left hMg_le (show (0 : ℝ) ≤ 2 * (n : ℝ) by positivity)
    linarith [show 2 * (n : ℝ) * (150 * L ^ 2 * paperLog ((n : ℝ) / δ)) =
      300 * (n : ℝ) * L ^ 2 * paperLog ((n : ℝ) / δ) by ring]
  · intro t
    have hgrp_cap : ∀ (g : Fin (2 * n)) (tg : AdaptiveBatchProtocol.Transcript (grpProt g).toAdaptiveBatch),
        AdaptiveBatchProtocol.transcriptCopies tg ≤ Mg := by
      intro g tg
      have hgrp_eq : (grpProt g).toAdaptiveBatch =
          protocolMap (fun (outs : Fin Mg → PauliString n → ℝ) Q => H.lambdaH * (Mg : ℝ)⁻¹ * ∑ t : Fin Mg, outs t Q)
            (protocolSeqFin (fun _ : Fin Mg =>
              (completeGroupShotProtocol spin H hlam (eGrp g).1 (eGrp g).2).toAdaptiveBatch)) := by
        dsimp only [grpProt]
        rw [CompleteGroupProtocol.map_toAdaptiveBatch, CompleteGroupProtocol.seqFin_toAdaptiveBatch]
      have haux : ∀ (Q : AdaptiveBatchProtocol (QubitVec n) (PauliString n → ℝ) 1),
          Q = protocolMap (fun (outs : Fin Mg → PauliString n → ℝ) Q => H.lambdaH * (Mg : ℝ)⁻¹ * ∑ t : Fin Mg, outs t Q)
                (protocolSeqFin (fun _ : Fin Mg =>
                  (completeGroupShotProtocol spin H hlam (eGrp g).1 (eGrp g).2).toAdaptiveBatch)) →
          ∀ ts : AdaptiveBatchProtocol.Transcript Q, AdaptiveBatchProtocol.transcriptCopies ts ≤ Mg := by
        rintro _ rfl ts
        refine transcriptCopies_map_le _ _ (N := Mg) (fun ts' => ?_) ts
        have h2 := transcriptCopies_seqFin_le
          (fun _ : Fin Mg => (completeGroupShotProtocol spin H hlam (eGrp g).1 (eGrp g).2).toAdaptiveBatch)
          (fun _ => 1) (fun _ => completeGroupShot_copies_le spin H hlam _ _) ts'
        simpa using h2
      exact haux (grpProt g).toAdaptiveBatch hgrp_eq tg
    have hP_eq : P.toAdaptiveBatch =
        protocolMap (fun allEst Q => allEst (grpOf Q) Q)
          (protocolSeqFin (fun g => (grpProt g).toAdaptiveBatch)) := by
      dsimp only [P]
      rw [CompleteGroupProtocol.map_toAdaptiveBatch, CompleteGroupProtocol.seqFin_toAdaptiveBatch]
    have hauxP : ∀ (Q : AdaptiveBatchProtocol (QubitVec n) (PauliString n → ℝ) 1),
        Q = protocolMap (fun allEst Q => allEst (grpOf Q) Q)
              (protocolSeqFin (fun g => (grpProt g).toAdaptiveBatch)) →
        ∀ t' : AdaptiveBatchProtocol.Transcript Q, AdaptiveBatchProtocol.transcriptCopies t' ≤ 2 * n * Mg := by
      rintro _ rfl t'
      refine transcriptCopies_map_le _ _ (N := 2 * n * Mg) (fun ts' => ?_) t'
      have h1 := transcriptCopies_seqFin_le (fun g => (grpProt g).toAdaptiveBatch) (fun _ => Mg) hgrp_cap ts'
      simpa [mul_comm] using h1
    exact hauxP P.toAdaptiveBatch hP_eq t
  · intro ρ
    rw [ge_iff_le]
    have hcompl : 1 - probEvent (AdaptiveBatchProtocol.transcriptLaw P.toAdaptiveBatch (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => ∀ Q ∈ qubitPoolSet spin,
          |(AdaptiveBatchProtocol.transcriptOut t) Q - H.grad ρ Q| ≤ ε / 2) =
        probEvent (AdaptiveBatchProtocol.transcriptLaw P.toAdaptiveBatch (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ∃ Q ∈ qubitPoolSet spin,
            ε / 2 < |(AdaptiveBatchProtocol.transcriptOut t) Q - H.grad ρ Q|) := by
      rw [← probEvent_compl]
      refine probEvent_congr_iff _ fun t => ?_
      simp only [not_forall, not_le]
      exact exists_congr fun Q => ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩
    suffices hbad : probEvent (AdaptiveBatchProtocol.transcriptLaw P.toAdaptiveBatch (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => ∃ Q ∈ qubitPoolSet spin,
          ε / 2 < |(AdaptiveBatchProtocol.transcriptOut t) Q - H.grad ρ Q|) ≤ δ by linarith
    refine (probEvent_biUnion_le _ (qubitPoolSet spin) _).trans ?_
    have hperQ : ∀ Q ∈ qubitPoolSet spin,
        probEvent (AdaptiveBatchProtocol.transcriptLaw P.toAdaptiveBatch (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ε / 2 < |(AdaptiveBatchProtocol.transcriptOut t) Q - H.grad ρ Q|) ≤
          δ / (32 * (n : ℝ) ^ 4) := by
      intro Q hQ
      set g := grpOf Q
      have hQgrp : IsQubitGroupWord spin (eGrp g).1 (eGrp g).2 Q := by
        dsimp only [g, grpOf]; simp only [hQ, ↓reduceDIte, Equiv.apply_symm_apply]
        exact Classical.choose_spec (Classical.choose_spec (exists_qubitGroup_of_mem hQ))
      dsimp only [P]
      rw [CompleteGroupProtocol.map_toAdaptiveBatch, CompleteGroupProtocol.seqFin_toAdaptiveBatch,
        probEvent_protocolMap (E := fun est : PauliString n → ℝ => ε / 2 < |est Q - H.grad ρ Q|),
        probEvent_seqFin_coord (E := fun est : PauliString n → ℝ => ε / 2 < |est Q - H.grad ρ Q|)]
      dsimp only [grpProt]
      rw [CompleteGroupProtocol.map_toAdaptiveBatch, CompleteGroupProtocol.seqFin_toAdaptiveBatch,
        probEvent_protocolMap (E := fun est : PauliString n → ℝ => ε / 2 < |est Q - H.grad ρ Q|)]
      -- Rewrite over `probProdPi` of `Mg` independent shots via `probEvent_seqFin_pi`
      let Pshot := (completeGroupShotProtocol spin H hlam (eGrp g).1 (eGrp g).2).toAdaptiveBatch
      let lawShot := AdaptiveBatchProtocol.transcriptLaw Pshot (AdaptiveBatchProtocol.iidSupply ρ)
      have hseq_law : probEvent (AdaptiveBatchProtocol.transcriptLaw
            (protocolSeqFin (fun _ : Fin Mg => Pshot)) (AdaptiveBatchProtocol.iidSupply ρ))
            (fun t => ε / 2 < |H.lambdaH * (Mg : ℝ)⁻¹ * (∑ i : Fin Mg, (AdaptiveBatchProtocol.transcriptOut t i) Q) - H.grad ρ Q|) =
          probEvent (probProdPi (fun _ : Fin Mg => lawShot))
            (fun ts => ε / 2 < |H.lambdaH * (Mg : ℝ)⁻¹ * (∑ i : Fin Mg, (AdaptiveBatchProtocol.transcriptOut (ts i)) Q) - H.grad ρ Q|) := by
        have hgen : ∀ (r : ℕ) (E : (Fin r → PauliString n → ℝ) → Prop) [DecidablePred E],
            probEvent (AdaptiveBatchProtocol.transcriptLaw
              (protocolSeqFin (fun _ : Fin r => Pshot)) (AdaptiveBatchProtocol.iidSupply ρ))
              (fun t => E (AdaptiveBatchProtocol.transcriptOut t)) =
            probEvent (probProdPi (fun _ : Fin r => lawShot))
              (fun ts => E (fun i => AdaptiveBatchProtocol.transcriptOut (ts i))) := by
          intro r
          induction r with
          | zero =>
              intro E _
              rw [probEvent_eq_expect, probEvent_eq_expect]
              have h1 : probExpect (AdaptiveBatchProtocol.transcriptLaw
                    (protocolSeqFin (fun _ : Fin 0 => Pshot)) (AdaptiveBatchProtocol.iidSupply ρ))
                    (fun t => if E (AdaptiveBatchProtocol.transcriptOut t) then (1 : ℝ) else 0) =
                  if E (fun i => Fin.elim0 i) then 1 else 0 := by
                exact probExpect_halt (fun i => Fin.elim0 i) (AdaptiveBatchProtocol.iidSupply ρ)
                  (fun x => if E x then (1 : ℝ) else 0)
              have h2 : probExpect (probProdPi (fun _ : Fin 0 => lawShot))
                    (fun ts => if E (fun i => AdaptiveBatchProtocol.transcriptOut (ts i)) then (1 : ℝ) else 0) =
                  if E (fun i => Fin.elim0 i) then 1 else 0 := by
                have huniq : ∀ ts : Fin 0 → AdaptiveBatchProtocol.Transcript Pshot,
                    (fun i => AdaptiveBatchProtocol.transcriptOut (ts i)) = (fun i => Fin.elim0 i) :=
                  fun _ => funext fun i => Fin.elim0 i
                simp_rw [huniq]
                exact probExpect_const _ _
              rw [h1, h2]
          | succ r ih =>
              intro E _
              change probEvent (AdaptiveBatchProtocol.transcriptLaw
                (protocolBind Pshot fun x₀ =>
                  protocolMap (Fin.cons (α := fun _ => PauliString n → ℝ) x₀)
                    (protocolSeqFin (fun _ : Fin r => Pshot)))
                (AdaptiveBatchProtocol.iidSupply ρ))
                (fun t => E (AdaptiveBatchProtocol.transcriptOut t)) = _
              rw [probEvent_protocolBind (E := E)]
              have hstep : ∀ t0 : AdaptiveBatchProtocol.Transcript Pshot,
                  probEvent (AdaptiveBatchProtocol.transcriptLaw
                    (protocolMap (Fin.cons (α := fun _ => PauliString n → ℝ) (AdaptiveBatchProtocol.transcriptOut t0))
                      (protocolSeqFin (fun _ : Fin r => Pshot))) (AdaptiveBatchProtocol.iidSupply ρ))
                    (fun t => E (AdaptiveBatchProtocol.transcriptOut t)) =
                  probEvent (probProdPi (fun _ : Fin r => lawShot))
                    (fun ts => E (Fin.cons (α := fun _ => PauliString n → ℝ) (AdaptiveBatchProtocol.transcriptOut t0)
                      (fun i => AdaptiveBatchProtocol.transcriptOut (ts i)))) := by
                intro t0
                rw [probEvent_protocolMap (E := E)]
                exact ih (fun rest => E (Fin.cons (α := fun _ => PauliString n → ℝ) (AdaptiveBatchProtocol.transcriptOut t0) rest))
              simp_rw [hstep]
              let eS : (Fin (r + 1) → AdaptiveBatchProtocol.Transcript Pshot) ≃
                  AdaptiveBatchProtocol.Transcript Pshot × (Fin r → AdaptiveBatchProtocol.Transcript Pshot) :=
                { toFun := fun ts => (ts 0, fun i => ts i.succ)
                  invFun := fun pr => Fin.cons (α := fun _ => AdaptiveBatchProtocol.Transcript Pshot) pr.1 pr.2
                  left_inv := fun ts => by funext i; refine Fin.cases ?_ ?_ i <;> simp
                  right_inv := fun ⟨a, b⟩ => Prod.ext (by simp) (funext fun i => by simp) }
              rw [probEvent_eq_expect]
              unfold probExpect
              rw [← Equiv.sum_comp eS.symm, Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun t0 _ => ?_
              dsimp only
              rw [probEvent_eq_expect, probExpect, Finset.mul_sum]
              refine Finset.sum_congr rfl fun ts _ => ?_
              dsimp only [eS, Equiv.coe_fn_symm_mk]
              have hpp : ((probProdPi (fun _ : Fin (r + 1) => lawShot)) (Fin.cons t0 ts) : ℝ) =
                  (lawShot t0 : ℝ) * (probProdPi (fun _ : Fin r => lawShot) ts : ℝ) := by
                rw [probProdPi_apply, Fin.prod_univ_succ, probProdPi_apply]; rfl
              rw [hpp]
              have hcons : (fun i : Fin (r + 1) => AdaptiveBatchProtocol.transcriptOut
                    (Fin.cons (α := fun _ => AdaptiveBatchProtocol.Transcript Pshot) t0 ts i)) =
                  Fin.cons (α := fun _ => PauliString n → ℝ) (AdaptiveBatchProtocol.transcriptOut t0)
                    (fun i => AdaptiveBatchProtocol.transcriptOut (ts i)) := by
                funext i; refine Fin.cases ?_ ?_ i <;> simp
              change (lawShot t0 : ℝ) * ((probProdPi (fun _ : Fin r => lawShot) ts : ℝ) * _) =
                ((lawShot t0 : ℝ) * (probProdPi (fun _ : Fin r => lawShot) ts : ℝ)) * _
              simp only [hcons]; ring
        exact hgen Mg (fun outs => ε / 2 < |H.lambdaH * (Mg : ℝ)⁻¹ * (∑ i : Fin Mg, outs i Q) - H.grad ρ Q|)
      rw [hseq_law]
      have hbm := completeGroupShot_bound_and_mean spin H hlam (eGrp g).1 (eGrp g).2 hQgrp ρ
      have hmono : probEvent (probProdPi (fun _ : Fin Mg => lawShot))
            (fun ts => ε / 2 < |H.lambdaH * (Mg : ℝ)⁻¹ * (∑ i : Fin Mg, (AdaptiveBatchProtocol.transcriptOut (ts i)) Q) - H.grad ρ Q|) ≤
          probEvent (probProdPi (fun _ : Fin Mg => lawShot))
            (fun ts => 1 / (2 * L) ≤ |((Finset.univ : Finset (Fin Mg)).card : ℝ)⁻¹ *
              (∑ i ∈ (Finset.univ : Finset (Fin Mg)), (AdaptiveBatchProtocol.transcriptOut (ts i)) Q) -
              H.grad ρ Q / H.lambdaH|) := by
        apply probEvent_mono
        intro ts hts
        rw [Finset.card_univ, Fintype.card_fin]
        have hfac : H.lambdaH * (Mg : ℝ)⁻¹ * (∑ i : Fin Mg, (AdaptiveBatchProtocol.transcriptOut (ts i)) Q) - H.grad ρ Q =
            H.lambdaH * ((Mg : ℝ)⁻¹ * (∑ i : Fin Mg, (AdaptiveBatchProtocol.transcriptOut (ts i)) Q) - H.grad ρ Q / H.lambdaH) := by
          field_simp [hlam.ne']
        rw [hfac, abs_mul, abs_of_pos hlam] at hts
        have hdiv : (ε / 2) / H.lambdaH = 1 / (2 * L) := by dsimp [L]; field_simp [hlam.ne', hε.ne']
        rw [← hdiv, div_le_iff₀' hlam]; linarith
      refine hmono.trans ?_
      have hhf := hoeffding_subset_avg (fun _ : Fin Mg => lawShot)
        (fun _ t => (AdaptiveBatchProtocol.transcriptOut t) Q)
        Finset.univ (by simp [hMg_pos]) (fun _ _ => hbm.1) (fun _ _ => hbm.2) (by positivity : (0 : ℝ) ≤ 1 / (2 * L))
      refine hhf.trans ?_
      rw [Finset.card_univ, Fintype.card_fin]
      have hlog_bound : Real.log (64 * (n : ℝ) ^ 4 / δ) ≤ 8 * paperLog ((n : ℝ) / δ) := by
        have h1 : 64 * (n : ℝ) ^ 4 / δ ≤ ((n : ℝ) / δ) ^ 10 := by
          have hnd : (2 : ℝ) ≤ (n : ℝ) / δ := by rw [le_div_iff₀ hδ0]; nlinarith
          have h64 : (64 : ℝ) ≤ ((n : ℝ) / δ) ^ 6 := by
            calc (64 : ℝ) = 2 ^ 6 := by norm_num
              _ ≤ ((n : ℝ) / δ) ^ 6 := pow_le_pow_left₀ (by norm_num) hnd 6
          have h4 : (n : ℝ) ^ 4 / δ ≤ ((n : ℝ) / δ) ^ 4 := by
            rw [div_pow]
            apply div_le_div_of_nonneg_left (pow_nonneg hn_pos.le 4) (pow_pos hδ0 4)
            have hle1 : δ ^ 3 ≤ 1 := pow_le_one₀ hδ0.le hδ1.le
            calc δ ^ 4 = δ ^ 3 * δ := by ring
              _ ≤ 1 * δ := mul_le_mul_of_nonneg_right hle1 hδ0.le
              _ = δ := one_mul δ
          calc 64 * (n : ℝ) ^ 4 / δ = 64 * ((n : ℝ) ^ 4 / δ) := by ring
            _ ≤ ((n : ℝ) / δ) ^ 6 * ((n : ℝ) / δ) ^ 4 := mul_le_mul h64 h4 (by positivity) (by positivity)
            _ = ((n : ℝ) / δ) ^ 10 := by ring
        calc Real.log (64 * (n : ℝ) ^ 4 / δ)
            ≤ Real.log (((n : ℝ) / δ) ^ 10) := Real.log_le_log (by positivity) h1
          _ = 10 * Real.log ((n : ℝ) / δ) := Real.log_pow _ 10
          _ ≤ 10 * (paperLog ((n : ℝ) / δ) * Real.log 2) :=
              mul_le_mul_of_nonneg_left log_le_paperLog_mul_log_two (by norm_num)
          _ ≤ 8 * paperLog ((n : ℝ) / δ) := by nlinarith [log_two_le_seven_tenths, paperLog_pos ((n : ℝ) / δ)]
      have hexp_le : -(Mg : ℝ) * (1 / (2 * L)) ^ 2 / 2 ≤ -Real.log (64 * (n : ℝ) ^ 4 / δ) := by
        have h1 : (Mg : ℝ) * (1 / (2 * L)) ^ 2 / 2 = (Mg : ℝ) / (8 * L ^ 2) := by field_simp [hLpos.ne']; ring
        rw [neg_mul, neg_div, h1, neg_le_neg_iff]
        have h2 : 8 * paperLog ((n : ℝ) / δ) ≤ (Mg : ℝ) / (8 * L ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          have hnn : 0 ≤ L ^ 2 * paperLog ((n : ℝ) / δ) := mul_nonneg (sq_nonneg L) (paperLog_pos _).le
          linarith
        linarith
      calc 2 * Real.exp (-(Mg : ℝ) * (1 / (2 * L)) ^ 2 / 2)
          ≤ 2 * Real.exp (-Real.log (64 * (n : ℝ) ^ 4 / δ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) zero_le_two
        _ = 2 * (64 * (n : ℝ) ^ 4 / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
        _ = δ / (32 * (n : ℝ) ^ 4) := by field_simp [hδ0.ne', hn_pos.ne']; ring
    have hcard_pool : ((qubitPoolSet spin).card : ℝ) ≤ 32 * (n : ℝ) ^ 4 := by
      exact_mod_cast card_qubitPoolSet_le (by omega) spin
    calc ∑ Q ∈ qubitPoolSet spin, probEvent _ _
        ≤ ∑ _Q ∈ qubitPoolSet spin, δ / (32 * (n : ℝ) ^ 4) := Finset.sum_le_sum hperQ
      _ = ((qubitPoolSet spin).card : ℝ) * (δ / (32 * (n : ℝ) ^ 4)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (32 * (n : ℝ) ^ 4) * (δ / (32 * (n : ℝ) ^ 4)) := mul_le_mul_of_nonneg_right hcard_pool (by positivity)
      _ = δ := mul_div_cancel₀ δ (by positivity)

/-! #### Symmetry Lemma: Shots Outside Pair `j` Are Completely Blind to `ρ_{jl}` vs `ρ_*` -/

/-- Pair symmetry Pauli string `L_{a_j} L_{b_j}` (`L ∈ {X, Y}`). -/
def pairSymPauli {n : ℕ} (hn : 20 ≤ n) (j : Fin (hardR n)) (L : Pauli1) : PauliString n :=
  fun q => if q = hardPairA hn j ∨ q = hardPairB hn j then L else .I

/-- Helper: weight-4 group word with exceptional site `q0`, letter `isY`, and 3 other sites `q1, q2, q3`. -/
def groupWord4 {n : ℕ} (q0 q1 q2 q3 : Fin n) (isY : Bool) : PauliString n :=
  fun q =>
    if q = q0 then (if isY then .Y else .X)
    else if q = q1 ∨ q = q2 ∨ q = q3 then (if isY then .X else .Y)
    else .I

private lemma groupWord4_isWeight4 {n : ℕ} {q0 q1 q2 q3 : Fin n} (isY : Bool)
    (h01 : q0 ≠ q1) (h02 : q0 ≠ q2) (h03 : q0 ≠ q3)
    (h12 : q1 ≠ q2) (h13 : q1 ≠ q3) (h23 : q2 ≠ q3)
    (hspin : (evenSpin n q0 = true ∧ evenSpin n q1 = true ∧ evenSpin n q2 = true ∧ evenSpin n q3 = true) ∨
      (evenSpin n q0 = false ∧ evenSpin n q1 = false ∧ evenSpin n q2 = true ∧ evenSpin n q3 = true)) :
    IsWeight4GroupWord (evenSpin n) q0 isY (groupWord4 q0 q1 q2 q3 isY) := by
  let Q := groupWord4 q0 q1 q2 q3 isY
  have hsupp : pauliSupport Q = {q0, q1, q2, q3} := by
    ext q; simp only [pauliSupport, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Q, groupWord4]
    cases isY <;> split_ifs <;> simp_all
  have hcard4 : (pauliSupport Q).card = 4 := by
    rw [hsupp, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [h01, h02, h03, h12, h13, h23]
  have hspinEven : Even ((pauliSupport Q).filter (fun q => evenSpin n q = true)).card ∧
      Even ((pauliSupport Q).filter (fun q => evenSpin n q = false)).card := by
    rcases hspin with ⟨s0, s1, s2, s3⟩ | ⟨s0, s1, s2, s3⟩
    · have ht : (pauliSupport Q).filter (fun q => evenSpin n q = true) = {q0, q1, q2, q3} := by
        rw [hsupp]; ext q; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact fun h => h.1
        · rintro (rfl | rfl | rfl | rfl) <;> simp [s0, s1, s2, s3]
      have hf : (pauliSupport Q).filter (fun q => evenSpin n q = false) = ∅ := by
        rw [hsupp]; ext q; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false, not_and]
        rintro (rfl | rfl | rfl | rfl) <;> simp [s0, s1, s2, s3]
      rw [ht, hf, ← hsupp, hcard4, Finset.card_empty]
      exact ⟨⟨2, rfl⟩, ⟨0, rfl⟩⟩
    · have ht : (pauliSupport Q).filter (fun q => evenSpin n q = true) = {q2, q3} := by
        rw [hsupp]; ext q; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, h⟩ <;> simp [s0, s1, s2, s3] at h ⊢
        · rintro (rfl | rfl) <;> simp [s2, s3]
      have hf : (pauliSupport Q).filter (fun q => evenSpin n q = false) = {q0, q1} := by
        rw [hsupp]; ext q; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, h⟩ <;> simp [s0, s1, s2, s3] at h ⊢
        · rintro (rfl | rfl) <;> simp [s0, s1]
      rw [ht, hf, Finset.card_pair h23, Finset.card_pair h01]
      exact ⟨⟨1, rfl⟩, ⟨1, rfl⟩⟩
  have hcounts :
      ((Finset.univ.filter (fun q => Q q = .Y)).card = 1 ∧ (Finset.univ.filter (fun q => Q q = .X)).card = 3) ∨
      ((Finset.univ.filter (fun q => Q q = .X)).card = 1 ∧ (Finset.univ.filter (fun q => Q q = .Y)).card = 3) := by
    cases isY
    · right
      have hX : Finset.univ.filter (fun q => Q q = .X) = {q0} := by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Q, groupWord4]
        split_ifs <;> simp_all
      have hY : Finset.univ.filter (fun q => Q q = .Y) = {q1, q2, q3} := by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Q, groupWord4]
        by_cases h0 : q = q0
        · subst h0; simp [h01, h02, h03]
        · simp [h0]; tauto
      rw [hX, hY, Finset.card_singleton, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton] <;> simp [h12, h13, h23]
    · left
      have hY : Finset.univ.filter (fun q => Q q = .Y) = {q0} := by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Q, groupWord4]
        split_ifs <;> simp_all
      have hX : Finset.univ.filter (fun q => Q q = .X) = {q1, q2, q3} := by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Q, groupWord4]
        by_cases h0 : q = q0
        · subst h0; simp [h01, h02, h03]
        · simp [h0]; tauto
      rw [hY, hX, Finset.card_singleton, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton] <;> simp [h12, h13, h23]
  refine ⟨⟨⟨?_, hspinEven.1, hspinEven.2, Or.inr ⟨hcard4, hcounts⟩⟩, ?_, ?_⟩, hcard4⟩
  · intro q; dsimp [Q, groupWord4]; cases isY <;> split_ifs <;> simp
  · dsimp [Q, groupWord4]; simp
  · intro q hq hne
    rw [hsupp] at hq
    have h123 : q = q1 ∨ q = q2 ∨ q = q3 := by
      rcases Finset.mem_insert.mp hq with h0 | hrest
      · exact False.elim (hne h0)
      · rcases Finset.mem_insert.mp hrest with h1 | hrest2
        · exact Or.inl h1
        · rcases Finset.mem_insert.mp hrest2 with h2 | h3
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (Finset.mem_singleton.mp h3))
    dsimp [Q, groupWord4]; simp [hne, h123]

/-- **Symmetry lemma (`app_qubits.tex:79–87`):** Any complete-group shot whose exceptional site
    lies outside pair `j` (`qEx ≠ a_j ∧ qEx ≠ b_j`) produces the EXACT SAME outcome distribution
    on `ρ_{jl}` and `ρ_*`! -/
lemma completeGroup_step_blind_outside_pair {n : ℕ} (hn : 20 ≤ n) {lamH α : ℝ}
    (hα0 : 0 ≤ α) (hα : 2 * α ≤ 3 / 4)
    (j l : Fin (hardR n)) {a : (hardZ0Obj (by omega) lamH).ι}
    {qEx : Fin n} (hout : qEx ≠ hardPairA hn j ∧ qEx ≠ hardPairB hn j) (isY : Bool)
    {m : ℕ} (Λ : POVM (Fin m) (Fin 1 → QubitVec n))
    (hcompat : CompleteGroupCompatible (evenSpin n) (hardZ0Obj (by omega) lamH) a qEx isY Λ) :
    Λ.measure ((hardAltState hn hα0 hα j l) ⊗ᴹ^ 1) =
      Λ.measure ((hardRefState hn hα0 hα) ⊗ᴹ^ 1) := by
  let L : Pauli1 := if isY then .X else .Y
  let S : PauliString n := pairSymPauli hn j L
  let Z0 : PauliString n := singleQubitPauli (hardSite0 hn) .Z
  have hPa : (hardZ0Obj (by omega) lamH).pauli a = Z0 := rfl
  -- Step 1: Exhibit two weight-4 words `Q₁, Q₂` in group `(qEx, isY)` hitting site `0` and swapping `a_j ↔ b_j`
  have hex_words : ∃ Q₁ Q₂ : PauliString n,
      IsWeight4GroupWord (evenSpin n) qEx isY Q₁ ∧
      IsWeight4GroupWord (evenSpin n) qEx isY Q₂ ∧
      pauliSymplectic Q₁ Z0 = 1 ∧ pauliSymplectic Q₂ Z0 = 1 ∧
      pauliMat Q₁ * pauliMat Q₂ = pauliMat S := by
    have hab : hardPairA hn j ≠ hardPairB hn j := by
      intro h; have := congrArg Fin.val h; dsimp [hardPairA, hardPairB] at this; omega
    have h0a : hardSite0 hn ≠ hardPairA hn j := by
      intro h; have := congrArg Fin.val h; dsimp [hardSite0, hardPairA] at this; omega
    have h0b : hardSite0 hn ≠ hardPairB hn j := by
      intro h; have := congrArg Fin.val h; dsimp [hardSite0, hardPairB] at this; omega
    have h1a : hardSpare1 hn ≠ hardPairA hn j := by
      intro h; have := congrArg Fin.val h; dsimp [hardSpare1, hardPairA] at this; omega
    have h1b : hardSpare1 hn ≠ hardPairB hn j := by
      intro h; have := congrArg Fin.val h; dsimp [hardSpare1, hardPairB] at this; omega
    have h2a : hardSpare2 hn ≠ hardPairA hn j := by
      intro h; have := congrArg Fin.val h; dsimp [hardSpare2, hardPairA] at this; omega
    have h2b : hardSpare2 hn ≠ hardPairB hn j := by
      intro h; have := congrArg Fin.val h; dsimp [hardSpare2, hardPairB] at this; omega
    have hspA : evenSpin n (hardPairA hn j) = true := by
      unfold evenSpin hardPairA; simp only [decide_eq_true_eq]; omega
    have hspB : evenSpin n (hardPairB hn j) = true := by
      unfold evenSpin hardPairB; simp only [decide_eq_true_eq]; omega
    have hsp0 : evenSpin n (hardSite0 hn) = true := by simp [evenSpin, hardSite0]
    have hsp1 : evenSpin n (hardSpare1 hn) = true := by simp [evenSpin, hardSpare1]
    have hsp2 : evenSpin n (hardSpare2 hn) = true := by simp [evenSpin, hardSpare2]
    -- Helper proving the product and Z0-anticommutation for any valid `(q1, q2)` disjoint from `{qEx, a_j, b_j}`
    have hbuild : ∀ (q1 q2 : Fin n),
        qEx ≠ q1 → qEx ≠ q2 → q1 ≠ q2 →
        q1 ≠ hardPairA hn j → q1 ≠ hardPairB hn j →
        q2 ≠ hardPairA hn j → q2 ≠ hardPairB hn j →
        (hardSite0 hn = qEx ∨ hardSite0 hn = q1 ∨ hardSite0 hn = q2) →
        ((evenSpin n qEx = true ∧ evenSpin n q1 = true ∧ evenSpin n q2 = true) ∨
         (evenSpin n qEx = false ∧ evenSpin n q1 = false ∧ evenSpin n q2 = true)) →
        ∃ Q₁ Q₂ : PauliString n,
          IsWeight4GroupWord (evenSpin n) qEx isY Q₁ ∧
          IsWeight4GroupWord (evenSpin n) qEx isY Q₂ ∧
          pauliSymplectic Q₁ Z0 = 1 ∧ pauliSymplectic Q₂ Z0 = 1 ∧
          pauliMat Q₁ * pauliMat Q₂ = pauliMat S := by
      intro q1 q2 h01 h02 h12 h1A h1B h2A h2B hhit hsp
      let Q₁ := groupWord4 qEx q1 q2 (hardPairA hn j) isY
      let Q₂ := groupWord4 qEx q1 q2 (hardPairB hn j) isY
      have hW1 : IsWeight4GroupWord (evenSpin n) qEx isY Q₁ :=
        groupWord4_isWeight4 isY h01 h02 hout.1 h12 h1A h2A (by
          rcases hsp with ⟨a, b, c⟩ | ⟨a, b, c⟩
          · exact Or.inl ⟨a, b, c, hspA⟩
          · exact Or.inr ⟨a, b, c, hspA⟩)
      have hW2 : IsWeight4GroupWord (evenSpin n) qEx isY Q₂ :=
        groupWord4_isWeight4 isY h01 h02 hout.2 h12 h1B h2B (by
          rcases hsp with ⟨a, b, c⟩ | ⟨a, b, c⟩
          · exact Or.inl ⟨a, b, c, hspB⟩
          · exact Or.inr ⟨a, b, c, hspB⟩)
      have hsympZ : ∀ (q3 : Fin n),
          pauliSymplectic (groupWord4 qEx q1 q2 q3 isY) Z0 = 1 := by
        intro q3
        unfold pauliSymplectic
        rw [Finset.sum_eq_single (hardSite0 hn)]
        · rcases hhit with hh | hh | hh
          · subst hh; simp [Z0, singleQubitPauli, groupWord4]; cases isY <;> decide
          · subst hh; simp [Z0, singleQubitPauli, groupWord4, h01.symm]; cases isY <;> decide
          · subst hh; simp [Z0, singleQubitPauli, groupWord4, h02.symm]; cases isY <;> decide
        · intro r _ hr; simp [Z0, singleQubitPauli, hr, pauli1Symplectic, pauli1X, pauli1Z]
        · simp
      have hprod : pauliMat Q₁ * pauliMat Q₂ = pauliMat S := by
        rw [pauliMat_eq_prodSingleQubitMat, pauliMat_eq_prodSingleQubitMat, prodSingleQubitMat_mul,
          pauliMat_eq_prodSingleQubitMat]
        congr 1; funext q
        have hsq1 : ∀ p : Pauli1, pauli1Mat p * pauli1Mat p = 1 := fun p => by
          cases p <;> ext u v <;> fin_cases u <;> fin_cases v <;>
            simp [pauli1Mat, Qubit.X, Qubit.Y, Qubit.Z, Matrix.mul_apply, Fin.sum_univ_two]
        by_cases hqA : q = hardPairA hn j
        · subst hqA
          simp [Q₁, Q₂, S, groupWord4, pairSymPauli, hout.1.symm, h1A.symm, h2A.symm, hab, pauli1Mat, L]
        · by_cases hqB : q = hardPairB hn j
          · subst hqB
            simp [Q₁, Q₂, S, groupWord4, pairSymPauli, hout.2.symm, h1B.symm, h2B.symm, hab.symm, pauli1Mat, L]
          · have hEq : Q₁ q = Q₂ q := by simp [Q₁, Q₂, groupWord4, hqA, hqB]
            rw [hEq, hsq1]; simp [S, pairSymPauli, hqA, hqB, pauli1Mat]
      exact ⟨Q₁, Q₂, hW1, hW2, hsympZ _, hsympZ _, hprod⟩
    -- Dispatch the 3 cases on `qEx`
    by_cases hq0 : qEx = hardSite0 hn
    · exact hbuild (hardSpare1 hn) (hardSpare2 hn)
        (by rw [hq0]; intro h; have := congrArg Fin.val h; simp [hardSite0, hardSpare1] at this)
        (by rw [hq0]; intro h; have := congrArg Fin.val h; simp [hardSite0, hardSpare2] at this)
        (by intro h; have := congrArg Fin.val h; simp [hardSpare1, hardSpare2] at this)
        h1a h1b h2a h2b (Or.inl hq0.symm) (Or.inl ⟨hq0 ▸ hsp0, hsp1, hsp2⟩)
    · by_cases hev : evenSpin n qEx = true
      · let w : Fin n := if qEx = hardSpare1 hn then hardSpare2 hn else hardSpare1 hn
        have hw_ne_qEx : qEx ≠ w := by
          dsimp [w]; split_ifs with h
          · rw [h]; intro he; have := congrArg Fin.val he; simp [hardSpare1, hardSpare2] at this
          · exact h
        have hw_ne0 : w ≠ hardSite0 hn := by
          dsimp [w]; split_ifs <;> (intro h; have := congrArg Fin.val h; simp [hardSpare1, hardSpare2, hardSite0] at this)
        have hwA : w ≠ hardPairA hn j := by dsimp [w]; split_ifs; exact h2a; exact h1a
        have hwB : w ≠ hardPairB hn j := by dsimp [w]; split_ifs; exact h2b; exact h1b
        have hwSp : evenSpin n w = true := by dsimp [w]; split_ifs; exact hsp2; exact hsp1
        exact hbuild w (hardSite0 hn) hw_ne_qEx hq0 hw_ne0 hwA hwB h0a h0b
          (Or.inr (Or.inr rfl)) (Or.inl ⟨hev, hwSp, hsp0⟩)
      · have hodd : evenSpin n qEx = false := Bool.eq_false_iff.mpr hev
        let o1 : Fin n := ⟨1, by omega⟩
        let o2 : Fin n := ⟨3, by omega⟩
        let w : Fin n := if qEx = o1 then o2 else o1
        have hw_ne_qEx : qEx ≠ w := by
          dsimp [w, o1, o2]; split_ifs with h
          · rw [h]; intro he; have := congrArg Fin.val he; simp at this
          · exact h
        have hw_ne0 : w ≠ hardSite0 hn := by
          dsimp [w, o1, o2]; split_ifs <;> (intro h; have := congrArg Fin.val h; simp [hardSite0] at this)
        have hwA : w ≠ hardPairA hn j := by
          dsimp [w, o1, o2]; split_ifs <;> (intro h; have := congrArg Fin.val h; dsimp [hardPairA] at this; omega)
        have hwB : w ≠ hardPairB hn j := by
          dsimp [w, o1, o2]; split_ifs <;> (intro h; have := congrArg Fin.val h; dsimp [hardPairB] at this; omega)
        have hwSp : evenSpin n w = false := by dsimp [w, o1, o2]; split_ifs <;> simp [evenSpin]
        exact hbuild w (hardSite0 hn) hw_ne_qEx hq0 hw_ne0 hwA hwB h0a h0b
          (Or.inr (Or.inr rfl)) (Or.inr ⟨hodd, hwSp, hsp0⟩)
  -- Step 2: Every effect commutes with `S`
  rcases hex_words with ⟨Q₁, Q₂, hW1, hW2, hZ1, hZ2, hprod⟩
  have hZ0Q2 : pauliMat Z0 * pauliMat Q₂ = -(pauliMat Q₂ * pauliMat Z0) :=
    pauliMat_anticomm_of_symp_one Z0 Q₂ (by rw [pauliSymplectic_symm]; exact hZ2)
  have hC12 : (pauliMat Q₁ * pauliMat Z0) * (pauliMat Q₂ * pauliMat Z0) = -pauliMat S := by
    calc (pauliMat Q₁ * pauliMat Z0) * (pauliMat Q₂ * pauliMat Z0)
        = pauliMat Q₁ * (pauliMat Z0 * pauliMat Q₂) * pauliMat Z0 := by simp only [Matrix.mul_assoc]
      _ = -(pauliMat Q₁ * pauliMat Q₂ * (pauliMat Z0 * pauliMat Z0)) := by
          rw [hZ0Q2, Matrix.mul_neg, Matrix.neg_mul]; simp only [Matrix.mul_assoc]
      _ = -pauliMat S := by rw [pauliMat_sq_one, Matrix.mul_one, hprod]
  have hE_comm_S : ∀ y : Fin m,
      let E := (Λ.mats y).mat.submatrix (equivFin1 (QubitVec n)).symm (equivFin1 (QubitVec n)).symm
      pauliMat S * E * pauliMat S = E := by
    intro y E
    have hc1 : E * (pauliMat Q₁ * pauliMat Z0) = (pauliMat Q₁ * pauliMat Z0) * E :=
      hcompat.2.2 Q₁ hW1 (hPa.symm ▸ hZ1) y
    have hc2 : E * (pauliMat Q₂ * pauliMat Z0) = (pauliMat Q₂ * pauliMat Z0) * E :=
      hcompat.2.2 Q₂ hW2 (hPa.symm ▸ hZ2) y
    have hES : E * pauliMat S = pauliMat S * E := by
      have hneg : E * (-pauliMat S) = (-pauliMat S) * E := by
        rw [← hC12, ← Matrix.mul_assoc, hc1, Matrix.mul_assoc, hc2, ← Matrix.mul_assoc]
      rw [Matrix.mul_neg, Matrix.neg_mul] at hneg
      exact neg_injective hneg
    calc pauliMat S * E * pauliMat S
        = pauliMat S * (pauliMat S * E) := by rw [Matrix.mul_assoc, hES]
      _ = (pauliMat S * pauliMat S) * E := by rw [Matrix.mul_assoc]
      _ = E := by rw [pauliMat_sq_one, Matrix.one_mul]
  -- Step 3: `S` preserves `ρ_*` and negates `T_{jl}`, so `S ρ_{jl} S + ρ_{jl} = 2 ρ_*`
  have hS_comm_RefT : pauliMat S * pauliMat (hardRefT hn) = pauliMat (hardRefT hn) * pauliMat S := by
    have hsymp : pauliSymplectic S (hardRefT hn) = 0 := by
      unfold pauliSymplectic
      refine Finset.sum_eq_zero fun q _ => ?_
      by_cases hq : q = hardPairA hn j ∨ q = hardPairB hn j
      · have h0 : q ≠ hardSite0 hn := by rcases hq with rfl | rfl <;> (intro h; have := congrArg Fin.val h; dsimp [hardPairA, hardPairB, hardSite0] at this; omega)
        have h1 : q ≠ hardSpare1 hn := by rcases hq with rfl | rfl <;> (intro h; have := congrArg Fin.val h; dsimp [hardPairA, hardPairB, hardSpare1] at this; omega)
        have h2 : q ≠ hardSpare2 hn := by rcases hq with rfl | rfl <;> (intro h; have := congrArg Fin.val h; dsimp [hardPairA, hardPairB, hardSpare2] at this; omega)
        have h3 : q ≠ hardSpare3 hn := by rcases hq with rfl | rfl <;> (intro h; have := congrArg Fin.val h; dsimp [hardPairA, hardPairB, hardSpare3] at this; omega)
        simp [hardRefT, h0, h1, h2, h3, pauli1Symplectic, pauli1X, pauli1Z]
      · simp [S, pairSymPauli, hq, pauli1Symplectic, pauli1X, pauli1Z]
    have h := pauliMat_comm_or_anticomm S (hardRefT hn); rw [hsymp] at h; simpa using h
  have hS_anti_AltT : pauliMat S * pauliMat (hardAltT hn j l) = -(pauliMat (hardAltT hn j l) * pauliMat S) := by
    have hab : hardPairA hn j ≠ hardPairB hn j := by
      intro h; have := congrArg Fin.val h; dsimp [hardPairA, hardPairB] at this; omega
    have h0a : hardPairA hn j ≠ hardSite0 hn := by intro h; have := congrArg Fin.val h; dsimp [hardPairA, hardSite0] at this; omega
    have h0b : hardPairB hn j ≠ hardSite0 hn := by intro h; have := congrArg Fin.val h; dsimp [hardPairB, hardSite0] at this; omega
    have hsymp : pauliSymplectic S (hardAltT hn j l) = 1 := by
      unfold pauliSymplectic
      have hpair : ∑ q : Fin n, pauli1Symplectic (S q) (hardAltT hn j l q) =
          pauli1Symplectic (S (hardPairA hn j)) (hardAltT hn j l (hardPairA hn j)) +
          pauli1Symplectic (S (hardPairB hn j)) (hardAltT hn j l (hardPairB hn j)) := by
        rw [← Finset.sum_subset (s₁ := {hardPairA hn j, hardPairB hn j}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hab]
        · intro q _ hnm
          have hnot : ¬ (q = hardPairA hn j ∨ q = hardPairB hn j) := by simpa using hnm
          simp [S, pairSymPauli, hnot, pauli1Symplectic, pauli1X, pauli1Z]
      rw [hpair]
      simp only [S, pairSymPauli, hardAltT, h0a, h0b, hab, hab.symm, ↓reduceIte, true_or, or_true, L]
      cases isY <;> decide
    exact pauliMat_anticomm_of_symp_one S (hardAltT hn j l) hsymp
  have hS_ref : pauliMat S * (hardRefState hn hα0 hα).m * pauliMat S = (hardRefState hn hα0 hα).m := by
    rw [hardRefState_m_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, hS_comm_RefT, Matrix.mul_assoc,
      pauliMat_sq_one, Matrix.mul_one]
  have hS_alt_sum :
      pauliMat S * (hardAltState hn hα0 hα j l).m * pauliMat S + (hardAltState hn hα0 hα j l).m =
      (2 : ℂ) • (hardRefState hn hα0 hα).m := by
    have hS_alt : pauliMat S * (hardAltState hn hα0 hα j l).m * pauliMat S =
        (hardRefState hn hα0 hα).m * (1 - ((2 * α : ℝ) : ℂ) • pauliMat (hardAltT hn j l)) := by
      rw [hardAltState_m_eq_mul]
      calc pauliMat S * ((hardRefState hn hα0 hα).m * (1 + ((2 * α : ℝ) : ℂ) • pauliMat (hardAltT hn j l))) * pauliMat S
          = (pauliMat S * (hardRefState hn hα0 hα).m * pauliMat S) *
              (pauliMat S * (1 + ((2 * α : ℝ) : ℂ) • pauliMat (hardAltT hn j l)) * pauliMat S) := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc (pauliMat S) (pauliMat S), pauliMat_sq_one, Matrix.one_mul]
        _ = (hardRefState hn hα0 hα).m * (1 - ((2 * α : ℝ) : ℂ) • pauliMat (hardAltT hn j l)) := by
              rw [hS_ref, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul,
                Matrix.smul_mul, hS_anti_AltT, Matrix.neg_mul, Matrix.mul_assoc, pauliMat_sq_one,
                Matrix.mul_one, smul_neg, sub_eq_add_neg]
    rw [hS_alt, hardAltState_m_eq_mul, ← Matrix.mul_add]
    have hadd : (1 - ((2 * α : ℝ) : ℂ) • pauliMat (hardAltT hn j l)) +
        (1 + ((2 * α : ℝ) : ℂ) • pauliMat (hardAltT hn j l)) = (2 : ℂ) • 1 := by
      ext u v; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hadd, Matrix.mul_smul, Matrix.mul_one]
  -- Step 4: Conclude equal measurement distributions
  ext y
  let E := (Λ.mats y).mat.submatrix (equivFin1 (QubitVec n)).symm (equivFin1 (QubitVec n)).symm
  have htr_eq : ∀ ρ : MState (QubitVec n),
      (Λ.measure (ρ ⊗ᴹ^ 1) y : ℝ) = RCLike.re ((E * ρ.m).trace) := by
    intro ρ
    change RCLike.re (((Λ.mats y).mat * (ρ ⊗ᴹ^ 1).m).trace) = RCLike.re ((E * ρ.m).trace)
    have h1 : (ρ ⊗ᴹ^ 1).m = ρ.m.submatrix (equivFin1 (QubitVec n)) (equivFin1 (QubitVec n)) := by
      ext f g; simp [MState.npow, MState.piProd, Matrix.piProd, equivFin1]; rfl
    rw [h1, trace_mul_reindex (equivFin1 (QubitVec n)) (Λ.mats y).mat ρ.m (fun i j => by simp)]
  rw [htr_eq, htr_eq]
  have htr_sym : (E * (pauliMat S * (hardAltState hn hα0 hα j l).m * pauliMat S)).trace =
      (E * (hardAltState hn hα0 hα j l).m).trace := by
    calc (E * (pauliMat S * (hardAltState hn hα0 hα j l).m * pauliMat S)).trace
        = ((E * pauliMat S * (hardAltState hn hα0 hα j l).m) * pauliMat S).trace := by simp only [Matrix.mul_assoc]
      _ = (pauliMat S * (E * pauliMat S * (hardAltState hn hα0 hα j l).m)).trace := Matrix.trace_mul_comm _ _
      _ = ((pauliMat S * E * pauliMat S) * (hardAltState hn hα0 hα j l).m).trace := by simp only [Matrix.mul_assoc]
      _ = (E * (hardAltState hn hα0 hα j l).m).trace := by rw [hE_comm_S y]
  have h2tr : (2 : ℂ) * (E * (hardAltState hn hα0 hα j l).m).trace =
      (2 : ℂ) * (E * (hardRefState hn hα0 hα).m).trace := by
    calc (2 : ℂ) * (E * (hardAltState hn hα0 hα j l).m).trace
        = (E * (pauliMat S * (hardAltState hn hα0 hα j l).m * pauliMat S)).trace +
          (E * (hardAltState hn hα0 hα j l).m).trace := by rw [htr_sym]; ring
      _ = (E * (pauliMat S * (hardAltState hn hα0 hα j l).m * pauliMat S +
            (hardAltState hn hα0 hα j l).m)).trace := by rw [← Matrix.trace_add, ← Matrix.mul_add]
      _ = (E * ((2 : ℂ) • (hardRefState hn hα0 hα).m)).trace := by rw [hS_alt_sum]
      _ = (2 : ℂ) * (E * (hardRefState hn hα0 hα).m).trace := by rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have htr_final : (E * (hardAltState hn hα0 hα j l).m).trace = (E * (hardRefState hn hα0 hα).m).trace :=
    mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2tr
  rw [htr_final]

/-! #### Stopped Protocol, Classical Simulation & Exact Mixture `χ² = ((1 + 4α²)^t - 1) / r` -/

/-- Uniform mixture over `l : Fin r` of `t`-copy alternative basis distributions `p_{jl}^{⊗ t}`. -/
def hardMixAltDist {n : ℕ} (hn : 20 ≤ n) {α : ℝ} (hα0 : 0 ≤ α) (hα : 2 * α ≤ 3 / 4)
    (j : Fin (hardR n)) (t : ℕ) : ProbDistribution (Fin t → QubitVec n) :=
  have hr_pos : (0 : ℝ) < (hardR n : ℝ) := by have := hardR_ge_two hn; exact_mod_cast (by omega : 0 < hardR n)
  ProbDistribution.mk'
    (fun x => (hardR n : ℝ)⁻¹ * ∑ l : Fin (hardR n),
      (probProdPi (fun _ : Fin t => hardAltDist hn hα0 hα j l) x : ℝ))
    (fun x => mul_nonneg (inv_nonneg.mpr hr_pos.le)
      (Finset.sum_nonneg fun l _ => prob_nonneg _ x))
    (by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [(probProdPi (fun _ : Fin t => hardAltDist hn hα0 hα j _)).normalized]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ hr_pos.ne')

/-- Exact `χ²`-divergence identity (`app_qubits.tex:100–104`):
    `χ²((1/r) ∑_l p_{jl}^{⊗ t} ‖ p_*^{⊗ t}) = ((1 + 4α²)^t - 1) / r`. -/
lemma chiSqDiv_hardMixAlt_eq {n : ℕ} (hn : 20 ≤ n) {α : ℝ} (hα0 : 0 ≤ α) (hα : 2 * α ≤ 3 / 4)
    (j : Fin (hardR n)) (t : ℕ) :
    chiSqDiv (hardMixAltDist hn hα0 hα j t) (probProdPi (fun _ : Fin t => hardRefDist hn hα0 hα)) =
      ((1 + 4 * α ^ 2) ^ t - 1) / (hardR n : ℝ) := by
  have hr2 := hardR_ge_two hn
  have hr_pos : (0 : ℝ) < (hardR n : ℝ) := by exact_mod_cast (by omega : 0 < hardR n)
  let p0 : ProbDistribution (Fin t → QubitVec n) := probProdPi (fun _ : Fin t => hardRefDist hn hα0 hα)
  have hp0_pos : ∀ x : Fin t → QubitVec n, 0 < (p0 x : ℝ) := fun x => by
    rw [probProdPi_apply]; exact Finset.prod_pos fun c _ => hardRefDist_pos hn hα0 hα (x c)
  let Lrat (l : Fin (hardR n)) (x : Fin t → QubitVec n) : ℝ :=
    ∏ c : Fin t, (1 + 2 * α * pauliZChar (hardAltT hn j l) (x c))
  have halt_eq : ∀ (l : Fin (hardR n)) (x : Fin t → QubitVec n),
      (probProdPi (fun _ : Fin t => hardAltDist hn hα0 hα j l) x : ℝ) = (p0 x : ℝ) * Lrat l x := by
    intro l x
    rw [probProdPi_apply, probProdPi_apply, ← Finset.prod_mul_distrib]
    rfl
  -- Single-copy inner product `∑_z p_*(z) (1 + 2α χ_{jl₁}(z)) (1 + 2α χ_{jl₂}(z))`
  have hinner1 : ∀ l₁ l₂ : Fin (hardR n),
      ∑ z : QubitVec n, (hardRefDist hn hα0 hα z : ℝ) *
        (1 + 2 * α * pauliZChar (hardAltT hn j l₁) z) *
        (1 + 2 * α * pauliZChar (hardAltT hn j l₂) z) =
      if l₁ = l₂ then 1 + 4 * α ^ 2 else 1 := by
    intro l₁ l₂
    have hmean0 : ∀ l : Fin (hardR n),
        ∑ z : QubitVec n, (hardRefDist hn hα0 hα z : ℝ) * pauliZChar (hardAltT hn j l) z = 0 := by
      intro l
      have hterm : ∀ z : QubitVec n,
          (hardRefDist hn hα0 hα z : ℝ) * pauliZChar (hardAltT hn j l) z =
          (2 : ℝ) ^ (-(n : ℤ)) * pauliZChar (hardAltT hn j l) z +
          (2 : ℝ) ^ (-(n : ℤ)) * α * pauliZChar (hardRefAltProd hn j l) z := by
        intro z
        rw [← pauliZChar_hardRefAltProd hn j l z]
        change (2 : ℝ) ^ (-(n : ℤ)) * (1 + α * pauliZChar (hardRefT hn) z) * pauliZChar (hardAltT hn j l) z = _
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_pauliZChar_hardAltT hn j l, sum_pauliZChar_hardRefAltProd hn j l]
      ring
    have hexp : ∀ z : QubitVec n,
        (hardRefDist hn hα0 hα z : ℝ) * (1 + 2 * α * pauliZChar (hardAltT hn j l₁) z) *
          (1 + 2 * α * pauliZChar (hardAltT hn j l₂) z) =
        (hardRefDist hn hα0 hα z : ℝ) +
        (2 * α) * ((hardRefDist hn hα0 hα z : ℝ) * pauliZChar (hardAltT hn j l₁) z) +
        (2 * α) * ((hardRefDist hn hα0 hα z : ℝ) * pauliZChar (hardAltT hn j l₂) z) +
        (4 * α ^ 2) * ((hardRefDist hn hα0 hα z : ℝ) * (pauliZChar (hardAltT hn j l₁) z * pauliZChar (hardAltT hn j l₂) z)) :=
      fun z => by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hmean0, (hardRefDist hn hα0 hα).normalized]
    by_cases heq : l₁ = l₂
    · subst heq
      simp only [↓reduceIte, mul_zero, add_zero]
      have hsq1 : ∀ z, (hardRefDist hn hα0 hα z : ℝ) *
          (pauliZChar (hardAltT hn j l₁) z * pauliZChar (hardAltT hn j l₁) z) = (hardRefDist hn hα0 hα z : ℝ) := by
        intro z; rw [← sq, pauliZChar_sq, mul_one]
      simp_rw [hsq1, (hardRefDist hn hα0 hα).normalized]; ring
    · simp only [heq, ↓reduceIte, mul_zero, add_zero]
      -- Cross-term `χ_{jl₁} * χ_{jl₂}` has support `{v_{l₁}, v_{l₂}}`, disjoint from `supp(T_*)`!
      have hv_ne : hardLabelV hn l₁ ≠ hardLabelV hn l₂ := fun h =>
        heq (Fin.ext (by have := congrArg Fin.val h; dsimp [hardLabelV] at this; omega))
      have hprod12 : ∀ z : QubitVec n,
          pauliZChar (hardAltT hn j l₁) z * pauliZChar (hardAltT hn j l₂) z =
          ∏ q ∈ ({hardLabelV hn l₁, hardLabelV hn l₂} : Finset (Fin n)), if z q = 0 then (1 : ℝ) else -1 := by
        intro z
        rw [pauliZChar_eq_prod_ite, pauliZChar_eq_prod_ite, ← Finset.prod_mul_distrib,
          ← Finset.prod_subset (s₁ := {hardLabelV hn l₁, hardLabelV hn l₂}) (Finset.subset_univ _)]
        · refine Finset.prod_congr rfl fun q hq => ?_
          have hq_cases : q = hardLabelV hn l₁ ∨ q = hardLabelV hn l₂ := by
            simpa using hq
          have h0 : q ≠ hardSite0 hn := by
            rcases hq_cases with rfl | rfl <;> (intro h; have := congrArg Fin.val h; dsimp [hardLabelV, hardSite0] at this; omega)
          have ha : q ≠ hardPairA hn j := by
            rcases hq_cases with rfl | rfl <;> (intro h; have := congrArg Fin.val h; dsimp [hardLabelV, hardPairA] at this; omega)
          have hb : q ≠ hardPairB hn j := by
            rcases hq_cases with rfl | rfl <;> (intro h; have := congrArg Fin.val h; dsimp [hardLabelV, hardPairB] at this; omega)
          rcases hq_cases with rfl | rfl
          · simp [hardAltT, h0, ha, hb, hv_ne]
          · simp [hardAltT, h0, ha, hb, hv_ne.symm]
        · intro q _ hnm
          have h1' : q ≠ hardLabelV hn l₁ := fun h => hnm (by simp [h])
          have h2' : q ≠ hardLabelV hn l₂ := fun h => hnm (by simp [h])
          have hEq : hardAltT hn j l₁ q = hardAltT hn j l₂ q := by simp [hardAltT, h1', h2']
          rw [hEq]; split_ifs <;> norm_num
      have hprodRef12 : ∀ z : QubitVec n,
          pauliZChar (hardRefT hn) z * (pauliZChar (hardAltT hn j l₁) z * pauliZChar (hardAltT hn j l₂) z) =
          ∏ q ∈ (pauliSupport (hardRefT hn) ∪ {hardLabelV hn l₁, hardLabelV hn l₂}),
            if z q = 0 then (1 : ℝ) else -1 := by
        intro z
        rw [hprod12 z, Finset.prod_union]
        · rfl
        · rw [Finset.disjoint_right]
          intro q hq hmem
          have hneI : hardRefT hn q ≠ .I := (Finset.mem_filter.mp hmem).2
          have hq_cases : q = hardLabelV hn l₁ ∨ q = hardLabelV hn l₂ := by simpa using hq
          have h0 : q ≠ hardSite0 hn := by
            rcases hq_cases with rfl | rfl <;> (intro h; have := congrArg Fin.val h; dsimp [hardLabelV, hardSite0] at this; omega)
          have h1 : q ≠ hardSpare1 hn := by
            rcases hq_cases with rfl | rfl <;> (intro h; have := congrArg Fin.val h; dsimp [hardLabelV, hardSpare1] at this; omega)
          have h2 : q ≠ hardSpare2 hn := by
            rcases hq_cases with rfl | rfl <;> (intro h; have := congrArg Fin.val h; dsimp [hardLabelV, hardSpare2] at this; omega)
          have h3 : q ≠ hardSpare3 hn := by
            rcases hq_cases with rfl | rfl <;> (intro h; have := congrArg Fin.val h; dsimp [hardLabelV, hardSpare3] at this; omega)
          exact hneI (by simp [hardRefT, h0, h1, h2, h3])
      have hcross0 : ∑ z : QubitVec n, (hardRefDist hn hα0 hα z : ℝ) *
          (pauliZChar (hardAltT hn j l₁) z * pauliZChar (hardAltT hn j l₂) z) = 0 := by
        have hterm : ∀ z : QubitVec n,
            (hardRefDist hn hα0 hα z : ℝ) * (pauliZChar (hardAltT hn j l₁) z * pauliZChar (hardAltT hn j l₂) z) =
            (2 : ℝ) ^ (-(n : ℤ)) * (∏ q ∈ ({hardLabelV hn l₁, hardLabelV hn l₂} : Finset (Fin n)), if z q = 0 then (1 : ℝ) else -1) +
            (2 : ℝ) ^ (-(n : ℤ)) * α * (∏ q ∈ (pauliSupport (hardRefT hn) ∪ {hardLabelV hn l₁, hardLabelV hn l₂}), if z q = 0 then (1 : ℝ) else -1) := by
          intro z
          rw [← hprod12 z, ← hprodRef12 z]
          change (2 : ℝ) ^ (-(n : ℤ)) * (1 + α * pauliZChar (hardRefT hn) z) * _ = _
          ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
          sum_zChar_eq_zero ⟨hardLabelV hn l₁, Finset.mem_insert_self _ _⟩,
          sum_zChar_eq_zero ⟨hardLabelV hn l₁, Finset.mem_union_right _ (Finset.mem_insert_self _ _)⟩]
        ring
      rw [hcross0]; ring
  -- Expand `chiSqDiv` by squaring the averaged likelihood ratio
  unfold chiSqDiv
  have hpt : ∀ x : Fin t → QubitVec n,
      (if (p0 x : ℝ) = 0 then (0 : ℝ) else
        ((hardMixAltDist hn hα0 hα j t x : ℝ) - (p0 x : ℝ)) ^ 2 / (p0 x : ℝ)) =
      ((hardR n : ℝ) ^ 2)⁻¹ * ∑ l₁ : Fin (hardR n), ∑ l₂ : Fin (hardR n),
        (p0 x : ℝ) * (Lrat l₁ x - 1) * (Lrat l₂ x - 1) := by
    intro x
    have hpx := hp0_pos x
    simp only [hpx.ne', ↓reduceIte]
    have hdiff : (hardMixAltDist hn hα0 hα j t x : ℝ) - (p0 x : ℝ) =
        (p0 x : ℝ) * ((hardR n : ℝ)⁻¹ * ∑ l : Fin (hardR n), (Lrat l x - 1)) := by
      change (hardR n : ℝ)⁻¹ * (∑ l : Fin (hardR n), (probProdPi (fun _ : Fin t => hardAltDist hn hα0 hα j l) x : ℝ)) -
        (p0 x : ℝ) = _
      simp_rw [halt_eq, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      field_simp [hr_pos.ne']
    rw [hdiff, mul_pow, mul_pow, sq (p0 x : ℝ), mul_assoc, mul_div_cancel_left₀ _ hpx.ne', inv_pow,
      sq (∑ l, (Lrat l x - 1)), Finset.sum_mul]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l₁ _ => Finset.sum_congr rfl fun l₂ _ => by ring
  refine (Finset.sum_congr rfl fun x _ => hpt x).trans ?_
  rw [← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap2 : ∑ l₁ : Fin (hardR n), ∑ x : Fin t → QubitVec n, ∑ l₂ : Fin (hardR n),
        (p0 x : ℝ) * (Lrat l₁ x - 1) * (Lrat l₂ x - 1) =
      ∑ l₁ : Fin (hardR n), ∑ l₂ : Fin (hardR n), ∑ x : Fin t → QubitVec n,
        (p0 x : ℝ) * (Lrat l₁ x - 1) * (Lrat l₂ x - 1) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hswap2]
  have hpair_sum : ∀ l₁ l₂ : Fin (hardR n),
      ∑ x : Fin t → QubitVec n, (p0 x : ℝ) * (Lrat l₁ x - 1) * (Lrat l₂ x - 1) =
        if l₁ = l₂ then (1 + 4 * α ^ 2) ^ t - 1 else 0 := by
    intro l₁ l₂
    have hexp : ∀ x : Fin t → QubitVec n,
        (p0 x : ℝ) * (Lrat l₁ x - 1) * (Lrat l₂ x - 1) =
        (p0 x : ℝ) * Lrat l₁ x * Lrat l₂ x - (p0 x : ℝ) * Lrat l₁ x - (p0 x : ℝ) * Lrat l₂ x + (p0 x : ℝ) :=
      fun _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← halt_eq,
      (probProdPi (fun _ : Fin t => hardAltDist hn hα0 hα j l₁)).normalized,
      (probProdPi (fun _ : Fin t => hardAltDist hn hα0 hα j l₂)).normalized, p0.normalized]
    have hprod_t : ∑ x : Fin t → QubitVec n, (p0 x : ℝ) * Lrat l₁ x * Lrat l₂ x =
        (if l₁ = l₂ then 1 + 4 * α ^ 2 else 1) ^ t := by
      have hfac : ∀ x : Fin t → QubitVec n,
          (p0 x : ℝ) * Lrat l₁ x * Lrat l₂ x =
          ∏ c : Fin t, ((hardRefDist hn hα0 hα (x c) : ℝ) *
            (1 + 2 * α * pauliZChar (hardAltT hn j l₁) (x c)) *
            (1 + 2 * α * pauliZChar (hardAltT hn j l₂) (x c))) := fun x => by
        dsimp only [p0, Lrat]; rw [probProdPi_apply, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      simp_rw [hfac]
      rw [← Fintype.prod_sum (fun (_ : Fin t) (z : QubitVec n) =>
        (hardRefDist hn hα0 hα z : ℝ) * (1 + 2 * α * pauliZChar (hardAltT hn j l₁) z) *
          (1 + 2 * α * pauliZChar (hardAltT hn j l₂) z))]
      simp_rw [hinner1 l₁ l₂, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp_rw [halt_eq]
    rw [hprod_t]
    split_ifs <;> simp
  simp_rw [hpair_sum]
  simp [Finset.sum_ite_eq]
  field_simp [hr_pos.ne']

/-- Count of quantum shots targeting pair `j` (`qEx ∈ {a_j, b_j}`) along a transcript of `P`. -/
def pairShotsCount {n : ℕ} (hn : 20 ≤ n) {lamH : ℝ} {Out : Type}
    (P : CompleteGroupProtocol n (evenSpin n) (hardZ0Obj (by omega) lamH) Out)
    (j : Fin (hardR n)) :
    AdaptiveBatchProtocol.Transcript P.toAdaptiveBatch → ℕ :=
  match P with
  | .halt _ => fun _ => 0
  | .coin _ _ _ next => fun ⟨y, t'⟩ => pairShotsCount hn (next y) j t'
  | .step _ qEx _ _ _ _ _ next => fun ⟨y, t'⟩ =>
      (if qEx = hardPairA hn j ∨ qEx = hardPairB hn j then 1 else 0) +
        pairShotsCount hn (next y) j t'

lemma sum_pairShotsCount_le_copies {n : ℕ} (hn : 20 ≤ n) {lamH : ℝ} {Out : Type}
    (P : CompleteGroupProtocol n (evenSpin n) (hardZ0Obj (by omega) lamH) Out)
    (t : AdaptiveBatchProtocol.Transcript P.toAdaptiveBatch) :
    ∑ j : Fin (hardR n), pairShotsCount hn P j t ≤ AdaptiveBatchProtocol.transcriptCopies t := by
  induction P with
  | halt _ => simp [pairShotsCount]
  | coin _ _ _ next ih =>
      rcases t with ⟨y, t'⟩
      simpa [pairShotsCount, CompleteGroupProtocol.toAdaptiveBatch, AdaptiveBatchProtocol.transcriptCopies] using ih y t'
  | step _ qEx _ _ _ _ _ next ih =>
      rcases t with ⟨y, t'⟩
      simp only [pairShotsCount, Finset.sum_add_distrib, CompleteGroupProtocol.toAdaptiveBatch,
        AdaptiveBatchProtocol.transcriptCopies]
      have h1 : ∑ j : Fin (hardR n), (if qEx = hardPairA hn j ∨ qEx = hardPairB hn j then 1 else 0) ≤ 1 := by
        rw [← Finset.card_filter]
        refine Finset.card_le_one.mpr fun j₁ h1 j₂ h2 => ?_
        have c1 := (Finset.mem_filter.mp h1).2
        have c2 := (Finset.mem_filter.mp h2).2
        apply Fin.ext
        rcases c1 with h1a | h1b <;> rcases c2 with h2a | h2b
        · have := congrArg Fin.val (h1a.symm.trans h2a); dsimp [hardPairA] at this; omega
        · have := congrArg Fin.val (h1a.symm.trans h2b); dsimp [hardPairA, hardPairB] at this; omega
        · have := congrArg Fin.val (h1b.symm.trans h2a); dsimp [hardPairA, hardPairB] at this; omega
        · have := congrArg Fin.val (h1b.symm.trans h2b); dsimp [hardPairB] at this; omega
      exact Nat.add_le_add h1 (ih y t')

/-- Pair-localized KL chain rule (Part (a)): `D(transcript_*(P) ‖ transcript_{jl}(P)) ≤ 16 α² E_*[N_j]`. -/
lemma completeGroup_kl_le_pairShots {n : ℕ} (hn : 20 ≤ n) {lamH α : ℝ}
    (hα0 : 0 ≤ α) (hα : 2 * α ≤ 3 / 4) {Out : Type}
    (P : CompleteGroupProtocol n (evenSpin n) (hardZ0Obj (by omega) lamH) Out)
    (j l : Fin (hardR n)) :
    AbsCont (AdaptiveBatchProtocol.transcriptLaw P.toAdaptiveBatch
        (AdaptiveBatchProtocol.iidSupply (hardRefState hn hα0 hα)))
      (AdaptiveBatchProtocol.transcriptLaw P.toAdaptiveBatch
        (AdaptiveBatchProtocol.iidSupply (hardAltState hn hα0 hα j l))) ∧
    klDiv (AdaptiveBatchProtocol.transcriptLaw P.toAdaptiveBatch
        (AdaptiveBatchProtocol.iidSupply (hardRefState hn hα0 hα)))
      (AdaptiveBatchProtocol.transcriptLaw P.toAdaptiveBatch
        (AdaptiveBatchProtocol.iidSupply (hardAltState hn hα0 hα j l))) ≤
      16 * α ^ 2 * probExpect (AdaptiveBatchProtocol.transcriptLaw P.toAdaptiveBatch
        (AdaptiveBatchProtocol.iidSupply (hardRefState hn hα0 hα)))
        (fun t => (pairShotsCount hn P j t : ℝ)) := by
  let s1 := AdaptiveBatchProtocol.iidSupply (B := 1) (hardRefState hn hα0 hα)
  let s2 := AdaptiveBatchProtocol.iidSupply (B := 1) (hardAltState hn hα0 hα j l)
  induction P with
  | halt out =>
      dsimp only [CompleteGroupProtocol.toAdaptiveBatch, AdaptiveBatchProtocol.transcriptLaw]
      refine ⟨absCont_refl _, ?_⟩
      unfold klDiv probExpect
      simp [pairShotsCount]
  | coin m hm p next ih =>
      have hcoin : (classicalCoinPOVM p).measure (s1 0 (by omega)) =
          (classicalCoinPOVM p).measure (s2 0 (by omega)) := by
        rw [classicalCoinPOVM_measure, classicalCoinPOVM_measure]
      have hac : AbsCont (AdaptiveBatchProtocol.transcriptLaw (CompleteGroupProtocol.coin m hm p next).toAdaptiveBatch s1)
          (AdaptiveBatchProtocol.transcriptLaw (CompleteGroupProtocol.coin m hm p next).toAdaptiveBatch s2) := by
        intro ⟨y, t'⟩ h0
        change ((classicalCoinPOVM p).measure (s2 0 (by omega)) y : ℝ) *
            (AdaptiveBatchProtocol.transcriptLaw (next y).toAdaptiveBatch s2 t' : ℝ) = 0 at h0
        change ((classicalCoinPOVM p).measure (s1 0 (by omega)) y : ℝ) *
            (AdaptiveBatchProtocol.transcriptLaw (next y).toAdaptiveBatch s1 t' : ℝ) = 0
        rw [hcoin]
        rcases mul_eq_zero.mp h0 with hy | ht
        · rw [hy, zero_mul]
        · rw [(ih y).1 t' ht, mul_zero]
      refine ⟨hac, ?_⟩
      have hac_coin : AbsCont ((classicalCoinPOVM p).measure (s1 0 (by omega)))
          ((classicalCoinPOVM p).measure (s2 0 (by omega))) := by
        rw [hcoin]; exact absCont_refl _
      change klDiv (AdaptiveBatchProtocol.transcriptLaw (.step 0 (by omega) m hm (classicalCoinPOVM p) _) s1)
        (AdaptiveBatchProtocol.transcriptLaw (.step 0 (by omega) m hm (classicalCoinPOVM p) _) s2) ≤ _
      rw [AdaptiveBatchProtocol.klDiv_transcriptLaw_step 0 (by omega) m hm (classicalCoinPOVM p) _ s1 s2
        hac_coin (fun y => (ih y).1)]
      have hkl0 : klDiv ((classicalCoinPOVM p).measure (s1 0 (by omega)))
          ((classicalCoinPOVM p).measure (s2 0 (by omega))) = 0 := by
        rw [hcoin]; unfold klDiv; refine Finset.sum_eq_zero fun y _ => ?_
        split_ifs with hy
        · rfl
        · rw [div_self hy, Real.log_one, mul_zero]
      rw [hkl0, zero_add]
      have hexp : probExpect (AdaptiveBatchProtocol.transcriptLaw
            (CompleteGroupProtocol.coin m hm p next).toAdaptiveBatch
            (AdaptiveBatchProtocol.iidSupply (hardRefState hn hα0 hα)))
            (fun t => (pairShotsCount hn (.coin m hm p next) j t : ℝ)) =
          probExpect ((classicalCoinPOVM p).measure (s1 0 (by omega)))
            (fun y => probExpect (AdaptiveBatchProtocol.transcriptLaw (next y).toAdaptiveBatch s1)
              (fun t' => (pairShotsCount hn (next y) j t' : ℝ))) := by
        change probExpect (AdaptiveBatchProtocol.transcriptLaw
            (.step 0 (by omega) m hm (classicalCoinPOVM p) (fun y => (next y).toAdaptiveBatch)) s1)
            (fun t => (pairShotsCount hn (.coin m hm p next) j t : ℝ)) = _
        unfold probExpect
        rw [AdaptiveBatchProtocol.sum_transcript_step]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t' _ => ?_
        change (((classicalCoinPOVM p).measure (s1 0 (by omega)) y : ℝ) *
          (AdaptiveBatchProtocol.transcriptLaw (next y).toAdaptiveBatch s1 t' : ℝ)) *
          (pairShotsCount hn (next y) j t' : ℝ) = _
        ring
      rw [hexp, ← probExpect_smul]
      exact probExpect_mono _ fun y => (ih y).2
  | step a qEx isY m hm Λ hcompat next ih =>
      have hac1 : AbsCont (Λ.measure (s1 1 le_rfl)) (Λ.measure (s2 1 le_rfl)) := by
        change AbsCont (Λ.measure ((hardRefState hn hα0 hα) ⊗ᴹ^ 1))
          (Λ.measure ((hardAltState hn hα0 hα j l) ⊗ᴹ^ 1))
        unfold hardRefState hardAltState
        rw [povm_measure_diagBasisState_pow, povm_measure_diagBasisState_pow]
        refine probMix_absCont (fun x hx0 => ?_) _
        rw [probProdPi_apply] at hx0
        rcases Finset.prod_eq_zero_iff.mp hx0 with ⟨c, _, hc0⟩
        exact False.elim ((hardAltDist_pos hn hα0 hα j l (x c)).ne' hc0)
      have hac : AbsCont (AdaptiveBatchProtocol.transcriptLaw (CompleteGroupProtocol.step a qEx isY m hm Λ hcompat next).toAdaptiveBatch s1)
          (AdaptiveBatchProtocol.transcriptLaw (CompleteGroupProtocol.step a qEx isY m hm Λ hcompat next).toAdaptiveBatch s2) := by
        intro ⟨y, t'⟩ h0
        change (Λ.measure (s2 1 le_rfl) y : ℝ) *
            (AdaptiveBatchProtocol.transcriptLaw (next y).toAdaptiveBatch s2 t' : ℝ) = 0 at h0
        change (Λ.measure (s1 1 le_rfl) y : ℝ) *
            (AdaptiveBatchProtocol.transcriptLaw (next y).toAdaptiveBatch s1 t' : ℝ) = 0
        rcases mul_eq_zero.mp h0 with hy | ht
        · rw [hac1 y hy, zero_mul]
        · rw [(ih y).1 t' ht, mul_zero]
      refine ⟨hac, ?_⟩
      change klDiv (AdaptiveBatchProtocol.transcriptLaw (.step 1 le_rfl m hm Λ _) s1)
        (AdaptiveBatchProtocol.transcriptLaw (.step 1 le_rfl m hm Λ _) s2) ≤ _
      rw [AdaptiveBatchProtocol.klDiv_transcriptLaw_step 1 le_rfl m hm Λ _ s1 s2 hac1 (fun y => (ih y).1)]
      have hstep_kl : klDiv (Λ.measure (s1 1 le_rfl)) (Λ.measure (s2 1 le_rfl)) ≤
          if qEx = hardPairA hn j ∨ qEx = hardPairB hn j then 16 * α ^ 2 else 0 := by
        split_ifs with hin
        · change klDiv (Λ.measure ((hardRefState hn hα0 hα) ⊗ᴹ^ 1))
            (Λ.measure ((hardAltState hn hα0 hα j l) ⊗ᴹ^ 1)) ≤ 16 * α ^ 2
          unfold hardRefState hardAltState
          rw [povm_measure_diagBasisState_pow, povm_measure_diagBasisState_pow]
          have hac1' : AbsCont (hardRefDist hn hα0 hα) (hardAltDist hn hα0 hα j l) :=
            fun x h0 => False.elim ((hardAltDist_pos hn hα0 hα j l x).ne' h0)
          have hac_k : AbsCont (probProdPi (fun _ : Fin 1 => hardRefDist hn hα0 hα))
              (probProdPi (fun _ : Fin 1 => hardAltDist hn hα0 hα j l)) := by
            intro x hx0; rw [probProdPi_apply] at hx0
            rcases Finset.prod_eq_zero_iff.mp hx0 with ⟨c, _, hc0⟩
            exact False.elim ((hardAltDist_pos hn hα0 hα j l (x c)).ne' hc0)
          calc klDiv _ _ ≤ klDiv (probProdPi (fun _ : Fin 1 => hardRefDist hn hα0 hα))
                (probProdPi (fun _ : Fin 1 => hardAltDist hn hα0 hα j l)) := klDiv_probMix_le hac_k _
            _ = ((1 : ℕ) : ℝ) * klDiv (hardRefDist hn hα0 hα) (hardAltDist hn hα0 hα j l) :=
                klDiv_probProdPi_const hac1' 1
            _ ≤ 16 * α ^ 2 := by simp; exact klDiv_hardRef_hardAlt_le hn hα0 hα j l
        · push Not at hin
          have hblind := completeGroup_step_blind_outside_pair hn hα0 hα j l hin isY Λ hcompat
          change klDiv (Λ.measure ((hardRefState hn hα0 hα) ⊗ᴹ^ 1))
            (Λ.measure ((hardAltState hn hα0 hα j l) ⊗ᴹ^ 1)) ≤ 0
          rw [hblind]; unfold klDiv
          have h0 : ∑ y : Fin m, (if (Λ.measure ((hardRefState hn hα0 hα) ⊗ᴹ^ 1) y : ℝ) = 0 then (0 : ℝ) else
              (Λ.measure ((hardRefState hn hα0 hα) ⊗ᴹ^ 1) y : ℝ) *
                Real.log ((Λ.measure ((hardRefState hn hα0 hα) ⊗ᴹ^ 1) y : ℝ) /
                  (Λ.measure ((hardRefState hn hα0 hα) ⊗ᴹ^ 1) y : ℝ))) = 0 := by
            refine Finset.sum_eq_zero fun y _ => ?_
            split_ifs with hy
            · rfl
            · rw [div_self hy, Real.log_one, mul_zero]
          rw [h0]
      have hexp : probExpect (AdaptiveBatchProtocol.transcriptLaw
            (CompleteGroupProtocol.step a qEx isY m hm Λ hcompat next).toAdaptiveBatch
            (AdaptiveBatchProtocol.iidSupply (hardRefState hn hα0 hα)))
            (fun t => (pairShotsCount hn (.step a qEx isY m hm Λ hcompat next) j t : ℝ)) =
          (if qEx = hardPairA hn j ∨ qEx = hardPairB hn j then (1 : ℝ) else 0) +
          probExpect (Λ.measure (s1 1 le_rfl))
            (fun y => probExpect (AdaptiveBatchProtocol.transcriptLaw (next y).toAdaptiveBatch s1)
              (fun t' => (pairShotsCount hn (next y) j t' : ℝ))) := by
        change probExpect (AdaptiveBatchProtocol.transcriptLaw
            (.step 1 le_rfl m hm Λ (fun y => (next y).toAdaptiveBatch)) s1)
            (fun t => (pairShotsCount hn (.step a qEx isY m hm Λ hcompat next) j t : ℝ)) = _
        unfold probExpect
        rw [AdaptiveBatchProtocol.sum_transcript_step]
        have hper : ∀ y : Fin m,
            ∑ t' : AdaptiveBatchProtocol.Transcript (next y).toAdaptiveBatch,
              (Λ.measure (s1 1 le_rfl) y : ℝ) * (AdaptiveBatchProtocol.transcriptLaw (next y).toAdaptiveBatch s1 t' : ℝ) *
                ((if qEx = hardPairA hn j ∨ qEx = hardPairB hn j then (1 : ℝ) else 0) +
                  (pairShotsCount hn (next y) j t' : ℝ)) =
            (Λ.measure (s1 1 le_rfl) y : ℝ) * (if qEx = hardPairA hn j ∨ qEx = hardPairB hn j then (1 : ℝ) else 0) +
            (Λ.measure (s1 1 le_rfl) y : ℝ) * ∑ t',
              (AdaptiveBatchProtocol.transcriptLaw (next y).toAdaptiveBatch s1 t' : ℝ) *
                (pairShotsCount hn (next y) j t' : ℝ) := by
          intro y
          have h1 : ∀ t', (Λ.measure (s1 1 le_rfl) y : ℝ) *
              (AdaptiveBatchProtocol.transcriptLaw (next y).toAdaptiveBatch s1 t' : ℝ) *
                ((if qEx = hardPairA hn j ∨ qEx = hardPairB hn j then (1 : ℝ) else 0) +
                  (pairShotsCount hn (next y) j t' : ℝ)) =
              ((Λ.measure (s1 1 le_rfl) y : ℝ) *
                (if qEx = hardPairA hn j ∨ qEx = hardPairB hn j then (1 : ℝ) else 0)) *
                (AdaptiveBatchProtocol.transcriptLaw (next y).toAdaptiveBatch s1 t' : ℝ) +
              (Λ.measure (s1 1 le_rfl) y : ℝ) *
                ((AdaptiveBatchProtocol.transcriptLaw (next y).toAdaptiveBatch s1 t' : ℝ) *
                  (pairShotsCount hn (next y) j t' : ℝ)) := fun _ => by ring
          simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum,
            (AdaptiveBatchProtocol.transcriptLaw (next y).toAdaptiveBatch s1).normalized, mul_one]
        trans ∑ y : Fin m,
          ((Λ.measure (s1 1 le_rfl) y : ℝ) * (if qEx = hardPairA hn j ∨ qEx = hardPairB hn j then (1 : ℝ) else 0) +
           (Λ.measure (s1 1 le_rfl) y : ℝ) * ∑ t',
             (AdaptiveBatchProtocol.transcriptLaw (next y).toAdaptiveBatch s1 t' : ℝ) *
               (pairShotsCount hn (next y) j t' : ℝ))
        · refine Finset.sum_congr rfl fun y _ => ?_
          rw [← hper y]
          refine Finset.sum_congr rfl fun t' _ => ?_
          change ((Λ.measure (s1 1 le_rfl) y : ℝ) *
            (AdaptiveBatchProtocol.transcriptLaw (next y).toAdaptiveBatch s1 t' : ℝ)) *
            (((if qEx = hardPairA hn j ∨ qEx = hardPairB hn j then 1 else 0) +
              pairShotsCount hn (next y) j t' : ℕ) : ℝ) = _
          rw [Nat.cast_add]; split_ifs <;> simp
        · rw [Finset.sum_add_distrib, ← Finset.sum_mul, (Λ.measure (s1 1 le_rfl)).normalized, one_mul]
      rw [hexp, mul_add]
      have hterm1 : (if qEx = hardPairA hn j ∨ qEx = hardPairB hn j then 16 * α ^ 2 else 0) =
          16 * α ^ 2 * (if qEx = hardPairA hn j ∨ qEx = hardPairB hn j then (1 : ℝ) else 0) := by
        split_ifs <;> ring
      rw [hterm1] at hstep_kl
      apply add_le_add hstep_kl
      rw [← probExpect_smul]
      exact probExpect_mono _ fun y => (ih y).2

/-- Truncated protocol `stopAtPair P j k` stopping immediately before the `(k + 1)`-st quantum
    shot on pair `j` (returning `none` if stopped, `some out` otherwise) (`app_qubits.tex:92–97`). -/
def stopAtPair {n : ℕ} (hn : 20 ≤ n) {lamH : ℝ} {Out : Type} :
    CompleteGroupProtocol n (evenSpin n) (hardZ0Obj (by omega) lamH) Out →
    Fin (hardR n) → ℕ → AdaptiveBatchProtocol (QubitVec n) (Option Out) 1
  | .halt o, _, _ => .halt (some o)
  | .coin m hm p next, j, k =>
      .step 0 (by omega) m hm (classicalCoinPOVM p) (fun y => stopAtPair hn (next y) j k)
  | .step _ qEx _ m hm Λ _ next, j, k =>
      if qEx = hardPairA hn j ∨ qEx = hardPairB hn j then
        match k with
        | 0 => .halt none
        | k' + 1 => .step 1 le_rfl m hm Λ (fun y => stopAtPair hn (next y) j k')
      else
        .step 1 le_rfl m hm Λ (fun y => stopAtPair hn (next y) j k)

/-- Computably decidable lift of a predicate `Pred : Out → Prop` to `Option Out`. -/
def optHolds {Out : Type*} (Pred : Out → Prop) : Option Out → Prop
  | none => False
  | some o => Pred o

instance {Out : Type*} (Pred : Out → Prop) [DecidablePred Pred] :
    DecidablePred (optHolds Pred) := fun x => by
  cases x <;> dsimp [optHolds] <;> infer_instance

private lemma probEvent_stop_eq {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    {P Q : AdaptiveBatchProtocol d Out B} (h : P = Q)
    (s : AdaptiveBatchProtocol.BatchSupply d B)
    (E : Out → Prop) [DecidablePred E] :
    probEvent (AdaptiveBatchProtocol.transcriptLaw P s) (fun t => E (AdaptiveBatchProtocol.transcriptOut t)) =
      probEvent (AdaptiveBatchProtocol.transcriptLaw Q s) (fun t => E (AdaptiveBatchProtocol.transcriptOut t)) := by
  subst h; rfl

private lemma probEvent_step_out {d Out : Type} [Fintype d] [DecidableEq d] {B k m : ℕ}
    (hk : k ≤ B) (hm : 0 < m) (Λ : POVM (Fin m) (Fin k → d))
    (next : Fin m → AdaptiveBatchProtocol d Out B)
    (s : AdaptiveBatchProtocol.BatchSupply d B)
    (E : Out → Prop) [DecidablePred E] :
    probEvent (AdaptiveBatchProtocol.transcriptLaw (.step k hk m hm Λ next) s)
        (fun t => E (AdaptiveBatchProtocol.transcriptOut t)) =
      ∑ y : Fin m, (Λ.measure (s k hk) y : ℝ) *
        probEvent (AdaptiveBatchProtocol.transcriptLaw (next y) s)
          (fun t' => E (AdaptiveBatchProtocol.transcriptOut t')) := by
  rw [probEvent_eq_expect]; unfold probExpect
  rw [AdaptiveBatchProtocol.sum_transcript_step]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [probEvent_eq_expect, probExpect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t' _ => ?_
  change ((Λ.measure (s k hk) y : ℝ) * (AdaptiveBatchProtocol.transcriptLaw (next y) s t' : ℝ)) *
      (if E (AdaptiveBatchProtocol.transcriptOut t') then (1 : ℝ) else 0) = _
  ring

lemma probEvent_stopAtPair_none {n : ℕ} (hn : 20 ≤ n) {lamH : ℝ} {Out : Type} [DecidableEq Out]
    (P : CompleteGroupProtocol n (evenSpin n) (hardZ0Obj (by omega) lamH) Out)
    (j : Fin (hardR n)) (ρ : MState (QubitVec n)) :
    ∀ k : ℕ,
      probEvent (AdaptiveBatchProtocol.transcriptLaw (stopAtPair hn P j k) (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => AdaptiveBatchProtocol.transcriptOut t = none) =
      probEvent (AdaptiveBatchProtocol.transcriptLaw P.toAdaptiveBatch (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => k < pairShotsCount hn P j t) := by
  let s := AdaptiveBatchProtocol.iidSupply (B := 1) ρ
  induction P with
  | halt o =>
      intro k
      change probEvent (AdaptiveBatchProtocol.transcriptLaw (.halt (some o)) s)
          (fun t => AdaptiveBatchProtocol.transcriptOut t = none) =
        probEvent (AdaptiveBatchProtocol.transcriptLaw (.halt o) s) (fun _ => k < 0)
      rw [probEvent_eq_expect, probEvent_eq_expect]
      unfold probExpect
      simp [AdaptiveBatchProtocol.transcriptLaw, AdaptiveBatchProtocol.transcriptOut]
  | coin m hm p next ih =>
      intro k
      rw [probEvent_eq_expect, probEvent_eq_expect]; unfold probExpect
      change (∑ t : AdaptiveBatchProtocol.Transcript
          (.step 0 (by omega) m hm (classicalCoinPOVM p) (fun y => stopAtPair hn (next y) j k)),
          (AdaptiveBatchProtocol.transcriptLaw
            (.step 0 (by omega) m hm (classicalCoinPOVM p) (fun y => stopAtPair hn (next y) j k)) s t : ℝ) *
          (if AdaptiveBatchProtocol.transcriptOut t = none then (1 : ℝ) else 0)) =
        ∑ t : AdaptiveBatchProtocol.Transcript
          (.step 0 (by omega) m hm (classicalCoinPOVM p) (fun y => (next y).toAdaptiveBatch)),
          (AdaptiveBatchProtocol.transcriptLaw
            (.step 0 (by omega) m hm (classicalCoinPOVM p) (fun y => (next y).toAdaptiveBatch)) s t : ℝ) *
          (if k < pairShotsCount hn (CompleteGroupProtocol.coin m hm p next) j t then (1 : ℝ) else 0)
      rw [AdaptiveBatchProtocol.sum_transcript_step, AdaptiveBatchProtocol.sum_transcript_step]
      refine Finset.sum_congr rfl fun y _ => ?_
      calc ∑ t', _ = ((classicalCoinPOVM p).measure (s 0 (by omega)) y : ℝ) *
            probEvent (AdaptiveBatchProtocol.transcriptLaw (stopAtPair hn (next y) j k) s)
              (fun t' => AdaptiveBatchProtocol.transcriptOut t' = none) := by
            rw [probEvent_eq_expect, probExpect, Finset.mul_sum]
            refine Finset.sum_congr rfl fun t' _ => ?_
            change ((classicalCoinPOVM p).measure (s 0 (by omega)) y : ℝ) *
              (AdaptiveBatchProtocol.transcriptLaw (stopAtPair hn (next y) j k) s t' : ℝ) *
              (if AdaptiveBatchProtocol.transcriptOut t' = none then (1 : ℝ) else 0) = _
            ring
        _ = ((classicalCoinPOVM p).measure (s 0 (by omega)) y : ℝ) *
            probEvent (AdaptiveBatchProtocol.transcriptLaw (next y).toAdaptiveBatch s)
              (fun t' => k < pairShotsCount hn (next y) j t') := by rw [ih y k]
        _ = _ := by
            rw [probEvent_eq_expect, probExpect, Finset.mul_sum]
            refine Finset.sum_congr rfl fun t' _ => ?_
            change _ = ((classicalCoinPOVM p).measure (s 0 (by omega)) y : ℝ) *
              (AdaptiveBatchProtocol.transcriptLaw (next y).toAdaptiveBatch s t' : ℝ) *
              (if k < pairShotsCount hn (next y) j t' then (1 : ℝ) else 0)
            ring
  | step a qEx isY m hm Λ hcompat next ih =>
      intro k
      by_cases hin : qEx = hardPairA hn j ∨ qEx = hardPairB hn j
      · cases k with
        | zero =>
            have hstop : stopAtPair hn (.step a qEx isY m hm Λ hcompat next) j 0 = .halt none := by
              rw [stopAtPair]; simp only [hin, ↓reduceIte]
            rw [probEvent_stop_eq hstop s (fun x : Option Out => x = none)]
            have h1 : probEvent (AdaptiveBatchProtocol.transcriptLaw (.halt none) s)
                (fun t => (fun x : Option Out => x = none) (AdaptiveBatchProtocol.transcriptOut t)) = 1 := by
              simp [probEvent_eq_expect, probExpect, AdaptiveBatchProtocol.transcriptLaw,
                AdaptiveBatchProtocol.transcriptOut]
            rw [h1]
            have hall : ∀ t : AdaptiveBatchProtocol.Transcript
                (CompleteGroupProtocol.step a qEx isY m hm Λ hcompat next).toAdaptiveBatch,
                0 < pairShotsCount hn (.step a qEx isY m hm Λ hcompat next) j t := by
              rintro ⟨y, t'⟩; simp [pairShotsCount, hin]
            simp only [probEvent, hall, Finset.filter_true]
            exact (AdaptiveBatchProtocol.transcriptLaw _ _).normalized.symm
        | succ k' =>
            have hstop : stopAtPair hn (.step a qEx isY m hm Λ hcompat next) j (k' + 1) =
                .step 1 le_rfl m hm Λ (fun y => stopAtPair hn (next y) j k') := by
              rw [stopAtPair]; simp only [hin, ↓reduceIte]
            rw [probEvent_stop_eq hstop s (fun x : Option Out => x = none),
              probEvent_step_out (k := 1) le_rfl hm Λ _ s (fun x : Option Out => x = none)]
            rw [probEvent_eq_expect]; unfold probExpect
            change _ = ∑ t : AdaptiveBatchProtocol.Transcript
                (.step 1 le_rfl m hm Λ (fun y => (next y).toAdaptiveBatch)),
                (AdaptiveBatchProtocol.transcriptLaw
                  (.step 1 le_rfl m hm Λ (fun y => (next y).toAdaptiveBatch)) s t : ℝ) *
                (if k' + 1 < pairShotsCount hn (CompleteGroupProtocol.step a qEx isY m hm Λ hcompat next) j t
                  then (1 : ℝ) else 0)
            rw [AdaptiveBatchProtocol.sum_transcript_step]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [ih y k', probEvent_eq_expect, probExpect, Finset.mul_sum]
            refine Finset.sum_congr rfl fun t' _ => ?_
            change _ = ((Λ.measure (s 1 le_rfl) y : ℝ) *
              (AdaptiveBatchProtocol.transcriptLaw (next y).toAdaptiveBatch s t' : ℝ)) *
              (if k' + 1 < (if qEx = hardPairA hn j ∨ qEx = hardPairB hn j then 1 else 0) +
                  pairShotsCount hn (next y) j t' then (1 : ℝ) else 0)
            have hiff : k' + 1 < 1 + pairShotsCount hn (next y) j t' ↔
                k' < pairShotsCount hn (next y) j t' := by omega
            simp only [hin, ↓reduceIte, hiff]; ring
      · have hstop : stopAtPair hn (.step a qEx isY m hm Λ hcompat next) j k =
            .step 1 le_rfl m hm Λ (fun y => stopAtPair hn (next y) j k) := by
          rw [stopAtPair.eq_def]; simp only [hin, ↓reduceIte]
        rw [probEvent_stop_eq hstop s (fun x : Option Out => x = none),
          probEvent_step_out (k := 1) le_rfl hm Λ _ s (fun x : Option Out => x = none)]
        rw [probEvent_eq_expect]; unfold probExpect
        change _ = ∑ t : AdaptiveBatchProtocol.Transcript
            (.step 1 le_rfl m hm Λ (fun y => (next y).toAdaptiveBatch)),
            (AdaptiveBatchProtocol.transcriptLaw
              (.step 1 le_rfl m hm Λ (fun y => (next y).toAdaptiveBatch)) s t : ℝ) *
            (if k < pairShotsCount hn (CompleteGroupProtocol.step a qEx isY m hm Λ hcompat next) j t
              then (1 : ℝ) else 0)
        rw [AdaptiveBatchProtocol.sum_transcript_step]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [ih y k, probEvent_eq_expect, probExpect, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t' _ => ?_
        change _ = ((Λ.measure (s 1 le_rfl) y : ℝ) *
          (AdaptiveBatchProtocol.transcriptLaw (next y).toAdaptiveBatch s t' : ℝ)) *
          (if k < (if qEx = hardPairA hn j ∨ qEx = hardPairB hn j then 1 else 0) +
              pairShotsCount hn (next y) j t' then (1 : ℝ) else 0)
        simp only [hin, ↓reduceIte, zero_add]; ring

lemma probEvent_stopAtPair_some_pred {n : ℕ} (hn : 20 ≤ n) {lamH : ℝ} {Out : Type}
    (P : CompleteGroupProtocol n (evenSpin n) (hardZ0Obj (by omega) lamH) Out)
    (j : Fin (hardR n)) (ρ : MState (QubitVec n)) (Pred : Out → Prop) [DecidablePred Pred] :
    ∀ k : ℕ,
      probEvent (AdaptiveBatchProtocol.transcriptLaw (stopAtPair hn P j k) (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => optHolds Pred (AdaptiveBatchProtocol.transcriptOut t)) =
      probEvent (AdaptiveBatchProtocol.transcriptLaw P.toAdaptiveBatch (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => pairShotsCount hn P j t ≤ k ∧ Pred (AdaptiveBatchProtocol.transcriptOut t)) := by
  let s := AdaptiveBatchProtocol.iidSupply (B := 1) ρ
  induction P with
  | halt o =>
      intro k
      change probEvent (AdaptiveBatchProtocol.transcriptLaw (.halt (some o)) s)
          (fun t => optHolds Pred (AdaptiveBatchProtocol.transcriptOut t)) =
        probEvent (AdaptiveBatchProtocol.transcriptLaw (.halt o) s) (fun _ => 0 ≤ k ∧ Pred o)
      rw [probEvent_eq_expect, probEvent_eq_expect]; unfold probExpect
      simp only [AdaptiveBatchProtocol.transcriptLaw, AdaptiveBatchProtocol.transcriptOut,
        optHolds, Nat.zero_le, true_and]
      rfl
  | coin m hm p next ih =>
      intro k
      rw [probEvent_eq_expect, probEvent_eq_expect]; unfold probExpect
      change (∑ t : AdaptiveBatchProtocol.Transcript
          (.step 0 (by omega) m hm (classicalCoinPOVM p) (fun y => stopAtPair hn (next y) j k)),
          (AdaptiveBatchProtocol.transcriptLaw
            (.step 0 (by omega) m hm (classicalCoinPOVM p) (fun y => stopAtPair hn (next y) j k)) s t : ℝ) *
          (if optHolds Pred (AdaptiveBatchProtocol.transcriptOut t) then (1 : ℝ) else 0)) =
        ∑ t : AdaptiveBatchProtocol.Transcript
          (.step 0 (by omega) m hm (classicalCoinPOVM p) (fun y => (next y).toAdaptiveBatch)),
          (AdaptiveBatchProtocol.transcriptLaw
            (.step 0 (by omega) m hm (classicalCoinPOVM p) (fun y => (next y).toAdaptiveBatch)) s t : ℝ) *
          (if pairShotsCount hn (CompleteGroupProtocol.coin m hm p next) j t ≤ k ∧
              Pred (AdaptiveBatchProtocol.transcriptOut t) then (1 : ℝ) else 0)
      rw [AdaptiveBatchProtocol.sum_transcript_step, AdaptiveBatchProtocol.sum_transcript_step]
      refine Finset.sum_congr rfl fun y _ => ?_
      calc ∑ t', _ = ((classicalCoinPOVM p).measure (s 0 (by omega)) y : ℝ) *
            probEvent (AdaptiveBatchProtocol.transcriptLaw (stopAtPair hn (next y) j k) s)
              (fun t' => optHolds Pred (AdaptiveBatchProtocol.transcriptOut t')) := by
            rw [probEvent_eq_expect, probExpect, Finset.mul_sum]
            refine Finset.sum_congr rfl fun t' _ => ?_
            change ((classicalCoinPOVM p).measure (s 0 (by omega)) y : ℝ) *
              (AdaptiveBatchProtocol.transcriptLaw (stopAtPair hn (next y) j k) s t' : ℝ) *
              (if optHolds Pred (AdaptiveBatchProtocol.transcriptOut t') then (1 : ℝ) else 0) = _
            ring
        _ = ((classicalCoinPOVM p).measure (s 0 (by omega)) y : ℝ) *
            probEvent (AdaptiveBatchProtocol.transcriptLaw (next y).toAdaptiveBatch s)
              (fun t' => pairShotsCount hn (next y) j t' ≤ k ∧ Pred (AdaptiveBatchProtocol.transcriptOut t')) := by
            rw [ih y k]
        _ = _ := by
            rw [probEvent_eq_expect, probExpect, Finset.mul_sum]
            refine Finset.sum_congr rfl fun t' _ => ?_
            change _ = ((classicalCoinPOVM p).measure (s 0 (by omega)) y : ℝ) *
              (AdaptiveBatchProtocol.transcriptLaw (next y).toAdaptiveBatch s t' : ℝ) *
              (if pairShotsCount hn (next y) j t' ≤ k ∧ Pred (AdaptiveBatchProtocol.transcriptOut t')
                then (1 : ℝ) else 0)
            ring
  | step a qEx isY m hm Λ hcompat next ih =>
      intro k
      by_cases hin : qEx = hardPairA hn j ∨ qEx = hardPairB hn j
      · cases k with
        | zero =>
            have hstop : stopAtPair hn (.step a qEx isY m hm Λ hcompat next) j 0 = .halt none := by
              rw [stopAtPair]; simp only [hin, ↓reduceIte]
            rw [probEvent_stop_eq hstop s (optHolds Pred), probEvent_halt]
            simp only [optHolds, ↓reduceIte]
            have hnone : ∀ t : AdaptiveBatchProtocol.Transcript
                (CompleteGroupProtocol.step a qEx isY m hm Λ hcompat next).toAdaptiveBatch,
                ¬ (pairShotsCount hn (.step a qEx isY m hm Λ hcompat next) j t ≤ 0 ∧
                   Pred (AdaptiveBatchProtocol.transcriptOut t)) := by
              rintro ⟨y, t'⟩ ⟨hle, _⟩; simp [pairShotsCount, hin] at hle
            simp only [probEvent, hnone, Finset.filter_false, Finset.sum_empty]
        | succ k' =>
            have hstop : stopAtPair hn (.step a qEx isY m hm Λ hcompat next) j (k' + 1) =
                .step 1 le_rfl m hm Λ (fun y => stopAtPair hn (next y) j k') := by
              rw [stopAtPair]; simp only [hin, ↓reduceIte]
            rw [probEvent_stop_eq hstop s (optHolds Pred), probEvent_step_out (k := 1) le_rfl hm Λ _ s (optHolds Pred)]
            rw [probEvent_eq_expect]; unfold probExpect
            change _ = ∑ t : AdaptiveBatchProtocol.Transcript
                (.step 1 le_rfl m hm Λ (fun y => (next y).toAdaptiveBatch)),
                (AdaptiveBatchProtocol.transcriptLaw
                  (.step 1 le_rfl m hm Λ (fun y => (next y).toAdaptiveBatch)) s t : ℝ) *
                (if pairShotsCount hn (CompleteGroupProtocol.step a qEx isY m hm Λ hcompat next) j t ≤ k' + 1 ∧
                    Pred (AdaptiveBatchProtocol.transcriptOut t) then (1 : ℝ) else 0)
            rw [AdaptiveBatchProtocol.sum_transcript_step]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [ih y k', probEvent_eq_expect, probExpect, Finset.mul_sum]
            refine Finset.sum_congr rfl fun t' _ => ?_
            change _ = ((Λ.measure (s 1 le_rfl) y : ℝ) *
              (AdaptiveBatchProtocol.transcriptLaw (next y).toAdaptiveBatch s t' : ℝ)) *
              (if (if qEx = hardPairA hn j ∨ qEx = hardPairB hn j then 1 else 0) +
                  pairShotsCount hn (next y) j t' ≤ k' + 1 ∧
                  Pred (AdaptiveBatchProtocol.transcriptOut t') then (1 : ℝ) else 0)
            have hiff : 1 + pairShotsCount hn (next y) j t' ≤ k' + 1 ↔
                pairShotsCount hn (next y) j t' ≤ k' := by omega
            simp only [hin, ↓reduceIte, hiff]; ring
      · have hstop : stopAtPair hn (.step a qEx isY m hm Λ hcompat next) j k =
            .step 1 le_rfl m hm Λ (fun y => stopAtPair hn (next y) j k) := by
          rw [stopAtPair.eq_def]; simp only [hin, ↓reduceIte]
        rw [probEvent_stop_eq hstop s (optHolds Pred), probEvent_step_out (k := 1) le_rfl hm Λ _ s (optHolds Pred)]
        rw [probEvent_eq_expect]; unfold probExpect
        change _ = ∑ t : AdaptiveBatchProtocol.Transcript
            (.step 1 le_rfl m hm Λ (fun y => (next y).toAdaptiveBatch)),
            (AdaptiveBatchProtocol.transcriptLaw
              (.step 1 le_rfl m hm Λ (fun y => (next y).toAdaptiveBatch)) s t : ℝ) *
            (if pairShotsCount hn (CompleteGroupProtocol.step a qEx isY m hm Λ hcompat next) j t ≤ k ∧
                Pred (AdaptiveBatchProtocol.transcriptOut t) then (1 : ℝ) else 0)
        rw [AdaptiveBatchProtocol.sum_transcript_step]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [ih y k, probEvent_eq_expect, probExpect, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t' _ => ?_
        change _ = ((Λ.measure (s 1 le_rfl) y : ℝ) *
          (AdaptiveBatchProtocol.transcriptLaw (next y).toAdaptiveBatch s t' : ℝ)) *
          (if (if qEx = hardPairA hn j ∨ qEx = hardPairB hn j then 1 else 0) +
              pairShotsCount hn (next y) j t' ≤ k ∧
              Pred (AdaptiveBatchProtocol.transcriptOut t') then (1 : ℝ) else 0)
        simp only [hin, ↓reduceIte, zero_add]; ring

/-- Constructive classical simulator for `stopAtPair P j k` consuming ONLY `k` classical basis
    strings `x : Fin k → QubitVec n` (generating all non-pair-`j` shots from `hardRefState`)
    (`app_qubits.tex:96–98`). -/
def simStoppedLaw {n : ℕ} (hn : 20 ≤ n) {lamH α : ℝ} (hα0 : 0 ≤ α) (hα : 2 * α ≤ 3 / 4)
    {Out : Type} [Fintype Out] [DecidableEq Out]
    (P : CompleteGroupProtocol n (evenSpin n) (hardZ0Obj (by omega) lamH) Out)
    (j : Fin (hardR n)) :
    ∀ k : ℕ, (Fin k → QubitVec n) → ProbDistribution (Option Out) :=
  match P with
  | .halt o => fun _ _ => ProbDistribution.constant (some o)
  | .coin _ _ p next => fun k x => probMix p (fun y => simStoppedLaw hn hα0 hα (next y) j k x)
  | .step _ qEx _ _ _ Λ _ next => fun k x =>
      if qEx = hardPairA hn j ∨ qEx = hardPairB hn j then
        match k with
        | 0 => ProbDistribution.constant none
        | k' + 1 =>
            probMix (povmDiagKernel (hardBasisU n) (hardBasisU_mem_unitary n) Λ (fun _ => x 0))
              (fun y => simStoppedLaw hn hα0 hα (next y) j k' (fun c => x c.succ))
      else
        probMix (Λ.measure ((hardRefState hn hα0 hα) ⊗ᴹ^ 1))
          (fun y => simStoppedLaw hn hα0 hα (next y) j k x)

lemma outputLaw_step_eq_probMix {d Out : Type} [Fintype d] [DecidableEq d]
    [Fintype Out] [DecidableEq Out] {B k m : ℕ} (hk : k ≤ B) (hm : 0 < m)
    (Λ : POVM (Fin m) (Fin k → d)) (next : Fin m → AdaptiveBatchProtocol d Out B)
    (s : AdaptiveBatchProtocol.BatchSupply d B) :
    AdaptiveBatchProtocol.outputLaw (.step k hk m hm Λ next) s =
      probMix (Λ.measure (s k hk)) (fun y => AdaptiveBatchProtocol.outputLaw (next y) s) := by
  ext o
  simp only [AdaptiveBatchProtocol.outputLaw, probMap_apply, probMix_apply]
  rw [Finset.sum_filter, AdaptiveBatchProtocol.sum_transcript_step]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t' _ => ?_
  change (if AdaptiveBatchProtocol.transcriptOut t' = o then
    (Λ.measure (s k hk) y : ℝ) * (AdaptiveBatchProtocol.transcriptLaw (next y) s t' : ℝ) else 0) = _
  split_ifs <;> ring

lemma probMix_assoc {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (p : ProbDistribution α) (K : α → ProbDistribution β) (L : β → ProbDistribution γ) :
    probMix (probMix p K) L = probMix p (fun a => probMix (K a) L) := by
  ext z
  simp only [probMix_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private lemma outputLaw_halt {d Out : Type} [Fintype d] [DecidableEq d]
    [Fintype Out] [DecidableEq Out] {B : ℕ} (o : Out)
    (s : AdaptiveBatchProtocol.BatchSupply d B) :
    AdaptiveBatchProtocol.outputLaw (.halt o) s = ProbDistribution.constant o := by
  ext y
  rw [AdaptiveBatchProtocol.outputLaw, probMap_apply, Finset.sum_filter]
  change (∑ t : PUnit, if o = y then (ProbDistribution.constant PUnit.unit t : ℝ) else 0) = _
  rw [Fintype.sum_unique]
  by_cases h : o = y
  · subst h; simp [ProbDistribution.constant_eq]
  · simp [h, ProbDistribution.constant_eq]

private lemma probMix_const_kernel {α β : Type*} [Fintype α] [Fintype β]
    (p : ProbDistribution α) (q : ProbDistribution β) :
    probMix p (fun _ => q) = q := by
  ext y
  rw [probMix_apply, ← Finset.sum_mul, p.normalized, one_mul]

/-- Exact simulation identity (`app_qubits.tex:96–98`): for BOTH `ρ_*` and EVERY `ρ_{jl}`,
    the output law of `stopAtPair P j k` equals `probMix (p^{⊗ k}) (simStoppedLaw P j k)`. -/
lemma outputLaw_stopAtPair_eq_sim {n : ℕ} (hn : 20 ≤ n) {lamH α : ℝ}
    (hα0 : 0 ≤ α) (hα : 2 * α ≤ 3 / 4) {Out : Type} [Fintype Out] [DecidableEq Out]
    (P : CompleteGroupProtocol n (evenSpin n) (hardZ0Obj (by omega) lamH) Out)
    (j : Fin (hardR n)) (p : ProbDistribution (QubitVec n))
    (hblind : ∀ (a : (hardZ0Obj (by omega) lamH).ι) (qEx : Fin n) (isY : Bool) (m : ℕ)
        (Λ : POVM (Fin m) (Fin 1 → QubitVec n)),
        qEx ≠ hardPairA hn j → qEx ≠ hardPairB hn j →
        CompleteGroupCompatible (evenSpin n) (hardZ0Obj (by omega) lamH) a qEx isY Λ →
        Λ.measure ((diagBasisState (hardBasisU n) (hardBasisU_mem_unitary n) p) ⊗ᴹ^ 1) =
          Λ.measure ((hardRefState hn hα0 hα) ⊗ᴹ^ 1)) :
    ∀ k : ℕ,
      AdaptiveBatchProtocol.outputLaw (stopAtPair hn P j k)
        (AdaptiveBatchProtocol.iidSupply (diagBasisState (hardBasisU n) (hardBasisU_mem_unitary n) p)) =
      probMix (probProdPi (fun _ : Fin k => p)) (simStoppedLaw hn hα0 hα P j k) := by
  let ρ := diagBasisState (hardBasisU n) (hardBasisU_mem_unitary n) p
  induction P with
  | halt o =>
      intro k
      simp only [stopAtPair, simStoppedLaw]
      rw [outputLaw_halt, probMix_const_kernel]
  | coin m hm pc next ih =>
      intro k
      simp only [stopAtPair, simStoppedLaw]
      rw [outputLaw_step_eq_probMix, classicalCoinPOVM_measure]
      simp_rw [ih _ k]
      ext out
      simp only [probMix_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
  | step a qEx isY m hm Λ hcompat next ih =>
      intro k
      by_cases hin : qEx = hardPairA hn j ∨ qEx = hardPairB hn j
      · cases k with
        | zero =>
            simp only [stopAtPair, simStoppedLaw, hin, ↓reduceIte]
            rw [outputLaw_halt, probMix_const_kernel]
        | succ k' =>
            simp only [stopAtPair, simStoppedLaw, hin, ↓reduceIte]
            rw [outputLaw_step_eq_probMix]
            change probMix (Λ.measure (ρ ⊗ᴹ^ 1)) _ = _
            rw [povm_measure_diagBasisState_pow]
            simp_rw [ih _ k']
            let eS : (Fin (k' + 1) → QubitVec n) ≃ QubitVec n × (Fin k' → QubitVec n) :=
              { toFun := fun x => (x 0, fun c => x c.succ)
                invFun := fun pr => Fin.cons (α := fun _ => QubitVec n) pr.1 pr.2
                left_inv := fun x => by funext i; refine Fin.cases ?_ ?_ i <;> simp
                right_inv := fun ⟨x0, xs⟩ => Prod.ext (by simp) (funext fun c => by simp) }
            let e1 : (Fin 1 → QubitVec n) ≃ QubitVec n := equivFin1 (QubitVec n)
            ext out
            simp only [probMix_apply]
            conv_rhs => rw [← Equiv.sum_comp eS.symm, Fintype.sum_prod_type]
            have hL : ∑ y : Fin m,
                  (∑ u : Fin 1 → QubitVec n, (probProdPi (fun _ : Fin 1 => p) u : ℝ) *
                    (povmDiagKernel (hardBasisU n) (hardBasisU_mem_unitary n) Λ u y : ℝ)) *
                  (∑ xs : Fin k' → QubitVec n, (probProdPi (fun _ : Fin k' => p) xs : ℝ) *
                    (simStoppedLaw hn hα0 hα (next y) j k' xs out : ℝ)) =
                ∑ x0 : QubitVec n, ∑ xs : Fin k' → QubitVec n,
                  ((p x0 : ℝ) * (probProdPi (fun _ : Fin k' => p) xs : ℝ)) *
                  ∑ y : Fin m, (povmDiagKernel (hardBasisU n) (hardBasisU_mem_unitary n) Λ (fun _ => x0) y : ℝ) *
                    (simStoppedLaw hn hα0 hα (next y) j k' xs out : ℝ) := by
              have hu : ∀ y : Fin m,
                  ∑ u : Fin 1 → QubitVec n, (probProdPi (fun _ : Fin 1 => p) u : ℝ) *
                    (povmDiagKernel (hardBasisU n) (hardBasisU_mem_unitary n) Λ u y : ℝ) =
                  ∑ x0 : QubitVec n, (p x0 : ℝ) *
                    (povmDiagKernel (hardBasisU n) (hardBasisU_mem_unitary n) Λ (fun _ => x0) y : ℝ) := by
                intro y
                rw [← Equiv.sum_comp e1.symm]
                refine Finset.sum_congr rfl fun x0 _ => ?_
                have h1p : (probProdPi (fun _ : Fin 1 => p) (e1.symm x0) : ℝ) = (p x0 : ℝ) := by
                  rw [probProdPi_apply, Fin.prod_univ_one]; rfl
                have hconst : e1.symm x0 = fun _ : Fin 1 => x0 := by funext i; fin_cases i; rfl
                rw [h1p, hconst]
              simp_rw [hu, Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x0 _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun xs _ => ?_
              refine Finset.sum_congr rfl fun y _ => by ring
            rw [hL]
            refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun xs _ => ?_
            have hprod : (probProdPi (fun _ : Fin (k' + 1) => p) (eS.symm (x0, xs)) : ℝ) =
                (p x0 : ℝ) * (probProdPi (fun _ : Fin k' => p) xs : ℝ) := by
              rw [probProdPi_apply, Fin.prod_univ_succ, probProdPi_apply]; rfl
            rw [hprod]
            congr 1
      · push Not at hin
        have hstop : stopAtPair hn (.step a qEx isY m hm Λ hcompat next) j k =
            .step 1 le_rfl m hm Λ (fun y => stopAtPair hn (next y) j k) := by
          rw [stopAtPair.eq_def]; simp only [not_or.mpr hin, ↓reduceIte]
        rw [hstop, outputLaw_step_eq_probMix]
        simp only [simStoppedLaw, not_or.mpr hin, ↓reduceIte]
        change probMix (Λ.measure (ρ ⊗ᴹ^ 1)) _ = _
        rw [hblind a qEx isY m Λ hin.1 hin.2 hcompat]
        simp_rw [ih _ k]
        ext out
        simp only [probMix_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring

private lemma probEvent_probMap {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (p : ProbDistribution α) (E : β → Prop) [DecidablePred E] :
    probEvent (probMap f p) E = probEvent p (fun x => E (f x)) := by
  simp only [probEvent, probMap_apply]
  have h1 := Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun x => E (f x)))
    (t := Finset.univ.filter E) (g := f)
    (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
    (fun x => (p x : ℝ))
  rw [← h1]
  refine Finset.sum_congr rfl fun y hy => ?_
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hEy : E y := (Finset.mem_filter.mp hy).2
  exact ⟨fun h => ⟨h ▸ hEy, h⟩, fun h => h.2⟩

/-- **Complete-commuting-group restriction lower & upper bounds (`app_qubits.tex:70–108`):**
    For `n ≥ 20`, `L = λ_H / ε ≥ 4`, `0 < δ ≤ 1/3`, `H = λ_H Z_0`, and `spin = evenSpin n`,
    the complete-commuting-group restriction forces `Θ(n L^2 paperLog(n / δ))` copies:
    1. **Upper bound (`qubit_pool_complete_group_ub`):** `O(n L^2 paperLog(n / δ))` copies suffice
       for full-list estimation to `ε / 2` (hence selection within `ε`).
    2. **Lower bound:** EVERY `CompleteGroupProtocol` solving `ε`-optimal selection (or full-list
       estimation to `ε / 2`) with probability ≥ `1 - δ` requires `Ω(n L^2 paperLog(n / δ))`
       expected copies on the reference state `ρ_*`! -/
theorem qubit_pool_complete_group_lb {n : ℕ} (hn : 20 ≤ n) {lamH ε δ : ℝ}
    (hlamH : 0 < lamH) (hε : 0 < ε) (hL : 4 ≤ lamH / ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 3) :
    let H := hardZ0Obj (by omega) lamH
    let L := lamH / ε
    (∃ (N : ℕ) (P : CompleteGroupProtocol n (evenSpin n) H (PauliString n → ℝ)),
      (N : ℝ) ≤ 300 * (n : ℝ) * L ^ 2 * paperLog ((n : ℝ) / δ) ∧
      (∀ t : AdaptiveBatchProtocol.Transcript P.toAdaptiveBatch,
        AdaptiveBatchProtocol.transcriptCopies t ≤ N) ∧
      ∀ ρ : MState (QubitVec n),
        probEvent (AdaptiveBatchProtocol.transcriptLaw P.toAdaptiveBatch (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ∀ Q ∈ qubitPoolSet (evenSpin n),
            |(AdaptiveBatchProtocol.transcriptOut t) Q - H.grad ρ Q| ≤ ε / 2) ≥ 1 - δ) ∧
    (∀ (P : CompleteGroupProtocol n (evenSpin n) H (PauliString n)),
      (∀ ρ : MState (QubitVec n),
        probEvent (AdaptiveBatchProtocol.transcriptLaw P.toAdaptiveBatch (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => AdaptiveBatchProtocol.transcriptOut t ∈ qubitPoolSet (evenSpin n) ∧
            ∀ Q ∈ qubitPoolSet (evenSpin n),
              |H.grad ρ Q| ≤ |H.grad ρ (AdaptiveBatchProtocol.transcriptOut t)| + ε) ≥ 1 - δ) →
      ∃ ρ : MState (QubitVec n),
        (1 / 100000 : ℝ) * (n : ℝ) * L ^ 2 * paperLog ((n : ℝ) / δ) ≤
          AdaptiveBatchProtocol.expectedCopies P.toAdaptiveBatch ρ) ∧
    (∀ (P : CompleteGroupProtocol n (evenSpin n) H (PauliString n → ℝ)),
      (∀ ρ : MState (QubitVec n),
        probEvent (AdaptiveBatchProtocol.transcriptLaw P.toAdaptiveBatch (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ∀ Q ∈ qubitPoolSet (evenSpin n),
            |(AdaptiveBatchProtocol.transcriptOut t) Q - H.grad ρ Q| ≤ ε / 2) ≥ 1 - δ) →
      ∃ ρ : MState (QubitVec n),
        (1 / 100000 : ℝ) * (n : ℝ) * L ^ 2 * paperLog ((n : ℝ) / δ) ≤
          AdaptiveBatchProtocol.expectedCopies P.toAdaptiveBatch ρ) := by
  classical
  intro H L
  have hLpos : 0 < L := div_pos hlamH hε
  have hlam : 0 < H.lambdaH := by rw [hardZ0Obj_lambdaH _ hlamH]; exact hlamH
  have hL_ge1 : 1 ≤ H.lambdaH / ε := by rw [hardZ0Obj_lambdaH _ hlamH]; linarith
  have hub := qubit_pool_complete_group_ub (by omega) (evenSpin n) H hlam hε hL_ge1 hδ0 (by linarith)
  have hub' : ∃ (N : ℕ) (P : CompleteGroupProtocol n (evenSpin n) H (PauliString n → ℝ)),
      (N : ℝ) ≤ 300 * (n : ℝ) * L ^ 2 * paperLog ((n : ℝ) / δ) ∧
      (∀ t : AdaptiveBatchProtocol.Transcript P.toAdaptiveBatch,
        AdaptiveBatchProtocol.transcriptCopies t ≤ N) ∧
      ∀ ρ : MState (QubitVec n),
        probEvent (AdaptiveBatchProtocol.transcriptLaw P.toAdaptiveBatch (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ∀ Q ∈ qubitPoolSet (evenSpin n),
            |(AdaptiveBatchProtocol.transcriptOut t) Q - H.grad ρ Q| ≤ ε / 2) ≥ 1 - δ := by
    rcases hub with ⟨N, P, hN, hcap, hok⟩
    rw [hardZ0Obj_lambdaH (by omega) hlamH] at hN
    exact ⟨N, P, hN, hcap, hok⟩
  let α : ℝ := 3 / (2 * L)
  have hα0 : 0 ≤ α := by positivity
  have hα : 2 * α ≤ 3 / 4 := by
    dsimp [α]; rw [show 2 * (3 / (2 * L)) = 3 / L by field_simp [hLpos.ne'], div_le_iff₀ hLpos]; linarith
  let ρRef := hardRefState hn hα0 hα
  let ρAlt (j l : Fin (hardR n)) := hardAltState hn hα0 hα j l
  have hr2 : 2 ≤ hardR n := hardR_ge_two hn
  have hr_pos : (0 : ℝ) < (hardR n : ℝ) := by exact_mod_cast (by omega : 0 < hardR n)
  have hsel : ∀ (P : CompleteGroupProtocol n (evenSpin n) H (PauliString n)),
      (∀ ρ : MState (QubitVec n),
        probEvent (AdaptiveBatchProtocol.transcriptLaw P.toAdaptiveBatch (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => AdaptiveBatchProtocol.transcriptOut t ∈ qubitPoolSet (evenSpin n) ∧
            ∀ Q ∈ qubitPoolSet (evenSpin n),
              |H.grad ρ Q| ≤ |H.grad ρ (AdaptiveBatchProtocol.transcriptOut t)| + ε) ≥ 1 - δ) →
      ∃ ρ : MState (QubitVec n),
        (1 / 100000 : ℝ) * (n : ℝ) * L ^ 2 * paperLog ((n : ℝ) / δ) ≤
          AdaptiveBatchProtocol.expectedCopies P.toAdaptiveBatch ρ := by
    intro P hP
    refine ⟨ρRef, ?_⟩
    let lawRef := AdaptiveBatchProtocol.transcriptLaw P.toAdaptiveBatch (AdaptiveBatchProtocol.iidSupply ρRef)
    have href_hit : 1 - δ ≤ probEvent lawRef (fun t => AdaptiveBatchProtocol.transcriptOut t = hardRefQ hn) :=
      (hP ρRef).trans (probEvent_mono _ fun t ht => hardRef_selection_unique hn hlamH hε hL ht.1 ht.2)
    -- Bound each pair `j : Fin r` separately via Part (a) (`log(1/δ)`) + Part (b) (`log r`)
    have hper_j : ∀ j : Fin (hardR n),
        (1 / 8000 : ℝ) * L ^ 2 * paperLog ((n : ℝ) / δ) ≤
          probExpect lawRef (fun t => (pairShotsCount hn P j t : ℝ)) := by
      intro j
      set ENj := probExpect lawRef (fun t => (pairShotsCount hn P j t : ℝ))
      have hENj_nn : 0 ≤ ENj :=
        probExpect_nonneg lawRef (fun t => Nat.cast_nonneg _)
      -- Part (a): `E_*[N_j] ≥ (1 / 510) * L^2 * max 1 (Real.log (1 / δ))`
      have hpartA : (1 / 510 : ℝ) * L ^ 2 * max 1 (Real.log (1 / δ)) ≤ ENj := by
        let l0 : Fin (hardR n) := ⟨0, by omega⟩
        obtain ⟨hac_full, hkl_le⟩ := completeGroup_kl_le_pairShots hn hα0 hα P j l0
        let lawAlt := AdaptiveBatchProtocol.transcriptLaw P.toAdaptiveBatch (AdaptiveBatchProtocol.iidSupply (ρAlt j l0))
        let E : AdaptiveBatchProtocol.Transcript P.toAdaptiveBatch → Prop :=
          fun t => AdaptiveBatchProtocol.transcriptOut t = hardRefQ hn
        have hdpi := binary_dpi_kl hac_full E
        set a := probEvent lawRef E
        set b := probEvent lawAlt E
        have ha_ge : 1 - δ ≤ a := href_hit
        have ha_le1 : a ≤ 1 := probEvent_le_one _ _
        have hb_le : b ≤ δ := by
          have h1 : 1 - δ ≤ probEvent lawAlt (fun t => AdaptiveBatchProtocol.transcriptOut t = hardAltQ hn j l0) :=
            (hP (ρAlt j l0)).trans (probEvent_mono _ fun t ht => hardAlt_selection_unique hn hlamH hε hL j l0 ht.1 ht.2)
          have h2 : probEvent lawAlt E ≤
              probEvent lawAlt (fun t => ¬ (AdaptiveBatchProtocol.transcriptOut t = hardAltQ hn j l0)) :=
            probEvent_mono _ fun t ht => by rw [ht]; exact hardRefQ_ne_hardAltQ hn j l0
          rw [probEvent_compl] at h2; linarith
        have hbin_ge : (1 / 14 : ℝ) * max 1 (Real.log (1 / δ)) ≤ binaryKL a b := by
          have hb_pos : 0 < b := by
            apply lt_of_le_of_ne (probEvent_nonneg _ _)
            intro h0
            have hq0 : ∀ t ∈ Finset.univ.filter E, (lawAlt t : ℝ) = 0 :=
              (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => prob_nonneg _ _).mp h0.symm
            have ha0 : a = 0 := Finset.sum_eq_zero fun t ht => hac_full t (hq0 t ht)
            linarith
          have hb_lt1 : b < 1 := by linarith
          -- Bernoulli Pinsker: `2 * (a - b)^2 ≤ binaryKL a b`
          have hbin_pinsker : (2 / 9 : ℝ) ≤ binaryKL a b := by
            let pA : ProbDistribution (Fin 2) := ProbDistribution.mk' (fun i => if i = 0 then a else 1 - a)
              (fun i => by fin_cases i <;> simp <;> linarith) (by simp [Fin.sum_univ_two])
            let pB : ProbDistribution (Fin 2) := ProbDistribution.mk' (fun i => if i = 0 then b else 1 - b)
              (fun i => by fin_cases i <;> simp <;> linarith) (by simp [Fin.sum_univ_two])
            have hacB : AbsCont pA pB := fun i hi => by
              fin_cases i
              · change b = 0 at hi; linarith
              · change 1 - b = 0 at hi; linarith
            have hp0 : (pA 0 : ℝ) = a := by simp [pA, ProbDistribution.mk']
            have hp1 : (pA 1 : ℝ) = 1 - a := by simp [pA, ProbDistribution.mk']
            have hq0 : (pB 0 : ℝ) = b := by simp [pB, ProbDistribution.mk']
            have hq1 : (pB 1 : ℝ) = 1 - b := by simp [pB, ProbDistribution.mk']
            have hklB : klDiv pA pB = binaryKL a b := by
              simp [klDiv, binaryKL, Fin.sum_univ_two, hp0, hp1, hq0, hq1]
            have htvB : tvDist pA pB = a - b := by
              simp only [tvDist, Fin.sum_univ_two, hp0, hp1, hq0, hq1]
              have h1 : |a - b| = a - b := abs_of_nonneg (by linarith)
              have h2 : |(1 - a) - (1 - b)| = a - b := by
                rw [show (1 - a) - (1 - b) = -(a - b) by ring, abs_neg, abs_of_nonneg (by linarith)]
              rw [h1, h2]; ring
            have hp := pinsker_ineq hacB
            rw [hklB, htvB] at hp
            nlinarith
          by_cases hδ8 : δ ≤ 1 / 8
          · have hlog8 : 3 * Real.log 2 ≤ Real.log (1 / δ) := by
              have h1 : (2 : ℝ) ^ 3 ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
              have h := Real.log_le_log (by norm_num) h1
              rw [Real.log_pow] at h; push_cast at h; exact h
            have hlog_ge1 : 1 ≤ Real.log (1 / δ) := by
              have hln2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
                have h := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ (2 : ℝ) ^ 2 by have := real_exp_one_le_four; linarith)
                rw [Real.log_exp, Real.log_pow] at h; push_cast at h; linarith
              linarith
            rw [max_eq_right hlog_ge1]
            have hbl := binaryKL_ge_mul_log_inv (by linarith) ha_le1 hb_pos hb_lt1
            have hinv : Real.log (1 / δ) ≤ Real.log (1 / b) :=
              Real.log_le_log (div_pos one_pos hδ0) (div_le_div_of_nonneg_left zero_le_one hb_pos hb_le)
            have hmul : (2 / 3 : ℝ) * Real.log (1 / δ) ≤ a * Real.log (1 / b) :=
              mul_le_mul (by linarith) hinv (by linarith) (by linarith)
            linarith
          · push Not at hδ8
            have hlog_lt : Real.log (1 / δ) ≤ 3 := by
              have h1 : 1 / δ ≤ (2 : ℝ) ^ 3 := by rw [div_le_iff₀ hδ0]; linarith
              have h := Real.log_le_log (div_pos one_pos hδ0) h1
              rw [Real.log_pow] at h; push_cast at h
              linarith [log_two_le_seven_tenths]
            have hmax_le3 : max 1 (Real.log (1 / δ)) ≤ 3 := max_le (by norm_num) hlog_lt
            linarith
        have hrate : 16 * α ^ 2 = 36 / L ^ 2 := by dsimp [α]; field_simp [hLpos.ne']; ring
        rw [hrate] at hkl_le
        have hcomb : (1 / 14 : ℝ) * max 1 (Real.log (1 / δ)) ≤ (36 / L ^ 2) * ENj :=
          hbin_ge.trans (hdpi.trans hkl_le)
        have hmul := mul_le_mul_of_nonneg_left hcomb (sq_nonneg L)
        have hsimp : L ^ 2 * ((36 / L ^ 2) * ENj) = 36 * ENj := by field_simp [hLpos.ne']
        rw [hsimp] at hmul
        have hnn : 0 ≤ L ^ 2 * max 1 (Real.log (1 / δ)) := mul_nonneg (sq_nonneg L) (le_max_of_le_left zero_le_one)
        linarith
      -- Part (b): Stopped protocol at `t = ⌊8 * E_*[N_j]⌋` + `χ² = ((1 + 4α²)^t - 1)/r` → `E_*[N_j] ≥ (1/72) L² log(1 + r/12)`
      have hpartB : (1 / 72 : ℝ) * L ^ 2 * Real.log (1 + (hardR n : ℝ) / 12) ≤ ENj := by
        let t : ℕ := Nat.floor (8 * ENj)
        have ht_le : (t : ℝ) ≤ 8 * ENj := Nat.floor_le (by linarith)
        have ht_gt : 8 * ENj < (t : ℝ) + 1 := Nat.lt_floor_add_one (8 * ENj)
        have hENj_pos : 0 < ENj := by
          have : (0 : ℝ) < (1 / 510 : ℝ) * L ^ 2 * max 1 (Real.log (1 / δ)) :=
            mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hLpos)) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
          linarith
        let Accept : Option (PauliString n) → Prop :=
          fun o => o = none ∨ ∃ l : Fin (hardR n), o = some (hardAltQ hn j l)
        let pRefT := probProdPi (fun _ : Fin t => hardRefDist hn hα0 hα)
        let pMixT := hardMixAltDist hn hα0 hα j t
        let Ksim := simStoppedLaw hn hα0 hα P j t
        -- Acceptance prob under `ρRef` is `≤ 1/8 + δ ≤ 11/24`
        have hA_ref : probEvent (probMix pRefT Ksim) Accept ≤ 11 / 24 := by
          have hsim_ref := outputLaw_stopAtPair_eq_sim hn hα0 hα P j (hardRefDist hn hα0 hα)
            (fun _ _ _ _ _ _ _ _ => rfl) t
          rw [← hsim_ref]
          change probEvent (probMap AdaptiveBatchProtocol.transcriptOut
            (AdaptiveBatchProtocol.transcriptLaw (stopAtPair hn P j t) (AdaptiveBatchProtocol.iidSupply ρRef))) Accept ≤ _
          rw [probEvent_probMap]
          have hunion := probEvent_union_le
            (AdaptiveBatchProtocol.transcriptLaw (stopAtPair hn P j t) (AdaptiveBatchProtocol.iidSupply ρRef))
            (fun tr => AdaptiveBatchProtocol.transcriptOut tr = none)
            (fun tr => ∃ l : Fin (hardR n), AdaptiveBatchProtocol.transcriptOut tr = some (hardAltQ hn j l))
          have h1 : probEvent (AdaptiveBatchProtocol.transcriptLaw (stopAtPair hn P j t) (AdaptiveBatchProtocol.iidSupply ρRef))
              (fun tr => AdaptiveBatchProtocol.transcriptOut tr = none) ≤ 1 / 8 := by
            rw [probEvent_stopAtPair_none]
            have hmarkov : probEvent lawRef (fun tr => t < pairShotsCount hn P j tr) * ((t : ℝ) + 1) ≤ ENj := by
              rw [probEvent_eq_expect, mul_comm, ← probExpect_smul]
              refine probExpect_mono lawRef fun tr => ?_
              split_ifs with hlt
              · have hge : t + 1 ≤ pairShotsCount hn P j tr := hlt
                have hcast : (t : ℝ) + 1 ≤ (pairShotsCount hn P j tr : ℝ) := by exact_mod_cast hge
                simpa using hcast
              · simp [Nat.cast_nonneg]
            have hden_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
            rw [← le_div_iff₀ hden_pos] at hmarkov
            calc probEvent lawRef (fun tr => t < pairShotsCount hn P j tr)
                ≤ ENj / ((t : ℝ) + 1) := hmarkov
              _ ≤ ENj / (8 * ENj) := div_le_div_of_nonneg_left hENj_nn (by linarith) ht_gt.le
              _ = 1 / 8 := by field_simp [hENj_pos.ne']
          have h2 : probEvent (AdaptiveBatchProtocol.transcriptLaw (stopAtPair hn P j t) (AdaptiveBatchProtocol.iidSupply ρRef))
              (fun tr => ∃ l : Fin (hardR n), AdaptiveBatchProtocol.transcriptOut tr = some (hardAltQ hn j l)) ≤ δ := by
            let PredAlt : PauliString n → Prop := fun o => ∃ l : Fin (hardR n), o = hardAltQ hn j l
            have heq : probEvent (AdaptiveBatchProtocol.transcriptLaw (stopAtPair hn P j t) (AdaptiveBatchProtocol.iidSupply ρRef))
                  (fun tr => ∃ l : Fin (hardR n), AdaptiveBatchProtocol.transcriptOut tr = some (hardAltQ hn j l)) =
                probEvent (AdaptiveBatchProtocol.transcriptLaw (stopAtPair hn P j t) (AdaptiveBatchProtocol.iidSupply ρRef))
                  (fun tr => optHolds PredAlt (AdaptiveBatchProtocol.transcriptOut tr)) := by
              refine probEvent_congr_iff _ fun tr => ?_
              cases htr : AdaptiveBatchProtocol.transcriptOut tr with
              | none => simp [optHolds]
              | some o => simp [optHolds, PredAlt]
            rw [heq, probEvent_stopAtPair_some_pred]
            have hsub : probEvent lawRef (fun tr => pairShotsCount hn P j tr ≤ t ∧ PredAlt (AdaptiveBatchProtocol.transcriptOut tr)) ≤
                probEvent lawRef (fun tr => ¬ (AdaptiveBatchProtocol.transcriptOut tr = hardRefQ hn)) :=
              probEvent_mono _ fun tr ⟨_, l, hl⟩ => by rw [hl]; exact (hardRefQ_ne_hardAltQ hn j l).symm
            rw [probEvent_compl] at hsub
            linarith
          linarith
        -- Acceptance prob under `probMix pMixT Ksim` is `≥ 1 - δ ≥ 16/24`
        have hA_mix : (16 / 24 : ℝ) ≤ probEvent (probMix pMixT Ksim) Accept := by
          have hper_l : ∀ l : Fin (hardR n),
              (16 / 24 : ℝ) ≤ probEvent (probMix (probProdPi (fun _ : Fin t => hardAltDist hn hα0 hα j l)) Ksim) Accept := by
            intro l
            have hsim_l := outputLaw_stopAtPair_eq_sim hn hα0 hα P j (hardAltDist hn hα0 hα j l)
              (fun a qEx isY m Λ hneA hneB hc =>
                completeGroup_step_blind_outside_pair hn hα0 hα j l ⟨hneA, hneB⟩ isY Λ hc) t
            rw [← hsim_l]
            change _ ≤ probEvent (probMap AdaptiveBatchProtocol.transcriptOut
              (AdaptiveBatchProtocol.transcriptLaw (stopAtPair hn P j t) (AdaptiveBatchProtocol.iidSupply (ρAlt j l)))) Accept
            rw [probEvent_probMap]
            let PredAlt : PauliString n → Prop := fun o => ∃ l' : Fin (hardR n), o = hardAltQ hn j l'
            have hdisj : probEvent (AdaptiveBatchProtocol.transcriptLaw (stopAtPair hn P j t) (AdaptiveBatchProtocol.iidSupply (ρAlt j l)))
                  (fun tr => AdaptiveBatchProtocol.transcriptOut tr = none ∨
                    ∃ l' : Fin (hardR n), AdaptiveBatchProtocol.transcriptOut tr = some (hardAltQ hn j l')) =
                probEvent (AdaptiveBatchProtocol.transcriptLaw (stopAtPair hn P j t) (AdaptiveBatchProtocol.iidSupply (ρAlt j l)))
                  (fun tr => AdaptiveBatchProtocol.transcriptOut tr = none) +
                probEvent (AdaptiveBatchProtocol.transcriptLaw (stopAtPair hn P j t) (AdaptiveBatchProtocol.iidSupply (ρAlt j l)))
                  (fun tr => optHolds PredAlt (AdaptiveBatchProtocol.transcriptOut tr)) := by
              simp only [probEvent]
              rw [← Finset.sum_union]
              · congr 1; ext tr; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
                cases htr : AdaptiveBatchProtocol.transcriptOut tr with
                | none => simp [optHolds]
                | some o => simp [optHolds, PredAlt]
              · rw [Finset.disjoint_left]; intro tr h1 h2
                have hnone : AdaptiveBatchProtocol.transcriptOut tr = none := (Finset.mem_filter.mp h1).2
                have hsome := (Finset.mem_filter.mp h2).2
                rw [hnone] at hsome; exact hsome
            rw [hdisj, probEvent_stopAtPair_none, probEvent_stopAtPair_some_pred]
            let lawL := AdaptiveBatchProtocol.transcriptLaw P.toAdaptiveBatch (AdaptiveBatchProtocol.iidSupply (ρAlt j l))
            have hhitL : 1 - δ ≤ probEvent lawL (fun tr => AdaptiveBatchProtocol.transcriptOut tr = hardAltQ hn j l) :=
              (hP (ρAlt j l)).trans (probEvent_mono _ fun tr htr => hardAlt_selection_unique hn hlamH hε hL j l htr.1 htr.2)
            have hsplit : probEvent lawL (fun tr => AdaptiveBatchProtocol.transcriptOut tr = hardAltQ hn j l) ≤
                probEvent lawL (fun tr => t < pairShotsCount hn P j tr) +
                probEvent lawL (fun tr => pairShotsCount hn P j tr ≤ t ∧ PredAlt (AdaptiveBatchProtocol.transcriptOut tr)) := by
              have hu := probEvent_union_le lawL
                (fun tr => t < pairShotsCount hn P j tr)
                (fun tr => pairShotsCount hn P j tr ≤ t ∧ PredAlt (AdaptiveBatchProtocol.transcriptOut tr))
              have hm : probEvent lawL (fun tr => AdaptiveBatchProtocol.transcriptOut tr = hardAltQ hn j l) ≤
                  probEvent lawL (fun tr => t < pairShotsCount hn P j tr ∨
                    (pairShotsCount hn P j tr ≤ t ∧ PredAlt (AdaptiveBatchProtocol.transcriptOut tr))) :=
                probEvent_mono _ fun tr htr => by
                  by_cases hlt : t < pairShotsCount hn P j tr
                  · exact Or.inl hlt
                  · exact Or.inr ⟨not_lt.mp hlt, l, htr⟩
              exact hm.trans hu
            linarith
          -- Linearity of `probEvent (probMix pMixT Ksim)` in `l : Fin r`
          have hlin : probEvent (probMix pMixT Ksim) Accept =
              (hardR n : ℝ)⁻¹ * ∑ l : Fin (hardR n),
                probEvent (probMix (probProdPi (fun _ : Fin t => hardAltDist hn hα0 hα j l)) Ksim) Accept := by
            simp only [probEvent, probMix_apply]
            have h1 : ∀ o : Option (PauliString n),
                (∑ x : Fin t → QubitVec n, (pMixT x : ℝ) * (Ksim x o : ℝ)) =
                (hardR n : ℝ)⁻¹ * ∑ l : Fin (hardR n),
                  ∑ x : Fin t → QubitVec n, (probProdPi (fun _ : Fin t => hardAltDist hn hα0 hα j l) x : ℝ) * (Ksim x o : ℝ) := by
              intro o
              change ∑ x, ((hardR n : ℝ)⁻¹ * ∑ l, _) * (Ksim x o : ℝ) = _
              simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
              congr 1; exact Finset.sum_comm
            simp_rw [h1, ← Finset.mul_sum]
            congr 1; exact Finset.sum_comm
          rw [hlin]
          calc (16 / 24 : ℝ) = (hardR n : ℝ)⁻¹ * ∑ _l : Fin (hardR n), (16 / 24 : ℝ) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
                  inv_mul_cancel₀ hr_pos.ne', one_mul]
            _ ≤ (hardR n : ℝ)⁻¹ * ∑ l : Fin (hardR n), _ :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => hper_l l) (inv_nonneg.mpr hr_pos.le)
        -- Pinsker + Markov DPI + `kl_le_chiSq` + `chiSqDiv_hardMixAlt_eq`
        have hacT : AbsCont pMixT pRefT := fun x hx0 => by
          rw [probProdPi_apply] at hx0
          rcases Finset.prod_eq_zero_iff.mp hx0 with ⟨c, _, hc0⟩
          exact False.elim ((hardRefDist_pos hn hα0 hα (x c)).ne' hc0)
        have htv_ge : (5 / 24 : ℝ) ≤ tvDist (probMix pMixT Ksim) (probMix pRefT Ksim) := by
          have h := abs_event_diff_le_tvDist (probMix pMixT Ksim) (probMix pRefT Ksim) Accept
          have h1 := le_abs_self (probEvent (probMix pMixT Ksim) Accept - probEvent (probMix pRefT Ksim) Accept)
          linarith
        have hchain : (1 / 12 : ℝ) ≤ ((1 + 4 * α ^ 2) ^ t - 1) / (hardR n : ℝ) := by
          calc (1 / 12 : ℝ) ≤ 2 * (5 / 24 : ℝ) ^ 2 := by norm_num
            _ ≤ 2 * (tvDist (probMix pMixT Ksim) (probMix pRefT Ksim)) ^ 2 := by
                nlinarith [tvDist_nonneg (probMix pMixT Ksim) (probMix pRefT Ksim)]
            _ ≤ klDiv (probMix pMixT Ksim) (probMix pRefT Ksim) := pinsker_ineq (probMix_absCont hacT Ksim)
            _ ≤ klDiv pMixT pRefT := klDiv_probMix_le hacT Ksim
            _ ≤ chiSqDiv pMixT pRefT := kl_le_chiSq hacT
            _ = ((1 + 4 * α ^ 2) ^ t - 1) / (hardR n : ℝ) := chiSqDiv_hardMixAlt_eq hn hα0 hα j t
        have hpow_ge : 1 + (hardR n : ℝ) / 12 ≤ (1 + 4 * α ^ 2) ^ t := by
          rw [le_div_iff₀ hr_pos] at hchain; linarith
        have hlog_ge : Real.log (1 + (hardR n : ℝ) / 12) ≤ (t : ℝ) * (4 * α ^ 2) := by
          have h1 := Real.log_le_log (by positivity) hpow_ge
          rw [Real.log_pow] at h1
          have h2 := Real.log_le_sub_one_of_pos (show 0 < 1 + 4 * α ^ 2 by positivity)
          have h3 : (t : ℝ) * Real.log (1 + 4 * α ^ 2) ≤ (t : ℝ) * (4 * α ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg t)
          linarith
        have hrate : 4 * α ^ 2 = 9 / L ^ 2 := by dsimp [α]; field_simp [hLpos.ne']; ring
        rw [hrate] at hlog_ge
        have hmul := mul_le_mul_of_nonneg_left hlog_ge (sq_nonneg L)
        have hsimp : L ^ 2 * ((t : ℝ) * (9 / L ^ 2)) = 9 * (t : ℝ) := by field_simp [hLpos.ne']
        rw [hsimp] at hmul
        linarith
      -- Combine Part (a) (`log(1/δ)`) and Part (b) (`log(1 + r/12)`) → `paperLog(n/δ)`!
      have hlog_comb : paperLog ((n : ℝ) / δ) ≤
          14 * max 1 (Real.log (1 / δ)) + 2 * Real.log (1 + (hardR n : ℝ) / 12) := by
        have hnd_ge2 : (2 : ℝ) ≤ (n : ℝ) / δ := by
          have : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          rw [le_div_iff₀ hδ0]; nlinarith
        have hpl_le : paperLog ((n : ℝ) / δ) ≤ 2 * Real.log ((n : ℝ) / δ) := by
          have hlogb_ge1 : (1 : ℝ) ≤ Real.logb 2 ((n : ℝ) / δ) := by
            rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
            exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hnd_ge2
          unfold paperLog
          rw [max_eq_right hlogb_ge1, Real.logb]
          have hln2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
            have h := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ (2 : ℝ) ^ 2 by have := real_exp_one_le_four; linarith)
            rw [Real.log_exp, Real.log_pow] at h; push_cast at h; linarith
          rw [div_le_iff₀ (Real.log_pos one_lt_two)]
          have hlog_nn : 0 ≤ Real.log ((n : ℝ) / δ) := Real.log_nonneg (by linarith)
          nlinarith
        have hn_le : (n : ℝ) ≤ 256 * (1 + (hardR n : ℝ) / 12) := by
          have h1 : (n : ℝ) ≤ 12 * (hardR n : ℝ) := by exact_mod_cast n_le_twelve_hardR hn
          linarith
        have hlog_n : Real.log (n : ℝ) ≤ 6 + Real.log (1 + (hardR n : ℝ) / 12) := by
          have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
          have h1 := Real.log_le_log hn_pos hn_le
          rw [Real.log_mul (by norm_num) (by positivity)] at h1
          have h256 : Real.log (256 : ℝ) ≤ 6 := by
            rw [show (256 : ℝ) = (2 : ℝ) ^ 8 by norm_num, Real.log_pow]; push_cast
            linarith [log_two_le_seven_tenths]
          linarith
        have hsplit : Real.log ((n : ℝ) / δ) = Real.log (n : ℝ) + Real.log (1 / δ) := by
          have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
          rw [show (n : ℝ) / δ = (n : ℝ) * (1 / δ) by ring, Real.log_mul hn_pos.ne' (div_pos one_pos hδ0).ne']
        have h1_le : (1 : ℝ) ≤ max 1 (Real.log (1 / δ)) := le_max_left _ _
        have hlogδ_le : Real.log (1 / δ) ≤ max 1 (Real.log (1 / δ)) := le_max_right _ _
        linarith
      have hmul := mul_le_mul_of_nonneg_left hlog_comb (sq_nonneg L)
      linarith [hpartA, hpartB, hmul,
        show (14 : ℝ) * (510 : ℝ) = 7140 by norm_num]
    -- Sum `hper_j` over all `r = hardR n` disjoint pairs (`n ≤ 12 r`)!
    have hsum_le : ∑ j : Fin (hardR n), probExpect lawRef (fun t => (pairShotsCount hn P j t : ℝ)) ≤
        AdaptiveBatchProtocol.expectedCopies P.toAdaptiveBatch ρRef := by
      unfold AdaptiveBatchProtocol.expectedCopies AdaptiveBatchProtocol.expectedCopiesSupply
      have hpull : ∑ j : Fin (hardR n), probExpect lawRef (fun t => (pairShotsCount hn P j t : ℝ)) =
          probExpect lawRef (fun t => ∑ j : Fin (hardR n), (pairShotsCount hn P j t : ℝ)) := by
        unfold probExpect
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
      rw [hpull]
      refine probExpect_mono lawRef fun t => ?_
      have hnat := sum_pairShotsCount_le_copies hn P t
      exact_mod_cast hnat
    have hsum_ge : (hardR n : ℝ) * ((1 / 8000 : ℝ) * L ^ 2 * paperLog ((n : ℝ) / δ)) ≤
        ∑ j : Fin (hardR n), probExpect lawRef (fun t => (pairShotsCount hn P j t : ℝ)) := by
      calc (hardR n : ℝ) * ((1 / 8000 : ℝ) * L ^ 2 * paperLog ((n : ℝ) / δ))
          = ∑ _j : Fin (hardR n), (1 / 8000 : ℝ) * L ^ 2 * paperLog ((n : ℝ) / δ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun j _ => hper_j j
    have hn12 : (n : ℝ) ≤ 12 * (hardR n : ℝ) := by exact_mod_cast n_le_twelve_hardR hn
    have hnn : 0 ≤ L ^ 2 * paperLog ((n : ℝ) / δ) := mul_nonneg (sq_nonneg L) (paperLog_pos _).le
    have h12 : (n : ℝ) * ((1 / 96000 : ℝ) * L ^ 2 * paperLog ((n : ℝ) / δ)) ≤
        (hardR n : ℝ) * ((1 / 8000 : ℝ) * L ^ 2 * paperLog ((n : ℝ) / δ)) := by
      have hm := mul_le_mul_of_nonneg_right hn12
        (show 0 ≤ (1 / 96000 : ℝ) * L ^ 2 * paperLog ((n : ℝ) / δ) by linarith [hnn])
      linarith [show 12 * (hardR n : ℝ) * ((1 / 96000 : ℝ) * L ^ 2 * paperLog ((n : ℝ) / δ)) =
        (hardR n : ℝ) * ((1 / 8000 : ℝ) * L ^ 2 * paperLog ((n : ℝ) / δ)) by ring]
    have h100k : (1 / 100000 : ℝ) * (n : ℝ) * L ^ 2 * paperLog ((n : ℝ) / δ) ≤
        (n : ℝ) * ((1 / 96000 : ℝ) * L ^ 2 * paperLog ((n : ℝ) / δ)) := by
      have : 0 ≤ (n : ℝ) * L ^ 2 * paperLog ((n : ℝ) / δ) := by
        have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hnn; linarith
      linarith
    linarith [h100k, h12, hsum_ge, hsum_le]
  refine ⟨hub', hsel, ?_⟩
  intro P hP
  have hne : (qubitPoolSet (evenSpin n)).Nonempty := ⟨hardRefQ hn, hardRefQ_mem_qubitPool hn⟩
  let pickMax : (PauliString n → ℝ) → PauliString n := fun est =>
    Classical.choose (Finset.exists_max_image (qubitPoolSet (evenSpin n)) (fun Q => |est Q|) hne)
  have hselP := hsel (P.map pickMax) fun ρ => by
    rw [CompleteGroupProtocol.map_toAdaptiveBatch, ge_iff_le,
      probEvent_protocolMap (E := fun out : PauliString n =>
        out ∈ qubitPoolSet (evenSpin n) ∧
          ∀ Q ∈ qubitPoolSet (evenSpin n), |H.grad ρ Q| ≤ |H.grad ρ out| + ε)]
    refine (hP ρ).trans (probEvent_mono _ fun t hok => ?_)
    set est := AdaptiveBatchProtocol.transcriptOut t
    have hspec := Classical.choose_spec (Finset.exists_max_image (qubitPoolSet (evenSpin n)) (fun Q => |est Q|) hne)
    refine ⟨hspec.1, fun Q hQ => ?_⟩
    have hmax := hspec.2 Q hQ
    have h1 := abs_sub_abs_le_abs_sub (H.grad ρ Q) (est Q)
    have h2 := abs_sub_abs_le_abs_sub (est (pickMax est)) (H.grad ρ (pickMax est))
    have he1 : |H.grad ρ Q - est Q| ≤ ε / 2 := by rw [abs_sub_comm]; exact hok Q hQ
    have he2 : |est (pickMax est) - H.grad ρ (pickMax est)| ≤ ε / 2 := hok (pickMax est) hspec.1
    linarith
  rcases hselP with ⟨ρ, hρ⟩
  refine ⟨ρ, hρ.trans (le_of_eq ?_)⟩
  rw [CompleteGroupProtocol.map_toAdaptiveBatch]
  have hmap_exp : ∀ (Q : AdaptiveBatchProtocol (QubitVec n) (PauliString n → ℝ) 1),
      AdaptiveBatchProtocol.expectedCopies (protocolMap pickMax Q) ρ =
        AdaptiveBatchProtocol.expectedCopies Q ρ := by
    intro Q
    induction Q with
    | halt o =>
        simp [protocolMap, protocolBind, AdaptiveBatchProtocol.expectedCopies,
          AdaptiveBatchProtocol.expectedCopiesSupply_halt]
    | step k hk m hm Λ next ih =>
        simp only [protocolMap, protocolBind, AdaptiveBatchProtocol.expectedCopies,
          AdaptiveBatchProtocol.expectedCopiesSupply_step]
        congr 1; congr 1; funext y; exact ih y
  exact hmap_exp P.toAdaptiveBatch

end QubitPoolBounds

end WUP.FermionicPool
