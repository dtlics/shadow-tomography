import WUP.Foundations
import WUP.LowerBounds.Core

/-!
# Fermionic Excitation Pool Lower Bounds Core (`WUP.FermionicPool.LowerCore`)

Core machinery for Appendix K.5–K.6 (`app_pool_lower.tex`) of *What Uncertainty Protects*:
1. Half-filling sector `HalfFilled n`, full occupied-to-virtual fermionic excitation pool
   `PoolGate n` built from concrete Jordan-Wigner `majoranaMat`/`fermiAnn`/`fermiCre`, mode-0
   doubles `StarDouble n`, exact signed-matching representation of `G_j = F_j + F_j†`,
   strict overlap bound `α = 2 C(n-4, n/2-2) / C(n, n/2) = n(n-2)/(8(n-1)(n-3)) > 1/8`
   (`half_filling_overlap_gt_eighth`), and self-contained Hastings cubic-square star uncertainty
   `∑_j Tr(σ G_j)^2 ≤ (3/4) n` (`star_uncertainty_doubles`, `eq:star-uncertainty`).
2. Perturbation states `R_S = I + u ∑_{j ∈ S} G_j`, reusable moment-to-symmetric transfer
   (`sym_transfer_of_moment_traceNorm`), real-eigenbasis symmetric transfer
   (`lem_sym_transfer_real`), symmetric Hilbert-Schmidt moment (`sym_hs_moment`, `eq:sym-hs`),
   and discrete roots-of-unity circle average (`circle_avg_higher_order`, `eq:linear-rest`).
3. Clipped-KL edge divergence (`edge_kl_bound`, `eq:edge-cost`) and Hellinger stopping-time
   linear-term removal (`hellinger_stopping_nonlinear`, `eq:nonlinear`).
-/

noncomputable section

namespace WUP.FermionicPool

open BigOperators Matrix
open WUP.Foundations
open WUP.LowerBounds
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

/-! ## Section 1: Half-Filling Sector, Fermionic Excitation Pool & Star Uncertainty -/

/-- Helper constructor for `HermitianMat` avoiding subtype-transparency mismatches. -/
private def mkHerm {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (h : Aᴴ = A) : HermitianMat α ℂ :=
  ⟨A, h⟩

private lemma mkHerm_mat {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (h : Aᴴ = A) : (mkHerm A h).mat = A := rfl

/-- Particle number (Hamming weight) of an `n`-mode occupation bitstring `x : QubitVec n`. -/
def occCount {n : ℕ} (x : QubitVec n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => x i = 1).card

/-- Computational basis of the half-filled (`n / 2`-particle) sector on `n` modes. -/
def HalfFilled (n : ℕ) : Type :=
  { x : QubitVec n // occCount x = n / 2 }

instance (n : ℕ) : DecidableEq (HalfFilled n) := by
  unfold HalfFilled; infer_instance

instance (n : ℕ) : Fintype (HalfFilled n) := by
  unfold HalfFilled; infer_instance

instance (n : ℕ) : Nonempty (HalfFilled n) := by
  refine ⟨⟨fun i : Fin n => if i.val < n / 2 then 1 else 0, ?_⟩⟩
  unfold occCount
  have hfilt : (Finset.univ.filter fun i : Fin n => (if i.val < n / 2 then (1 : Qubit) else 0) = 1) =
      Finset.univ.filter (fun i : Fin n => i.val < n / 2) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : i.val < n / 2 <;> simp [h]
  rw [hfilt]
  have hbij : (Finset.univ.filter fun i : Fin n => i.val < n / 2).card =
      (Finset.univ : Finset (Fin (n / 2))).card := by
    refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ h; exact Fin.ext (congrArg (Fin.val (n := n / 2)) h)
    · intro b _
      exact ⟨⟨b.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, rfl⟩
  rw [hbij, Finset.card_univ, Fintype.card_fin]

/-- Dimension of the half-filled sector equals `C(n, n / 2)`. -/
lemma card_halfFilled (n : ℕ) : Fintype.card (HalfFilled n) = Nat.choose n (n / 2) := by
  have heq : HalfFilled n ≃ { s : Finset (Fin n) // s ∈ Finset.powersetCard (n / 2) Finset.univ } :=
    { toFun := fun x => ⟨Finset.univ.filter fun i : Fin n => x.1 i = 1,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, x.2⟩⟩
      invFun := fun s => ⟨fun i => if i ∈ s.1 then 1 else 0, by
        unfold occCount
        have h : (Finset.univ.filter fun i : Fin n => (if i ∈ s.1 then (1 : Qubit) else 0) = 1) = s.1 := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hi : i ∈ s.1 <;> simp [hi]
        rw [h]
        exact (Finset.mem_powersetCard.mp s.2).2⟩
      left_inv := fun x => by
        apply Subtype.ext; funext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hbit : x.1 i = 0 ∨ x.1 i = 1 := by
          generalize x.1 i = b; fin_cases b <;> simp
        rcases hbit with h | h <;> simp [h]
      right_inv := fun s => by
        apply Subtype.ext; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hi : i ∈ s.1 <;> simp [hi] }
  rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- Lower bound `2^n / (n + 1) ≤ C(n, n / 2)` (the middle binomial coefficient is largest). -/
lemma choose_half_ge_pow_div (n : ℕ) :
    (2 : ℝ) ^ n / (n + 1 : ℝ) ≤ (Nat.choose n (n / 2) : ℝ) := by
  have hsum : ∑ k ∈ Finset.range (n + 1), Nat.choose n k = 2 ^ n := Nat.sum_range_choose n
  have hle : ∑ k ∈ Finset.range (n + 1), Nat.choose n k ≤
      ∑ _k ∈ Finset.range (n + 1), Nat.choose n (n / 2) :=
    Finset.sum_le_sum fun k _ => Nat.choose_le_middle k n
  rw [hsum, Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
  have hr : (2 : ℝ) ^ n ≤ (n + 1 : ℝ) * (Nat.choose n (n / 2) : ℝ) := by
    exact_mod_cast hle
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)]
  linarith

/-- Strict half-filling overlap identity and bound (`app_pool_lower.tex` L34–35, Blueprint §4.7):
    for all even `n ≥ 4`, `α = 2 C(n-4, n/2-2) / C(n, n/2) = n(n-2) / (8(n-1)(n-3)) > 1/8`. -/
theorem half_filling_overlap_gt_eighth {n : ℕ} (heven : Even n) (hn : 4 ≤ n) :
    2 * (Nat.choose (n - 4) (n / 2 - 2) : ℝ) / (Nat.choose n (n / 2) : ℝ) =
      (n : ℝ) * ((n : ℝ) - 2) / (8 * ((n : ℝ) - 1) * ((n : ℝ) - 3)) ∧
    (1 / 8 : ℝ) < 2 * (Nat.choose (n - 4) (n / 2 - 2) : ℝ) / (Nat.choose n (n / 2) : ℝ) := by
  rcases heven with ⟨m, rfl⟩
  have hm : 2 ≤ m := by omega
  have hhalf : (m + m) / 2 = m := by omega
  rw [hhalf]
  have hsub4 : m + m - 4 = 2 * (m - 2) := by omega
  have hstep : ∀ k : ℕ, 1 ≤ k →
      (Nat.choose (2 * k) k : ℝ) * (k : ℝ) =
        (Nat.choose (2 * (k - 1)) (k - 1) : ℝ) * (2 * (2 * (k : ℝ) - 1)) := by
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have h1 : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
    have h2 : Nat.choose (2 * j + 1) (j + 1) * (j + 1) =
        Nat.choose (2 * j) j * (2 * j + 1) := by
      have h := Nat.add_one_mul_choose_eq (2 * j) j
      linarith
    have h3 : Nat.choose ((2 * j + 1) + 1) (j + 1) * (j + 1) =
        Nat.choose (2 * j + 1) j * ((2 * j + 1) + 1) := by
      have h := Nat.add_one_mul_choose_eq (2 * j + 1) j
      linarith
    have hsym : Nat.choose (2 * j + 1) j = Nat.choose (2 * j + 1) (j + 1) := by
      have h := Nat.choose_symm (by omega : j ≤ 2 * j + 1)
      have hsub : 2 * j + 1 - j = j + 1 := by omega
      rw [hsub] at h
      exact h.symm
    rw [h1]
    have hnat : Nat.choose (2 * j + 1 + 1) (j + 1) * (j + 1) =
        Nat.choose (2 * j) j * (2 * (2 * j + 1)) := by
      have hmul : Nat.choose (2 * j + 1 + 1) (j + 1) * (j + 1) * (j + 1) =
          Nat.choose (2 * j) j * (2 * (2 * j + 1)) * (j + 1) := by
        calc Nat.choose (2 * j + 1 + 1) (j + 1) * (j + 1) * (j + 1)
            = Nat.choose (2 * j + 1) j * ((2 * j + 1) + 1) * (j + 1) := by rw [h3]
          _ = Nat.choose (2 * j + 1) (j + 1) * (j + 1) * (2 * (j + 1)) := by rw [hsym]; ring1
          _ = Nat.choose (2 * j) j * (2 * j + 1) * (2 * (j + 1)) := by rw [h2]
          _ = Nat.choose (2 * j) j * (2 * (2 * j + 1)) * (j + 1) := by ring1
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < j + 1) hmul
    have hcast : ((Nat.choose (2 * j + 1 + 1) (j + 1) * (j + 1) : ℕ) : ℝ) =
        ((Nat.choose (2 * j) j * (2 * (2 * j + 1)) : ℕ) : ℝ) := by exact_mod_cast hnat
    have hsub0 : j + 1 - 1 = j := Nat.add_sub_cancel j 1
    rw [hsub0]
    push_cast at hcast ⊢
    linarith
  have h1 := hstep m (by omega)
  have h2 := hstep (m - 1) (by omega)
  have hsub1 : m - 1 - 1 = m - 2 := by omega
  rw [hsub1] at h2
  have hCpos : (0 : ℝ) < (Nat.choose (2 * m) m : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : m ≤ 2 * m)
  have hC1pos : (0 : ℝ) < (Nat.choose (2 * (m - 1)) (m - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : m - 1 ≤ 2 * (m - 1))
  have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hcast_m1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  rw [hcast_m1] at h2
  have hrel : (Nat.choose (2 * m) m : ℝ) * ((m : ℝ) * ((m : ℝ) - 1)) =
      (Nat.choose (2 * (m - 2)) (m - 2) : ℝ) * (4 * (2 * (m : ℝ) - 1) * (2 * (m : ℝ) - 3)) := by
    have hmul : (Nat.choose (2 * m) m : ℝ) * (m : ℝ) * ((m : ℝ) - 1) =
        (Nat.choose (2 * (m - 1)) (m - 1) : ℝ) * ((m : ℝ) - 1) * (2 * (2 * (m : ℝ) - 1)) := by
      rw [h1]; ring1
    rw [h2] at hmul
    linarith
  have h2m : m + m = 2 * m := by omega
  have heq : 2 * (Nat.choose (m + m - 4) (m - 2) : ℝ) / (Nat.choose (m + m) m : ℝ) =
      ((m + m : ℕ) : ℝ) * (((m + m : ℕ) : ℝ) - 2) /
        (8 * (((m + m : ℕ) : ℝ) - 1) * (((m + m : ℕ) : ℝ) - 3)) := by
    rw [hsub4, h2m]
    have hden1 : (Nat.choose (2 * m) m : ℝ) ≠ 0 := hCpos.ne'
    have hden2 : 8 * (((2 * m : ℕ) : ℝ) - 1) * (((2 * m : ℕ) : ℝ) - 3) ≠ 0 := by
      push_cast; nlinarith
    rw [div_eq_div_iff hden1 hden2]
    push_cast
    nlinarith [hrel]
  refine ⟨heq, ?_⟩
  rw [heq]
  have hn_r : (4 : ℝ) ≤ ((m + m : ℕ) : ℝ) := by push_cast; linarith
  have hden_pos : (0 : ℝ) < 8 * (((m + m : ℕ) : ℝ) - 1) * (((m + m : ℕ) : ℝ) - 3) := by
    nlinarith
  rw [lt_div_iff₀ hden_pos]
  nlinarith

/-- Predicate that a pure ket has purely real amplitudes in the computational basis. -/
def IsRealKet {d : Type*} [Fintype d] (ψ : Ket d) : Prop :=
  ∀ x : d, (ψ.vec x).im = 0

/-- Predicate that a complex matrix has purely real entries. -/
def IsRealMatrix {d : Type*} (A : Matrix d d ℂ) : Prop :=
  ∀ x y : d, (A x y).im = 0

/-- Isometric embedding `HalfFilled n ↪ QubitVec n` as a `2^n × D` matrix. -/
def sectorEmbed (n : ℕ) : Matrix (QubitVec n) (HalfFilled n) ℂ :=
  Matrix.of fun x y => if x = y.1 then 1 else 0

lemma sectorEmbed_isometry (n : ℕ) : (sectorEmbed n)ᴴ * sectorEmbed n = 1 := by
  ext y₁ y₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, sectorEmbed, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single y₁.1]
  · simp only [↓reduceIte, star_one, one_mul]
    by_cases h : y₁ = y₂
    · subst h; simp
    · have hval : y₁.1 ≠ y₂.1 := fun hv => h (Subtype.ext hv)
      simp [h, hval]
  · intro x _ hx; simp [hx]
  · simp

/-- Embed a half-filled ket `ψ : Ket (HalfFilled n)` into an `n`-qubit ket supported strictly
    on `HalfFilled n`. -/
def embedHalfFilledKet {n : ℕ} (ψ : Ket (HalfFilled n)) : Ket (QubitVec n) where
  vec := fun x => if h : occCount x = n / 2 then ψ.vec ⟨x, h⟩ else 0
  normalized' := by
    have hsum : ∑ x : QubitVec n, ‖if h : occCount x = n / 2 then ψ.vec ⟨x, h⟩ else 0‖ ^ 2 =
        ∑ x ∈ Finset.univ.filter (fun x : QubitVec n => occCount x = n / 2),
          ‖if h : occCount x = n / 2 then ψ.vec ⟨x, h⟩ else 0‖ ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : occCount x = n / 2 <;> simp [hx]
    rw [hsum]
    have hbij : ∑ x ∈ Finset.univ.filter (fun x : QubitVec n => occCount x = n / 2),
          ‖if h : occCount x = n / 2 then ψ.vec ⟨x, h⟩ else 0‖ ^ 2 =
        ∑ y : HalfFilled n, ‖ψ.vec y‖ ^ 2 := by
      symm
      refine Finset.sum_bij (fun y _ => y.1) ?_ ?_ ?_ ?_
      · intro y _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩
      · intro a _ b _ h; exact Subtype.ext h
      · intro x hx
        exact ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩
      · intro y _; rcases y with ⟨x, hx⟩; simp [hx]
    rw [hbij]
    exact ψ.normalized'

lemma embedHalfFilledKet_isReal {n : ℕ} {ψ : Ket (HalfFilled n)} (hreal : IsRealKet ψ) :
    IsRealKet (embedHalfFilledKet ψ) := by
  intro x
  unfold embedHalfFilledKet
  dsimp only
  split_ifs with h
  · exact hreal ⟨x, h⟩
  · simp

lemma embedHalfFilledKet_support {n : ℕ} (ψ : Ket (HalfFilled n)) (x : QubitVec n)
    (hx : occCount x ≠ n / 2) : (embedHalfFilledKet ψ).vec x = 0 := by
  simp [embedHalfFilledKet, hx]

/-- Restriction of an `n`-qubit matrix to the half-filled sector. -/
def sectorRestrict (n : ℕ) (A : Matrix (QubitVec n) (QubitVec n) ℂ) :
    Matrix (HalfFilled n) (HalfFilled n) ℂ :=
  fun x y => A x.1 y.1

/-- Restriction of an `n`-qubit Hermitian operator to the half-filled sector. -/
def sectorRestrictHerm (n : ℕ) (A : HermitianMat (QubitVec n) ℂ) :
    HermitianMat (HalfFilled n) ℂ :=
  mkHerm (sectorRestrict n A.mat) (by
    ext x y
    simp only [Matrix.conjTranspose_apply, sectorRestrict]
    exact congrFun₂ A.H.eq x.1 y.1)

lemma exp_val_embedHalfFilledKet {n : ℕ} (ψ : Ket (HalfFilled n))
    (A : HermitianMat (QubitVec n) ℂ) :
    (MState.pure (embedHalfFilledKet ψ)).exp_val A =
      (MState.pure ψ).exp_val (sectorRestrictHerm n A) := by
  change Complex.re ((MState.pure (embedHalfFilledKet ψ)).m * A.mat).trace =
    Complex.re ((MState.pure ψ).m * (sectorRestrict n A.mat)).trace
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have hpure_emb : ∀ x y : QubitVec n,
      (MState.pure (embedHalfFilledKet ψ)).m x y =
        (embedHalfFilledKet ψ).vec x * star ((embedHalfFilledKet ψ).vec y) := fun _ _ => rfl
  have hpure_sec : ∀ x y : HalfFilled n,
      (MState.pure ψ).m x y = ψ.vec x * star (ψ.vec y) := fun _ _ => rfl
  simp_rw [hpure_emb, hpure_sec]
  have hsum_restrict : ∀ f : QubitVec n → ℂ,
      (∀ x, occCount x ≠ n / 2 → f x = 0) →
      ∑ x : QubitVec n, f x = ∑ y : HalfFilled n, f y.1 := by
    intro f hf
    rw [← Finset.sum_filter_of_ne (p := fun x => occCount x = n / 2) (fun x _ hne => by
      by_contra h0; exact hne (hf x h0))]
    symm
    refine Finset.sum_bij (fun y _ => y.1) ?_ ?_ ?_ ?_
    · intro y _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩
    · intro a _ b _ h; exact Subtype.ext h
    · intro x hx; exact ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  rw [hsum_restrict _ (fun x hx => Finset.sum_eq_zero fun y _ => by
    simp [embedHalfFilledKet_support ψ x hx])]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hsum_restrict _ (fun y hy => by simp [embedHalfFilledKet_support ψ y hy])]
  refine Finset.sum_congr rfl fun y _ => ?_
  rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
  simp [embedHalfFilledKet, hx, hy, sectorRestrict]

/-! ### Explicit Jordan-Wigner Action of `fermiAnn`, `fermiCre`, and Full Pool Operators -/

/-- Jordan-Wigner sign `∏_{m < j} (-1)^{x_m}` (in `ℝ`, values in `{-1, +1}`). -/
def jwParityReal {n : ℕ} (j : Fin n) (x : QubitVec n) : ℝ :=
  ∏ m ∈ Finset.univ.filter (fun m : Fin n => m.val < j.val),
    if x m = 0 then (1 : ℝ) else -1

lemma jwParityReal_sq {n : ℕ} (j : Fin n) (x : QubitVec n) :
    (jwParityReal j x) ^ 2 = 1 := by
  unfold jwParityReal
  rw [← Finset.prod_pow]
  refine Finset.prod_eq_one fun m _ => ?_
  split_ifs <;> norm_num

lemma jwParityReal_eq_of_agree_lt {n : ℕ} {j : Fin n} {x y : QubitVec n}
    (h : ∀ m : Fin n, m.val < j.val → x m = y m) :
    jwParityReal j x = jwParityReal j y := by
  unfold jwParityReal
  refine Finset.prod_congr rfl fun m hm => ?_
  rw [h m (Finset.mem_filter.mp hm).2]

/-- Exact entrywise action of `fermiAnn n j`: annihilates mode `j` (`1 ↦ 0`) with JW parity sign. -/
lemma fermiAnn_apply {n : ℕ} (j : Fin n) (x y : QubitVec n) :
    fermiAnn n j x y =
      if x j = 0 ∧ y j = 1 ∧ (∀ m : Fin n, m ≠ j → x m = y m) then
        (jwParityReal j x : ℂ)
      else 0 := by
  unfold fermiAnn
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, majoranaMat, pauliMat_apply]
  have hprod_split : ∀ (P : PauliString n),
      (∏ m : Fin n, pauli1Mat (P m) (x m) (y m)) =
        pauli1Mat (P j) (x j) (y j) *
          ∏ m ∈ Finset.univ.erase j, pauli1Mat (P m) (x m) (y m) := fun P =>
    (Finset.mul_prod_erase Finset.univ (fun m => pauli1Mat (P m) (x m) (y m))
      (Finset.mem_univ j)).symm
  let a0 : Fin (2 * n) := ⟨2 * j.val, by omega⟩
  let a1 : Fin (2 * n) := ⟨2 * j.val + 1, by omega⟩
  have hsame_rest : ∀ m ∈ Finset.univ.erase j,
      pauli1Mat (majoranaPauli n a1 m) (x m) (y m) =
        pauli1Mat (majoranaPauli n a0 m) (x m) (y m) := by
    intro m hm
    have hne : m.val ≠ j.val := fun h => (Finset.mem_erase.mp hm).1 (Fin.ext h)
    unfold majoranaPauli
    have hd0 : a0.val / 2 = j.val := by dsimp [a0]; omega
    have hd1 : a1.val / 2 = j.val := by dsimp [a1]; omega
    simp [hd0, hd1, hne]
  have hrest_eq : ∏ m ∈ Finset.univ.erase j, pauli1Mat (majoranaPauli n a1 m) (x m) (y m) =
      ∏ m ∈ Finset.univ.erase j, pauli1Mat (majoranaPauli n a0 m) (x m) (y m) :=
    Finset.prod_congr rfl hsame_rest
  have hj0 : majoranaPauli n a0 j = .X := by
    unfold majoranaPauli; dsimp [a0]
    have hd : 2 * j.val / 2 = j.val := by omega
    have hm : 2 * j.val % 2 = 0 := by omega
    rw [hd, hm]; simp
  have hj1 : majoranaPauli n a1 j = .Y := by
    unfold majoranaPauli; dsimp [a1]
    have hd : (2 * j.val + 1) / 2 = j.val := by omega
    rw [hd]; simp
  change (1 / 2 : ℂ) * ((∏ m : Fin n, pauli1Mat (majoranaPauli n a0 m) (x m) (y m)) +
      Complex.I * ∏ m : Fin n, pauli1Mat (majoranaPauli n a1 m) (x m) (y m)) = _
  rw [hprod_split (majoranaPauli n a0), hprod_split (majoranaPauli n a1), hrest_eq, hj0, hj1]
  have hcomb : (1 / 2 : ℂ) * (pauli1Mat .X (x j) (y j) + Complex.I * pauli1Mat .Y (x j) (y j)) =
      if x j = 0 ∧ y j = 1 then 1 else 0 := by
    generalize x j = bx; generalize y j = by_
    fin_cases bx <;> fin_cases by_ <;>
      norm_num [pauli1Mat, Qubit.X, Qubit.Y, mul_neg, Complex.I_mul_I]
  have hfac : (1 / 2 : ℂ) * (pauli1Mat .X (x j) (y j) *
        (∏ m ∈ Finset.univ.erase j, pauli1Mat (majoranaPauli n a0 m) (x m) (y m)) +
      Complex.I * (pauli1Mat .Y (x j) (y j) *
        (∏ m ∈ Finset.univ.erase j, pauli1Mat (majoranaPauli n a0 m) (x m) (y m)))) =
      ((1 / 2 : ℂ) * (pauli1Mat .X (x j) (y j) + Complex.I * pauli1Mat .Y (x j) (y j))) *
        (∏ m ∈ Finset.univ.erase j, pauli1Mat (majoranaPauli n a0 m) (x m) (y m)) := by ring1
  rw [hfac, hcomb]
  have hrest_val : ∏ m ∈ Finset.univ.erase j, pauli1Mat (majoranaPauli n a0 m) (x m) (y m) =
      if ∀ m : Fin n, m ≠ j → x m = y m then (jwParityReal j x : ℂ) else 0 := by
    by_cases hall : ∀ m : Fin n, m ≠ j → x m = y m
    · rw [ite_eq_left hall]
      unfold jwParityReal
      rw [Complex.ofReal_prod]
      have hsplit_er : Finset.univ.erase j =
          (Finset.univ.filter fun m : Fin n => m.val < j.val) ∪
          (Finset.univ.filter fun m : Fin n => j.val < m.val) := by
        ext m; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_filter, true_and]
        constructor
        · intro hne; exact lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
        · rintro (hlt | hgt) rfl <;> omega
      have hdisj : Disjoint (Finset.univ.filter fun m : Fin n => m.val < j.val)
          (Finset.univ.filter fun m : Fin n => j.val < m.val) := by
        rw [Finset.disjoint_left]
        intro m h1 h2
        have a := (Finset.mem_filter.mp h1).2
        have b := (Finset.mem_filter.mp h2).2
        omega
      rw [hsplit_er, Finset.prod_union hdisj]
      have hgt_one : ∏ m ∈ Finset.univ.filter (fun m : Fin n => j.val < m.val),
          pauli1Mat (majoranaPauli n a0 m) (x m) (y m) = 1 := by
        refine Finset.prod_eq_one fun m hm => ?_
        have hgt : j.val < m.val := (Finset.mem_filter.mp hm).2
        have hne : m ≠ j := fun h => by subst h; omega
        have hxy : x m = y m := hall m hne
        have hd0 : a0.val / 2 = j.val := by dsimp [a0]; omega
        have hI : majoranaPauli n a0 m = .I := by
          unfold majoranaPauli; rw [hd0]
          have h1 : ¬ m.val < j.val := by omega
          have h2 : m.val ≠ j.val := by omega
          rw [ite_eq_right h1, ite_eq_right h2]
        rw [hI, hxy]; simp [pauli1Mat]
      rw [hgt_one, mul_one]
      refine Finset.prod_congr rfl fun m hm => ?_
      have hlt : m.val < j.val := (Finset.mem_filter.mp hm).2
      have hne : m ≠ j := fun h => by subst h; omega
      have hxy : x m = y m := hall m hne
      have hd0 : a0.val / 2 = j.val := by dsimp [a0]; omega
      have hZ : majoranaPauli n a0 m = .Z := by
        unfold majoranaPauli; rw [hd0]; simp [hlt]
      rw [hZ, hxy]
      generalize y m = bm; fin_cases bm <;> simp [pauli1Mat, Qubit.Z]
    · rw [ite_eq_right hall]
      push Not at hall
      rcases hall with ⟨m₀, hm₀_ne, hm₀_xy⟩
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hm₀_ne, Finset.mem_univ m₀⟩) ?_
      have hd0 : a0.val / 2 = j.val := by dsimp [a0]; omega
      unfold majoranaPauli
      have hne_v : m₀.val ≠ j.val := Fin.val_ne_of_ne hm₀_ne
      by_cases hlt : m₀.val < j.val
      · simp only [hd0, hlt, ↓reduceIte, pauli1Mat]
        generalize hxm : x m₀ = bx; generalize hym : y m₀ = by_
        rw [hxm, hym] at hm₀_xy
        fin_cases bx <;> fin_cases by_ <;> simp_all [Qubit.Z]
      · simp only [hd0, hlt, hne_v, ↓reduceIte, pauli1Mat, Matrix.one_apply, hm₀_xy]
  rw [hrest_val]
  by_cases h1 : x j = 0 ∧ y j = 1 <;> by_cases h2 : ∀ m : Fin n, m ≠ j → x m = y m
  · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1.1, h1.2, h2⟩, one_mul]
  · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun h => h2 h.2.2), mul_zero]
  · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right (fun h => h1 ⟨h.1, h.2.1⟩), zero_mul]
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (fun h => h1 ⟨h.1, h.2.1⟩), zero_mul]

/-- Exact entrywise action of `fermiCre n j`: creates mode `j` (`0 ↦ 1`) with JW parity sign. -/
lemma fermiCre_apply {n : ℕ} (j : Fin n) (x y : QubitVec n) :
    fermiCre n j x y =
      if x j = 1 ∧ y j = 0 ∧ (∀ m : Fin n, m ≠ j → x m = y m) then
        (jwParityReal j x : ℂ)
      else 0 := by
  unfold fermiCre
  rw [Matrix.conjTranspose_apply, fermiAnn_apply]
  by_cases h : x j = 1 ∧ y j = 0 ∧ (∀ m : Fin n, m ≠ j → x m = y m)
  · have h' : y j = 0 ∧ x j = 1 ∧ (∀ m : Fin n, m ≠ j → y m = x m) :=
      ⟨h.2.1, h.1, fun m hm => (h.2.2 m hm).symm⟩
    rw [ite_eq_left h', ite_eq_left h, Complex.star_def, Complex.conj_ofReal]
    congr 1
    exact jwParityReal_eq_of_agree_lt fun m hm => (h.2.2 m (fun heq => by subst heq; omega)).symm
  · have h' : ¬ (y j = 0 ∧ x j = 1 ∧ (∀ m : Fin n, m ≠ j → y m = x m)) := fun h' =>
      h ⟨h'.2.1, h'.1, fun m hm => (h'.2.2 m hm).symm⟩
    rw [ite_eq_right h', ite_eq_right h, star_zero]

/-- `Z_0` Pauli string on `n` qubits (acting as `Z` on mode `0` and `I` elsewhere). -/
def pauliZ0 (n : ℕ) : PauliString n :=
  fun i => if i.val = 0 then .Z else .I

/-- Objective Hamiltonian `H = λ_H Z_0` (`app_pool_lower.tex` L11). -/
def H_Z0 (n : ℕ) (lamH : ℝ) : HermitianMat (QubitVec n) ℂ :=
  lamH • pauliHerm (pauliZ0 n)

lemma pauliZ0_mat_apply {n : ℕ} (hn : 0 < n) (x y : QubitVec n) :
    pauliMat (pauliZ0 n) x y =
      if x = y then (if x ⟨0, hn⟩ = 0 then (1 : ℂ) else -1) else 0 := by
  rw [pauliMat_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [ite_eq_left rfl, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
    have hrest : ∏ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n),
        pauli1Mat (pauliZ0 n i) (x i) (x i) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hne : i.val ≠ 0 := fun h0 => (Finset.mem_erase.mp hi).1 (Fin.ext h0)
      simp [pauliZ0, hne, pauli1Mat]
    rw [hrest, mul_one]
    simp only [pauliZ0, ↓reduceIte, pauli1Mat]
    generalize x ⟨0, hn⟩ = b; fin_cases b <;> simp [Qubit.Z]
  · rw [ite_eq_right hxy]
    have hex : ∃ i : Fin n, x i ≠ y i := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    rcases hex with ⟨i, hi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    unfold pauliZ0
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceIte, pauli1Mat]
      generalize hxi : x i = bx; generalize hyi : y i = by_
      rw [hxi, hyi] at hi
      fin_cases bx <;> fin_cases by_ <;> simp_all [Qubit.Z]
    · simp [h0, pauli1Mat, hi]

lemma pauliZ0_mul_fermiAnn {n : ℕ} (hn : 0 < n) (j : Fin n) :
    pauliMat (pauliZ0 n) * fermiAnn n j =
      if j.val = 0 then fermiAnn n j else fermiAnn n j * pauliMat (pauliZ0 n) := by
  by_cases hj : j.val = 0
  · rw [ite_eq_left hj]
    have hj0 : j = ⟨0, hn⟩ := Fin.ext hj
    ext x y
    simp only [Matrix.mul_apply, pauliZ0_mat_apply hn]
    rw [Finset.sum_eq_single x]
    · simp only [↓reduceIte, fermiAnn_apply]
      by_cases hc : x j = 0 ∧ y j = 1 ∧ ∀ m : Fin n, m ≠ j → x m = y m
      · rw [ite_eq_left hc, ← hj0, hc.1]; simp
      · rw [ite_eq_right hc, mul_zero]
    · intro z _ hzx; simp [Ne.symm hzx]
    · simp
  · rw [ite_eq_right hj]
    ext x y
    simp only [Matrix.mul_apply, pauliZ0_mat_apply hn]
    rw [Finset.sum_eq_single x, Finset.sum_eq_single y]
    · simp only [↓reduceIte, fermiAnn_apply]
      by_cases hc : x j = 0 ∧ y j = 1 ∧ ∀ m : Fin n, m ≠ j → x m = y m
      · have hne0 : (⟨0, hn⟩ : Fin n) ≠ j := fun heq => hj (congrArg Fin.val heq).symm
        rw [ite_eq_left hc, hc.2.2 ⟨0, hn⟩ hne0]; ring1
      · rw [ite_eq_right hc, mul_zero, zero_mul]
    · intro z _ hzy; simp [hzy]
    · simp
    · intro z _ hzx; simp [Ne.symm hzx]
    · simp

lemma fermiAnn_mul_pauliZ0 {n : ℕ} (hn : 0 < n) (j : Fin n) (hj : j.val = 0) :
    fermiAnn n j * pauliMat (pauliZ0 n) = -fermiAnn n j := by
  have hj0 : j = ⟨0, hn⟩ := Fin.ext hj
  ext x y
  simp only [Matrix.mul_apply, pauliZ0_mat_apply hn, Matrix.neg_apply]
  rw [Finset.sum_eq_single y]
  · simp only [↓reduceIte, fermiAnn_apply]
    by_cases hc : x j = 0 ∧ y j = 1 ∧ ∀ m : Fin n, m ≠ j → x m = y m
    · rw [ite_eq_left hc, ← hj0, hc.2.1]; simp
    · rw [ite_eq_right hc, zero_mul, neg_zero]
  · intro z _ hzy; simp [hzy]
  · simp

lemma pauliZ0_comm_fermiCre {n : ℕ} (hn : 0 < n) (j : Fin n) (hj : j.val ≠ 0) :
    pauliMat (pauliZ0 n) * fermiCre n j = fermiCre n j * pauliMat (pauliZ0 n) := by
  have h := congrArg Matrix.conjTranspose (pauliZ0_mul_fermiAnn hn j)
  rw [ite_eq_right hj, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    (pauliMat_hermitian (pauliZ0 n)).eq] at h
  exact h.symm

/-- Full pool of individual occupied-to-virtual single and double excitations on `n` modes
    (occupied `< n / 2`, virtual `≥ n / 2`). -/
inductive PoolGate (n : ℕ) : Type
  | single (i p : Fin n) (hi : i.val < n / 2) (hp : n / 2 ≤ p.val) : PoolGate n
  | double (i j p q : Fin n) (hij : i.val < j.val) (hj : j.val < n / 2)
      (hp : n / 2 ≤ p.val) (hpq : p.val < q.val) : PoolGate n
  deriving DecidableEq

/-- Occupied-to-virtual double excitations emptying mode `0` (`app_pool_lower.tex` L24–28). -/
structure StarDouble (n : ℕ) : Type where
  i : Fin n
  p : Fin n
  q : Fin n
  hi_pos : 0 < i.val
  hi_occ : i.val < n / 2
  hp_virt : n / 2 ≤ p.val
  hpq : p.val < q.val
  deriving DecidableEq

lemma StarDouble.zero_lt {n : ℕ} (s : StarDouble n) : 0 < n := by
  have := s.hi_pos; have := s.i.isLt; omega

lemma StarDouble.zero_lt_half {n : ℕ} (s : StarDouble n) : 0 < n / 2 := by
  have := s.hi_pos; have := s.hi_occ; omega

lemma StarDouble.zero_lt_p {n : ℕ} (s : StarDouble n) : 0 < s.p.val := by
  have := s.zero_lt_half; have := s.hp_virt; omega

lemma StarDouble.zero_lt_q {n : ℕ} (s : StarDouble n) : 0 < s.q.val := by
  have := s.zero_lt_p; have := s.hpq; omega

lemma StarDouble.i_lt_p {n : ℕ} (s : StarDouble n) : s.i.val < s.p.val := by
  have := s.hi_occ; have := s.hp_virt; omega

lemma StarDouble.i_lt_q {n : ℕ} (s : StarDouble n) : s.i.val < s.q.val := by
  have := s.i_lt_p; have := s.hpq; omega

/-- View a mode-0 double as an element of the full excitation pool. -/
def StarDouble.toPoolGate {n : ℕ} (s : StarDouble n) : PoolGate n :=
  PoolGate.double ⟨0, s.zero_lt⟩ s.i s.p s.q s.hi_pos s.hi_occ s.hp_virt s.hpq

lemma StarDouble.toPoolGate_injective {n : ℕ} :
    Function.Injective (StarDouble.toPoolGate (n := n)) := by
  intro a b h
  cases a; cases b
  simp only [StarDouble.toPoolGate, PoolGate.double.injEq] at h
  rcases h with ⟨_, hi, hp, hq⟩
  subst hi; subst hp; subst hq; rfl

/-- Explicit `Fintype` instance on `PoolGate n` via embedding into sums of `Fin n` tuples. -/
instance (n : ℕ) : Fintype (PoolGate n) := by
  let S1 := { x : Fin n × Fin n // x.1.val < n / 2 ∧ n / 2 ≤ x.2.val }
  let S2 := { x : (Fin n × Fin n) × (Fin n × Fin n) //
    x.1.1.val < x.1.2.val ∧ x.1.2.val < n / 2 ∧ n / 2 ≤ x.2.1.val ∧ x.2.1.val < x.2.2.val }
  let e : PoolGate n ≃ S1 ⊕ S2 :=
    { toFun := fun g => match g with
        | .single i p hi hp => Sum.inl ⟨(i, p), hi, hp⟩
        | .double i j p q hij hj hp hpq => Sum.inr ⟨((i, j), (p, q)), hij, hj, hp, hpq⟩
      invFun := fun s => match s with
        | Sum.inl ⟨(i, p), hi, hp⟩ => .single i p hi hp
        | Sum.inr ⟨((i, j), (p, q)), hij, hj, hp, hpq⟩ => .double i j p q hij hj hp hpq
      left_inv := fun g => by cases g <;> rfl
      right_inv := fun s => by rcases s with ⟨⟨i, p⟩, _, _⟩ | ⟨⟨⟨i, j⟩, ⟨p, q⟩⟩, _, _, _, _⟩ <;> rfl }
  exact Fintype.ofEquiv (S1 ⊕ S2) e.symm

instance (n : ℕ) : Fintype (StarDouble n) := by
  let S := { x : Fin n × Fin n × Fin n //
    0 < x.1.val ∧ x.1.val < n / 2 ∧ n / 2 ≤ x.2.1.val ∧ x.2.1.val < x.2.2.val }
  let e : StarDouble n ≃ S :=
    { toFun := fun s => ⟨(s.i, s.p, s.q), s.hi_pos, s.hi_occ, s.hp_virt, s.hpq⟩
      invFun := fun x => ⟨x.1.1, x.1.2.1, x.1.2.2, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2⟩
      left_inv := fun s => by cases s; rfl
      right_inv := fun x => by rcases x with ⟨⟨i, p, q⟩, _, _, _, _⟩; rfl }
  exact Fintype.ofEquiv S e.symm

lemma card_poolGate_le (n : ℕ) : Fintype.card (PoolGate n) ≤ n ^ 4 + n ^ 2 := by
  let S1 := { x : Fin n × Fin n // x.1.val < n / 2 ∧ n / 2 ≤ x.2.val }
  let S2 := { x : (Fin n × Fin n) × (Fin n × Fin n) //
    x.1.1.val < x.1.2.val ∧ x.1.2.val < n / 2 ∧ n / 2 ≤ x.2.1.val ∧ x.2.1.val < x.2.2.val }
  let e : PoolGate n ≃ S1 ⊕ S2 :=
    { toFun := fun g => match g with
        | .single i p hi hp => Sum.inl ⟨(i, p), hi, hp⟩
        | .double i j p q hij hj hp hpq => Sum.inr ⟨((i, j), (p, q)), hij, hj, hp, hpq⟩
      invFun := fun s => match s with
        | Sum.inl ⟨(i, p), hi, hp⟩ => .single i p hi hp
        | Sum.inr ⟨((i, j), (p, q)), hij, hj, hp, hpq⟩ => .double i j p q hij hj hp hpq
      left_inv := fun g => by cases g <;> rfl
      right_inv := fun s => by rcases s with ⟨⟨i, p⟩, _, _⟩ | ⟨⟨⟨i, j⟩, ⟨p, q⟩⟩, _, _, _, _⟩ <;> rfl }
  rw [Fintype.card_congr e, Fintype.card_sum]
  have h1 : Fintype.card S1 ≤ n ^ 2 := by
    calc Fintype.card S1 ≤ Fintype.card (Fin n × Fin n) := Fintype.card_subtype_le _
      _ = n ^ 2 := by simp [sq]
  have h2 : Fintype.card S2 ≤ n ^ 4 := by
    calc Fintype.card S2 ≤ Fintype.card ((Fin n × Fin n) × (Fin n × Fin n)) :=
          Fintype.card_subtype_le _
      _ = n ^ 4 := by simp [pow_succ]; ring1
  omega

/-- Exact count `r = (n/2 - 1) * C(n/2, 2)` of mode-0 doubles for even `n`. -/
theorem card_starDouble {n : ℕ} (heven : Even n) :
    Fintype.card (StarDouble n) = (n / 2 - 1) * Nat.choose (n / 2) 2 := by
  rcases heven with ⟨m, rfl⟩
  have hhalf : (m + m) / 2 = m := by omega
  rw [hhalf]
  let I := { i : Fin (m + m) // 0 < i.val ∧ i.val < m }
  let PQ := { s : Finset (Fin m) // s ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin m)) }
  let e : StarDouble (m + m) ≃ I × PQ :=
    { toFun := fun s =>
        let p' : Fin m := ⟨s.p.val - m, by omega⟩
        let q' : Fin m := ⟨s.q.val - m, by omega⟩
        (⟨s.i, s.hi_pos, by have := s.hi_occ; omega⟩,
         ⟨({p', q'} : Finset (Fin m)),
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
            rw [Finset.card_pair]
            intro heq
            have hv := congrArg Fin.val heq
            dsimp [p', q'] at hv
            have hpv := s.hp_virt
            have hpq := s.hpq
            omega⟩⟩)
      invFun := fun ⟨i, pq⟩ =>
        let hcard : pq.1.card = 2 := (Finset.mem_powersetCard.mp pq.2).2
        let hne : pq.1.Nonempty := Finset.card_pos.mp (by omega)
        let p0 : Fin m := pq.1.min' hne
        let q0 : Fin m := pq.1.max' hne
        have hpq0 : p0.val < q0.val := by
          by_contra hge
          have hle : p0 ≤ q0 := Finset.min'_le _ _ (Finset.max'_mem _ hne)
          have heq : p0 = q0 := le_antisymm hle (by exact not_lt.mp hge)
          have hsub : pq.1 ⊆ {p0} := by
            intro x hx
            rw [Finset.mem_singleton]
            exact le_antisymm (heq ▸ Finset.le_max' _ _ hx) (Finset.min'_le _ _ hx)
          have hc := Finset.card_le_card hsub
          simp only [Finset.card_singleton] at hc
          omega
        ⟨i.1, ⟨m + p0.val, by omega⟩, ⟨m + q0.val, by omega⟩,
          i.2.1, by have := i.2.2; omega, by dsimp; omega, by dsimp; omega⟩
      left_inv := fun s => by
        cases s with | mk i p q hi_pos hi_occ hp_virt hpq =>
        dsimp only
        have hp_lt : p.val - m < q.val - m := by omega
        let a : Fin m := ⟨p.val - m, by omega⟩
        let b : Fin m := ⟨q.val - m, by omega⟩
        have hab : a < b := hp_lt
        have hmin : ({a, b} : Finset (Fin m)).min' (by simp) = a := by
          apply le_antisymm
          · exact Finset.min'_le _ _ (by simp)
          · apply Finset.le_min'; intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact le_rfl
            · exact hab.le
        have hmax : ({a, b} : Finset (Fin m)).max' (by simp) = b := by
          apply le_antisymm
          · apply Finset.max'_le; intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hab.le
            · exact le_rfl
          · exact Finset.le_max' _ _ (by simp)
        congr 1
        · apply Fin.ext; dsimp only; rw [hmin]; dsimp [a]; omega
        · apply Fin.ext; dsimp only; rw [hmax]; dsimp [b]; omega
      right_inv := fun ⟨i, pq⟩ => by
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          dsimp only
          have hcard : pq.1.card = 2 := (Finset.mem_powersetCard.mp pq.2).2
          have hne : pq.1.Nonempty := Finset.card_pos.mp (by omega)
          have hp_lt_q : (pq.1.min' hne) < (pq.1.max' hne) := by
            by_contra hge
            have hle := Finset.min'_le _ _ (Finset.max'_mem _ hne)
            have heq : pq.1.min' hne = pq.1.max' hne := le_antisymm hle (not_lt.mp hge)
            have hsub : pq.1 ⊆ {pq.1.min' hne} := fun x hx =>
              Finset.mem_singleton.mpr (le_antisymm (heq ▸ Finset.le_max' _ _ hx) (Finset.min'_le _ _ hx))
            have := Finset.card_le_card hsub; simp at this; omega
          have hpair_eq : ({⟨m + (pq.1.min' hne).val - m, by omega⟩,
              ⟨m + (pq.1.max' hne).val - m, by omega⟩} : Finset (Fin m)) =
              {pq.1.min' hne, pq.1.max' hne} := by
            ext x; simp [Fin.ext_iff]
          rw [hpair_eq]
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Finset.min'_mem _ hne
            · exact Finset.max'_mem _ hne
          · rw [Finset.card_pair hp_lt_q.ne, hcard] }
  rw [Fintype.card_congr e, Fintype.card_prod]
  have hI : Fintype.card I = m - 1 := by
    have heI : I ≃ Fin (m - 1) :=
      { toFun := fun i => ⟨i.1.val - 1, by have := i.2.1; have := i.2.2; omega⟩
        invFun := fun k => ⟨⟨k.val + 1, by omega⟩, by dsimp; omega, by dsimp; omega⟩
        left_inv := fun i => by apply Subtype.ext; apply Fin.ext; dsimp; have := i.2.1; omega
        right_inv := fun k => by apply Fin.ext; dsimp }
    rw [Fintype.card_congr heI, Fintype.card_fin]
  have hPQ : Fintype.card PQ = Nat.choose m 2 := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hI, hPQ]

lemma card_starDouble_bounds {n : ℕ} (heven : Even n) (hn : 8 ≤ n) :
    2 ≤ Fintype.card (StarDouble n) ∧
    (n : ℝ) ^ 3 / 64 ≤ (Fintype.card (StarDouble n) : ℝ) ∧
    (Fintype.card (StarDouble n) : ℝ) ≤ (n : ℝ) ^ 3 / 16 := by
  rw [card_starDouble heven]
  rcases heven with ⟨m, rfl⟩
  have hm : 4 ≤ m := by omega
  have hhalf : (m + m) / 2 = m := by omega
  rw [hhalf, Nat.choose_two_right]
  have hdiv : (m - 1) * (m * (m - 1) / 2) * 2 = (m - 1) * (m * (m - 1)) := by
    have hev : Even (m * (m - 1)) := by
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k - 1), by ring1⟩
      · refine ⟨(2 * k + 1) * k, ?_⟩
        have hsub : 2 * k + 1 - 1 = 2 * k := by omega
        rw [hsub]; ring1
    rcases hev with ⟨t, ht⟩
    have hq : m * (m - 1) / 2 = t := by omega
    rw [hq, ht]; ring1
  have hge2 : 2 ≤ (m - 1) * (m * (m - 1) / 2) := by
    have h1 : 3 ≤ m - 1 := by omega
    have h2 : 6 ≤ m * (m - 1) / 2 := by
      have : 12 ≤ m * (m - 1) := by nlinarith
      omega
    nlinarith
  have hsub1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hcast : ((m : ℝ) - 1) * ((m * (m - 1) / 2 : ℕ) : ℝ) * 2 =
      ((m : ℝ) - 1) * ((m : ℝ) * ((m : ℝ) - 1)) := by
    have hc : (((m - 1) * (m * (m - 1) / 2) * 2 : ℕ) : ℝ) =
        (((m - 1) * (m * (m - 1)) : ℕ) : ℝ) := by exact_mod_cast hdiv
    push_cast at hc
    rwa [hsub1] at hc
  have hmr : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpoly : (m : ℝ) * ((m : ℝ) - 1) ^ 2 - 2 * ((m : ℝ) + m) ^ 3 / 64 =
      (m : ℝ) * (3 * (m : ℝ) - 2) * ((m : ℝ) - 2) / 4 := by ring1
  have hpoly_nn : 0 ≤ (m : ℝ) * (3 * (m : ℝ) - 2) * ((m : ℝ) - 2) / 4 := by
    have h1 : (0 : ℝ) ≤ (m : ℝ) := by linarith
    have h2 : (0 : ℝ) ≤ 3 * (m : ℝ) - 2 := by linarith
    have h3 : (0 : ℝ) ≤ (m : ℝ) - 2 := by linarith
    positivity
  have hpoly2 : 2 * ((m : ℝ) + m) ^ 3 / 16 - (m : ℝ) * ((m : ℝ) - 1) ^ 2 =
      (m : ℝ) * (2 * (m : ℝ) - 1) := by ring1
  have hpoly2_nn : 0 ≤ (m : ℝ) * (2 * (m : ℝ) - 1) := by
    have h1 : (0 : ℝ) ≤ (m : ℝ) := by linarith
    have h2 : (0 : ℝ) ≤ 2 * (m : ℝ) - 1 := by linarith
    positivity
  refine ⟨hge2, ?_, ?_⟩
  · push_cast; rw [hsub1]; nlinarith [hcast, hpoly, hpoly_nn]
  · push_cast; rw [hsub1]; nlinarith [hcast, hpoly2, hpoly2_nn]

lemma sqrt_div_48_ge_two {L : ℝ} (hL : 192 ≤ L) : 2 ≤ Real.sqrt (L / 48) := by
  have h4 : (4 : ℝ) ≤ L / 48 := by linarith
  calc (2 : ℝ) = Real.sqrt 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ Real.sqrt (L / 48) := Real.sqrt_le_sqrt h4

/-- Excitation operator `F_g` for each gate `g` in the full pool (`app_pool_lower.tex` L25–28). -/
def poolF (n : ℕ) : PoolGate n → Matrix (QubitVec n) (QubitVec n) ℂ
  | .single i p _ _ => fermiCre n p * fermiAnn n i
  | .double i j p q _ _ _ _ => fermiCre n p * fermiCre n q * fermiAnn n j * fermiAnn n i

/-- Anti-Hermitian excitation generator `F_g - F_g†`. -/
def poolGen (n : ℕ) (g : PoolGate n) : Matrix (QubitVec n) (QubitVec n) ℂ :=
  poolF n g - (poolF n g)ᴴ

/-- Commutator gradient observable `[H_Z0, F_g - F_g†]` on `QubitVec n`. -/
def poolGradOp (n : ℕ) (lamH : ℝ) (g : PoolGate n) : HermitianMat (QubitVec n) ℂ :=
  mkHerm ((H_Z0 n lamH).mat * poolGen n g - poolGen n g * (H_Z0 n lamH).mat) (by
    have hG : (poolGen n g)ᴴ = -poolGen n g := by
      unfold poolGen; simp [Matrix.conjTranspose_sub]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      (H_Z0 n lamH).H.eq, hG, Matrix.neg_mul, Matrix.mul_neg, sub_neg_eq_add, neg_add_eq_sub])

/-- Derivative `⟨[H_Z0, F_g - F_g†]⟩_ρ` of a pool gate on an `n`-qubit state `ρ`. -/
def poolDeriv (n : ℕ) (lamH : ℝ) (g : PoolGate n) (ρ : MState (QubitVec n)) : ℝ :=
  ρ.exp_val (poolGradOp n lamH g)

/-- Exact commutator formula `[H_Z0, F_g - F_g†]`:
    equals `2 λ_H (F_g + F_g†)` if `g` empties mode `0`, and `0` otherwise (`app_pool_lower.tex` L27, 38). -/
lemma poolGradOp_eq {n : ℕ} (hn : 0 < n) (lamH : ℝ) (g : PoolGate n) :
    (poolGradOp n lamH g).mat =
      match g with
      | .single i _ _ _ =>
          if i.val = 0 then ((2 * lamH : ℝ) : ℂ) • (poolF n g + (poolF n g)ᴴ) else 0
      | .double i _ _ _ _ _ _ _ =>
          if i.val = 0 then ((2 * lamH : ℝ) : ℂ) • (poolF n g + (poolF n g)ᴴ) else 0 := by
  have hH : (H_Z0 n lamH).mat = ((lamH : ℝ) : ℂ) • pauliMat (pauliZ0 n) := by
    unfold H_Z0
    rw [HermitianMat.mat_smul, pauliHerm_mat]
    ext x y
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  have hcomm_F : ∀ (F : Matrix (QubitVec n) (QubitVec n) ℂ),
      (pauliMat (pauliZ0 n) * F = F ∧ F * pauliMat (pauliZ0 n) = -F) →
      (H_Z0 n lamH).mat * (F - Fᴴ) - (F - Fᴴ) * (H_Z0 n lamH).mat =
        ((2 * lamH : ℝ) : ℂ) • (F + Fᴴ) := by
    intro F ⟨hL, hR⟩
    have hL' : pauliMat (pauliZ0 n) * Fᴴ = -Fᴴ := by
      have h := congrArg Matrix.conjTranspose hR
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_neg, (pauliMat_hermitian (pauliZ0 n)).eq] at h
      exact h
    have hR' : Fᴴ * pauliMat (pauliZ0 n) = Fᴴ := by
      have h := congrArg Matrix.conjTranspose hL
      rw [Matrix.conjTranspose_mul, (pauliMat_hermitian (pauliZ0 n)).eq] at h
      exact h
    rw [hH, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sub, Matrix.sub_mul,
      hL, hL', hR, hR']
    ext x y
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
      smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring1
  have hzero_F : ∀ (F : Matrix (QubitVec n) (QubitVec n) ℂ),
      pauliMat (pauliZ0 n) * F = F * pauliMat (pauliZ0 n) →
      (H_Z0 n lamH).mat * (F - Fᴴ) - (F - Fᴴ) * (H_Z0 n lamH).mat = 0 := by
    intro F hC
    have hC' : pauliMat (pauliZ0 n) * Fᴴ = Fᴴ * pauliMat (pauliZ0 n) := by
      have h := congrArg Matrix.conjTranspose hC
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (pauliMat_hermitian (pauliZ0 n)).eq] at h
      exact h.symm
    rw [hH, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sub, Matrix.sub_mul, hC, hC', sub_self]
  change (H_Z0 n lamH).mat * (poolF n g - (poolF n g)ᴴ) -
      (poolF n g - (poolF n g)ᴴ) * (H_Z0 n lamH).mat = _
  cases g with
  | single i p hi hp =>
      dsimp only
      have hp0 : p.val ≠ 0 := by omega
      have hcp := pauliZ0_comm_fermiCre hn p hp0
      by_cases hi0 : i.val = 0
      · rw [ite_eq_left hi0]
        apply hcomm_F
        constructor
        · dsimp only [poolF]
          have hia := pauliZ0_mul_fermiAnn hn i; rw [ite_eq_left hi0] at hia
          rw [← Matrix.mul_assoc, hcp, Matrix.mul_assoc, hia]
        · dsimp only [poolF]
          rw [Matrix.mul_assoc, fermiAnn_mul_pauliZ0 hn i hi0, Matrix.mul_neg]
      · rw [ite_eq_right hi0]
        apply hzero_F
        dsimp only [poolF]
        have hia := pauliZ0_mul_fermiAnn hn i; rw [ite_eq_right hi0] at hia
        rw [← Matrix.mul_assoc, hcp, Matrix.mul_assoc, hia, ← Matrix.mul_assoc]
  | double i j p q hij hj hp hpq =>
      dsimp only
      have hj0 : j.val ≠ 0 := by omega
      have hp0 : p.val ≠ 0 := by omega
      have hq0 : q.val ≠ 0 := by omega
      have hcp := pauliZ0_comm_fermiCre hn p hp0
      have hcq := pauliZ0_comm_fermiCre hn q hq0
      have hcj : pauliMat (pauliZ0 n) * fermiAnn n j = fermiAnn n j * pauliMat (pauliZ0 n) := by
        have := pauliZ0_mul_fermiAnn hn j; rwa [ite_eq_right hj0] at this
      by_cases hi0 : i.val = 0
      · rw [ite_eq_left hi0]
        apply hcomm_F
        constructor
        · have hia := pauliZ0_mul_fermiAnn hn i; rw [ite_eq_left hi0] at hia
          dsimp only [poolF]
          calc pauliMat (pauliZ0 n) * (fermiCre n p * fermiCre n q * fermiAnn n j * fermiAnn n i)
              = (pauliMat (pauliZ0 n) * fermiCre n p) * fermiCre n q * fermiAnn n j * fermiAnn n i := by
                simp [Matrix.mul_assoc]
            _ = fermiCre n p * (pauliMat (pauliZ0 n) * fermiCre n q) * fermiAnn n j * fermiAnn n i := by
                rw [hcp]; simp [Matrix.mul_assoc]
            _ = fermiCre n p * fermiCre n q * (pauliMat (pauliZ0 n) * fermiAnn n j) * fermiAnn n i := by
                rw [hcq]; simp [Matrix.mul_assoc]
            _ = fermiCre n p * fermiCre n q * fermiAnn n j * (pauliMat (pauliZ0 n) * fermiAnn n i) := by
                rw [hcj]; simp [Matrix.mul_assoc]
            _ = fermiCre n p * fermiCre n q * fermiAnn n j * fermiAnn n i := by rw [hia]
        · dsimp only [poolF]
          rw [Matrix.mul_assoc, fermiAnn_mul_pauliZ0 hn i hi0, Matrix.mul_neg]
      · rw [ite_eq_right hi0]
        apply hzero_F
        have hia : pauliMat (pauliZ0 n) * fermiAnn n i = fermiAnn n i * pauliMat (pauliZ0 n) := by
          have := pauliZ0_mul_fermiAnn hn i; rwa [ite_eq_right hi0] at this
        dsimp only [poolF]
        calc pauliMat (pauliZ0 n) * (fermiCre n p * fermiCre n q * fermiAnn n j * fermiAnn n i)
            = (pauliMat (pauliZ0 n) * fermiCre n p) * fermiCre n q * fermiAnn n j * fermiAnn n i := by
              simp [Matrix.mul_assoc]
          _ = fermiCre n p * (pauliMat (pauliZ0 n) * fermiCre n q) * fermiAnn n j * fermiAnn n i := by
              rw [hcp]; simp [Matrix.mul_assoc]
          _ = fermiCre n p * fermiCre n q * (pauliMat (pauliZ0 n) * fermiAnn n j) * fermiAnn n i := by
              rw [hcq]; simp [Matrix.mul_assoc]
          _ = fermiCre n p * fermiCre n q * fermiAnn n j * (pauliMat (pauliZ0 n) * fermiAnn n i) := by
              rw [hcj]; simp [Matrix.mul_assoc]
          _ = fermiCre n p * fermiCre n q * fermiAnn n j * fermiAnn n i * pauliMat (pauliZ0 n) := by
              rw [hia]; simp [Matrix.mul_assoc]

/-! ### Exact Signed-Matching Structure of `G_j = F_j + F_j†` on `HalfFilled n` -/

/-- Flip four distinct modes `0, i, p, q` in a bitstring `x : QubitVec n`. -/
def flip4 {n : ℕ} (s : StarDouble n) (x : QubitVec n) : QubitVec n :=
  fun m =>
    if m.val = 0 ∨ m = s.i ∨ m = s.p ∨ m = s.q then x m + 1 else x m

lemma flip4_invol {n : ℕ} (s : StarDouble n) (x : QubitVec n) :
    flip4 s (flip4 s x) = x := by
  funext m
  unfold flip4
  split_ifs
  · generalize x m = b; fin_cases b <;> decide
  · rfl

lemma flip4_ne {n : ℕ} (s : StarDouble n) (x : QubitVec n) :
    flip4 s x ≠ x := by
  intro h
  have h0 := congrFun h ⟨0, by have := s.hi_pos; omega⟩
  unfold flip4 at h0
  simp only [true_or, ↓reduceIte] at h0
  generalize hx0 : x ⟨0, by have := s.hi_pos; omega⟩ = b
  rw [hx0] at h0
  fin_cases b <;> exact absurd h0 (by decide)

/-- Predicate that `x` is the source (`1,1,0,0`) of the directed edge of `StarDouble n`. -/
def isEdgeSrc {n : ℕ} (s : StarDouble n) (x : QubitVec n) : Prop :=
  x ⟨0, by have := s.hi_pos; omega⟩ = 1 ∧ x s.i = 1 ∧ x s.p = 0 ∧ x s.q = 0

/-- Predicate that `x` is the target (`0,0,1,1`) of the directed edge of `StarDouble n`. -/
def isEdgeTgt {n : ℕ} (s : StarDouble n) (x : QubitVec n) : Prop :=
  x ⟨0, by have := s.hi_pos; omega⟩ = 0 ∧ x s.i = 0 ∧ x s.p = 1 ∧ x s.q = 1

instance {n : ℕ} (s : StarDouble n) (x : QubitVec n) : Decidable (isEdgeSrc s x) := by
  unfold isEdgeSrc; infer_instance

instance {n : ℕ} (s : StarDouble n) (x : QubitVec n) : Decidable (isEdgeTgt s x) := by
  unfold isEdgeTgt; infer_instance

lemma isEdgeSrc_flip4 {n : ℕ} (s : StarDouble n) (x : QubitVec n) :
    isEdgeSrc s (flip4 s x) ↔ isEdgeTgt s x := by
  have hi0 : s.i.val ≠ 0 := s.hi_pos.ne'
  have hp0 : s.p.val ≠ 0 := by have := s.hi_pos; have := s.hi_occ; have := s.hp_virt; omega
  have hq0 : s.q.val ≠ 0 := by have := s.hi_pos; have := s.hi_occ; have := s.hp_virt; have := s.hpq; omega
  have h10 : (0 : Qubit) + 1 = 1 := by decide
  have h11 : (1 : Qubit) + 1 = 0 := by decide
  unfold isEdgeSrc isEdgeTgt flip4
  simp only [true_or, or_true, ↓reduceIte]
  constructor
  · rintro ⟨h0, hi, hp, hq⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · generalize h : x ⟨0, _⟩ = b at h0 ⊢; fin_cases b <;> simp_all
    · generalize h : x s.i = b at hi ⊢; fin_cases b <;> simp_all
    · generalize h : x s.p = b at hp ⊢; fin_cases b <;> simp_all
    · generalize h : x s.q = b at hq ⊢; fin_cases b <;> simp_all
  · rintro ⟨h0, hi, hp, hq⟩
    simp [h0, hi, hp, hq, h10, h11]

lemma isEdgeTgt_flip4 {n : ℕ} (s : StarDouble n) (x : QubitVec n) :
    isEdgeTgt s (flip4 s x) ↔ isEdgeSrc s x := by
  rw [← isEdgeSrc_flip4 s (flip4 s x), flip4_invol]

/-- `flip4` preserves particle count on active edge endpoints (`isEdgeSrc ∨ isEdgeTgt`). -/
lemma occCount_flip4 {n : ℕ} (s : StarDouble n) (x : QubitVec n)
    (hact : isEdgeSrc s x ∨ isEdgeTgt s x) :
    occCount (flip4 s x) = occCount x := by
  let m0 : Fin n := ⟨0, s.zero_lt⟩
  let S4 : Finset (Fin n) := {m0, s.i, s.p, s.q}
  have hne0i : m0 ≠ s.i := fun h => s.hi_pos.ne' (congrArg Fin.val h).symm
  have hne0p : m0 ≠ s.p := fun h => s.zero_lt_p.ne' (congrArg Fin.val h).symm
  have hne0q : m0 ≠ s.q := fun h => s.zero_lt_q.ne' (congrArg Fin.val h).symm
  have hneip : s.i ≠ s.p := fun h => s.i_lt_p.ne (congrArg Fin.val h)
  have hneiq : s.i ≠ s.q := fun h => s.i_lt_q.ne (congrArg Fin.val h)
  have hnepq : s.p ≠ s.q := fun h => s.hpq.ne (congrArg Fin.val h)
  unfold occCount
  have hsplit : ∀ y : QubitVec n,
      (Finset.univ.filter fun m : Fin n => y m = 1).card =
        (S4.filter fun m => y m = 1).card + ((Finset.univ \ S4).filter fun m => y m = 1).card := by
    intro y
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_sdiff]; tauto
    · rw [Finset.disjoint_left]; intro m h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
  rw [hsplit (flip4 s x), hsplit x]
  have hout : ((Finset.univ \ S4).filter fun m => flip4 s x m = 1) =
      ((Finset.univ \ S4).filter fun m => x m = 1) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨hm, hy⟩ <;> refine ⟨hm, ?_⟩
    · have hnot : ¬ (m.val = 0 ∨ m = s.i ∨ m = s.p ∨ m = s.q) := by
        intro hor; apply hm; simp only [S4, Finset.mem_insert, Finset.mem_singleton]
        rcases hor with h0 | h1 | h2 | h3
        · exact Or.inl (Fin.ext h0)
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (Or.inl h2))
        · exact Or.inr (Or.inr (Or.inr h3))
      simpa [flip4, hnot] using hy
    · have hnot : ¬ (m.val = 0 ∨ m = s.i ∨ m = s.p ∨ m = s.q) := by
        intro hor; apply hm; simp only [S4, Finset.mem_insert, Finset.mem_singleton]
        rcases hor with h0 | h1 | h2 | h3
        · exact Or.inl (Fin.ext h0)
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (Or.inl h2))
        · exact Or.inr (Or.inr (Or.inr h3))
      simpa [flip4, hnot] using hy
  rw [hout]
  congr 1
  have hcard_src : ∀ y : QubitVec n, isEdgeSrc s y → (S4.filter fun m => y m = 1).card = 2 := by
    intro y hy
    have heq : (S4.filter fun m => y m = 1) = {m0, s.i} := by
      ext m; simp only [S4, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hm⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hm (by rw [hy.2.2.1]; decide)
        · exact absurd hm (by rw [hy.2.2.2]; decide)
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, hy.1⟩
        · exact ⟨Or.inr (Or.inl rfl), hy.2.1⟩
    rw [heq, Finset.card_pair hne0i]
  have hcard_tgt : ∀ y : QubitVec n, isEdgeTgt s y → (S4.filter fun m => y m = 1).card = 2 := by
    intro y hy
    have heq : (S4.filter fun m => y m = 1) = {s.p, s.q} := by
      ext m; simp only [S4, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hm⟩
        · exact absurd hm (by rw [hy.1]; decide)
        · exact absurd hm (by rw [hy.2.1]; decide)
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hy.2.2.1⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hy.2.2.2⟩
    rw [heq, Finset.card_pair hnepq]
  rcases hact with hsrc | htgt
  · rw [hcard_src x hsrc, hcard_tgt (flip4 s x) ((isEdgeTgt_flip4 s x).mpr hsrc)]
  · rw [hcard_tgt x htgt, hcard_src (flip4 s x) ((isEdgeSrc_flip4 s x).mpr htgt)]

/-- Flipping the 4 modes of a mode-0 double inside `HalfFilled n` (on active endpoints). -/
def flip4HF {n : ℕ} (s : StarDouble n) (x : HalfFilled n)
    (hact : isEdgeSrc s x.1 ∨ isEdgeTgt s x.1) : HalfFilled n :=
  ⟨flip4 s x.1, (occCount_flip4 s x.1 hact).trans x.2⟩

/-- Explicit real sign `±1` of the double excitation `F_s = a_p† a_q† a_i a_0` on target `x`
    (with source `y = flip4 s x`): product of the four JW parities in order `0 < i < p < q`.
    Modes strictly between `0` and `i` or strictly between `p` and `q` determine the sign. -/
def doubleEdgeSign {n : ℕ} (s : StarDouble n) (x : QubitVec n) : ℝ :=
  ∏ m ∈ Finset.univ.filter (fun m : Fin n =>
      (0 < m.val ∧ m.val < s.i.val) ∨ (s.p.val < m.val ∧ m.val < s.q.val)),
    if x m = 0 then (1 : ℝ) else -1

lemma doubleEdgeSign_sq {n : ℕ} (s : StarDouble n) (x : QubitVec n) :
    (doubleEdgeSign s x) ^ 2 = 1 := by
  unfold doubleEdgeSign
  rw [← Finset.prod_pow]
  refine Finset.prod_eq_one fun m _ => by split_ifs <;> norm_num

lemma doubleEdgeSign_flip4 {n : ℕ} (s : StarDouble n) (x : QubitVec n) :
    doubleEdgeSign s (flip4 s x) = doubleEdgeSign s x := by
  unfold doubleEdgeSign
  refine Finset.prod_congr rfl fun m hm => ?_
  have hmem := (Finset.mem_filter.mp hm).2
  have hnot : ¬ (m.val = 0 ∨ m = s.i ∨ m = s.p ∨ m = s.q) := by
    rintro (h0 | rfl | rfl | rfl) <;> rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      have := s.hi_pos <;> have := s.hi_occ <;> have := s.hp_virt <;> have := s.hpq <;> omega
  simp [flip4, hnot]

/-- Exact entrywise formula for `poolF n s.toPoolGate = a_p† a_q† a_i a_0`! -/
lemma poolF_starDouble_apply {n : ℕ} (s : StarDouble n) (x y : QubitVec n) :
    poolF n s.toPoolGate x y =
      if isEdgeTgt s x ∧ y = flip4 s x then (doubleEdgeSign s x : ℂ) else 0 := by
  let m0 : Fin n := ⟨0, s.zero_lt⟩
  have h0i : m0.val < s.i.val := s.hi_pos
  have hip : s.i.val < s.p.val := s.i_lt_p
  have hpq : s.p.val < s.q.val := s.hpq
  -- Helper: set a single bit in a `QubitVec n`
  let setBit : Fin n → Qubit → QubitVec n → QubitVec n := fun k b v m => if m = k then b else v m
  unfold poolF StarDouble.toPoolGate
  dsimp only
  have hmul : (fermiCre n s.p * fermiCre n s.q * fermiAnn n s.i * fermiAnn n m0) x y =
      ∑ u₁ : QubitVec n, ∑ u₂ : QubitVec n, ∑ u₃ : QubitVec n,
        fermiCre n s.p x u₁ * fermiCre n s.q u₁ u₂ * fermiAnn n s.i u₂ u₃ * fermiAnn n m0 u₃ y := by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    conv_lhs => arg 2; ext u₃; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u₁ _ => ?_
    rw [Finset.sum_comm]
  rw [hmul]
  let u1 := setBit s.p 0 x
  let u2 := setBit s.q 0 u1
  let u3 := setBit s.i 1 u2
  have hu1_uniq : ∀ u : QubitVec n,
      (x s.p = 1 ∧ u s.p = 0 ∧ ∀ m, m ≠ s.p → x m = u m) ↔ (x s.p = 1 ∧ u = u1) := by
    intro u; constructor
    · rintro ⟨hx, hu, hrest⟩; refine ⟨hx, funext fun m => ?_⟩
      by_cases hm : m = s.p
      · subst hm; simp [u1, setBit, hu]
      · simp [u1, setBit, hm, (hrest m hm).symm]
    · rintro ⟨hx, rfl⟩; refine ⟨hx, by simp [u1, setBit], fun m hm => by simp [u1, setBit, hm]⟩
  have hu2_uniq : ∀ u : QubitVec n,
      (u1 s.q = 1 ∧ u s.q = 0 ∧ ∀ m, m ≠ s.q → u1 m = u m) ↔ (u1 s.q = 1 ∧ u = u2) := by
    intro u; constructor
    · rintro ⟨hx, hu, hrest⟩; refine ⟨hx, funext fun m => ?_⟩
      by_cases hm : m = s.q
      · subst hm; simp [u2, setBit, hu]
      · simp [u2, setBit, hm, (hrest m hm).symm]
    · rintro ⟨hx, rfl⟩; refine ⟨hx, by simp [u2, setBit], fun m hm => by simp [u2, setBit, hm]⟩
  have hu3_uniq : ∀ u : QubitVec n,
      (u2 s.i = 0 ∧ u s.i = 1 ∧ ∀ m, m ≠ s.i → u2 m = u m) ↔ (u2 s.i = 0 ∧ u = u3) := by
    intro u; constructor
    · rintro ⟨hx, hu, hrest⟩; refine ⟨hx, funext fun m => ?_⟩
      by_cases hm : m = s.i
      · subst hm; simp [u3, setBit, hu]
      · simp [u3, setBit, hm, (hrest m hm).symm]
    · rintro ⟨hx, rfl⟩; refine ⟨hx, by simp [u3, setBit], fun m hm => by simp [u3, setBit, hm]⟩
  rw [Finset.sum_eq_single u1]
  · rw [Finset.sum_eq_single u2]
    · rw [Finset.sum_eq_single u3]
      · simp only [fermiCre_apply, fermiAnn_apply, hu1_uniq, hu2_uniq, hu3_uniq, and_true]
        have hne_qp : s.q ≠ s.p := fun h => s.hpq.ne' (congrArg Fin.val h)
        have hne_iq : s.i ≠ s.q := fun h => s.i_lt_q.ne (congrArg Fin.val h)
        have hne_ip : s.i ≠ s.p := fun h => s.i_lt_p.ne (congrArg Fin.val h)
        have hne_0i : m0 ≠ s.i := fun h => s.hi_pos.ne' (congrArg Fin.val h).symm
        have hne_0q : m0 ≠ s.q := fun h => s.zero_lt_q.ne' (congrArg Fin.val h).symm
        have hne_0p : m0 ≠ s.p := fun h => s.zero_lt_p.ne' (congrArg Fin.val h).symm
        have hu1q : u1 s.q = x s.q := by simp [u1, setBit, hne_qp]
        have hu2i : u2 s.i = x s.i := by simp [u2, u1, setBit, hne_iq, hne_ip]
        have hu30 : u3 m0 = x m0 := by simp [u3, u2, u1, setBit, hne_0i, hne_0q, hne_0p]
        have hcond : (x s.p = 1 ∧ u1 s.q = 1 ∧ u2 s.i = 0 ∧
            (u3 m0 = 0 ∧ y m0 = 1 ∧ ∀ m, m ≠ m0 → u3 m = y m)) ↔
            (isEdgeTgt s x ∧ y = flip4 s x) := by
          rw [hu1q, hu2i, hu30]
          have h10 : (0 : Qubit) + 1 = 1 := by decide
          have h11 : (1 : Qubit) + 1 = 0 := by decide
          constructor
          · rintro ⟨hxp, hxq, hxi, hx0, hy0, hrest⟩
            have htgt : isEdgeTgt s x := ⟨hx0, hxi, hxp, hxq⟩
            refine ⟨htgt, funext fun m => ?_⟩
            by_cases hm0 : m = m0
            · subst hm0; simp [flip4, m0, hx0, hy0, h10]
            · rw [← hrest m hm0]
              unfold flip4
              by_cases hmi : m = s.i
              · subst hmi; simp [u3, setBit, hxi, h10]
              · by_cases hmp : m = s.p
                · subst hmp
                  simp [u3, u2, u1, setBit, hmi, hne_qp.symm, hxp, h11]
                · by_cases hmq : m = s.q
                  · subst hmq
                    simp [u3, u2, setBit, hmi, hxq, h11]
                  · have hm0v : m.val ≠ 0 := fun h0 => hm0 (Fin.ext h0)
                    simp [u3, u2, u1, setBit, hm0v, hmi, hmp, hmq]
          · rintro ⟨⟨hx0, hxi, hxp, hxq⟩, rfl⟩
            refine ⟨hxp, hxq, hxi, hx0, ?_, ?_⟩
            · simp [flip4, m0, hx0, h10]
            · intro m hm0
              have hm0v : m.val ≠ 0 := fun h0 => hm0 (Fin.ext h0)
              unfold flip4
              by_cases hmi : m = s.i
              · subst hmi; simp [u3, setBit, hxi, h10]
              · by_cases hmp : m = s.p
                · subst hmp
                  simp [u3, u2, u1, setBit, hmi, hne_qp.symm, hxp, h11]
                · by_cases hmq : m = s.q
                  · subst hmq
                    simp [u3, u2, setBit, hmi, hxq, h11]
                  · simp [u3, u2, u1, setBit, hm0v, hmi, hmp, hmq]
        by_cases hc : isEdgeTgt s x ∧ y = flip4 s x
        · have hc' := hcond.mpr hc
          rw [ite_eq_left hc, ite_eq_left hc'.1, ite_eq_left hc'.2.1, ite_eq_left hc'.2.2.1,
            ite_eq_left hc'.2.2.2]
          norm_cast
          -- Now compute the exact product of the four `jwParityReal` factors!
          have hp0 : jwParityReal m0 u3 = 1 := by
            unfold jwParityReal; refine Finset.prod_eq_one fun m hm => ?_
            have := (Finset.mem_filter.mp hm).2; dsimp [m0] at this; omega
          rw [hp0, mul_one]
          have hpi : jwParityReal s.i u2 =
              ∏ m ∈ Finset.univ.filter (fun m : Fin n => 0 < m.val ∧ m.val < s.i.val),
                if x m = 0 then (1 : ℝ) else -1 := by
            unfold jwParityReal
            have hsplit : (Finset.univ.filter fun m : Fin n => m.val < s.i.val) =
                insert m0 (Finset.univ.filter fun m : Fin n => 0 < m.val ∧ m.val < s.i.val) := by
              ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.ext_iff, m0]; omega
            have hnotmem : m0 ∉ Finset.univ.filter (fun m : Fin n => 0 < m.val ∧ m.val < s.i.val) := by
              simp [m0]
            rw [hsplit, Finset.prod_insert hnotmem]
            have hu20 : u2 m0 = 0 := by
              have hx0 : x m0 = 0 := hc.1.1
              simp [u2, u1, setBit, hne_0q, hne_0p, hx0]
            rw [hu20, ite_eq_left rfl, one_mul]
            refine Finset.prod_congr rfl fun m hm => ?_
            have hlt := (Finset.mem_filter.mp hm).2.2
            have hmq : m ≠ s.q := fun h => by subst h; have := s.i_lt_q; omega
            have hmp : m ≠ s.p := fun h => by subst h; have := s.i_lt_p; omega
            simp [u2, u1, setBit, hmq, hmp]
          have hpp_q : jwParityReal s.p x * jwParityReal s.q u1 =
              ∏ m ∈ Finset.univ.filter (fun m : Fin n => s.p.val < m.val ∧ m.val < s.q.val),
                if x m = 0 then (1 : ℝ) else -1 := by
            unfold jwParityReal
            have hsplit : (Finset.univ.filter fun m : Fin n => m.val < s.q.val) =
                (Finset.univ.filter fun m : Fin n => m.val < s.p.val) ∪
                insert s.p (Finset.univ.filter fun m : Fin n => s.p.val < m.val ∧ m.val < s.q.val) := by
              ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                Finset.mem_insert, Fin.ext_iff]; omega
            have hdisj : Disjoint (Finset.univ.filter fun m : Fin n => m.val < s.p.val)
                (insert s.p (Finset.univ.filter fun m : Fin n => s.p.val < m.val ∧ m.val < s.q.val)) := by
              rw [Finset.disjoint_left]; intro m h1 h2
              have hm1 := (Finset.mem_filter.mp h1).2
              simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at h2
              rcases h2 with rfl | ⟨hm2, _⟩ <;> omega
            have hnotmem : s.p ∉ Finset.univ.filter (fun m : Fin n => s.p.val < m.val ∧ m.val < s.q.val) := by
              simp
            rw [hsplit, Finset.prod_union hdisj, Finset.prod_insert hnotmem]
            have hlt_eq : (∏ m ∈ Finset.univ.filter (fun m : Fin n => m.val < s.p.val),
                if u1 m = 0 then (1 : ℝ) else -1) =
              ∏ m ∈ Finset.univ.filter (fun m : Fin n => m.val < s.p.val),
                if x m = 0 then (1 : ℝ) else -1 :=
              Finset.prod_congr rfl fun m hm => by
                have hmp : m ≠ s.p := fun h => by subst h; have := (Finset.mem_filter.mp hm).2; omega
                simp [u1, setBit, hmp]
            have hmid_eq : (∏ m ∈ Finset.univ.filter (fun m : Fin n => s.p.val < m.val ∧ m.val < s.q.val),
                if u1 m = 0 then (1 : ℝ) else -1) =
              ∏ m ∈ Finset.univ.filter (fun m : Fin n => s.p.val < m.val ∧ m.val < s.q.val),
                if x m = 0 then (1 : ℝ) else -1 :=
              Finset.prod_congr rfl fun m hm => by
                have hmp : m ≠ s.p := fun h => by subst h; have := (Finset.mem_filter.mp hm).2.1; omega
                simp [u1, setBit, hmp]
            have hu1p : u1 s.p = 0 := by simp [u1, setBit]
            rw [hlt_eq, hmid_eq, hu1p, ite_eq_left rfl, one_mul, ← mul_assoc]
            have hsq1 : (∏ m ∈ Finset.univ.filter (fun m : Fin n => m.val < s.p.val),
                if x m = 0 then (1 : ℝ) else -1) *
              (∏ m ∈ Finset.univ.filter (fun m : Fin n => m.val < s.p.val),
                if x m = 0 then (1 : ℝ) else -1) = 1 := by
              rw [← sq]; exact jwParityReal_sq s.p x
            rw [hsq1, one_mul]
          rw [hpp_q, hpi]
          unfold doubleEdgeSign
          have hunion : (Finset.univ.filter fun m : Fin n =>
                (0 < m.val ∧ m.val < s.i.val) ∨ (s.p.val < m.val ∧ m.val < s.q.val)) =
              (Finset.univ.filter fun m : Fin n => 0 < m.val ∧ m.val < s.i.val) ∪
              (Finset.univ.filter fun m : Fin n => s.p.val < m.val ∧ m.val < s.q.val) := by
            ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          have hdisj_ip : Disjoint
              (Finset.univ.filter fun m : Fin n => 0 < m.val ∧ m.val < s.i.val)
              (Finset.univ.filter fun m : Fin n => s.p.val < m.val ∧ m.val < s.q.val) := by
            rw [Finset.disjoint_left]; intro m h1 h2
            have a := (Finset.mem_filter.mp h1).2.2
            have b := (Finset.mem_filter.mp h2).2.1
            omega
          rw [hunion, Finset.prod_union hdisj_ip, mul_comm]
        · rw [ite_eq_right hc]
          have hnc : ¬ (x s.p = 1 ∧ u1 s.q = 1 ∧ u2 s.i = 0 ∧
              (u3 m0 = 0 ∧ y m0 = 1 ∧ ∀ m, m ≠ m0 → u3 m = y m)) := fun h => hc (hcond.mp h)
          by_cases h1 : x s.p = 1 <;> by_cases h2 : u1 s.q = 1 <;>
            by_cases h3 : u2 s.i = 0 <;> simp_all
      · intro u _ hu; simp [fermiAnn_apply, hu3_uniq, hu]
      · simp
    · intro u _ hu; refine Finset.sum_eq_zero fun _ _ => by simp [fermiCre_apply, hu2_uniq, hu]
    · simp
  · intro u _ hu; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
      simp [fermiCre_apply, hu1_uniq, hu]
  · simp

/-- Full `2^n × 2^n` Hermitian operator `G_s = F_s + F_s†` for a mode-0 double `s : StarDouble n`. -/
def starGFull (n : ℕ) (s : StarDouble n) : HermitianMat (QubitVec n) ℂ :=
  mkHerm (poolF n s.toPoolGate + (poolF n s.toPoolGate)ᴴ) (by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm])

/-- Sector-restricted Hermitian operator `G_s` on `HalfFilled n` (`app_pool_lower.tex` L28–36). -/
def starG (n : ℕ) (s : StarDouble n) : HermitianMat (HalfFilled n) ℂ :=
  sectorRestrictHerm n (starGFull n s)

lemma starGFull_apply {n : ℕ} (s : StarDouble n) (x y : QubitVec n) :
    (starGFull n s).mat x y =
      if (isEdgeSrc s x ∨ isEdgeTgt s x) ∧ y = flip4 s x then (doubleEdgeSign s x : ℂ) else 0 := by
  change poolF n s.toPoolGate x y + star (poolF n s.toPoolGate y x) = _
  rw [poolF_starDouble_apply, poolF_starDouble_apply]
  have hsym : (isEdgeTgt s y ∧ x = flip4 s y) ↔ (isEdgeSrc s x ∧ y = flip4 s x) := by
    constructor
    · rintro ⟨hy, rfl⟩
      exact ⟨(isEdgeSrc_flip4 s y).mpr hy, (flip4_invol s y).symm⟩
    · rintro ⟨hx, rfl⟩
      exact ⟨(isEdgeTgt_flip4 s x).mpr hx, (flip4_invol s x).symm⟩
  have hdisj : ¬ (isEdgeSrc s x ∧ isEdgeTgt s x) := by
    rintro ⟨h1, h2⟩
    have := h1.1; have := h2.1; simp_all
  by_cases h1 : isEdgeTgt s x ∧ y = flip4 s x
  · have h2 : ¬ (isEdgeTgt s y ∧ x = flip4 s y) := fun h => hdisj ⟨(hsym.mp h).1, h1.1⟩
    rw [ite_eq_left h1, ite_eq_right h2, star_zero, add_zero, ite_eq_left ⟨Or.inr h1.1, h1.2⟩]
  · by_cases h2 : isEdgeSrc s x ∧ y = flip4 s x
    · have h2' := hsym.mpr h2
      rw [ite_eq_right h1, ite_eq_left h2', zero_add, ite_eq_left ⟨Or.inl h2.1, h2.2⟩,
        Complex.star_def, Complex.conj_ofReal, h2.2, doubleEdgeSign_flip4]
    · have h2' : ¬ (isEdgeTgt s y ∧ x = flip4 s y) := fun h => h2 (hsym.mp h)
      have hboth : ¬ ((isEdgeSrc s x ∨ isEdgeTgt s x) ∧ y = flip4 s x) := by
        rintro ⟨hsrc | htgt, hy⟩
        · exact h2 ⟨hsrc, hy⟩
        · exact h1 ⟨htgt, hy⟩
      rw [ite_eq_right h1, ite_eq_right h2', ite_eq_right hboth, star_zero, add_zero]

lemma starG_apply {n : ℕ} (s : StarDouble n) (x y : HalfFilled n) :
    (starG n s).mat x y =
      if (isEdgeSrc s x.1 ∨ isEdgeTgt s x.1) ∧ y.1 = flip4 s x.1 then
        (doubleEdgeSign s x.1 : ℂ)
      else 0 :=
  starGFull_apply s x.1 y.1

lemma starG_isReal {n : ℕ} (s : StarDouble n) : IsRealMatrix (starG n s).mat := by
  intro x y; rw [starG_apply]; split_ifs <;> simp

lemma starG_trace_zero {n : ℕ} (s : StarDouble n) : (starG n s).trace = 0 := by
  rw [HermitianMat.trace_eq_re_trace]
  change (∑ x : HalfFilled n, (starG n s).mat x x).re = 0
  have hdiag : ∀ x : HalfFilled n, (starG n s).mat x x = 0 := by
    intro x; rw [starG_apply]
    have hne : x.1 ≠ flip4 s x.1 := (flip4_ne s x.1).symm
    simp [hne]
  simp only [hdiag, Finset.sum_const_zero, Complex.zero_re]

lemma starG_sq_apply {n : ℕ} (s : StarDouble n) (x y : HalfFilled n) :
    ((starG n s).mat * (starG n s).mat) x y =
      if x = y ∧ (isEdgeSrc s x.1 ∨ isEdgeTgt s x.1) then 1 else 0 := by
  change ∑ w : HalfFilled n, (starG n s).mat x w * (starG n s).mat w y = _
  by_cases hact : isEdgeSrc s x.1 ∨ isEdgeTgt s x.1
  · let z : HalfFilled n := flip4HF s x hact
    rw [Finset.sum_eq_single z]
    · rw [starG_apply, starG_apply]
      have hz1 : z.1 = flip4 s x.1 := rfl
      rw [hz1, ite_eq_left ⟨hact, rfl⟩, flip4_invol]
      have hz_act : isEdgeSrc s (flip4 s x.1) ∨ isEdgeTgt s (flip4 s x.1) := by
        rcases hact with h | h
        · exact Or.inr ((isEdgeTgt_flip4 s x.1).mpr h)
        · exact Or.inl ((isEdgeSrc_flip4 s x.1).mpr h)
      by_cases hxy : x = y
      · subst hxy
        rw [ite_eq_left ⟨hz_act, rfl⟩, ite_eq_left ⟨rfl, hact⟩, doubleEdgeSign_flip4]
        norm_cast
        rw [← sq]
        exact doubleEdgeSign_sq s x.1
      · have hval : y.1 ≠ x.1 := fun h => hxy (Subtype.ext h.symm)
        rw [ite_eq_right (fun h => hval h.2), ite_eq_right (fun h => hxy h.1), mul_zero]
    · intro w _ hw
      have hval : w.1 ≠ flip4 s x.1 := fun h => hw (Subtype.ext h)
      rw [starG_apply, ite_eq_right (fun h => hval h.2), zero_mul]
    · simp
  · rw [ite_eq_right (fun h => hact h.2)]
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [starG_apply, ite_eq_right (fun h => hact h.1), zero_mul]

/-- Each `starG n s` is a contraction (`‖G_s‖ ≤ 1`), since `G_s^2 ≤ I`. -/
lemma starG_norm_le_one {n : ℕ} (s : StarDouble n) : ‖(starG n s).mat‖ ≤ 1 := by
  have hsq : ‖(starG n s).mat‖ * ‖(starG n s).mat‖ = ‖(starG n s).matᴴ * (starG n s).mat‖ :=
    (Matrix.l2_opNorm_conjTranspose_mul_self _).symm
  have hdiag : (starG n s).matᴴ * (starG n s).mat =
      Matrix.diagonal (fun x : HalfFilled n => if isEdgeSrc s x.1 ∨ isEdgeTgt s x.1 then (1 : ℂ) else 0) := by
    rw [(starG n s).H.eq]
    ext x y
    rw [starG_sq_apply]
    by_cases hxy : x = y <;> simp [hxy, Matrix.diagonal]
  rw [hdiag, Matrix.l2_opNorm_diagonal, Pi.norm_def] at hsq
  have hle_nn : Finset.univ.sup (fun x : HalfFilled n =>
      ‖if isEdgeSrc s x.1 ∨ isEdgeTgt s x.1 then (1 : ℂ) else 0‖₊) ≤ (1 : NNReal) :=
    Finset.sup_le fun x _ => by split_ifs <;> simp
  have hle : ((Finset.univ.sup fun x : HalfFilled n =>
      ‖if isEdgeSrc s x.1 ∨ isEdgeTgt s x.1 then (1 : ℂ) else 0‖₊ : NNReal) : ℝ) ≤ 1 := by
    exact_mod_cast hle_nn
  nlinarith [norm_nonneg (starG n s).mat]

/-- Distinct mode-0 doubles flip distinct 4-mode sets, so `flip4 s₁ x = flip4 s₂ x` implies `s₁ = s₂`. -/
lemma starDouble_eq_of_flip4_eq {n : ℕ} {s₁ s₂ : StarDouble n} {x : QubitVec n}
    (h : flip4 s₁ x = flip4 s₂ x) : s₁ = s₂ := by
  have hflip_set : ∀ (s : StarDouble n) (m : Fin n),
      (flip4 s x m ≠ x m) ↔ (m.val = 0 ∨ m = s.i ∨ m = s.p ∨ m = s.q) := by
    intro s m; unfold flip4
    split_ifs with hm
    · refine ⟨fun _ => hm, fun _ => ?_⟩
      generalize x m = b; fin_cases b <;> decide
    · simp [hm]
  have hmem_iff : ∀ m : Fin n,
      (m.val = 0 ∨ m = s₁.i ∨ m = s₁.p ∨ m = s₁.q) ↔
      (m.val = 0 ∨ m = s₂.i ∨ m = s₂.p ∨ m = s₂.q) := fun m => by
    rw [← hflip_set s₁ m, ← hflip_set s₂ m, h]
  have hi : s₁.i = s₂.i := by
    have h1 := (hmem_iff s₁.i).mp (Or.inr (Or.inl rfl))
    rcases h1 with h0 | h1 | h2 | h3
    · exact absurd h0 s₁.hi_pos.ne'
    · exact h1
    · have := congrArg Fin.val h2; have := s₁.hi_occ; have := s₂.hp_virt; omega
    · have := congrArg Fin.val h3; have := s₁.hi_occ; have := s₂.hp_virt; have := s₂.hpq; omega
  have hp_in : s₁.p = s₂.p ∨ s₁.p = s₂.q := by
    have h1 := (hmem_iff s₁.p).mp (Or.inr (Or.inr (Or.inl rfl)))
    rcases h1 with h0 | h1 | h2 | h3
    · have := s₁.zero_lt_p; omega
    · have := congrArg Fin.val h1; have := s₁.hp_virt; have := s₂.hi_occ; omega
    · exact Or.inl h2
    · exact Or.inr h3
  have hq_in : s₁.q = s₂.p ∨ s₁.q = s₂.q := by
    have h1 := (hmem_iff s₁.q).mp (Or.inr (Or.inr (Or.inr rfl)))
    rcases h1 with h0 | h1 | h2 | h3
    · have := s₁.zero_lt_q; omega
    · have := congrArg Fin.val h1; have := s₁.hp_virt; have := s₁.hpq; have := s₂.hi_occ; omega
    · exact Or.inl h2
    · exact Or.inr h3
  have hp : s₁.p = s₂.p := by
    rcases hp_in with h1 | h1
    · exact h1
    · rcases hq_in with h2 | h2
      · have := s₁.hpq; have := s₂.hpq; rw [h1, h2] at *; omega
      · have := s₁.hpq; rw [h1, h2] at *; omega
  have hq : s₁.q = s₂.q := by
    rcases hq_in with h2 | h2
    · have := s₁.hpq; rw [hp, h2] at *; omega
    · exact h2
  cases s₁; cases s₂
  simp only at hi hp hq
  subst hi; subst hp; subst hq; rfl

/-- Exact Hilbert-Schmidt orthogonality & overlap of `starG` on `HalfFilled n`
    (`app_pool_lower.tex` L34–35):
    `Tr(G_{s₁} G_{s₂}) = 2 C(n - 4, n / 2 - 2) * 1_{s₁ = s₂}` (so `D⁻¹ Tr(G_i G_j) = α δ_{ij}`). -/
theorem starG_trace_mul {n : ℕ} (_heven : Even n) (hn : 4 ≤ n) (s₁ s₂ : StarDouble n) :
    ((starG n s₁).mat * (starG n s₂).mat).trace.re =
      if s₁ = s₂ then (2 * Nat.choose (n - 4) (n / 2 - 2) : ℝ) else 0 := by
  by_cases hs : s₁ = s₂
  · subst hs
    rw [ite_eq_left rfl]
    have htr : ((starG n s₁).mat * (starG n s₁).mat).trace =
        ((Finset.univ.filter fun x : HalfFilled n => isEdgeSrc s₁ x.1 ∨ isEdgeTgt s₁ x.1).card : ℂ) := by
      simp only [Matrix.trace, Matrix.diag_apply, starG_sq_apply, true_and]
      simp [Finset.sum_boole]
    rw [htr, Complex.natCast_re]
    have hdisj : Disjoint
        (Finset.univ.filter fun x : HalfFilled n => isEdgeSrc s₁ x.1)
        (Finset.univ.filter fun x : HalfFilled n => isEdgeTgt s₁ x.1) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have a := (Finset.mem_filter.mp h1).2.1
      have b := (Finset.mem_filter.mp h2).2.1
      simp_all
    have hunion : (Finset.univ.filter fun x : HalfFilled n => isEdgeSrc s₁ x.1 ∨ isEdgeTgt s₁ x.1) =
        (Finset.univ.filter fun x : HalfFilled n => isEdgeSrc s₁ x.1) ∪
        (Finset.univ.filter fun x : HalfFilled n => isEdgeTgt s₁ x.1) := by
      ext x; simp [Finset.mem_union]
    rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hsrc_eq_tgt : (Finset.univ.filter fun x : HalfFilled n => isEdgeSrc s₁ x.1).card =
        (Finset.univ.filter fun x : HalfFilled n => isEdgeTgt s₁ x.1).card := by
      refine Finset.card_bij (fun x hx => flip4HF s₁ x (Or.inl (Finset.mem_filter.mp hx).2)) ?_ ?_ ?_
      · intro x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (isEdgeTgt_flip4 s₁ x.1).mpr (Finset.mem_filter.mp hx).2⟩
      · intro x₁ _ x₂ _ heq
        have hv := congrArg (flip4 s₁) (congrArg Subtype.val heq)
        simp only [flip4HF, flip4_invol] at hv
        exact Subtype.ext hv
      · intro y hy
        have hyt := (Finset.mem_filter.mp hy).2
        refine ⟨flip4HF s₁ y (Or.inr hyt), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (isEdgeSrc_flip4 s₁ y.1).mpr hyt⟩, Subtype.ext (flip4_invol s₁ y.1)⟩
    have hsrc_card : (Finset.univ.filter fun x : HalfFilled n => isEdgeSrc s₁ x.1).card =
        Nat.choose (n - 4) (n / 2 - 2) := by
      let m0 : Fin n := ⟨0, s₁.zero_lt⟩
      let S4 : Finset (Fin n) := {m0, s₁.i, s₁.p, s₁.q}
      have hne0i : m0 ≠ s₁.i := fun h => s₁.hi_pos.ne' (congrArg Fin.val h).symm
      have hne0p : m0 ≠ s₁.p := fun h => s₁.zero_lt_p.ne' (congrArg Fin.val h).symm
      have hne0q : m0 ≠ s₁.q := fun h => s₁.zero_lt_q.ne' (congrArg Fin.val h).symm
      have hneip : s₁.i ≠ s₁.p := fun h => s₁.i_lt_p.ne (congrArg Fin.val h)
      have hneiq : s₁.i ≠ s₁.q := fun h => s₁.i_lt_q.ne (congrArg Fin.val h)
      have hnepq : s₁.p ≠ s₁.q := fun h => s₁.hpq.ne (congrArg Fin.val h)
      have hS4_card : S4.card = 4 := by
        simp [S4, Finset.card_insert_of_notMem, hne0i, hne0p, hne0q, hneip, hneiq, hnepq]
      let rest : Finset (Fin n) := Finset.univ \ S4
      have hrest_card : rest.card = n - 4 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hS4_card]
      have hbij : (Finset.univ.filter fun x : HalfFilled n => isEdgeSrc s₁ x.1).card =
          (Finset.powersetCard (n / 2 - 2) rest).card := by
        refine Finset.card_bij (fun x _ => rest.filter fun m => x.1 m = 1) ?_ ?_ ?_
        · intro x hx
          have hsrc := (Finset.mem_filter.mp hx).2
          refine Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, ?_⟩
          have htot : occCount x.1 = (S4.filter fun m => x.1 m = 1).card +
              (rest.filter fun m => x.1 m = 1).card := by
            unfold occCount
            rw [← Finset.card_union_of_disjoint]
            · congr 1; ext m; simp only [rest, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_union, Finset.mem_sdiff]; tauto
            · rw [Finset.disjoint_left]; intro m h1 h2
              exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
          have hS4_two : (S4.filter fun m => x.1 m = 1).card = 2 := by
            have heq : (S4.filter fun m => x.1 m = 1) = {m0, s₁.i} := by
              ext m; simp only [S4, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl | rfl | rfl, hm⟩
                · exact Or.inl rfl
                · exact Or.inr rfl
                · exact absurd hm (by rw [hsrc.2.2.1]; decide)
                · exact absurd hm (by rw [hsrc.2.2.2]; decide)
              · rintro (rfl | rfl)
                · exact ⟨Or.inl rfl, hsrc.1⟩
                · exact ⟨Or.inr (Or.inl rfl), hsrc.2.1⟩
            rw [heq, Finset.card_pair hne0i]
          have hx2 := x.2
          omega
        · intro x₁ hx₁ x₂ hx₂ heq
          have h1 := (Finset.mem_filter.mp hx₁).2
          have h2 := (Finset.mem_filter.mp hx₂).2
          apply Subtype.ext; funext m
          by_cases hm : m ∈ S4
          · simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl | rfl
            · rw [h1.1, h2.1]
            · rw [h1.2.1, h2.2.1]
            · rw [h1.2.2.1, h2.2.2.1]
            · rw [h1.2.2.2, h2.2.2.2]
          · have hmr : m ∈ rest := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hm⟩
            have hiff : x₁.1 m = 1 ↔ x₂.1 m = 1 := by
              have hmem := Finset.ext_iff.mp heq m
              simpa [Finset.mem_filter, hmr] using hmem
            have hb1 : x₁.1 m = 0 ∨ x₁.1 m = 1 := by generalize x₁.1 m = b; fin_cases b <;> simp
            have hb2 : x₂.1 m = 0 ∨ x₂.1 m = 1 := by generalize x₂.1 m = b; fin_cases b <;> simp
            rcases hb1 with a | a <;> rcases hb2 with b | b <;> simp_all
        · intro T hT
          obtain ⟨hT_sub, hT_card⟩ := Finset.mem_powersetCard.mp hT
          let v : QubitVec n := fun m => if m = m0 ∨ m = s₁.i ∨ m ∈ T then 1 else 0
          have hv_src : isEdgeSrc s₁ v := by
            have hnp : s₁.p ∉ T := fun h => (Finset.mem_sdiff.mp (hT_sub h)).2 (by simp [S4])
            have hnq : s₁.q ∉ T := fun h => (Finset.mem_sdiff.mp (hT_sub h)).2 (by simp [S4])
            refine ⟨by simp [v, m0], by simp [v], by simp [v, hne0p.symm, hneip.symm, hnp],
              by simp [v, hne0q.symm, hneiq.symm, hnq]⟩
          have hv_occ : occCount v = n / 2 := by
            unfold occCount
            have hfilt : (Finset.univ.filter fun m : Fin n => v m = 1) = ({m0, s₁.i} : Finset (Fin n)) ∪ T := by
              ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                Finset.mem_insert, Finset.mem_singleton, v]
              by_cases h : m = m0 ∨ m = s₁.i ∨ m ∈ T <;> simp [h] <;> tauto
            have hdisjT : Disjoint ({m0, s₁.i} : Finset (Fin n)) T := by
              rw [Finset.disjoint_left]; intro m hm hmt
              have hns := (Finset.mem_sdiff.mp (hT_sub hmt)).2
              apply hns
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with rfl | rfl <;> simp [S4]
            rw [hfilt, Finset.card_union_of_disjoint hdisjT, Finset.card_pair hne0i, hT_card]
            omega
          refine ⟨⟨v, hv_occ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_src⟩, ?_⟩
          ext m
          simp only [Finset.mem_filter, v]
          constructor
          · rintro ⟨hmr, hv1⟩
            have hnotS4 := (Finset.mem_sdiff.mp hmr).2
            have hn0 : m ≠ m0 := fun h => hnotS4 (by subst h; simp [S4])
            have hni : m ≠ s₁.i := fun h => hnotS4 (by subst h; simp [S4])
            by_cases hmT : m ∈ T
            · exact hmT
            · simp [hn0, hni, hmT] at hv1
          · intro hmT
            exact ⟨hT_sub hmT, by simp [hmT]⟩
      rw [hbij, Finset.card_powersetCard, hrest_card]
    rw [← hsrc_eq_tgt, hsrc_card]
    push_cast; ring1
  · rw [ite_eq_right hs]
    have hdiag0 : ∀ x : HalfFilled n, ((starG n s₁).mat * (starG n s₂).mat) x x = 0 := by
      intro x
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [starG_apply, starG_apply]
      split_ifs with h1 h2
      · exfalso
        have hfl : flip4 s₁ x.1 = flip4 s₂ x.1 := by
          rw [← h1.2, h2.2, flip4_invol]
        exact hs (starDouble_eq_of_flip4_eq hfl)
      · ring1
      · ring1
      · ring1
    have htr : ((starG n s₁).mat * (starG n s₂).mat).trace = 0 := by
      simp [Matrix.trace, Matrix.diag_apply, hdiag0]
    rw [htr]; simp

/-- Mode-0 doubles are orthogonal in trace to every mode-0 single excitation (`app_pool_lower.tex` L37). -/
lemma starG_orth_single {n : ℕ} (s : StarDouble n) (p : Fin n) (hp : n / 2 ≤ p.val) :
    (sectorRestrict n (poolF n (PoolGate.single ⟨0, s.zero_lt⟩ p s.zero_lt_half hp) +
      (poolF n (PoolGate.single ⟨0, s.zero_lt⟩ p s.zero_lt_half hp))ᴴ) * (starG n s).mat).trace = 0 := by
  let m0 : Fin n := ⟨0, s.zero_lt⟩
  let gs : PoolGate n := PoolGate.single m0 p s.zero_lt_half hp
  have hsingle_ne : ∀ x y : QubitVec n,
      (poolF n gs) x y ≠ 0 → ∀ m : Fin n, m ≠ m0 → m ≠ p → x m = y m := by
    intro x y hne m hm0 hmp
    change (fermiCre n p * fermiAnn n m0) x y ≠ 0 at hne
    rw [Matrix.mul_apply] at hne
    obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have h1 : fermiCre n p x u ≠ 0 := left_ne_zero_of_mul hu
    have h2 : fermiAnn n m0 u y ≠ 0 := right_ne_zero_of_mul hu
    rw [fermiCre_apply] at h1; rw [fermiAnn_apply] at h2
    split_ifs at h1 with hc1
    · split_ifs at h2 with hc2
      · exact (hc1.2.2 m hmp).trans (hc2.2.2 m hm0)
      · exact absurd rfl h2
    · exact absurd rfl h1
  have hne_add1 : ∀ b : Qubit, b ≠ b + 1 := fun b => by fin_cases b <;> decide
  have hdiag0 : ∀ x : HalfFilled n,
      (sectorRestrict n (poolF n gs + (poolF n gs)ᴴ) * (starG n s).mat) x x = 0 := by
    intro x
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [starG_apply]
    split_ifs with hact
    · have hsingle_zero : (poolF n gs + (poolF n gs)ᴴ) x.1 y.1 = 0 := by
        have hmi0 : s.i ≠ m0 := fun h => s.hi_pos.ne' (congrArg Fin.val h)
        have hmip : s.i ≠ p := fun h => by have := congrArg Fin.val h; have := s.hi_occ; omega
        have hF0 : poolF n gs x.1 y.1 = 0 := by
          by_contra hne
          have heq := hsingle_ne x.1 y.1 hne s.i hmi0 hmip
          rw [hact.2] at heq
          unfold flip4 at heq
          simp only [true_or, or_true, ↓reduceIte] at heq
          exact hne_add1 (y.1 s.i) heq.symm
        have hFd0 : poolF n gs y.1 x.1 = 0 := by
          by_contra hne
          have heq := hsingle_ne y.1 x.1 hne s.i hmi0 hmip
          rw [hact.2] at heq
          unfold flip4 at heq
          simp only [true_or, or_true, ↓reduceIte] at heq
          exact hne_add1 (y.1 s.i) heq
        change poolF n gs x.1 y.1 + star (poolF n gs y.1 x.1) = 0
        rw [hF0, hFd0, star_zero, add_zero]
      change (poolF n gs + (poolF n gs)ᴴ) x.1 y.1 * _ = 0
      rw [hsingle_zero, zero_mul]
    · ring1
  change (sectorRestrict n (poolF n gs + (poolF n gs)ᴴ) * (starG n s).mat).trace = 0
  simp [Matrix.trace, Matrix.diag_apply, hdiag0]

/-! ### Self-Contained Hastings Cubic-Square Star Uncertainty (`eq:star-uncertainty`) -/

/-- Four-Majorana product `γ_{a₀} γ_{a₁} γ_{a₂} γ_{a₃}` for four distinct Majorana indices. -/
private def quarticMaj {n : ℕ} (a₀ a₁ a₂ a₃ : Fin (2 * n)) : Matrix (QubitVec n) (QubitVec n) ℂ :=
  majoranaMat n a₀ * majoranaMat n a₁ * majoranaMat n a₂ * majoranaMat n a₃

private lemma majoranaMat_mul_self {n : ℕ} (a : Fin (2 * n)) :
    majoranaMat n a * majoranaMat n a = 1 :=
  pauliMat_sq_one (majoranaPauli n a)

private lemma majoranaMat_mul_comm_sign {n : ℕ} (a b : Fin (2 * n)) :
    majoranaMat n a * majoranaMat n b =
      if a = b then majoranaMat n b * majoranaMat n a
      else -(majoranaMat n b * majoranaMat n a) := by
  by_cases h : a = b
  · subst h; simp
  · rw [ite_eq_right h]
    have hac := majoranaMat_anticomm n a b
    rw [ite_eq_right h] at hac
    exact eq_neg_of_add_eq_zero_left hac

private lemma quarticMaj_hermitian {n : ℕ} {a₀ a₁ a₂ a₃ : Fin (2 * n)}
    (h01 : a₀ ≠ a₁) (h02 : a₀ ≠ a₂) (h03 : a₀ ≠ a₃)
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃) :
    (quarticMaj a₀ a₁ a₂ a₃)ᴴ = quarticMaj a₀ a₁ a₂ a₃ := by
  unfold quarticMaj
  have hH : ∀ a : Fin (2 * n), (majoranaMat n a)ᴴ = majoranaMat n a := majoranaMat_hermitian n
  have hac : ∀ a b : Fin (2 * n), a ≠ b → majoranaMat n a * majoranaMat n b = -(majoranaMat n b * majoranaMat n a) :=
    fun a b hab => by simpa [hab] using majoranaMat_mul_comm_sign a b
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    hH, hH, hH, hH]
  calc majoranaMat n a₃ * (majoranaMat n a₂ * (majoranaMat n a₁ * majoranaMat n a₀))
      = -(majoranaMat n a₃ * (majoranaMat n a₂ * (majoranaMat n a₀ * majoranaMat n a₁))) := by
        rw [hac a₁ a₀ h01.symm, Matrix.mul_neg, Matrix.mul_neg]
    _ = majoranaMat n a₃ * (majoranaMat n a₀ * (majoranaMat n a₂ * majoranaMat n a₁)) := by
        rw [← Matrix.mul_assoc (majoranaMat n a₂), hac a₂ a₀ h02.symm, Matrix.neg_mul,
          Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    _ = -(majoranaMat n a₀ * (majoranaMat n a₃ * (majoranaMat n a₂ * majoranaMat n a₁))) := by
        rw [← Matrix.mul_assoc (majoranaMat n a₃), hac a₃ a₀ h03.symm, Matrix.neg_mul,
          Matrix.mul_assoc]
    _ = majoranaMat n a₀ * (majoranaMat n a₃ * (majoranaMat n a₁ * majoranaMat n a₂)) := by
        rw [hac a₂ a₁ h12.symm, Matrix.mul_neg, Matrix.mul_neg, neg_neg]
    _ = -(majoranaMat n a₀ * (majoranaMat n a₁ * (majoranaMat n a₃ * majoranaMat n a₂))) := by
        rw [← Matrix.mul_assoc (majoranaMat n a₃), hac a₃ a₁ h13.symm, Matrix.neg_mul,
          Matrix.mul_neg, Matrix.mul_assoc]
    _ = majoranaMat n a₀ * majoranaMat n a₁ * majoranaMat n a₂ * majoranaMat n a₃ := by
        rw [hac a₃ a₂ h23.symm]
        simp only [Matrix.mul_neg, neg_neg, Matrix.mul_assoc]

private lemma quarticMaj_sq_one {n : ℕ} {a₀ a₁ a₂ a₃ : Fin (2 * n)}
    (h01 : a₀ ≠ a₁) (h02 : a₀ ≠ a₂) (h03 : a₀ ≠ a₃)
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃) :
    quarticMaj a₀ a₁ a₂ a₃ * quarticMaj a₀ a₁ a₂ a₃ = 1 := by
  have hH := quarticMaj_hermitian h01 h02 h03 h12 h13 h23
  nth_rw 2 [← hH]
  unfold quarticMaj
  have hHm : ∀ a : Fin (2 * n), (majoranaMat n a)ᴴ = majoranaMat n a := majoranaMat_hermitian n
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    hHm, hHm, hHm, hHm]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (majoranaMat n a₃), majoranaMat_mul_self, Matrix.one_mul,
    ← Matrix.mul_assoc (majoranaMat n a₂), majoranaMat_mul_self, Matrix.one_mul,
    ← Matrix.mul_assoc (majoranaMat n a₁), majoranaMat_mul_self, Matrix.one_mul,
    majoranaMat_mul_self]

private lemma majorana_comm_quartic {n : ℕ} (c a₀ a₁ a₂ a₃ : Fin (2 * n))
    (h01 : a₀ ≠ a₁) (h02 : a₀ ≠ a₂) (h03 : a₀ ≠ a₃)
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃) :
    majoranaMat n c * quarticMaj a₀ a₁ a₂ a₃ =
      (if c ∈ ({a₀, a₁, a₂, a₃} : Finset (Fin (2 * n))) then (-1 : ℂ) else 1) •
        (quarticMaj a₀ a₁ a₂ a₃ * majoranaMat n c) := by
  unfold quarticMaj
  have hstep : ∀ (x y : Fin (2 * n)), majoranaMat n x * majoranaMat n y =
      (if x = y then (1 : ℂ) else -1) • (majoranaMat n y * majoranaMat n x) := by
    intro x y
    rw [majoranaMat_mul_comm_sign x y]
    split_ifs <;> simp
  calc majoranaMat n c * (majoranaMat n a₀ * majoranaMat n a₁ * majoranaMat n a₂ * majoranaMat n a₃)
      = (majoranaMat n c * majoranaMat n a₀) * (majoranaMat n a₁ * majoranaMat n a₂ * majoranaMat n a₃) := by
        simp [Matrix.mul_assoc]
    _ = (if c = a₀ then (1 : ℂ) else -1) •
          (majoranaMat n a₀ * ((majoranaMat n c * majoranaMat n a₁) * (majoranaMat n a₂ * majoranaMat n a₃))) := by
        rw [hstep c a₀, Matrix.smul_mul]; simp [Matrix.mul_assoc]
    _ = ((if c = a₀ then (1 : ℂ) else -1) * (if c = a₁ then (1 : ℂ) else -1)) •
          (majoranaMat n a₀ * majoranaMat n a₁ * ((majoranaMat n c * majoranaMat n a₂) * majoranaMat n a₃)) := by
        rw [hstep c a₁, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; simp [Matrix.mul_assoc]
    _ = ((if c = a₀ then (1 : ℂ) else -1) * (if c = a₁ then (1 : ℂ) else -1) *
          (if c = a₂ then (1 : ℂ) else -1)) •
          (majoranaMat n a₀ * majoranaMat n a₁ * majoranaMat n a₂ * (majoranaMat n c * majoranaMat n a₃)) := by
        rw [hstep c a₂, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; simp [Matrix.mul_assoc]
    _ = ((if c = a₀ then (1 : ℂ) else -1) * (if c = a₁ then (1 : ℂ) else -1) *
          (if c = a₂ then (1 : ℂ) else -1) * (if c = a₃ then (1 : ℂ) else -1)) •
          (majoranaMat n a₀ * majoranaMat n a₁ * majoranaMat n a₂ * majoranaMat n a₃ * majoranaMat n c) := by
        rw [hstep c a₃, Matrix.mul_smul, smul_smul]; simp [Matrix.mul_assoc]
    _ = (if c ∈ ({a₀, a₁, a₂, a₃} : Finset (Fin (2 * n))) then (-1 : ℂ) else 1) •
          (majoranaMat n a₀ * majoranaMat n a₁ * majoranaMat n a₂ * majoranaMat n a₃ * majoranaMat n c) := by
        congr 1
        by_cases hc0 : c = a₀
        · subst hc0; simp [h01, h02, h03]
        · by_cases hc1 : c = a₁
          · subst hc1; simp [h01.symm, h12, h13]
          · by_cases hc2 : c = a₂
            · subst hc2; simp [h02.symm, h12.symm, h23]
            · by_cases hc3 : c = a₃
              · subst hc3; simp [h03.symm, h13.symm, h23.symm]
              · simp [hc0, hc1, hc2, hc3]

private lemma comm_four_mul {α : Type*} [Fintype α] [DecidableEq α]
    (A B C D Q : Matrix α α ℂ) (sA sB sC sD : ℂ)
    (hA : A * Q = sA • (Q * A)) (hB : B * Q = sB • (Q * B))
    (hC : C * Q = sC • (Q * C)) (hD : D * Q = sD • (Q * D)) :
    (A * B * C * D) * Q = (sA * sB * sC * sD) • (Q * (A * B * C * D)) := by
  calc A * B * C * D * Q
      = A * B * C * (D * Q) := by simp only [Matrix.mul_assoc]
    _ = sD • (A * B * (C * Q) * D) := by rw [hD, Matrix.mul_smul]; simp only [Matrix.mul_assoc]
    _ = (sD * sC) • (A * (B * Q) * C * D) := by
        rw [hC, Matrix.mul_smul, Matrix.smul_mul, smul_smul]; simp only [Matrix.mul_assoc]
    _ = (sD * sC * sB) • ((A * Q) * B * C * D) := by
        rw [hB, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul]; simp only [Matrix.mul_assoc]
    _ = (sD * sC * sB * sA) • (Q * (A * B * C * D)) := by
        rw [hA, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, smul_smul]; simp only [Matrix.mul_assoc]
    _ = (sA * sB * sC * sD) • (Q * (A * B * C * D)) := by
        rw [show sD * sC * sB * sA = sA * sB * sC * sD by ring1]

/-- Two 4-Majorana Hermitian products commute iff their supports share an even number of Majoranas,
    and anticommute iff their supports share an odd number (`(-1)^|A ∩ C|`). -/
private lemma quarticMaj_comm {n : ℕ}
    {a₀ a₁ a₂ a₃ c₀ c₁ c₂ c₃ : Fin (2 * n)}
    (ha01 : a₀ ≠ a₁) (ha02 : a₀ ≠ a₂) (ha03 : a₀ ≠ a₃)
    (ha12 : a₁ ≠ a₂) (ha13 : a₁ ≠ a₃) (ha23 : a₂ ≠ a₃)
    (hc01 : c₀ ≠ c₁) (hc02 : c₀ ≠ c₂) (hc03 : c₀ ≠ c₃)
    (hc12 : c₁ ≠ c₂) (hc13 : c₁ ≠ c₃) (hc23 : c₂ ≠ c₃) :
    quarticMaj c₀ c₁ c₂ c₃ * quarticMaj a₀ a₁ a₂ a₃ =
      ((-1 : ℂ) ^ (({a₀, a₁, a₂, a₃} : Finset (Fin (2 * n))) ∩ {c₀, c₁, c₂, c₃}).card) •
        (quarticMaj a₀ a₁ a₂ a₃ * quarticMaj c₀ c₁ c₂ c₃) := by
  let A : Finset (Fin (2 * n)) := {a₀, a₁, a₂, a₃}
  let Q := quarticMaj a₀ a₁ a₂ a₃
  have hmc : ∀ c : Fin (2 * n), majoranaMat n c * Q =
      (if c ∈ A then (-1 : ℂ) else 1) • (Q * majoranaMat n c) :=
    fun c => majorana_comm_quartic c a₀ a₁ a₂ a₃ ha01 ha02 ha03 ha12 ha13 ha23
  have hprod : quarticMaj c₀ c₁ c₂ c₃ * Q =
      ((if c₀ ∈ A then (-1 : ℂ) else 1) * (if c₁ ∈ A then (-1 : ℂ) else 1) *
       (if c₂ ∈ A then (-1 : ℂ) else 1) * (if c₃ ∈ A then (-1 : ℂ) else 1)) •
        (Q * quarticMaj c₀ c₁ c₂ c₃) :=
    comm_four_mul (majoranaMat n c₀) (majoranaMat n c₁) (majoranaMat n c₂) (majoranaMat n c₃) Q
      _ _ _ _ (hmc c₀) (hmc c₁) (hmc c₂) (hmc c₃)
  rw [hprod]
  refine congrArg (· • (Q * quarticMaj c₀ c₁ c₂ c₃)) ?_
  have hcard : (A ∩ ({c₀, c₁, c₂, c₃} : Finset (Fin (2 * n)))).card =
      (if c₀ ∈ A then 1 else 0) + (if c₁ ∈ A then 1 else 0) +
      (if c₂ ∈ A then 1 else 0) + (if c₃ ∈ A then 1 else 0) := by
    have hfilt : A ∩ ({c₀, c₁, c₂, c₃} : Finset (Fin (2 * n))) =
        ({c₀, c₁, c₂, c₃} : Finset (Fin (2 * n))).filter (· ∈ A) := by
      ext x; simp [and_comm]
    rw [hfilt, Finset.card_filter, Finset.sum_insert (by simp [hc01, hc02, hc03]),
      Finset.sum_insert (by simp [hc12, hc13]), Finset.sum_insert (by simp [hc23]),
      Finset.sum_singleton]
    ring1
  have hite_pow : ∀ (P : Prop) [Decidable P],
      ((-1 : ℂ) ^ (if P then 1 else 0)) = if P then (-1 : ℂ) else 1 := fun P _ => by
    split_ifs <;> simp
  rw [hcard, pow_add, pow_add, pow_add, hite_pow, hite_pow, hite_pow, hite_pow]

/-- Anticommuting Hermitian-unitary uncertainty bound: if `{Q_a}_{a ∈ S}` are Hermitian unitaries
    that pairwise anticommute, then `∑_{a ∈ S} Tr(τ Q_a)^2 ≤ 1` for every state `τ`. -/
private lemma anticomm_herm_unitary_sum_sq_le_one {α ι : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq ι] (S : Finset ι) (Q : ι → HermitianMat α ℂ)
    (hsq : ∀ a ∈ S, (Q a).mat * (Q a).mat = 1)
    (hac : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (Q a).mat * (Q b).mat + (Q b).mat * (Q a).mat = 0)
    (τ : MState α) :
    ∑ a ∈ S, (τ.exp_val (Q a)) ^ 2 ≤ 1 := by
  let c : ι → ℝ := fun a => τ.exp_val (Q a)
  let M : HermitianMat α ℂ := ∑ a ∈ S, c a • Q a
  have hM2 : (M ^ 2).mat = ((∑ a ∈ S, (c a) ^ 2 : ℝ) : ℂ) • (1 : Matrix α α ℂ) := by
    rw [HermitianMat.mat_pow, sq]
    have hmat : M.mat = ∑ a ∈ S, ((c a : ℝ) : ℂ) • (Q a).mat := by
      rw [HermitianMat.mat_finset_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      ext x y; simp [Matrix.smul_apply, Complex.real_smul]
    rw [hmat, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hsplit : ∑ a ∈ S, ∑ b ∈ S, (((c a : ℝ) : ℂ) * ((c b : ℝ) : ℂ)) • ((Q a).mat * (Q b).mat) =
        ∑ a ∈ S, (((c a : ℝ) : ℂ) * ((c a : ℝ) : ℂ)) • ((Q a).mat * (Q a).mat) +
        ∑ a ∈ S, ∑ b ∈ S.erase a, (((c a : ℝ) : ℂ) * ((c b : ℝ) : ℂ)) • ((Q a).mat * (Q b).mat) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha => (Finset.add_sum_erase _ _ ha).symm
    rw [hsplit]
    have hoff : ∑ a ∈ S, ∑ b ∈ S.erase a,
        (((c a : ℝ) : ℂ) * ((c b : ℝ) : ℂ)) • ((Q a).mat * (Q b).mat) = 0 := by
      have h2 : (2 : ℂ) • ∑ a ∈ S, ∑ b ∈ S.erase a,
          (((c a : ℝ) : ℂ) * ((c b : ℝ) : ℂ)) • ((Q a).mat * (Q b).mat) = 0 := by
        rw [two_smul]
        have hswap : ∑ a ∈ S, ∑ b ∈ S.erase a,
            (((c a : ℝ) : ℂ) * ((c b : ℝ) : ℂ)) • ((Q a).mat * (Q b).mat) =
            ∑ a ∈ S, ∑ b ∈ S.erase a,
              (((c a : ℝ) : ℂ) * ((c b : ℝ) : ℂ)) • ((Q b).mat * (Q a).mat) := by
          have hite : ∀ f : ι → ι → Matrix α α ℂ,
              ∑ a ∈ S, ∑ b ∈ S.erase a, f a b =
                ∑ a ∈ S, ∑ b ∈ S, if a ≠ b then f a b else 0 := fun f =>
            Finset.sum_congr rfl fun a _ => by
              rw [← Finset.sum_filter]
              congr 1; ext b; simp only [Finset.mem_erase, Finset.mem_filter]; tauto
          rw [hite, hite, Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          by_cases hab : a = b
          · subst hab; simp
          · simp [hab, Ne.symm hab, mul_comm]
        nth_rw 2 [hswap]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun a ha => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun b hb => ?_
        have hne : a ≠ b := (Finset.mem_erase.mp hb).1.symm
        rw [← smul_add, hac a ha b (Finset.mem_erase.mp hb).2 hne, smul_zero]
      have h2ne : (2 : ℂ) ≠ 0 := by norm_num
      exact (smul_eq_zero.mp h2).resolve_left h2ne
    rw [hoff, add_zero]
    have hdiag : ∀ a ∈ S, (((c a : ℝ) : ℂ) * ((c a : ℝ) : ℂ)) • ((Q a).mat * (Q a).mat) =
        (((c a) ^ 2 : ℝ) : ℂ) • (1 : Matrix α α ℂ) := fun a ha => by
      rw [hsq a ha]; congr 1; push_cast; ring1
    rw [Finset.sum_congr rfl hdiag, ← Finset.sum_smul, Complex.ofReal_sum]
  have hvar_nn : 0 ≤ τ.exp_val ((M - τ.exp_val M • (1 : HermitianMat α ℂ)) ^ 2) := by
    refine MState.exp_val_nonneg τ ?_
    rw [HermitianMat.zero_le_iff, HermitianMat.mat_pow, sq]
    nth_rw 1 [← (M - τ.exp_val M • 1).H]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hM_exp : τ.exp_val M = ∑ a ∈ S, (c a) ^ 2 := by
    change ⟪τ.M, ∑ a ∈ S, c a • Q a⟫ = _
    rw [inner_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [real_inner_smul_right]; change c a * c a = c a ^ 2; ring1
  have hM2_exp : τ.exp_val (M ^ 2) = ∑ a ∈ S, (c a) ^ 2 := by
    change (τ.m * (M ^ 2).mat).trace.re = _
    rw [hM2, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    have htr : τ.m.trace.re = 1 := τ.tr
    rw [htr, mul_one]
  have hexpand : τ.exp_val ((M - τ.exp_val M • (1 : HermitianMat α ℂ)) ^ 2) =
      τ.exp_val (M ^ 2) - (τ.exp_val M) ^ 2 := by
    have hmat : ((M - τ.exp_val M • (1 : HermitianMat α ℂ)) ^ 2).mat =
        (M ^ 2).mat - ((2 * τ.exp_val M : ℝ) : ℂ) • M.mat +
          (((τ.exp_val M) ^ 2 : ℝ) : ℂ) • (1 : Matrix α α ℂ) := by
      ext x y
      simp only [HermitianMat.mat_pow, sq, HermitianMat.mat_sub, HermitianMat.mat_smul,
        HermitianMat.mat_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Complex.real_smul, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
      ring1
    change (τ.m * ((M - τ.exp_val M • 1) ^ 2).mat).trace.re = _
    rw [hmat, Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul, Complex.add_re, Complex.sub_re,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    have htr : τ.m.trace.re = 1 := τ.tr
    change τ.exp_val (M ^ 2) - 2 * τ.exp_val M * τ.exp_val M + (τ.exp_val M) ^ 2 * τ.m.trace.re = _
    rw [htr]; ring1
  rw [hexpand, hM2_exp, hM_exp] at hvar_nn
  set T := ∑ a ∈ S, (c a) ^ 2
  have hT_nn : 0 ≤ T := Finset.sum_nonneg fun a _ => sq_nonneg _
  nlinarith

/-- Hastings cubic-square unit-weight uncertainty bound for any family of distinct 3-subsets
    `E ⊆ Powerset_3(Fin (2n))` sharing a fixed Majorana `b₀ ∉ e`:
    `∑_{e ∈ E} Tr(σ Q_e)^2 ≤ 3 n` for EVERY `n`-qubit state `σ`! -/
private lemma hastings_unit_triple_bound {n : ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (supp : ι → Finset (Fin (2 * n)))
    (hcard3 : ∀ e : ι, (supp e).card = 3)
    (hinj : Function.Injective supp)
    (Q : ι → HermitianMat (QubitVec n) ℂ)
    (hsq : ∀ e : ι, (Q e).mat * (Q e).mat = 1)
    (hcomm : ∀ e₁ e₂ : ι,
      (Q e₁).mat * (Q e₂).mat =
        ((-1 : ℂ) ^ (1 + (supp e₁ ∩ supp e₂).card)) • ((Q e₂).mat * (Q e₁).mat))
    (σ : MState (QubitVec n)) :
    ∑ e : ι, (σ.exp_val (Q e)) ^ 2 ≤ 3 * (n : ℝ) := by
  -- Step 1: For every vertex `v` and every state `τ`, `∑_{e ∋ v} Tr(τ Q_e)^2 ≤ n`.
  have hvertex_bound : ∀ (v : Fin (2 * n)) (τ : MState (QubitVec n)),
      ∑ e ∈ Finset.univ.filter (fun e : ι => v ∈ supp e), (τ.exp_val (Q e)) ^ 2 ≤ (n : ℝ) := by
    intro v τ
    have hpair_ac : ∀ u : Fin (2 * n), u ≠ v →
        ∑ e ∈ Finset.univ.filter (fun e : ι => v ∈ supp e ∧ u ∈ supp e),
          (τ.exp_val (Q e)) ^ 2 ≤ 1 := by
      intro u huv
      refine anticomm_herm_unitary_sum_sq_le_one _ Q (fun e _ => hsq e) ?_ τ
      intro e₁ he₁ e₂ he₂ hne
      have h1 := (Finset.mem_filter.mp he₁).2
      have h2 := (Finset.mem_filter.mp he₂).2
      have hsub : ({v, u} : Finset (Fin (2 * n))) ⊆ supp e₁ ∩ supp e₂ := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨h1.1, h2.1⟩
        · exact Finset.mem_inter.mpr ⟨h1.2, h2.2⟩
      have hge2 : 2 ≤ (supp e₁ ∩ supp e₂).card := by
        calc 2 = ({v, u} : Finset (Fin (2 * n))).card := (Finset.card_pair huv.symm).symm
          _ ≤ (supp e₁ ∩ supp e₂).card := Finset.card_le_card hsub
      have hlt3 : (supp e₁ ∩ supp e₂).card < 3 := by
        by_contra hge3
        have hle3 : (supp e₁ ∩ supp e₂).card ≤ 3 :=
          (Finset.card_le_card Finset.inter_subset_left).trans_eq (hcard3 e₁)
        have heq3 : (supp e₁ ∩ supp e₂).card = 3 := by omega
        have h1eq : supp e₁ ∩ supp e₂ = supp e₁ :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hcard3 e₁, heq3])
        have h2eq : supp e₁ ∩ supp e₂ = supp e₂ :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hcard3 e₂, heq3])
        exact hne (hinj (h1eq.symm.trans h2eq))
      have hint2 : (supp e₁ ∩ supp e₂).card = 2 := by omega
      have hc := hcomm e₁ e₂
      rw [hint2] at hc
      norm_num at hc
      rw [hc, neg_add_cancel]
    -- Double-count pairs `(e, u)` with `v ∈ supp e`, `u ∈ supp e`, `u ≠ v` (each `e ∋ v` has 2 such `u`)!
    have hdc : 2 * ∑ e ∈ Finset.univ.filter (fun e : ι => v ∈ supp e), (τ.exp_val (Q e)) ^ 2 =
        ∑ u ∈ Finset.univ.erase v,
          ∑ e ∈ Finset.univ.filter (fun e : ι => v ∈ supp e ∧ u ∈ supp e),
            (τ.exp_val (Q e)) ^ 2 := by
      have hrew : ∀ u ∈ Finset.univ.erase v,
          ∑ e ∈ Finset.univ.filter (fun e : ι => v ∈ supp e ∧ u ∈ supp e), (τ.exp_val (Q e)) ^ 2 =
          ∑ e ∈ Finset.univ.filter (fun e : ι => v ∈ supp e),
            if u ∈ supp e then (τ.exp_val (Q e)) ^ 2 else 0 := by
        intro u _
        rw [← Finset.sum_filter]
        congr 1; ext e; simp
      rw [Finset.sum_congr rfl hrew, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      have hv_in := (Finset.mem_filter.mp he).2
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard2 : ((Finset.univ.erase v).filter fun u => u ∈ supp e).card = 2 := by
        have heq : ((Finset.univ.erase v).filter fun u => u ∈ supp e) = (supp e).erase v := by
          ext u; simp [Finset.mem_erase, and_comm]
        rw [heq, Finset.card_erase_of_mem hv_in, hcard3 e]
      rw [hcard2]; norm_num
    have hsum_le : ∑ u ∈ Finset.univ.erase v,
        ∑ e ∈ Finset.univ.filter (fun e : ι => v ∈ supp e ∧ u ∈ supp e),
          (τ.exp_val (Q e)) ^ 2 ≤ (2 * n : ℝ) := by
      calc ∑ u ∈ Finset.univ.erase v,
            ∑ e ∈ Finset.univ.filter (fun e : ι => v ∈ supp e ∧ u ∈ supp e),
              (τ.exp_val (Q e)) ^ 2
          ≤ ∑ _u ∈ Finset.univ.erase v, (1 : ℝ) :=
            Finset.sum_le_sum fun u hu => hpair_ac u (Finset.mem_erase.mp hu).1
        _ = ((Finset.univ.erase v).card : ℝ) := by simp
        _ ≤ (2 * n : ℝ) := by
            have hle : (Finset.univ.erase v).card ≤ 2 * n := by
              calc (Finset.univ.erase v).card ≤ (Finset.univ : Finset (Fin (2 * n))).card :=
                    Finset.card_le_card (Finset.erase_subset _ _)
                _ = 2 * n := by simp
            exact_mod_cast hle
    linarith
  -- Step 2: Set `b_e := Tr(σ Q_e)`, `K := ∑_e b_e Q_e`, `K_v := ∑_{e ∋ v} b_e Q_e`, and prove
  -- Hastings' cubic square identity `K^2 = ∑_v K_v^2 - 2 (∑_e b_e^2) I`!
  let b : ι → ℝ := fun e => σ.exp_val (Q e)
  let K : HermitianMat (QubitVec n) ℂ := ∑ e : ι, b e • Q e
  let Kv : Fin (2 * n) → HermitianMat (QubitVec n) ℂ :=
    fun v => ∑ e ∈ Finset.univ.filter (fun e : ι => v ∈ supp e), b e • Q e
  have hK_mat : K.mat = ∑ e : ι, ((b e : ℝ) : ℂ) • (Q e).mat := by
    rw [HermitianMat.mat_finset_sum]
    refine Finset.sum_congr rfl fun e _ => by
      ext x y; simp [Matrix.smul_apply, Complex.real_smul]
  have hKv_mat : ∀ v : Fin (2 * n),
      (Kv v).mat = ∑ e ∈ Finset.univ.filter (fun e : ι => v ∈ supp e), ((b e : ℝ) : ℂ) • (Q e).mat := by
    intro v
    rw [HermitianMat.mat_finset_sum]
    refine Finset.sum_congr rfl fun e _ => by
      ext x y; simp [Matrix.smul_apply, Complex.real_smul]
  have hcubic : (K ^ 2).mat =
      (∑ v : Fin (2 * n), (Kv v ^ 2).mat) -
        ((2 * ∑ e : ι, (b e) ^ 2 : ℝ) : ℂ) • (1 : Matrix (QubitVec n) (QubitVec n) ℂ) := by
    -- Compute the symmetric expansion of any subset sum `(∑_{e ∈ T} b_e Q_e)^2`
    have hsq_exp : ∀ (T : Finset ι),
        (∑ e ∈ T, ((b e : ℝ) : ℂ) • (Q e).mat) * (∑ e ∈ T, ((b e : ℝ) : ℂ) • (Q e).mat) =
        ∑ e₁ ∈ T, ∑ e₂ ∈ T,
          if (supp e₁ ∩ supp e₂).card = 1 ∨ e₁ = e₂ then
            (((b e₁ : ℝ) : ℂ) * ((b e₂ : ℝ) : ℂ)) • ((Q e₁).mat * (Q e₂).mat)
          else 0 := by
      intro T
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      -- Symmetrize `(e₁, e₂)` and `(e₂, e₁)` so odd-`1 + |e₁ ∩ e₂|` pairs cancel!
      have hsym_zero : ∑ e₁ ∈ T, ∑ e₂ ∈ T,
          (if ¬ ((supp e₁ ∩ supp e₂).card = 1 ∨ e₁ = e₂) then
            (((b e₁ : ℝ) : ℂ) * ((b e₂ : ℝ) : ℂ)) • ((Q e₁).mat * (Q e₂).mat) else 0) = 0 := by
        have h2 : (2 : ℂ) • ∑ e₁ ∈ T, ∑ e₂ ∈ T,
            (if ¬ ((supp e₁ ∩ supp e₂).card = 1 ∨ e₁ = e₂) then
              (((b e₁ : ℝ) : ℂ) * ((b e₂ : ℝ) : ℂ)) • ((Q e₁).mat * (Q e₂).mat) else 0) = 0 := by
          rw [two_smul]
          nth_rw 2 [Finset.sum_comm]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun e₁ _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun e₂ _ => ?_
          have hcond_sym : (¬ ((supp e₁ ∩ supp e₂).card = 1 ∨ e₁ = e₂)) ↔
              (¬ ((supp e₂ ∩ supp e₁).card = 1 ∨ e₂ = e₁)) := by
            rw [Finset.inter_comm, eq_comm (a := e₁) (b := e₂)]
          by_cases hc : ¬ ((supp e₁ ∩ supp e₂).card = 1 ∨ e₁ = e₂)
          · rw [ite_eq_left hc, ite_eq_left (hcond_sym.mp hc)]
            have hne : e₁ ≠ e₂ := fun h => hc (Or.inr h)
            have hne1 : (supp e₁ ∩ supp e₂).card ≠ 1 := fun h => hc (Or.inl h)
            have hlt3 : (supp e₁ ∩ supp e₂).card < 3 := by
              by_contra hge3
              have hle3 : (supp e₁ ∩ supp e₂).card ≤ 3 :=
                (Finset.card_le_card Finset.inter_subset_left).trans_eq (hcard3 e₁)
              have heq3 : (supp e₁ ∩ supp e₂).card = 3 := by omega
              have h1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hcard3 e₁, heq3])
              have h2 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hcard3 e₂, heq3])
              exact hne (hinj (h1.symm.trans h2))
            have h02 : (supp e₁ ∩ supp e₂).card = 0 ∨ (supp e₁ ∩ supp e₂).card = 2 := by omega
            have hcomm' := hcomm e₁ e₂
            rcases h02 with h0 | h2
            · rw [h0] at hcomm'; norm_num at hcomm'
              rw [hcomm', mul_comm ((b e₂ : ℝ) : ℂ), smul_neg, neg_add_cancel]
            · rw [h2] at hcomm'; norm_num at hcomm'
              rw [hcomm', mul_comm ((b e₂ : ℝ) : ℂ), smul_neg, neg_add_cancel]
          · rw [ite_eq_right hc, ite_eq_right (mt hcond_sym.mpr hc), add_zero]
        exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
      have hdecomp : ∑ e₁ ∈ T, ∑ e₂ ∈ T,
          (((b e₁ : ℝ) : ℂ) * ((b e₂ : ℝ) : ℂ)) • ((Q e₁).mat * (Q e₂).mat) =
        (∑ e₁ ∈ T, ∑ e₂ ∈ T,
          if (supp e₁ ∩ supp e₂).card = 1 ∨ e₁ = e₂ then
            (((b e₁ : ℝ) : ℂ) * ((b e₂ : ℝ) : ℂ)) • ((Q e₁).mat * (Q e₂).mat) else 0) +
        (∑ e₁ ∈ T, ∑ e₂ ∈ T,
          if ¬ ((supp e₁ ∩ supp e₂).card = 1 ∨ e₁ = e₂) then
            (((b e₁ : ℝ) : ℂ) * ((b e₂ : ℝ) : ℂ)) • ((Q e₁).mat * (Q e₂).mat) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e₁ _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e₂ _ => by split_ifs <;> simp
      rw [hdecomp, hsym_zero, add_zero]
    rw [HermitianMat.mat_pow, sq, hK_mat, hsq_exp Finset.univ]
    have hsum_Kv : ∑ v : Fin (2 * n), (Kv v ^ 2).mat =
        ∑ e₁ : ι, ∑ e₂ : ι,
          (((supp e₁ ∩ supp e₂).card : ℕ) : ℂ) •
            (if (supp e₁ ∩ supp e₂).card = 1 ∨ e₁ = e₂ then
              (((b e₁ : ℝ) : ℂ) * ((b e₂ : ℝ) : ℂ)) • ((Q e₁).mat * (Q e₂).mat) else 0) := by
      have hterm : ∀ v : Fin (2 * n), (Kv v ^ 2).mat =
          ∑ e₁ : ι, ∑ e₂ : ι,
            if v ∈ supp e₁ ∩ supp e₂ then
              (if (supp e₁ ∩ supp e₂).card = 1 ∨ e₁ = e₂ then
                (((b e₁ : ℝ) : ℂ) * ((b e₂ : ℝ) : ℂ)) • ((Q e₁).mat * (Q e₂).mat) else 0)
            else 0 := by
        intro v
        rw [HermitianMat.mat_pow, sq, hKv_mat v, hsq_exp]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun e₁ _ => ?_
        by_cases h1 : v ∈ supp e₁
        · rw [ite_eq_left h1, Finset.sum_filter]
          refine Finset.sum_congr rfl fun e₂ _ => ?_
          by_cases h2 : v ∈ supp e₂ <;> simp [h1, h2]
        · rw [ite_eq_right h1]
          symm
          refine Finset.sum_eq_zero fun e₂ _ => by simp [h1]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e₂ _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const]
      have hf : (Finset.univ.filter fun v : Fin (2 * n) => v ∈ supp e₁ ∩ supp e₂) =
          supp e₁ ∩ supp e₂ := by ext v; simp
      rw [hf, ← Nat.cast_smul_eq_nsmul ℂ]
    rw [hsum_Kv]
    have hdiag_diff : ((2 * ∑ e : ι, (b e) ^ 2 : ℝ) : ℂ) • (1 : Matrix (QubitVec n) (QubitVec n) ℂ) =
        ∑ e₁ : ι, ∑ e₂ : ι,
          if e₁ = e₂ then
            (((2 : ℂ) * (((b e₁ : ℝ) : ℂ) * ((b e₂ : ℝ) : ℂ))) • ((Q e₁).mat * (Q e₂).mat))
          else 0 := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hsq]
      rw [← Finset.sum_smul]
      congr 1
      push_cast [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => by ring1
    rw [hdiag_diff, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e₂ _ => ?_
    by_cases heq : e₁ = e₂
    · subst heq
      simp only [or_true, ↓reduceIte, Finset.inter_self, hcard3 e₁]
      ext x y; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring1
    · by_cases h1 : (supp e₁ ∩ supp e₂).card = 1
      · simp [heq, h1]
      · simp [heq, h1]
  -- Step 3: Bound `Tr(σ (Kv v)^2) ≤ n * ∑_{e ∋ v} b_e^2` using spectral decomp + `hvertex_bound`!
  have hKv_sq_le : ∀ v : Fin (2 * n),
      σ.exp_val (Kv v ^ 2) ≤
        (n : ℝ) * ∑ e ∈ Finset.univ.filter (fun e : ι => v ∈ supp e), (b e) ^ 2 := by
    intro v
    set S_v := Finset.univ.filter fun e : ι => v ∈ supp e
    set C_v := (n : ℝ) * ∑ e ∈ S_v, (b e) ^ 2
    have hle_op : Kv v ^ 2 ≤ C_v • (1 : HermitianMat (QubitVec n) ℂ) := by
      rw [HermitianMat.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨(C_v • (1 : HermitianMat (QubitVec n) ℂ) - Kv v ^ 2).H.eq, fun w => ?_⟩
      by_cases hw : (∑ x : QubitVec n, ‖w x‖ ^ 2 : ℝ) = 0
      · have hw0 : w = 0 := by
          funext x
          have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => sq_nonneg (‖w y‖)).mp hw x (Finset.mem_univ x)
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
        subst hw0; simp
      · have hw_pos : 0 < (∑ x : QubitVec n, ‖w x‖ ^ 2 : ℝ) :=
          lt_of_le_of_ne (Finset.sum_nonneg fun x _ => sq_nonneg _) (Ne.symm hw)
        let normw : ℝ := Real.sqrt (∑ x : QubitVec n, ‖w x‖ ^ 2)
        have hnormw_pos : 0 < normw := Real.sqrt_pos.mpr hw_pos
        let ψ : Ket (QubitVec n) :=
          { vec := fun x => ((normw⁻¹ : ℝ) : ℂ) * w x
            normalized' := by
              have hnormw_sq : normw ^ 2 = ∑ x : QubitVec n, ‖w x‖ ^ 2 := Real.sq_sqrt hw_pos.le
              simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnormw_pos),
                mul_pow, ← Finset.mul_sum, inv_pow, hnormw_sq]
              exact inv_mul_cancel₀ hw_pos.ne' }
        -- For every eigenvector `φ` of `Kv v`, `|⟨φ, Kv v φ⟩|^2 ≤ C_v` ⇒ `‖Kv v w‖^2 ≤ C_v ‖w‖^2`!
        have heig_sq : ∀ k : QubitVec n, ((Kv v).H.eigenvalues k) ^ 2 ≤ C_v := by
          intro k
          let U := (Kv v).H.eigenvectorUnitary
          let φ : Ket (QubitVec n) :=
            { vec := fun x => U.val x k
              normalized' := by
                have hU : U.valᴴ * U.val = 1 := (Matrix.mem_unitaryGroup_iff').mp U.2
                have hkk := congrFun₂ hU k k
                simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hkk
                have hre := congrArg Complex.re hkk
                simp only [Complex.re_sum, Complex.one_re] at hre
                rw [← hre]
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re] }
          have hexp_eig : (MState.pure φ).exp_val (Kv v) = (Kv v).H.eigenvalues k := by
            have hspec : (Kv v).mat =
                U.val * Matrix.diagonal (fun j => ((Kv v).H.eigenvalues j : ℂ)) * U.valᴴ := by
              simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
                (Kv v).H.spectral_theorem
            have hUU : U.valᴴ * U.val = 1 := (Matrix.mem_unitaryGroup_iff').mp U.2
            change ((MState.pure φ).m * (Kv v).mat).trace.re = _
            have hmat : (MState.pure φ).m = U.val * Matrix.single k k 1 * U.valᴴ := by
              ext x y
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
              rw [Finset.sum_eq_single k]
              · rw [Finset.sum_eq_single k]
                · rw [ite_eq_left ⟨rfl, rfl⟩, mul_one]; rfl
                · intro l _ hl; simp [hl.symm]
                · simp
              · intro j _ hj
                exact mul_eq_zero_of_left (Finset.sum_eq_zero fun l _ => by simp [hj.symm]) _
              · simp
            rw [hmat]
            conv_lhs => rw [hspec]
            have hcyc : (U.val * Matrix.single k k 1 * U.valᴴ *
                (U.val * Matrix.diagonal (fun j => ((Kv v).H.eigenvalues j : ℂ)) * U.valᴴ)).trace =
                (Matrix.single k k 1 * Matrix.diagonal (fun j => ((Kv v).H.eigenvalues j : ℂ))).trace := by
              calc (U.val * Matrix.single k k 1 * U.valᴴ *
                    (U.val * Matrix.diagonal (fun j => ((Kv v).H.eigenvalues j : ℂ)) * U.valᴴ)).trace
                  = (U.val * Matrix.single k k 1 * (U.valᴴ * U.val) *
                      Matrix.diagonal (fun j => ((Kv v).H.eigenvalues j : ℂ)) * U.valᴴ).trace := by
                    simp only [Matrix.mul_assoc]
                _ = (U.valᴴ * (U.val * Matrix.single k k 1 *
                      Matrix.diagonal (fun j => ((Kv v).H.eigenvalues j : ℂ)))).trace := by
                    rw [hUU, Matrix.mul_one, Matrix.trace_mul_cycle]; simp only [Matrix.mul_assoc]
                _ = ((U.valᴴ * U.val) * (Matrix.single k k 1 *
                      Matrix.diagonal (fun j => ((Kv v).H.eigenvalues j : ℂ)))).trace := by
                    simp only [Matrix.mul_assoc]
                _ = _ := by rw [hUU, Matrix.one_mul]
            rw [hcyc]
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single, Complex.re_sum]
            rw [Finset.sum_eq_single k]
            · rw [Finset.sum_eq_single k]
              · simp
              · intro i _ hi; simp [hi.symm]
              · simp
            · intro x _ hx; refine Finset.sum_eq_zero fun i _ => by simp [hx.symm]
            · simp
          have hcs : ((MState.pure φ).exp_val (Kv v)) ^ 2 ≤ C_v := by
            have hlin : (MState.pure φ).exp_val (Kv v) =
                ∑ e ∈ S_v, b e * (MState.pure φ).exp_val (Q e) := by
              change ⟪(MState.pure φ).M, ∑ e ∈ S_v, b e • Q e⟫ = _
              rw [inner_sum]
              refine Finset.sum_congr rfl fun e _ => by rw [real_inner_smul_right]; rfl
            rw [hlin]
            calc (∑ e ∈ S_v, b e * (MState.pure φ).exp_val (Q e)) ^ 2
                ≤ (∑ e ∈ S_v, (b e) ^ 2) * ∑ e ∈ S_v, ((MState.pure φ).exp_val (Q e)) ^ 2 :=
                  Finset.sum_mul_sq_le_sq_mul_sq S_v b (fun e => (MState.pure φ).exp_val (Q e))
              _ ≤ (∑ e ∈ S_v, (b e) ^ 2) * (n : ℝ) :=
                  mul_le_mul_of_nonneg_left (hvertex_bound v (MState.pure φ))
                    (Finset.sum_nonneg fun e _ => sq_nonneg _)
              _ = C_v := mul_comm _ _
          rwa [hexp_eig] at hcs
        -- Now evaluate the quadratic form in the eigenbasis `U` of `Kv v`!
        let U := (Kv v).H.eigenvectorUnitary
        have hspec : (Kv v).mat =
            U.val * Matrix.diagonal (fun j => ((Kv v).H.eigenvalues j : ℂ)) * U.valᴴ := by
          simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
            (Kv v).H.spectral_theorem
        have hUU : U.valᴴ * U.val = 1 := (Matrix.mem_unitaryGroup_iff').mp U.2
        have hUUt : U.val * U.valᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp U.2
        have hspec2 : (Kv v ^ 2).mat =
            U.val * Matrix.diagonal (fun j => (((Kv v).H.eigenvalues j) ^ 2 : ℂ)) * U.valᴴ := by
          let D : Matrix (QubitVec n) (QubitVec n) ℂ :=
            Matrix.diagonal (fun j => ((Kv v).H.eigenvalues j : ℂ))
          have hspec' : (Kv v).mat = U.val * D * U.valᴴ := hspec
          rw [HermitianMat.mat_pow, sq]
          conv_lhs => rw [hspec']
          calc U.val * D * U.valᴴ * (U.val * D * U.valᴴ)
              = U.val * D * (U.valᴴ * U.val) * D * U.valᴴ := by simp only [Matrix.mul_assoc]
            _ = U.val * (D * D) * U.valᴴ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = U.val * Matrix.diagonal (fun j => (((Kv v).H.eigenvalues j) ^ 2 : ℂ)) * U.valᴴ := by
                dsimp only [D]
                rw [Matrix.diagonal_mul_diagonal]
                congr 2; congr 1; funext j; ring1
        have hdiff_mat : (C_v • (1 : HermitianMat (QubitVec n) ℂ) - Kv v ^ 2).mat =
            U.val * Matrix.diagonal (fun j => ((C_v - ((Kv v).H.eigenvalues j) ^ 2 : ℝ) : ℂ)) * U.valᴴ := by
          have h1 : (C_v • (1 : HermitianMat (QubitVec n) ℂ)).mat =
              U.val * Matrix.diagonal (fun _ : QubitVec n => (C_v : ℂ)) * U.valᴴ := by
            rw [show Matrix.diagonal (fun _ : QubitVec n => (C_v : ℂ)) = (C_v : ℂ) • (1 : Matrix _ _ ℂ) by
              ext x y; by_cases h : x = y <;> simp [h]]
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUUt]
            ext x y; simp [Matrix.smul_apply, Complex.real_smul]
          rw [HermitianMat.mat_sub, h1, hspec2, ← Matrix.sub_mul, ← Matrix.mul_sub]
          congr 2
          ext x y
          by_cases hxy : x = y <;> simp [hxy]
        rw [hdiff_mat]
        let y := U.valᴴ *ᵥ w
        have hquad : star w ⬝ᵥ ((U.val * Matrix.diagonal (fun j => ((C_v - ((Kv v).H.eigenvalues j) ^ 2 : ℝ) : ℂ)) * U.valᴴ) *ᵥ w) =
            ∑ j : QubitVec n, ((C_v - ((Kv v).H.eigenvalues j) ^ 2 : ℝ) : ℂ) * (star (y j) * y j) := by
          have hmv : (U.val * Matrix.diagonal (fun j => ((C_v - ((Kv v).H.eigenvalues j) ^ 2 : ℝ) : ℂ)) * U.valᴴ) *ᵥ w =
              U.val *ᵥ (Matrix.diagonal (fun j => ((C_v - ((Kv v).H.eigenvalues j) ^ 2 : ℝ) : ℂ)) *ᵥ y) := by
            simp only [y, ← Matrix.mulVec_mulVec]
          rw [hmv, Matrix.dotProduct_mulVec]
          have hst : star w ᵥ* U.val = star y := by
            ext j
            simp only [y, Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply,
              Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
            refine Finset.sum_congr rfl fun x _ => by ring1
          rw [hst]
          simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
          refine Finset.sum_congr rfl fun j _ => by ring1
        rw [hquad]
        refine Finset.sum_nonneg fun j _ => ?_
        have h1 : (0 : ℂ) ≤ ((C_v - ((Kv v).H.eigenvalues j) ^ 2 : ℝ) : ℂ) := by
          exact_mod_cast sub_nonneg.mpr (heig_sq j)
        have h2 : (0 : ℂ) ≤ star (y j) * y j := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj]
          exact_mod_cast Complex.normSq_nonneg _
        exact mul_nonneg h1 h2
    have hnn := MState.exp_val_nonneg σ (sub_nonneg.mpr hle_op)
    change 0 ≤ ⟪σ.M, C_v • (1 : HermitianMat (QubitVec n) ℂ) - Kv v ^ 2⟫ at hnn
    rw [inner_sub_right, real_inner_smul_right] at hnn
    have h1 : ⟪σ.M, (1 : HermitianMat (QubitVec n) ℂ)⟫ = 1 := by simp [MState.tr]
    rw [h1, mul_one] at hnn
    change ⟪σ.M, Kv v ^ 2⟫ ≤ C_v
    linarith
  -- Step 4: Combine `hcubic`, `hKv_sq_le`, and `(Tr(σ K))^2 ≤ Tr(σ K^2)`!
  have hK_sq_exp : σ.exp_val (K ^ 2) =
      (∑ v : Fin (2 * n), σ.exp_val (Kv v ^ 2)) - 2 * ∑ e : ι, (b e) ^ 2 := by
    change (σ.m * (K ^ 2).mat).trace.re = _
    rw [hcubic, Matrix.mul_sub, Matrix.mul_sum, Matrix.mul_smul, Matrix.mul_one,
      Matrix.trace_sub, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
      Complex.sub_re, Complex.re_sum, Complex.re_ofReal_mul]
    have htr : σ.m.trace.re = 1 := σ.tr
    rw [htr, mul_one]; rfl
  have hK_exp : σ.exp_val K = ∑ e : ι, (b e) ^ 2 := by
    change ⟪σ.M, ∑ e : ι, b e • Q e⟫ = _
    rw [inner_sum]
    refine Finset.sum_congr rfl fun e _ => by rw [real_inner_smul_right]; change b e * b e = b e ^ 2; ring1
  have hvar : (σ.exp_val K) ^ 2 ≤ σ.exp_val (K ^ 2) := by
    have hnn : 0 ≤ σ.exp_val ((K - σ.exp_val K • (1 : HermitianMat (QubitVec n) ℂ)) ^ 2) := by
      refine MState.exp_val_nonneg σ ?_
      rw [HermitianMat.zero_le_iff, HermitianMat.mat_pow, sq]
      nth_rw 1 [← (K - σ.exp_val K • 1).H]
      exact Matrix.posSemidef_conjTranspose_mul_self _
    have hexp : σ.exp_val ((K - σ.exp_val K • (1 : HermitianMat (QubitVec n) ℂ)) ^ 2) =
        σ.exp_val (K ^ 2) - (σ.exp_val K) ^ 2 := by
      have hmat : ((K - σ.exp_val K • (1 : HermitianMat (QubitVec n) ℂ)) ^ 2).mat =
          (K ^ 2).mat - ((2 * σ.exp_val K : ℝ) : ℂ) • K.mat +
            (((σ.exp_val K) ^ 2 : ℝ) : ℂ) • (1 : Matrix (QubitVec n) (QubitVec n) ℂ) := by
        ext x y
        simp only [HermitianMat.mat_pow, sq, HermitianMat.mat_sub, HermitianMat.mat_smul,
          HermitianMat.mat_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          Complex.real_smul, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
        ring1
      change (σ.m * ((K - σ.exp_val K • 1) ^ 2).mat).trace.re = _
      rw [hmat, Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub,
        Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_smul,
        smul_eq_mul, smul_eq_mul, Complex.add_re, Complex.sub_re,
        Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      have htr : σ.m.trace.re = 1 := σ.tr
      change σ.exp_val (K ^ 2) - 2 * σ.exp_val K * σ.exp_val K + (σ.exp_val K) ^ 2 * σ.m.trace.re = _
      rw [htr]; ring1
    linarith
  have hsum_Kv_le : ∑ v : Fin (2 * n), σ.exp_val (Kv v ^ 2) ≤
      3 * (n : ℝ) * ∑ e : ι, (b e) ^ 2 := by
    calc ∑ v : Fin (2 * n), σ.exp_val (Kv v ^ 2)
        ≤ ∑ v : Fin (2 * n), (n : ℝ) * ∑ e ∈ Finset.univ.filter (fun e : ι => v ∈ supp e), (b e) ^ 2 :=
          Finset.sum_le_sum fun v _ => hKv_sq_le v
      _ = (n : ℝ) * ∑ v : Fin (2 * n), ∑ e : ι, if v ∈ supp e then (b e) ^ 2 else 0 := by
          rw [← Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun v _ => Finset.sum_filter _ _
      _ = (n : ℝ) * ∑ e : ι, ∑ v : Fin (2 * n), if v ∈ supp e then (b e) ^ 2 else 0 := by
          rw [Finset.sum_comm]
      _ = (n : ℝ) * ∑ e : ι, 3 * (b e) ^ 2 := by
          congr 1; refine Finset.sum_congr rfl fun e _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hf : (Finset.univ.filter fun v : Fin (2 * n) => v ∈ supp e) = supp e := by ext v; simp
          rw [hf, hcard3 e]; norm_num
      _ = 3 * (n : ℝ) * ∑ e : ι, (b e) ^ 2 := by rw [← Finset.mul_sum]; ring1
  set S_tot := ∑ e : ι, (b e) ^ 2
  have hS_nn : 0 ≤ S_tot := Finset.sum_nonneg fun e _ => sq_nonneg _
  rw [hK_exp, hK_sq_exp] at hvar
  have hquad : S_tot ^ 2 ≤ (3 * (n : ℝ) - 2) * S_tot := by linarith
  nlinarith

/-- Embed an `MState (HalfFilled n)` into an `n`-qubit `MState (QubitVec n)` supported strictly on
    the half-filled sector via `sectorEmbed n`. -/
def embedHalfFilledState {n : ℕ} (σ : MState (HalfFilled n)) : MState (QubitVec n) where
  M := σ.M.conj (sectorEmbed n)
  nonneg := HermitianMat.conj_nonneg (sectorEmbed n) σ.nonneg
  tr := by
    rw [HermitianMat.trace_eq_re_trace, HermitianMat.conj_apply_mat, Matrix.trace_mul_cycle,
      sectorEmbed_isometry, Matrix.one_mul]
    exact σ.tr

lemma exp_val_embedHalfFilledState {n : ℕ} (σ : MState (HalfFilled n))
    (A : HermitianMat (QubitVec n) ℂ) :
    (embedHalfFilledState σ).exp_val A = σ.exp_val (sectorRestrictHerm n A) := by
  have hmat : (sectorEmbed n)ᴴ * A.mat * sectorEmbed n = sectorRestrict n A.mat := by
    ext x y
    rw [Matrix.mul_apply, Finset.sum_eq_single y.val]
    · rw [Matrix.mul_apply, Finset.sum_eq_single x.val]
      · simp [sectorEmbed, sectorRestrict]
      · intro j _ hj; simp [sectorEmbed, hj]
      · simp
    · intro z _ hz; simp [sectorEmbed, hz]
    · simp
  change ((sectorEmbed n * σ.m * (sectorEmbed n)ᴴ) * A.mat).trace.re =
    (σ.m * sectorRestrict n A.mat).trace.re
  congr 1
  calc ((sectorEmbed n * σ.m * (sectorEmbed n)ᴴ) * A.mat).trace
      = (sectorEmbed n * (σ.m * ((sectorEmbed n)ᴴ * A.mat))).trace := by simp only [Matrix.mul_assoc]
    _ = (σ.m * ((sectorEmbed n)ᴴ * A.mat) * sectorEmbed n).trace := Matrix.trace_mul_comm _ _
    _ = (σ.m * ((sectorEmbed n)ᴴ * A.mat * sectorEmbed n)).trace := by simp only [Matrix.mul_assoc]
    _ = (σ.m * sectorRestrict n A.mat).trace := by rw [hmat]

private lemma sum_smul_mul_four {α : Type*} [Fintype α] [DecidableEq α]
    {ι₁ ι₂ ι₃ ι₄ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄]
    (c₁ : ι₁ → ℂ) (A₁ : ι₁ → Matrix α α ℂ)
    (c₂ : ι₂ → ℂ) (A₂ : ι₂ → Matrix α α ℂ)
    (c₃ : ι₃ → ℂ) (A₃ : ι₃ → Matrix α α ℂ)
    (c₄ : ι₄ → ℂ) (A₄ : ι₄ → Matrix α α ℂ) :
    (∑ p, c₁ p • A₁ p) * (∑ q, c₂ q • A₂ q) * (∑ i, c₃ i • A₃ i) * (∑ z, c₄ z • A₄ z) =
    ∑ z, ∑ i, ∑ p, ∑ q, (c₁ p * c₂ q * c₃ i * c₄ z) • (A₁ p * A₂ q * A₃ i * A₄ z) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1; ring1

/-- **Star uncertainty bound for mode-0 doubles (`eq:star-uncertainty`, `app_pool_lower.tex` L44–52):**
    For every mixed state `σ` on the half-filled sector (and in fact any `n`-qubit state),
    `∑_{s : StarDouble n} Tr(σ G_s)^2 ≤ (3 / 4) * n ≤ n`. -/
theorem star_uncertainty_doubles {n : ℕ} (σ : MState (HalfFilled n)) :
    ∑ s : StarDouble n, (σ.exp_val (starG n s)) ^ 2 ≤ (3 / 4 : ℝ) * (n : ℝ) := by
  -- Work on the embedded `n`-qubit state `τ := embedHalfFilledState σ`.
  let τ : MState (QubitVec n) := embedHalfFilledState σ
  have hτ_eq : ∀ s : StarDouble n, σ.exp_val (starG n s) = τ.exp_val (starGFull n s) :=
    fun s => (exp_val_embedHalfFilledState σ (starGFull n s)).symm
  simp_rw [hτ_eq]
  -- Expand each `starGFull n s = F_s + F_s†` into 8 Majorana quartics with coefficient `± 1/8`!
  let maj : Fin n → Fin 2 → Fin (2 * n) := fun m b => ⟨2 * m.val + b.val, by omega⟩
  have hmaj_inj : ∀ m₁ b₁ m₂ b₂, maj m₁ b₁ = maj m₂ b₂ → m₁ = m₂ ∧ b₁ = b₂ := by
    intro m₁ b₁ m₂ b₂ h
    have hv := congrArg Fin.val h; dsimp [maj] at hv
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  let quartOf : StarDouble n → Fin 2 → Fin 2 → Fin 2 → Fin 2 → HermitianMat (QubitVec n) ℂ :=
    fun s b0 bi bp bq =>
      let m0 : Fin n := ⟨0, s.zero_lt⟩
      have h0i : m0 ≠ s.i := fun h => s.hi_pos.ne' (congrArg Fin.val h).symm
      have h0p : m0 ≠ s.p := fun h => s.zero_lt_p.ne' (congrArg Fin.val h).symm
      have h0q : m0 ≠ s.q := fun h => s.zero_lt_q.ne' (congrArg Fin.val h).symm
      have hip : s.i ≠ s.p := fun h => s.i_lt_p.ne (congrArg Fin.val h)
      have hiq : s.i ≠ s.q := fun h => s.i_lt_q.ne (congrArg Fin.val h)
      have hpq : s.p ≠ s.q := fun h => s.hpq.ne (congrArg Fin.val h)
      mkHerm (quarticMaj (maj s.p bp) (maj s.q bq) (maj s.i bi) (maj m0 b0))
        (quarticMaj_hermitian
          (fun h => hpq (hmaj_inj _ _ _ _ h).1)
          (fun h => hip.symm (hmaj_inj _ _ _ _ h).1)
          (fun h => h0p.symm (hmaj_inj _ _ _ _ h).1)
          (fun h => hiq.symm (hmaj_inj _ _ _ _ h).1)
          (fun h => h0q.symm (hmaj_inj _ _ _ _ h).1)
          (fun h => h0i.symm (hmaj_inj _ _ _ _ h).1))
  -- Real sign `coeff (bp, bq, bi, b0) = Re((-I)^{bp+bq} * I^{bi+b0}) ∈ {-1, 0, +1}`:
  -- nonzero (`±1`) iff `(b0 + bi + bp + bq) % 2 = 0`!
  let coeffC : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ := fun b0 bi bp bq =>
    (-Complex.I) ^ bp.val * (-Complex.I) ^ bq.val * Complex.I ^ bi.val * Complex.I ^ b0.val
  let coeffR : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ := fun b0 bi bp bq => (coeffC b0 bi bp bq).re
  have hcoeff_sum : ∀ b0 bi bp bq : Fin 2,
      coeffC b0 bi bp bq + star (coeffC b0 bi bp bq) = ((2 * coeffR b0 bi bp bq : ℝ) : ℂ) := by
    intro b0 bi bp bq
    dsimp [coeffR]
    change coeffC b0 bi bp bq + starRingEnd ℂ (coeffC b0 bi bp bq) = _
    rw [Complex.add_conj]
  have hcoeff_sq : ∀ b0 bi bp bq : Fin 2,
      (coeffR b0 bi bp bq) ^ 2 =
        if (b0.val + bi.val + bp.val + bq.val) % 2 = 0 then (1 : ℝ) else 0 := by
    intro b0 bi bp bq
    fin_cases b0 <;> fin_cases bi <;> fin_cases bp <;> fin_cases bq <;>
      simp [coeffR, coeffC]
  -- Exact expansion `starGFull n s = (1/8) * ∑_{b0,bi,bp,bq} coeffR • quartOf s b0 bi bp bq`!
  have hexp_G : ∀ s : StarDouble n,
      (starGFull n s).mat =
        ∑ b0 : Fin 2, ∑ bi : Fin 2, ∑ bp : Fin 2, ∑ bq : Fin 2,
          (((1 / 8 : ℝ) * coeffR b0 bi bp bq : ℝ) : ℂ) • (quartOf s b0 bi bp bq).mat := by
    intro s
    let m0 : Fin n := ⟨0, s.zero_lt⟩
    have hAnn : ∀ m : Fin n, fermiAnn n m =
        ∑ b : Fin 2, (((1 / 2 : ℂ) * Complex.I ^ b.val)) • majoranaMat n (maj m b) := by
      intro m; rw [Fin.sum_univ_two]; unfold fermiAnn
      simp only [maj, Fin.val_zero, Fin.val_one, add_zero, pow_zero, pow_one, mul_one,
        smul_add, smul_smul]
    have hCre : ∀ m : Fin n, fermiCre n m =
        ∑ b : Fin 2, (((1 / 2 : ℂ) * (-Complex.I) ^ b.val)) • majoranaMat n (maj m b) := by
      intro m; rw [Fin.sum_univ_two, fermiCre_eq]
      simp only [maj, Fin.val_zero, Fin.val_one, add_zero, pow_zero, pow_one, mul_one,
        sub_eq_add_neg, smul_add, mul_neg, neg_smul, smul_neg, smul_smul]
    have hF : poolF n s.toPoolGate =
        ∑ b0 : Fin 2, ∑ bi : Fin 2, ∑ bp : Fin 2, ∑ bq : Fin 2,
          ((1 / 16 : ℂ) * coeffC b0 bi bp bq) • (quartOf s b0 bi bp bq).mat := by
      change fermiCre n s.p * fermiCre n s.q * fermiAnn n s.i * fermiAnn n m0 = _
      rw [hCre s.p, hCre s.q, hAnn s.i, hAnn m0, sum_smul_mul_four]
      refine Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun bi _ =>
        Finset.sum_congr rfl fun bp _ => Finset.sum_congr rfl fun bq _ => ?_
      refine congrArg (· • (quartOf s b0 bi bp bq).mat) ?_
      dsimp [coeffC]; ring1
    change poolF n s.toPoolGate + (poolF n s.toPoolGate)ᴴ = _
    rw [hF, Matrix.conjTranspose_sum]
    simp_rw [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, (quartOf s _ _ _ _).H.eq]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b0 _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun bi _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun bp _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun bq _ => ?_
    rw [← add_smul]
    refine congrArg (· • (quartOf s b0 bi bp bq).mat) ?_
    have h16 : star (1 / 16 : ℂ) = (1 / 16 : ℂ) := by simp
    rw [star_mul', h16, ← mul_add, hcoeff_sum]
    push_cast; ring1
  -- Now Cauchy-Schwarz over the 8 nonzero `(b0, bi, bp, bq)` tuples per `s`!
  -- Each `(b0, bi, bp)` uniquely determines the parity-matching `bq : Fin 2` via `b0 + bi + bp`!
  let matchBq : Fin 2 → Fin 2 → Fin 2 → Fin 2 := fun b0 bi bp =>
    if (b0.val + bi.val + bp.val) % 2 = 0 then 0 else 1
  have hmatch_even : ∀ b0 bi bp : Fin 2,
      (b0.val + bi.val + bp.val + (matchBq b0 bi bp).val) % 2 = 0 := by
    intro b0 bi bp; fin_cases b0 <;> fin_cases bi <;> fin_cases bp <;> decide
  have hmatch_uniq : ∀ b0 bi bp bq : Fin 2,
      (b0.val + bi.val + bp.val + bq.val) % 2 = 0 ↔ bq = matchBq b0 bi bp := by
    intro b0 bi bp bq; fin_cases b0 <;> fin_cases bi <;> fin_cases bp <;> fin_cases bq <;> decide
  have hexp_val_G : ∀ s : StarDouble n,
      (τ.exp_val (starGFull n s)) ^ 2 ≤
        (1 / 8 : ℝ) * ∑ b0 : Fin 2, ∑ bi : Fin 2, ∑ bp : Fin 2,
          (τ.exp_val (quartOf s b0 bi bp (matchBq b0 bi bp))) ^ 2 := by
    intro s
    have hlin : τ.exp_val (starGFull n s) =
        ∑ p : Fin 2 × Fin 2 × Fin 2,
          ((1 / 8 : ℝ) * coeffR p.1 p.2.1 p.2.2 (matchBq p.1 p.2.1 p.2.2)) *
            τ.exp_val (quartOf s p.1 p.2.1 p.2.2 (matchBq p.1 p.2.1 p.2.2)) := by
      change (τ.m * (starGFull n s).mat).trace.re = _
      rw [hexp_G s]
      simp_rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, Matrix.mul_smul,
        Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun bi _ =>
        Finset.sum_congr rfl fun bp _ => ?_
      rw [Finset.sum_eq_single (matchBq b0 bi bp)]
      · rfl
      · intro bq _ hne
        have hodd : (b0.val + bi.val + bp.val + bq.val) % 2 ≠ 0 :=
          mt (hmatch_uniq b0 bi bp bq).mp hne
        have h0 : coeffR b0 bi bp bq = 0 := by
          have hsq0 := hcoeff_sq b0 bi bp bq
          rw [ite_eq_right hodd] at hsq0
          exact sq_eq_zero_iff.mp hsq0
        simp [h0]
      · simp
    rw [hlin]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 2 × Fin 2 × Fin 2))
      (fun p => (1 / 8 : ℝ) * coeffR p.1 p.2.1 p.2.2 (matchBq p.1 p.2.1 p.2.2))
      (fun p => τ.exp_val (quartOf s p.1 p.2.1 p.2.2 (matchBq p.1 p.2.1 p.2.2)))
    have hwt : ∑ p : Fin 2 × Fin 2 × Fin 2,
        ((1 / 8 : ℝ) * coeffR p.1 p.2.1 p.2.2 (matchBq p.1 p.2.1 p.2.2)) ^ 2 = 1 / 8 := by
      have hterm : ∀ p : Fin 2 × Fin 2 × Fin 2,
          ((1 / 8 : ℝ) * coeffR p.1 p.2.1 p.2.2 (matchBq p.1 p.2.1 p.2.2)) ^ 2 = 1 / 64 := by
        intro p
        rw [mul_pow, hcoeff_sq, ite_eq_left (hmatch_even p.1 p.2.1 p.2.2)]
        norm_num
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      norm_num
    rw [hwt] at hcs
    simpa only [Fintype.sum_prod_type] using hcs
  -- Group by `b0 : Fin 2` and apply `hastings_unit_triple_bound` to each fixed `b0`!
  have hfixed_b0 : ∀ b0 : Fin 2,
      ∑ s : StarDouble n, ∑ bi : Fin 2, ∑ bp : Fin 2,
        (τ.exp_val (quartOf s b0 bi bp (matchBq b0 bi bp))) ^ 2 ≤ 3 * (n : ℝ) := by
    intro b0
    by_cases hn0 : n = 0
    · subst hn0
      have hemp : IsEmpty (StarDouble 0) := ⟨fun s => by exact Fin.elim0 s.i⟩
      simp
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
    let b0_idx : Fin (2 * n) := maj ⟨0, hnpos⟩ b0
    let Idx := StarDouble n × Fin 2 × Fin 2
    let supp : Idx → Finset (Fin (2 * n)) := fun ⟨s, bi, bp⟩ =>
      {maj s.i bi, maj s.p bp, maj s.q (matchBq b0 bi bp)}
    have hcard3 : ∀ e : Idx, (supp e).card = 3 := by
      rintro ⟨s, bi, bp⟩
      have hip : maj s.i bi ≠ maj s.p bp := fun h => by
        have := congrArg Fin.val (hmaj_inj _ _ _ _ h).1; have := s.hi_occ; have := s.hp_virt; omega
      have hiq : maj s.i bi ≠ maj s.q (matchBq b0 bi bp) := fun h => by
        have := congrArg Fin.val (hmaj_inj _ _ _ _ h).1; have := s.hi_occ; have := s.hp_virt; have := s.hpq; omega
      have hpq : maj s.p bp ≠ maj s.q (matchBq b0 bi bp) := fun h => by
        have := congrArg Fin.val (hmaj_inj _ _ _ _ h).1; have := s.hpq; omega
      simp [supp, Finset.card_insert_of_notMem, hip, hiq, hpq]
    have hb0_not : ∀ e : Idx, b0_idx ∉ supp e := by
      rintro ⟨s, bi, bp⟩ hmem
      simp only [supp, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h
      · have := congrArg Fin.val (hmaj_inj _ _ _ _ h).1; dsimp at this; have := s.hi_pos; omega
      · have := congrArg Fin.val (hmaj_inj _ _ _ _ h).1; dsimp at this; have := s.hi_pos; have := s.hi_occ; have := s.hp_virt; omega
      · have := congrArg Fin.val (hmaj_inj _ _ _ _ h).1; dsimp at this; have := s.hi_pos; have := s.hi_occ; have := s.hp_virt; have := s.hpq; omega
    have hinj : Function.Injective supp := by
      rintro ⟨s₁, bi₁, bp₁⟩ ⟨s₂, bi₂, bp₂⟩ heq
      have hdiv : ∀ m b, (maj m b).val / 2 = m.val := fun m b => by dsimp [maj]; omega
      have hmem1 : maj s₁.i bi₁ ∈ supp (s₂, bi₂, bp₂) := heq ▸ by simp [supp]
      simp only [supp, Finset.mem_insert, Finset.mem_singleton] at hmem1
      have hi_eq : s₁.i = s₂.i ∧ bi₁ = bi₂ := by
        rcases hmem1 with h | h | h
        · exact hmaj_inj _ _ _ _ h
        · have := congrArg Fin.val (hmaj_inj _ _ _ _ h).1; have := s₁.hi_occ; have := s₂.hp_virt; omega
        · have := congrArg Fin.val (hmaj_inj _ _ _ _ h).1; have := s₁.hi_occ; have := s₂.hp_virt; have := s₂.hpq; omega
      have hmem_p : maj s₁.p bp₁ ∈ supp (s₂, bi₂, bp₂) := heq ▸ by simp [supp]
      simp only [supp, Finset.mem_insert, Finset.mem_singleton] at hmem_p
      have hmem_q : maj s₁.q (matchBq b0 bi₁ bp₁) ∈ supp (s₂, bi₂, bp₂) := heq ▸ by simp [supp]
      simp only [supp, Finset.mem_insert, Finset.mem_singleton] at hmem_q
      have hp_cases : (s₁.p = s₂.p ∧ bp₁ = bp₂) ∨ (s₁.p = s₂.q) := by
        rcases hmem_p with h | h | h
        · have := congrArg Fin.val (hmaj_inj _ _ _ _ h).1; have := s₁.hp_virt; have := s₂.hi_occ; omega
        · exact Or.inl (hmaj_inj _ _ _ _ h)
        · exact Or.inr (hmaj_inj _ _ _ _ h).1
      have hq_cases : s₁.q = s₂.p ∨ s₁.q = s₂.q := by
        rcases hmem_q with h | h | h
        · have := congrArg Fin.val (hmaj_inj _ _ _ _ h).1; have := s₁.hp_virt; have := s₁.hpq; have := s₂.hi_occ; omega
        · exact Or.inl (hmaj_inj _ _ _ _ h).1
        · exact Or.inr (hmaj_inj _ _ _ _ h).1
      have hp_eq : s₁.p = s₂.p ∧ bp₁ = bp₂ := by
        rcases hp_cases with h | h
        · exact h
        · rcases hq_cases with hq | hq
          · have := s₁.hpq; have := s₂.hpq; rw [h, hq] at *; omega
          · have := s₁.hpq; rw [h, hq] at *; omega
      have hq_eq : s₁.q = s₂.q := by
        rcases hq_cases with hq | hq
        · have := s₁.hpq; rw [hp_eq.1, hq] at *; omega
        · exact hq
      have hs_eq : s₁ = s₂ := by
        cases s₁; cases s₂
        simp only at hi_eq hp_eq hq_eq
        rcases hi_eq with ⟨rfl, _⟩; rcases hp_eq with ⟨rfl, _⟩; subst hq_eq; rfl
      exact Prod.ext hs_eq (Prod.ext hi_eq.2 hp_eq.2)
    let Q : Idx → HermitianMat (QubitVec n) ℂ :=
      fun ⟨s, bi, bp⟩ => quartOf s b0 bi bp (matchBq b0 bi bp)
    have hsq : ∀ e : Idx, (Q e).mat * (Q e).mat = 1 := by
      rintro ⟨s, bi, bp⟩
      let m0 : Fin n := ⟨0, s.zero_lt⟩
      have h0i : m0 ≠ s.i := fun h => s.hi_pos.ne' (congrArg Fin.val h).symm
      have h0p : m0 ≠ s.p := fun h => s.zero_lt_p.ne' (congrArg Fin.val h).symm
      have h0q : m0 ≠ s.q := fun h => s.zero_lt_q.ne' (congrArg Fin.val h).symm
      have hip : s.i ≠ s.p := fun h => s.i_lt_p.ne (congrArg Fin.val h)
      have hiq : s.i ≠ s.q := fun h => s.i_lt_q.ne (congrArg Fin.val h)
      have hpq : s.p ≠ s.q := fun h => s.hpq.ne (congrArg Fin.val h)
      exact quarticMaj_sq_one
        (fun h => hpq (hmaj_inj _ _ _ _ h).1)
        (fun h => hip.symm (hmaj_inj _ _ _ _ h).1)
        (fun h => h0p.symm (hmaj_inj _ _ _ _ h).1)
        (fun h => hiq.symm (hmaj_inj _ _ _ _ h).1)
        (fun h => h0q.symm (hmaj_inj _ _ _ _ h).1)
        (fun h => h0i.symm (hmaj_inj _ _ _ _ h).1)
    have hcomm : ∀ e₁ e₂ : Idx,
        (Q e₁).mat * (Q e₂).mat =
          ((-1 : ℂ) ^ (1 + (supp e₁ ∩ supp e₂).card)) • ((Q e₂).mat * (Q e₁).mat) := by
      rintro ⟨s₁, bi₁, bp₁⟩ ⟨s₂, bi₂, bp₂⟩
      let m0 : Fin n := ⟨0, hnpos⟩
      have hne : ∀ (s : StarDouble n) (bi bp : Fin 2),
          maj s.p bp ≠ maj s.q (matchBq b0 bi bp) ∧
          maj s.p bp ≠ maj s.i bi ∧
          maj s.p bp ≠ maj m0 b0 ∧
          maj s.q (matchBq b0 bi bp) ≠ maj s.i bi ∧
          maj s.q (matchBq b0 bi bp) ≠ maj m0 b0 ∧
          maj s.i bi ≠ maj m0 b0 := by
        intro s bi bp
        refine ⟨fun h => s.hpq.ne (congrArg Fin.val (hmaj_inj _ _ _ _ h).1),
          fun h => s.i_lt_p.ne' (congrArg Fin.val (hmaj_inj _ _ _ _ h).1),
          fun h => s.zero_lt_p.ne' (congrArg Fin.val (hmaj_inj _ _ _ _ h).1),
          fun h => s.i_lt_q.ne' (congrArg Fin.val (hmaj_inj _ _ _ _ h).1),
          fun h => s.zero_lt_q.ne' (congrArg Fin.val (hmaj_inj _ _ _ _ h).1),
          fun h => s.hi_pos.ne' (congrArg Fin.val (hmaj_inj _ _ _ _ h).1)⟩
      have h1 := hne s₁ bi₁ bp₁
      have h2 := hne s₂ bi₂ bp₂
      have hc := quarticMaj_comm h2.1 h2.2.1 h2.2.2.1 h2.2.2.2.1 h2.2.2.2.2.1 h2.2.2.2.2.2
        h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1 h1.2.2.2.2.2
      have hinter_eq : (({maj s₂.p bp₂, maj s₂.q (matchBq b0 bi₂ bp₂), maj s₂.i bi₂, b0_idx} :
            Finset (Fin (2 * n))) ∩
          {maj s₁.p bp₁, maj s₁.q (matchBq b0 bi₁ bp₁), maj s₁.i bi₁, b0_idx}).card =
          1 + (supp (s₁, bi₁, bp₁) ∩ supp (s₂, bi₂, bp₂)).card := by
        have hset1 : ({maj s₁.p bp₁, maj s₁.q (matchBq b0 bi₁ bp₁), maj s₁.i bi₁, b0_idx} :
            Finset (Fin (2 * n))) = insert b0_idx (supp (s₁, bi₁, bp₁)) := by
          ext x; simp [supp]; tauto
        have hset2 : ({maj s₂.p bp₂, maj s₂.q (matchBq b0 bi₂ bp₂), maj s₂.i bi₂, b0_idx} :
            Finset (Fin (2 * n))) = insert b0_idx (supp (s₂, bi₂, bp₂)) := by
          ext x; simp [supp]; tauto
        have hins_inter : (insert b0_idx (supp (s₂, bi₂, bp₂))) ∩ (insert b0_idx (supp (s₁, bi₁, bp₁))) =
            insert b0_idx (supp (s₂, bi₂, bp₂) ∩ supp (s₁, bi₁, bp₁)) := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert]; tauto
        rw [hset1, hset2, hins_inter, Finset.card_insert_of_notMem,
          Finset.inter_comm, add_comm]
        intro hmem
        exact hb0_not (s₂, bi₂, bp₂) (Finset.mem_inter.mp hmem).1
      change quarticMaj (maj s₁.p bp₁) (maj s₁.q (matchBq b0 bi₁ bp₁)) (maj s₁.i bi₁) (maj m0 b0) *
          quarticMaj (maj s₂.p bp₂) (maj s₂.q (matchBq b0 bi₂ bp₂)) (maj s₂.i bi₂) (maj m0 b0) = _
      rw [hc]
      refine congrArg (· • (quarticMaj (maj s₂.p bp₂) (maj s₂.q (matchBq b0 bi₂ bp₂))
        (maj s₂.i bi₂) (maj m0 b0) *
        quarticMaj (maj s₁.p bp₁) (maj s₁.q (matchBq b0 bi₁ bp₁)) (maj s₁.i bi₁) (maj m0 b0))) ?_
      change (-1 : ℂ) ^ (({maj s₂.p bp₂, maj s₂.q (matchBq b0 bi₂ bp₂), maj s₂.i bi₂, b0_idx} :
            Finset (Fin (2 * n))) ∩
          {maj s₁.p bp₁, maj s₁.q (matchBq b0 bi₁ bp₁), maj s₁.i bi₁, b0_idx}).card = _
      rw [hinter_eq]
    have hbound := hastings_unit_triple_bound supp hcard3 hinj Q hsq hcomm τ
    dsimp only [Idx, Q] at hbound
    rw [Fintype.sum_prod_type] at hbound
    simp_rw [Fintype.sum_prod_type] at hbound
    exact hbound
  -- Sum `hexp_val_G` over `s : StarDouble n` and apply `hfixed_b0` for `b0 = 0, 1`!
  calc ∑ s : StarDouble n, (τ.exp_val (starGFull n s)) ^ 2
      ≤ ∑ s : StarDouble n, (1 / 8 : ℝ) * ∑ b0 : Fin 2, ∑ bi : Fin 2, ∑ bp : Fin 2,
          (τ.exp_val (quartOf s b0 bi bp (matchBq b0 bi bp))) ^ 2 :=
        Finset.sum_le_sum fun s _ => hexp_val_G s
    _ = (1 / 8 : ℝ) * ∑ b0 : Fin 2, ∑ s : StarDouble n, ∑ bi : Fin 2, ∑ bp : Fin 2,
          (τ.exp_val (quartOf s b0 bi bp (matchBq b0 bi bp))) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (1 / 8 : ℝ) * ∑ _b0 : Fin 2, (3 * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b0 _ => hfixed_b0 b0) (by norm_num)
    _ = (3 / 4 : ℝ) * (n : ℝ) := by simp; ring1

end WUP.FermionicPool

