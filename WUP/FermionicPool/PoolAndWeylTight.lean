import WUP.FermionicPool.Upper
import WUP.FermionicPool.PoolCircuits

/-!
# Tight Qubit-Pool, Fixed-Accuracy Weyl, and Elementary Dicke / Star-Uncertainty Bounds (`WUP.FermionicPool.PoolAndWeylTight`)

Closes coverage Items 18, 20, and 24 of *What Uncertainty Protects* without modifying any of the
77 certified baseline modules:

1. **Item 18 (`app_qubits.tex:31–108`):**
   - Direct hard-family list decoder `qubitListDecode` thresholding alternative coordinates
     `{hardAltQ hn j l}` at `3 * ε / 2`, proving BOTH unrestricted-batch and complete-group
     signed-list lower bounds directly at tolerance **`ε`** (not `ε / 2`) for ALL **`4 ≤ L`**
     (covering `4 ≤ L < 8`), plus concrete `L = 4` regression check `item18_regression_L4`.
   - Genuine eigenspace resolution predicate `ResolvesCompleteGroup` (every effect `E_y` resolves
     every nonzero commutator `i Q P_a` in group `(qEx, isY)` via `E_y * K_Q = ± E_y`, allowing
     arbitrary refinements inside each joint eigenspace), proving `ResolvesCompleteGroup →
     CompleteGroupCompatible`, separating counterexample `trivialOneOutcomePOVM_compat_not_resolves`
     (1-outcome identity POVM satisfies `CompleteGroupCompatible` while failing
     `ResolvesCompleteGroup`), `completeGroupStepPOVM_resolves`, and matching UB + LB for
     `ResolvingCompleteGroupProtocol`.

2. **Item 20 (`app_batch.tex:23–60`):**
   - Exact adjoint-pair identities `weylW_neg_eq_conjTranspose`, `weylReHerm_neg`, `weylImHerm_neg`.
   - Canonical nonidentity adjoint-pair observables of exact count `p^2 - 1` (`p * (p - 1)` shift-clock
     + `p - 1` pure-clock), padded to `Fin M` (`weylPaddedObs`), embedded on `q = Nat.clog 2 p`
     qubits (`embedWeylUnitary`, exact identity on unused states `p ≤ y < 2^q`) and compiled to
     `O(log p)`-gate `ElemShiftPhaseGate` circuits (`weylShiftPhaseCircuit`, `weylPureClockCircuit`)
     with 1-ancilla LCU block-encoding of `Re` / `Im`.
   - Exact protocol pullback from `q`-qubit `Fin M → ℝ` protocols to `ZMod p` Weyl protocols
     (`weyl_fixed_accuracy_qubit_M_lb`), logarithmic batch consequence `B = Ω(log M)` for
     `N = polylog M` (`weyl_fixed_accuracy_polylog_batch_lb`), and concrete `p = 3, M = 9`
     shape/redundancy regression check `item20_regression_p3_M9`.

3. **Item 24 (`app_pool_lower.tex:317–335`, `sec_applications.tex:208–217`):**
   - **All-state** star uncertainty inequality `star_uncertainty_doubles_all_states`
     (`∑_s Tr(τ G_s)^2 ≤ (3 / 4) n` for EVERY `τ : MState (QubitVec n)`), derivative form
     `star_uncertainty_poolDeriv_all_states`, specialization `star_uncertainty_doubles_of_all_states`
     to `HalfFilled n`, and concrete `n = 4` regression checks outside `HalfFilled 4`
     (`|0000⟩`, `|1111⟩`, `|1000⟩`, and `(|0000⟩ + |1111⟩)/√2`).
   - Unified elementary `{H, X, Z, CNOT, Toffoli, Ry(θ)}` preparation circuits
     (`ElemShortCircuitUniformHF`, ZERO `DickeGate` macros) wiring `compileDickeCircuit` +
     `matchedPhaseCircuit` from `|0^{n + a_tot}⟩` with clean ancillas and exact identity on unused
     counter encodings `n + 1 ≤ r < 2^w`, transferring all six lower bounds of
     `pool_short_prep_circuits` to `pool_short_prep_circuits_elementary`.
   - Alternative finite-gate-set rejection-sampling Dicke preparation (`app_pool_lower.tex:328–335`):
     exact `H^{⊗ m}` acceptance probability `p_acc = D / 2^m > 1/2`, uniform post-accepted law on
     `Fin D ≃ HalfFilled n`, and exact geometric expected retries `p_acc⁻¹ < 2`.
-/

noncomputable section

namespace WUP.FermionicPool

open BigOperators Finset WUP.Foundations WUP.LowerBounds
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexOrder Matrix HermitianMat

/-! ## Section 1: Item 18 — Exact-`ε` Signed-List Lower Bounds (`4 ≤ L`) & Eigenspace Resolution -/

section Item18QubitPoolTight

/-- Direct hard-family list decoder (`app_qubits.tex:58–59`): thresholds the alternative coordinates
    `{hardAltQ hn j l}` at `3 * ε / 2` in magnitude, returning the matching alternative word if one
    exceeds the threshold and `hardRefQ hn` otherwise. -/
def qubitListDecode {n : ℕ} (hn : 20 ≤ n) (ε : ℝ) (est : PauliString n → ℝ) : PauliString n :=
  letI := Classical.dec
  if h : ∃ jl : Fin (hardR n) × Fin (hardR n), (3 / 2 : ℝ) * ε < |est (hardAltQ hn jl.1 jl.2)| then
    let jl := Classical.choose h
    hardAltQ hn jl.1 jl.2
  else
    hardRefQ hn

/-- On `hardRefState`, ANY signed-list estimate within **exact `ε`** decodes uniquely to
    `hardRefQ hn` (works for all `4 ≤ L`, without halving `ε`). -/
lemma qubitListDecode_hardRef {n : ℕ} (hn : 20 ≤ n) {lamH ε : ℝ}
    (hlamH : 0 < lamH) (hε : 0 < ε) (hL : 4 ≤ lamH / ε)
    {est : PauliString n → ℝ}
    (hok : ∀ Q ∈ qubitPoolSet (evenSpin n),
      let α := 3 / (2 * (lamH / ε))
      have hα0 : 0 ≤ α := by positivity
      have hα : 2 * α ≤ 3 / 4 := by
        dsimp [α]; have hLp : 0 < lamH / ε := div_pos hlamH hε
        rw [show 2 * (3 / (2 * (lamH / ε))) = 3 / (lamH / ε) by field_simp [hLp.ne'],
          div_le_iff₀ hLp]; linarith
      |est Q - (hardZ0Obj (by omega) lamH).grad (hardRefState hn hα0 hα) Q| ≤ ε) :
    qubitListDecode hn ε est = hardRefQ hn := by
  classical
  unfold qubitListDecode
  have hno : ¬ ∃ jl : Fin (hardR n) × Fin (hardR n),
      (3 / 2 : ℝ) * ε < |est (hardAltQ hn jl.1 jl.2)| := by
    rintro ⟨⟨j, l⟩, hgt⟩
    have hmem := hardAltQ_mem_qubitPool hn j l
    have herr := hok (hardAltQ hn j l) hmem
    dsimp only at herr
    have htrue := hardRefState_grad_abs hn hlamH hε hL hmem
    dsimp only at htrue
    rw [ite_eq_right (hardRefQ_ne_hardAltQ hn j l).symm] at htrue
    have h0 : (hardZ0Obj (by omega) lamH).grad (hardRefState hn _ _) (hardAltQ hn j l) = 0 :=
      abs_eq_zero.mp htrue
    rw [h0, sub_zero] at herr
    linarith
  simp [hno]

/-- On `hardAltState j l`, ANY signed-list estimate within **exact `ε`** decodes uniquely to
    `hardAltQ hn j l` (`3ε - ε = 2ε > 3ε/2 > ε`, working for all `4 ≤ L`). -/
lemma qubitListDecode_hardAlt {n : ℕ} (hn : 20 ≤ n) {lamH ε : ℝ}
    (hlamH : 0 < lamH) (hε : 0 < ε) (hL : 4 ≤ lamH / ε)
    (j l : Fin (hardR n)) {est : PauliString n → ℝ}
    (hok : ∀ Q ∈ qubitPoolSet (evenSpin n),
      let α := 3 / (2 * (lamH / ε))
      have hα0 : 0 ≤ α := by positivity
      have hα : 2 * α ≤ 3 / 4 := by
        dsimp [α]; have hLp : 0 < lamH / ε := div_pos hlamH hε
        rw [show 2 * (3 / (2 * (lamH / ε))) = 3 / (lamH / ε) by field_simp [hLp.ne'],
          div_le_iff₀ hLp]; linarith
      |est Q - (hardZ0Obj (by omega) lamH).grad (hardAltState hn hα0 hα j l) Q| ≤ ε) :
    qubitListDecode hn ε est = hardAltQ hn j l := by
  classical
  let α : ℝ := 3 / (2 * (lamH / ε))
  have hα0 : 0 ≤ α := by positivity
  have hα : 2 * α ≤ 3 / 4 := by
    dsimp [α]; have hLp : 0 < lamH / ε := div_pos hlamH hε
    rw [show 2 * (3 / (2 * (lamH / ε))) = 3 / (lamH / ε) by field_simp [hLp.ne'],
      div_le_iff₀ hLp]; linarith
  have hhit : (3 / 2 : ℝ) * ε < |est (hardAltQ hn j l)| := by
    have hmem := hardAltQ_mem_qubitPool hn j l
    have herr := hok (hardAltQ hn j l) hmem
    dsimp only at herr
    have htrue := hardAltState_grad_abs hn hlamH hε hL j l hmem
    dsimp only at htrue
    rw [ite_eq_left rfl] at htrue
    have htri := abs_sub_abs_le_abs_sub
      ((hardZ0Obj (by omega) lamH).grad (hardAltState hn hα0 hα j l) (hardAltQ hn j l))
      (est (hardAltQ hn j l))
    rw [abs_sub_comm] at htri
    linarith
  have huniq : ∀ jl' : Fin (hardR n) × Fin (hardR n),
      (3 / 2 : ℝ) * ε < |est (hardAltQ hn jl'.1 jl'.2)| → jl' = (j, l) := by
    intro ⟨j', l'⟩ hgt
    by_contra hne
    have hqne : hardAltQ hn j' l' ≠ hardAltQ hn j l := by
      intro h; have ⟨hj, hl⟩ := hardAltQ_injective hn h; exact hne (Prod.ext hj hl)
    have hmem := hardAltQ_mem_qubitPool hn j' l'
    have herr := hok (hardAltQ hn j' l') hmem
    dsimp only at herr
    have htrue := hardAltState_grad_abs hn hlamH hε hL j l hmem
    dsimp only at htrue
    rw [ite_eq_right hqne, ite_eq_right (hardRefQ_ne_hardAltQ hn j' l').symm] at htrue
    have h0 : (hardZ0Obj (by omega) lamH).grad (hardAltState hn hα0 hα j l) (hardAltQ hn j' l') = 0 :=
      abs_eq_zero.mp htrue
    rw [h0, sub_zero] at herr
    linarith
  unfold qubitListDecode
  have hex : ∃ jl' : Fin (hardR n) × Fin (hardR n),
      (3 / 2 : ℝ) * ε < |est (hardAltQ hn jl'.1 jl'.2)| := ⟨(j, l), hhit⟩
  simp only [hex, ↓reduceDIte]
  have heq : Classical.choose hex = (j, l) := huniq _ (Classical.choose_spec hex)
  rw [heq]

private lemma probEvent_congr_iff_local {α : Type} [Fintype α] (p : ProbDistribution α)
    {E₁ E₂ : α → Prop} [DecidablePred E₁] [DecidablePred E₂]
    (h : ∀ x, E₁ x ↔ E₂ x) : probEvent p E₁ = probEvent p E₂ := by
  rw [probEvent_eq_expect, probEvent_eq_expect]
  refine Finset.sum_congr rfl fun x _ => by simp [h x]

/-- Helper: `protocolMap g P` preserves `expectedCopies` identically. -/
private lemma expectedCopies_protocolMap_eq {d O₁ O₂ : Type} [Fintype d] [DecidableEq d]
    {B : ℕ} (g : O₁ → O₂) (P : AdaptiveBatchProtocol d O₁ B) (ρ : MState d) :
    AdaptiveBatchProtocol.expectedCopies (protocolMap g P) ρ =
      AdaptiveBatchProtocol.expectedCopies P ρ := by
  induction P with
  | halt o =>
      simp [protocolMap, protocolBind, AdaptiveBatchProtocol.expectedCopies,
        AdaptiveBatchProtocol.expectedCopiesSupply_halt]
  | step k hk m hm Λ next ih =>
      simp only [protocolMap, protocolBind, AdaptiveBatchProtocol.expectedCopies,
        AdaptiveBatchProtocol.expectedCopiesSupply_step]
      congr 1; congr 1; funext y; exact ih y

/-- Hard-family unrestricted-batch lower bound for ANY decoder `Q` distinguishing `hardRefState`
    from `{hardAltState j l}` with probability `≥ 1 - δ` (`4 ≤ L`, `0 < δ ≤ 1/3`). -/
theorem qubit_hard_family_unrestricted_lb {n : ℕ} (hn : 20 ≤ n) {lamH ε δ : ℝ}
    (hlamH : 0 < lamH) (hε : 0 < ε) (hL : 4 ≤ lamH / ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 3)
    (B : ℕ) (P : AdaptiveBatchProtocol (QubitVec n) (PauliString n) B)
    (hRef :
      let α := 3 / (2 * (lamH / ε))
      have hα0 : 0 ≤ α := by positivity
      have hα : 2 * α ≤ 3 / 4 := by
        dsimp [α]; have hLp : 0 < lamH / ε := div_pos hlamH hε
        rw [show 2 * (3 / (2 * (lamH / ε))) = 3 / (lamH / ε) by field_simp [hLp.ne'],
          div_le_iff₀ hLp]; linarith
      1 - δ ≤ probEvent (AdaptiveBatchProtocol.transcriptLaw P
        (AdaptiveBatchProtocol.iidSupply (hardRefState hn hα0 hα)))
        (fun t => AdaptiveBatchProtocol.transcriptOut t = hardRefQ hn))
    (hAlt : ∀ j l : Fin (hardR n),
      let α := 3 / (2 * (lamH / ε))
      have hα0 : 0 ≤ α := by positivity
      have hα : 2 * α ≤ 3 / 4 := by
        dsimp [α]; have hLp : 0 < lamH / ε := div_pos hlamH hε
        rw [show 2 * (3 / (2 * (lamH / ε))) = 3 / (lamH / ε) by field_simp [hLp.ne'],
          div_le_iff₀ hLp]; linarith
      1 - δ ≤ probEvent (AdaptiveBatchProtocol.transcriptLaw P
        (AdaptiveBatchProtocol.iidSupply (hardAltState hn hα0 hα j l)))
        (fun t => AdaptiveBatchProtocol.transcriptOut t = hardAltQ hn j l)) :
    ∃ ρ : MState (QubitVec n),
      (1 / 200 : ℝ) * (lamH / ε) ^ 2 * paperLog ((n : ℝ) / δ) ≤
        AdaptiveBatchProtocol.expectedCopies P ρ := by
  classical
  set L := lamH / ε
  have hLpos : 0 < L := div_pos hlamH hε
  let α : ℝ := 3 / (2 * L)
  have hα0 : 0 ≤ α := by positivity
  have hα : 2 * α ≤ 3 / 4 := by
    dsimp [α]; rw [show 2 * (3 / (2 * L)) = 3 / L by field_simp [hLpos.ne'], div_le_iff₀ hLpos]
    linarith
  let ρRef := hardRefState hn hα0 hα
  let ρAlt (j l : Fin (hardR n)) := hardAltState hn hα0 hα j l
  have hr2 : 2 ≤ hardR n := hardR_ge_two hn
  have hr_pos : (0 : ℝ) < (hardR n : ℝ) := by exact_mod_cast (by omega : 0 < hardR n)
  let lawRef := AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρRef)
  have href_hit : 1 - δ ≤ probEvent lawRef (fun t => AdaptiveBatchProtocol.transcriptOut t = hardRefQ hn) :=
    hRef
  have hsum_alt : ∑ jl : Fin (hardR n) × Fin (hardR n),
      probEvent lawRef (fun t => AdaptiveBatchProtocol.transcriptOut t = hardAltQ hn jl.1 jl.2) ≤ δ := by
    have hsum_eq : ∑ jl : Fin (hardR n) × Fin (hardR n),
        probEvent lawRef (fun t => AdaptiveBatchProtocol.transcriptOut t = hardAltQ hn jl.1 jl.2) =
        probEvent lawRef (fun t => ∃ jl : Fin (hardR n) × Fin (hardR n),
          AdaptiveBatchProtocol.transcriptOut t = hardAltQ hn jl.1 jl.2) := by
      rw [probEvent_eq_expect]
      simp_rw [probEvent_eq_expect]
      unfold probExpect
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.mul_sum]; congr 1
      by_cases hex : ∃ jl : Fin (hardR n) × Fin (hardR n),
          AdaptiveBatchProtocol.transcriptOut t = hardAltQ hn jl.1 jl.2
      · rcases hex with ⟨jl₀, hjl₀⟩
        simp only [show ∃ jl : Fin (hardR n) × Fin (hardR n),
          AdaptiveBatchProtocol.transcriptOut t = hardAltQ hn jl.1 jl.2 from ⟨jl₀, hjl₀⟩, ↓reduceIte]
        rw [Finset.sum_eq_single jl₀]
        · simp [hjl₀]
        · intro jl _ hne
          have hne' : AdaptiveBatchProtocol.transcriptOut t ≠ hardAltQ hn jl.1 jl.2 := fun h =>
            hne (Prod.ext (hardAltQ_injective hn (h.symm.trans hjl₀)).1
              (hardAltQ_injective hn (h.symm.trans hjl₀)).2)
          simp [hne']
        · simp
      · simp only [hex, ↓reduceIte]
        refine Finset.sum_eq_zero fun jl _ => ?_
        have hne : AdaptiveBatchProtocol.transcriptOut t ≠ hardAltQ hn jl.1 jl.2 := fun h => hex ⟨jl, h⟩
        simp [hne]
    rw [hsum_eq]
    have hsub : probEvent lawRef (fun t => ∃ jl : Fin (hardR n) × Fin (hardR n),
          AdaptiveBatchProtocol.transcriptOut t = hardAltQ hn jl.1 jl.2) ≤
        probEvent lawRef (fun t => ¬ (AdaptiveBatchProtocol.transcriptOut t = hardRefQ hn)) :=
      probEvent_mono _ fun t ⟨jl, hjl⟩ => by rw [hjl]; exact (hardRefQ_ne_hardAltQ hn jl.1 jl.2).symm
    rw [probEvent_compl] at hsub; linarith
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
  have hac_step : ∀ (k : ℕ) (_hk : k ≤ B) (m : ℕ) (Λ : POVM (Fin m) (Fin k → QubitVec n)),
      AbsCont (Λ.measure ((ρAlt j l) ⊗ᴹ^ k)) (Λ.measure (ρRef ⊗ᴹ^ k)) ∧
      klDiv (Λ.measure ((ρAlt j l) ⊗ᴹ^ k)) (Λ.measure (ρRef ⊗ᴹ^ k)) ≤ (k : ℝ) * (4 * α ^ 2) := by
    intro k _ m Λ
    dsimp only [ρAlt, ρRef, hardAltState, hardRefState]
    rw [povm_measure_diagBasisState_pow, povm_measure_diagBasisState_pow]
    have hac1 : AbsCont (hardAltDist hn hα0 hα j l) (hardRefDist hn hα0 hα) :=
      fun x h0 => False.elim ((hardRefDist_pos hn hα0 hα x).ne' h0)
    have hac_k : AbsCont (probProdPi (fun _ : Fin k => hardAltDist hn hα0 hα j l))
        (probProdPi (fun _ : Fin k => hardRefDist hn hα0 hα)) := by
      intro x hx0; rw [probProdPi_apply] at hx0
      rcases Finset.prod_eq_zero_iff.mp hx0 with ⟨c, _, hc0⟩
      exact False.elim ((hardRefDist_pos hn hα0 hα (x c)).ne' hc0)
    refine ⟨probMix_absCont hac_k _, ?_⟩
    calc klDiv _ _ ≤ klDiv (probProdPi (fun _ : Fin k => hardAltDist hn hα0 hα j l))
          (probProdPi (fun _ : Fin k => hardRefDist hn hα0 hα)) := klDiv_probMix_le hac_k _
      _ = (k : ℝ) * klDiv (hardAltDist hn hα0 hα j l) (hardRefDist hn hα0 hα) :=
          klDiv_probProdPi_const hac1 k
      _ ≤ (k : ℝ) * (4 * α ^ 2) :=
          mul_le_mul_of_nonneg_left (klDiv_hardAlt_hardRef_le hn hα0 hα j l) (Nat.cast_nonneg k)
  have hchain : AbsCont lawAlt lawRef ∧
      klDiv lawAlt lawRef ≤ (4 * α ^ 2) * AdaptiveBatchProtocol.expectedCopies P (ρAlt j l) := by
    have hgen : ∀ (Q : AdaptiveBatchProtocol (QubitVec n) (PauliString n) B),
        AbsCont (AdaptiveBatchProtocol.transcriptLaw Q (AdaptiveBatchProtocol.iidSupply (ρAlt j l)))
          (AdaptiveBatchProtocol.transcriptLaw Q (AdaptiveBatchProtocol.iidSupply ρRef)) ∧
        klDiv (AdaptiveBatchProtocol.transcriptLaw Q (AdaptiveBatchProtocol.iidSupply (ρAlt j l)))
          (AdaptiveBatchProtocol.transcriptLaw Q (AdaptiveBatchProtocol.iidSupply ρRef)) ≤
          (4 * α ^ 2) * AdaptiveBatchProtocol.expectedCopies Q (ρAlt j l) := by
      intro Q
      induction Q with
      | halt o =>
          dsimp only [AdaptiveBatchProtocol.transcriptLaw]
          refine ⟨absCont_refl _, ?_⟩
          rw [AdaptiveBatchProtocol.expectedCopies, AdaptiveBatchProtocol.expectedCopiesSupply_halt,
            mul_zero]
          unfold klDiv
          simp
      | step k hk m hm Λ next ih =>
          have hst := hac_step k hk m Λ
          have hac_all : AbsCont
              (AdaptiveBatchProtocol.transcriptLaw (.step k hk m hm Λ next) (AdaptiveBatchProtocol.iidSupply (ρAlt j l)))
              (AdaptiveBatchProtocol.transcriptLaw (.step k hk m hm Λ next) (AdaptiveBatchProtocol.iidSupply ρRef)) := by
            intro ⟨y, t'⟩ h0
            change (Λ.measure (ρRef ⊗ᴹ^ k) y : ℝ) *
              (AdaptiveBatchProtocol.transcriptLaw (next y) (AdaptiveBatchProtocol.iidSupply ρRef) t' : ℝ) = 0 at h0
            change (Λ.measure ((ρAlt j l) ⊗ᴹ^ k) y : ℝ) *
              (AdaptiveBatchProtocol.transcriptLaw (next y) (AdaptiveBatchProtocol.iidSupply (ρAlt j l)) t' : ℝ) = 0
            rcases mul_eq_zero.mp h0 with hy | ht
            · rw [hst.1 y hy, zero_mul]
            · rw [(ih y).1 t' ht, mul_zero]
          refine ⟨hac_all, ?_⟩
          rw [AdaptiveBatchProtocol.klDiv_transcriptLaw_step k hk m hm Λ next
            (AdaptiveBatchProtocol.iidSupply (ρAlt j l)) (AdaptiveBatchProtocol.iidSupply ρRef)
            hst.1 (fun y => (ih y).1)]
          rw [AdaptiveBatchProtocol.expectedCopies, AdaptiveBatchProtocol.expectedCopiesSupply_step,
            mul_add]
          apply add_le_add
          · change klDiv (Λ.measure ((ρAlt j l) ⊗ᴹ^ k)) (Λ.measure (ρRef ⊗ᴹ^ k)) ≤ _
            linarith [hst.2]
          · rw [← probExpect_smul]
            exact probExpect_mono _ fun y => (ih y).2
    exact hgen P
  let E : AdaptiveBatchProtocol.Transcript P → Prop :=
    fun t => AdaptiveBatchProtocol.transcriptOut t = hardAltQ hn j l
  have hdpi := binary_dpi_kl hchain.1 E
  set a := probEvent lawAlt E
  set b := probEvent lawRef E
  have ha_ge : 1 - δ ≤ a := hAlt j l
  have ha_le1 : a ≤ 1 := probEvent_le_one _ _
  have hb_pos : 0 < b := by
    apply lt_of_le_of_ne (probEvent_nonneg _ _)
    intro h0
    have hq0 : ∀ t ∈ Finset.univ.filter E, (lawRef t : ℝ) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => prob_nonneg _ _).mp h0.symm
    have ha0 : a = 0 := Finset.sum_eq_zero fun t ht => hchain.1 t (hq0 t ht)
    linarith
  have hb_lt1 : b < 1 := by
    have h1 : δ / (hardR n : ℝ) ^ 2 ≤ (1 / 3 : ℝ) / 4 := by
      have h4 : (4 : ℝ) ≤ (hardR n : ℝ) ^ 2 := by
        have h2r : (2 : ℝ) ≤ (hardR n : ℝ) := by exact_mod_cast hr2
        nlinarith
      exact div_le_div₀ (by norm_num) hδ1 (by norm_num) h4
    linarith
  have hbin := binaryKL_ge_mul_log_inv (by linarith) ha_le1 hb_pos hb_lt1
  have hlog_b : Real.log ((hardR n : ℝ) ^ 2 / δ) ≤ Real.log (1 / b) := by
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ hδ0 hb_pos, one_mul]
    rw [le_div_iff₀ (pow_pos hr_pos 2)] at hb_le
    linarith
  have hlog2_le : Real.log 2 ≤ 7 / 10 := log_two_le_seven_tenths
  have hlog_nd : (1 / 6 : ℝ) * Real.log ((n : ℝ) / δ) ≤ (2 / 3 : ℝ) * Real.log ((hardR n : ℝ) ^ 2 / δ) - Real.log 2 := by
    have hn12 : (n : ℝ) ≤ 12 * (hardR n : ℝ) := by exact_mod_cast n_le_twelve_hardR hn
    have hnd_ge : (60 : ℝ) ≤ (n : ℝ) / δ := by
      have hn20 : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [le_div_iff₀ hδ0]; nlinarith
    have h64 : (64 : ℝ) * ((n : ℝ) / δ) ≤ ((hardR n : ℝ) ^ 2 / δ) ^ 4 := by
      have hδ3 : δ ^ 3 ≤ 1 / 27 := by
        calc δ ^ 3 ≤ (1 / 3 : ℝ) ^ 3 := pow_le_pow_left₀ hδ0.le hδ1 3
          _ = 1 / 27 := by norm_num
      have h2r : (2 : ℝ) ≤ (hardR n : ℝ) := by exact_mod_cast hr2
      have hr8 : 128 * (hardR n : ℝ) ≤ (hardR n : ℝ) ^ 8 := by
        have h1 : (128 : ℝ) ≤ (hardR n : ℝ) ^ 7 := by
          calc (128 : ℝ) = 2 ^ 7 := by norm_num
            _ ≤ (hardR n : ℝ) ^ 7 := pow_le_pow_left₀ (by norm_num) h2r 7
        calc 128 * (hardR n : ℝ) ≤ (hardR n : ℝ) ^ 7 * (hardR n : ℝ) :=
              mul_le_mul_of_nonneg_right h1 hr_pos.le
          _ = (hardR n : ℝ) ^ 8 := by ring
      have hnum : 64 * (n : ℝ) * δ ^ 3 ≤ (hardR n : ℝ) ^ 8 := by
        have hn_pos : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have h1 : 64 * (n : ℝ) * δ ^ 3 ≤ 64 * (12 * (hardR n : ℝ)) * (1 / 27 : ℝ) :=
          mul_le_mul (by linarith) hδ3 (pow_nonneg hδ0.le 3) (by positivity)
        linarith
      rw [div_pow, le_div_iff₀ (pow_pos hδ0 4)]
      have hmul : 64 * ((n : ℝ) / δ) * δ ^ 4 = 64 * (n : ℝ) * δ ^ 3 := by field_simp [hδ0.ne']
      rw [hmul, ← pow_mul]; exact hnum
    have hlog := Real.log_le_log (by positivity) h64
    rw [Real.log_mul (by norm_num) (by positivity),
      show (64 : ℝ) = (2 : ℝ) ^ 6 by norm_num, Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog; linarith
  have hpl_le : paperLog ((n : ℝ) / δ) ≤ 2 * Real.log ((n : ℝ) / δ) := by
    have hnd_ge2 : (2 : ℝ) ≤ (n : ℝ) / δ := by
      have : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [le_div_iff₀ hδ0]; nlinarith
    have hlogb_ge1 : (1 : ℝ) ≤ Real.logb 2 ((n : ℝ) / δ) := by
      rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hnd_ge2
    unfold paperLog; rw [max_eq_right hlogb_ge1, Real.logb]
    have hln2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.log_le_log (Real.exp_pos 1)
        (show Real.exp 1 ≤ (2 : ℝ) ^ 2 by have := real_exp_one_le_four; linarith)
      rw [Real.log_exp, Real.log_pow] at h; push_cast at h; linarith
    rw [div_le_iff₀ (Real.log_pos one_lt_two)]
    have hlog_nn : 0 ≤ Real.log ((n : ℝ) / δ) := Real.log_nonneg (by linarith)
    nlinarith
  have hlow : (1 / 12 : ℝ) * paperLog ((n : ℝ) / δ) ≤ binaryKL a b := by
    have hlog_nn : 0 ≤ Real.log ((hardR n : ℝ) ^ 2 / δ) := by
      apply Real.log_nonneg
      rw [one_le_div hδ0]
      have : (2 : ℝ) ≤ (hardR n : ℝ) := by exact_mod_cast hr2
      nlinarith
    have ha_mul : (2 / 3 : ℝ) * Real.log ((hardR n : ℝ) ^ 2 / δ) ≤ a * Real.log (1 / b) :=
      mul_le_mul (by linarith) hlog_b hlog_nn (by linarith)
    linarith [hbin, ha_mul, hlog_nd, hpl_le]
  have hrate : 4 * α ^ 2 = 9 / L ^ 2 := by dsimp [α]; field_simp [hLpos.ne']; ring
  have hchain2 := hchain.2; rw [hrate] at hchain2
  have hcomb : (1 / 12 : ℝ) * paperLog ((n : ℝ) / δ) ≤
      (9 / L ^ 2) * AdaptiveBatchProtocol.expectedCopies P (ρAlt j l) :=
    hlow.trans (hdpi.trans hchain2)
  have hmul := mul_le_mul_of_nonneg_left hcomb (sq_nonneg L)
  have hsimp : L ^ 2 * ((9 / L ^ 2) * AdaptiveBatchProtocol.expectedCopies P (ρAlt j l)) =
      9 * AdaptiveBatchProtocol.expectedCopies P (ρAlt j l) := by field_simp [hLpos.ne']
  rw [hsimp] at hmul
  have hnn : 0 ≤ L ^ 2 * paperLog ((n : ℝ) / δ) := mul_nonneg (sq_nonneg L) (paperLog_pos _).le
  linarith

/-- **Item 18 (Unrestricted-batch signed-list lower bound at EXACT `ε` for ALL `4 ≤ L`):**
    Requires ONLY `|est Q - H.grad ρ Q| ≤ ε` (NOT `ε / 2`), covering the full range `4 ≤ L`
    including `4 ≤ L < 8` (`app_qubits.tex:33–68`). -/
theorem qubit_pool_unrestricted_signed_list_lb_exact_eps {n : ℕ} (hn : 20 ≤ n) {lamH ε δ : ℝ}
    (hlamH : 0 < lamH) (hε : 0 < ε) (hL : 4 ≤ lamH / ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 3) (B : ℕ)
    (P : AdaptiveBatchProtocol (QubitVec n) (PauliString n → ℝ) B)
    (hP : ∀ ρ : MState (QubitVec n),
      probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => ∀ Q ∈ qubitPoolSet (evenSpin n),
          |(AdaptiveBatchProtocol.transcriptOut t) Q - (hardZ0Obj (by omega) lamH).grad ρ Q| ≤ ε) ≥ 1 - δ) :
    ∃ ρ : MState (QubitVec n),
      (1 / 200 : ℝ) * (lamH / ε) ^ 2 * paperLog ((n : ℝ) / δ) ≤
        AdaptiveBatchProtocol.expectedCopies P ρ := by
  have hdec := qubit_hard_family_unrestricted_lb hn hlamH hε hL hδ0 hδ1 B
    (protocolMap (qubitListDecode hn ε) P)
    (by
      intro α hα0 hα
      rw [probEvent_protocolMap (E := fun out : PauliString n => out = hardRefQ hn)]
      exact (hP (hardRefState hn hα0 hα)).trans
        (probEvent_mono _ fun t ht => qubitListDecode_hardRef hn hlamH hε hL ht))
    (by
      intro j l α hα0 hα
      rw [probEvent_protocolMap (E := fun out : PauliString n => out = hardAltQ hn j l)]
      exact (hP (hardAltState hn hα0 hα j l)).trans
        (probEvent_mono _ fun t ht => qubitListDecode_hardAlt hn hlamH hε hL j l ht))
  rcases hdec with ⟨ρ, hρ⟩
  refine ⟨ρ, hρ.trans (le_of_eq (expectedCopies_protocolMap_eq _ P ρ))⟩

private lemma probEvent_probMap_local {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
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

/-- Hard-family complete-group lower bound for ANY `CompleteGroupProtocol` decoder `P`
    distinguishing `hardRefState` from `{hardAltState j l}` with probability `≥ 1 - δ` (`4 ≤ L`). -/
theorem qubit_hard_family_complete_group_lb {n : ℕ} (hn : 20 ≤ n) {lamH ε δ : ℝ}
    (hlamH : 0 < lamH) (hε : 0 < ε) (hL : 4 ≤ lamH / ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 3)
    (P : CompleteGroupProtocol n (evenSpin n) (hardZ0Obj (by omega) lamH) (PauliString n))
    (hRef :
      let α := 3 / (2 * (lamH / ε))
      have hα0 : 0 ≤ α := by positivity
      have hα : 2 * α ≤ 3 / 4 := by
        dsimp [α]; have hLp : 0 < lamH / ε := div_pos hlamH hε
        rw [show 2 * (3 / (2 * (lamH / ε))) = 3 / (lamH / ε) by field_simp [hLp.ne'],
          div_le_iff₀ hLp]; linarith
      1 - δ ≤ probEvent (AdaptiveBatchProtocol.transcriptLaw P.toAdaptiveBatch
        (AdaptiveBatchProtocol.iidSupply (hardRefState hn hα0 hα)))
        (fun t => AdaptiveBatchProtocol.transcriptOut t = hardRefQ hn))
    (hAlt : ∀ j l : Fin (hardR n),
      let α := 3 / (2 * (lamH / ε))
      have hα0 : 0 ≤ α := by positivity
      have hα : 2 * α ≤ 3 / 4 := by
        dsimp [α]; have hLp : 0 < lamH / ε := div_pos hlamH hε
        rw [show 2 * (3 / (2 * (lamH / ε))) = 3 / (lamH / ε) by field_simp [hLp.ne'],
          div_le_iff₀ hLp]; linarith
      1 - δ ≤ probEvent (AdaptiveBatchProtocol.transcriptLaw P.toAdaptiveBatch
        (AdaptiveBatchProtocol.iidSupply (hardAltState hn hα0 hα j l)))
        (fun t => AdaptiveBatchProtocol.transcriptOut t = hardAltQ hn j l)) :
    ∃ ρ : MState (QubitVec n),
      (1 / 100000 : ℝ) * (n : ℝ) * (lamH / ε) ^ 2 * paperLog ((n : ℝ) / δ) ≤
        AdaptiveBatchProtocol.expectedCopies P.toAdaptiveBatch ρ := by
  classical
  set L := lamH / ε
  have hLpos : 0 < L := div_pos hlamH hε
  let α : ℝ := 3 / (2 * L)
  have hα0 : 0 ≤ α := by positivity
  have hα : 2 * α ≤ 3 / 4 := by
    dsimp [α]; rw [show 2 * (3 / (2 * L)) = 3 / L by field_simp [hLpos.ne'], div_le_iff₀ hLpos]
    linarith
  let ρRef := hardRefState hn hα0 hα
  let ρAlt (j l : Fin (hardR n)) := hardAltState hn hα0 hα j l
  have hr2 : 2 ≤ hardR n := hardR_ge_two hn
  have hr_pos : (0 : ℝ) < (hardR n : ℝ) := by exact_mod_cast (by omega : 0 < hardR n)
  refine ⟨ρRef, ?_⟩
  let lawRef := AdaptiveBatchProtocol.transcriptLaw P.toAdaptiveBatch (AdaptiveBatchProtocol.iidSupply ρRef)
  have href_hit : 1 - δ ≤ probEvent lawRef (fun t => AdaptiveBatchProtocol.transcriptOut t = hardRefQ hn) := hRef
  have hper_j : ∀ j : Fin (hardR n),
      (1 / 8000 : ℝ) * L ^ 2 * paperLog ((n : ℝ) / δ) ≤
        probExpect lawRef (fun t => (pairShotsCount hn P j t : ℝ)) := by
    intro j
    set ENj := probExpect lawRef (fun t => (pairShotsCount hn P j t : ℝ))
    have hENj_nn : 0 ≤ ENj := probExpect_nonneg lawRef (fun _ => Nat.cast_nonneg _)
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
          hAlt j l0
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
          rw [hklB, htvB] at hp; nlinarith
        by_cases hδ8 : δ ≤ 1 / 8
        · have hlog8 : 3 * Real.log 2 ≤ Real.log (1 / δ) := by
            have h1 : (2 : ℝ) ^ 3 ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
            have h := Real.log_le_log (by norm_num) h1
            rw [Real.log_pow] at h; push_cast at h; exact h
          have hlog_ge1 : 1 ≤ Real.log (1 / δ) := by
            have hln2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
              have h := Real.log_le_log (Real.exp_pos 1)
                (show Real.exp 1 ≤ (2 : ℝ) ^ 2 by have := real_exp_one_le_four; linarith)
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
            rw [Real.log_pow] at h; push_cast at h; linarith [log_two_le_seven_tenths]
          have hmax_le3 : max 1 (Real.log (1 / δ)) ≤ 3 := max_le (by norm_num) hlog_lt
          linarith
      have hrate : 16 * α ^ 2 = 36 / L ^ 2 := by dsimp [α]; field_simp [hLpos.ne']; ring
      rw [hrate] at hkl_le
      have hcomb : (1 / 14 : ℝ) * max 1 (Real.log (1 / δ)) ≤ (36 / L ^ 2) * ENj :=
        hbin_ge.trans (hdpi.trans hkl_le)
      have hmul := mul_le_mul_of_nonneg_left hcomb (sq_nonneg L)
      have hsimp : L ^ 2 * ((36 / L ^ 2) * ENj) = 36 * ENj := by field_simp [hLpos.ne']
      rw [hsimp] at hmul
      have hnn : 0 ≤ L ^ 2 * max 1 (Real.log (1 / δ)) :=
        mul_nonneg (sq_nonneg L) (le_max_of_le_left zero_le_one)
      linarith
    -- Part (b): Stopped protocol at `t = ⌊8 * E_*[N_j]⌋`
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
      have hA_ref : probEvent (probMix pRefT Ksim) Accept ≤ 11 / 24 := by
        have hsim_ref := outputLaw_stopAtPair_eq_sim hn hα0 hα P j (hardRefDist hn hα0 hα)
          (fun _ _ _ _ _ _ _ _ => rfl) t
        rw [← hsim_ref]
        change probEvent (probMap AdaptiveBatchProtocol.transcriptOut
          (AdaptiveBatchProtocol.transcriptLaw (stopAtPair hn P j t) (AdaptiveBatchProtocol.iidSupply ρRef))) Accept ≤ _
        rw [probEvent_probMap_local]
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
            refine probEvent_congr_iff_local _ fun tr => ?_
            cases htr : AdaptiveBatchProtocol.transcriptOut tr with
            | none => simp [optHolds]
            | some o => simp [optHolds, PredAlt]
          rw [heq, probEvent_stopAtPair_some_pred]
          have hsub : probEvent lawRef (fun tr => pairShotsCount hn P j tr ≤ t ∧ PredAlt (AdaptiveBatchProtocol.transcriptOut tr)) ≤
              probEvent lawRef (fun tr => ¬ (AdaptiveBatchProtocol.transcriptOut tr = hardRefQ hn)) :=
            probEvent_mono _ fun tr ⟨_, l, hl⟩ => by rw [hl]; exact (hardRefQ_ne_hardAltQ hn j l).symm
          rw [probEvent_compl] at hsub; linarith
        linarith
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
          rw [probEvent_probMap_local]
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
            hAlt j l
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
          simp_rw [h1, ← Finset.mul_sum]; congr 1; exact Finset.sum_comm
        rw [hlin]
        calc (16 / 24 : ℝ) = (hardR n : ℝ)⁻¹ * ∑ _l : Fin (hardR n), (16 / 24 : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
                inv_mul_cancel₀ hr_pos.ne', one_mul]
          _ ≤ (hardR n : ℝ)⁻¹ * ∑ l : Fin (hardR n), _ :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => hper_l l) (inv_nonneg.mpr hr_pos.le)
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
      rw [hsimp] at hmul; linarith
    have hlog_comb : paperLog ((n : ℝ) / δ) ≤
        14 * max 1 (Real.log (1 / δ)) + 2 * Real.log (1 + (hardR n : ℝ) / 12) := by
      have hnd_ge2 : (2 : ℝ) ≤ (n : ℝ) / δ := by
        have : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        rw [le_div_iff₀ hδ0]; nlinarith
      have hpl_le : paperLog ((n : ℝ) / δ) ≤ 2 * Real.log ((n : ℝ) / δ) := by
        have hlogb_ge1 : (1 : ℝ) ≤ Real.logb 2 ((n : ℝ) / δ) := by
          rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
          exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hnd_ge2
        unfold paperLog; rw [max_eq_right hlogb_ge1, Real.logb]
        have hln2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
          have h := Real.log_le_log (Real.exp_pos 1)
            (show Real.exp 1 ≤ (2 : ℝ) ^ 2 by have := real_exp_one_le_four; linarith)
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
        rw [show (n : ℝ) / δ = (n : ℝ) * (1 / δ) by ring,
          Real.log_mul hn_pos.ne' (div_pos one_pos hδ0).ne']
      have h1_le : (1 : ℝ) ≤ max 1 (Real.log (1 / δ)) := le_max_left _ _
      have hlogδ_le : Real.log (1 / δ) ≤ max 1 (Real.log (1 / δ)) := le_max_right _ _
      linarith
    have hmul := mul_le_mul_of_nonneg_left hlog_comb (sq_nonneg L)
    linarith [hpartA, hpartB, hmul, show (14 : ℝ) * (510 : ℝ) = 7140 by norm_num]
  have hsum_le : ∑ j : Fin (hardR n), probExpect lawRef (fun t => (pairShotsCount hn P j t : ℝ)) ≤
      AdaptiveBatchProtocol.expectedCopies P.toAdaptiveBatch ρRef := by
    unfold AdaptiveBatchProtocol.expectedCopies AdaptiveBatchProtocol.expectedCopiesSupply
    have hpull : ∑ j : Fin (hardR n), probExpect lawRef (fun t => (pairShotsCount hn P j t : ℝ)) =
        probExpect lawRef (fun t => ∑ j : Fin (hardR n), (pairShotsCount hn P j t : ℝ)) := by
      unfold probExpect; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    rw [hpull]
    refine probExpect_mono lawRef fun t => ?_
    exact_mod_cast sum_pairShotsCount_le_copies hn P t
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

/-- **Item 18 (Complete-group signed-list lower bound at EXACT `ε` for ALL `4 ≤ L`):**
    Requires ONLY `|est Q - H.grad ρ Q| ≤ ε` (NOT `ε / 2`), covering `4 ≤ L < 8` (`app_qubits.tex:70–108`). -/
theorem qubit_pool_complete_group_signed_list_lb_exact_eps {n : ℕ} (hn : 20 ≤ n) {lamH ε δ : ℝ}
    (hlamH : 0 < lamH) (hε : 0 < ε) (hL : 4 ≤ lamH / ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 3)
    (P : CompleteGroupProtocol n (evenSpin n) (hardZ0Obj (by omega) lamH) (PauliString n → ℝ))
    (hP : ∀ ρ : MState (QubitVec n),
      probEvent (AdaptiveBatchProtocol.transcriptLaw P.toAdaptiveBatch (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => ∀ Q ∈ qubitPoolSet (evenSpin n),
          |(AdaptiveBatchProtocol.transcriptOut t) Q - (hardZ0Obj (by omega) lamH).grad ρ Q| ≤ ε) ≥ 1 - δ) :
    ∃ ρ : MState (QubitVec n),
      (1 / 100000 : ℝ) * (n : ℝ) * (lamH / ε) ^ 2 * paperLog ((n : ℝ) / δ) ≤
        AdaptiveBatchProtocol.expectedCopies P.toAdaptiveBatch ρ := by
  have hdec := qubit_hard_family_complete_group_lb hn hlamH hε hL hδ0 hδ1
    (P.map (qubitListDecode hn ε))
    (by
      intro α hα0 hα
      rw [CompleteGroupProtocol.map_toAdaptiveBatch,
        probEvent_protocolMap (E := fun out : PauliString n => out = hardRefQ hn)]
      exact (hP (hardRefState hn hα0 hα)).trans
        (probEvent_mono _ fun t ht => qubitListDecode_hardRef hn hlamH hε hL ht))
    (by
      intro j l α hα0 hα
      rw [CompleteGroupProtocol.map_toAdaptiveBatch,
        probEvent_protocolMap (E := fun out : PauliString n => out = hardAltQ hn j l)]
      exact (hP (hardAltState hn hα0 hα j l)).trans
        (probEvent_mono _ fun t ht => qubitListDecode_hardAlt hn hlamH hε hL j l ht))
  rcases hdec with ⟨ρ, hρ⟩
  refine ⟨ρ, hρ.trans (le_of_eq ?_)⟩
  rw [CompleteGroupProtocol.map_toAdaptiveBatch]
  exact expectedCopies_protocolMap_eq _ P.toAdaptiveBatch ρ

private theorem item18_regression_L4_aux {n : ℕ} (hn : 20 ≤ n) :
    let lamH : ℝ := 4
    let ε : ℝ := 1
    let δ : ℝ := 1 / 3
    let H := hardZ0Obj (by omega : 1 ≤ n) lamH
    let α : ℝ := 3 / (2 * (lamH / ε))
    have hα0 : 0 ≤ α := by positivity
    have hα : 2 * α ≤ 3 / 4 := by dsimp [α, lamH, ε]; norm_num
    let z0 : Fin (hardR n) := ⟨0, by have := hardR_ge_two hn; omega⟩
    (lamH / ε = 4 ∧ 4 ≤ lamH / ε ∧ lamH / ε < 8) ∧
    (0 < (1 / 200 : ℝ) * (lamH / ε) ^ 2 * paperLog ((n : ℝ) / δ)) ∧
    (|H.grad (hardRefState hn hα0 hα) (hardRefQ hn)| = 3 / 2 ∧
     |H.grad (hardRefState hn hα0 hα) (hardAltQ hn z0 z0)| = 0 ∧
     |H.grad (hardAltState hn hα0 hα z0 z0) (hardAltQ hn z0 z0)| = 3) ∧
    (let estRef : PauliString n → ℝ := fun Q => H.grad (hardRefState hn hα0 hα) Q + 3 / 4
     (∀ Q ∈ qubitPoolSet (evenSpin n), |estRef Q - H.grad (hardRefState hn hα0 hα) Q| ≤ ε) ∧
     (ε / 2 < |estRef (hardRefQ hn) - H.grad (hardRefState hn hα0 hα) (hardRefQ hn)|) ∧
     qubitListDecode hn ε estRef = hardRefQ hn) ∧
    (∀ (B : ℕ) (P : AdaptiveBatchProtocol (QubitVec n) (PauliString n → ℝ) B),
      (∀ ρ : MState (QubitVec n),
        probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ∀ Q ∈ qubitPoolSet (evenSpin n),
            |(AdaptiveBatchProtocol.transcriptOut t) Q - H.grad ρ Q| ≤ ε) ≥ 1 - δ) →
      ∃ ρ : MState (QubitVec n),
        (1 / 200 : ℝ) * (lamH / ε) ^ 2 * paperLog ((n : ℝ) / δ) ≤
          AdaptiveBatchProtocol.expectedCopies P ρ) ∧
    (∀ (P : CompleteGroupProtocol n (evenSpin n) H (PauliString n → ℝ)),
      (∀ ρ : MState (QubitVec n),
        probEvent (AdaptiveBatchProtocol.transcriptLaw P.toAdaptiveBatch (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ∀ Q ∈ qubitPoolSet (evenSpin n),
            |(AdaptiveBatchProtocol.transcriptOut t) Q - H.grad ρ Q| ≤ ε) ≥ 1 - δ) →
      ∃ ρ : MState (QubitVec n),
        (1 / 100000 : ℝ) * (n : ℝ) * (lamH / ε) ^ 2 * paperLog ((n : ℝ) / δ) ≤
          AdaptiveBatchProtocol.expectedCopies P.toAdaptiveBatch ρ) := by
  intro lamH ε δ H α hα0 hα z0
  have hlamH : (0 : ℝ) < lamH := by norm_num [lamH]
  have hε : (0 : ℝ) < ε := by norm_num [ε]
  have hL : (4 : ℝ) ≤ lamH / ε := by norm_num [lamH, ε]
  have hδ0 : (0 : ℝ) < δ := by norm_num [δ]
  have hδ1 : δ ≤ 1 / 3 := by norm_num [δ]
  refine ⟨by norm_num [lamH, ε], ?_, ?_, ?_, ?_, ?_⟩
  · have hpl := paperLog_pos ((n : ℝ) / δ)
    positivity
  · refine ⟨?_, ?_, ?_⟩
    · have h := hardRefState_grad_abs hn hlamH hε hL (hardRefQ_mem_qubitPool hn)
      dsimp only at h; rw [ite_eq_left rfl] at h
      rw [show (3 / 2 : ℝ) * ε = 3 / 2 by dsimp [ε]; norm_num] at h
      exact h
    · have h := hardRefState_grad_abs hn hlamH hε hL (hardAltQ_mem_qubitPool hn z0 z0)
      dsimp only at h
      rw [ite_eq_right (hardRefQ_ne_hardAltQ hn z0 z0).symm] at h
      exact h
    · have h := hardAltState_grad_abs hn hlamH hε hL z0 z0 (hardAltQ_mem_qubitPool hn z0 z0)
      dsimp only at h; rw [ite_eq_left rfl] at h
      rw [show (3 : ℝ) * ε = 3 by dsimp [ε]; norm_num] at h
      exact h
  · intro estRef
    have hok : ∀ Q ∈ qubitPoolSet (evenSpin n),
        |estRef Q - H.grad (hardRefState hn hα0 hα) Q| ≤ ε := fun Q _ => by
      dsimp [estRef, ε]; norm_num
    refine ⟨hok, by dsimp [estRef, ε]; norm_num, qubitListDecode_hardRef hn hlamH hε hL hok⟩
  · intro B P hP
    exact qubit_pool_unrestricted_signed_list_lb_exact_eps hn hlamH hε hL hδ0 hδ1 B P hP
  · intro P hP
    exact qubit_pool_complete_group_signed_list_lb_exact_eps hn hlamH hε hL hδ0 hδ1 P hP

/-- **Item 18 concrete `L = 4` regression check (`4 ≤ L < 8`):**
    Instantiates `n = 20, lamH = 4, ε = 1, δ = 1 / 3` (`L = 4 < 8`), verifying non-vacuity,
    exact `|grad|` separation (`0` vs `3/2` vs `3`), exact decoding even at error `3/4 > ε/2`,
    and both exact-`ε` lower bounds at `L = 4`. -/
theorem item18_regression_L4 :
    let hn : 20 ≤ 20 := le_rfl
    let lamH : ℝ := 4
    let ε : ℝ := 1
    let δ : ℝ := 1 / 3
    let H := hardZ0Obj (by omega : 1 ≤ 20) lamH
    let α : ℝ := 3 / (2 * (lamH / ε))
    have hα0 : 0 ≤ α := by positivity
    have hα : 2 * α ≤ 3 / 4 := by dsimp [α, lamH, ε]; norm_num
    (lamH / ε = 4 ∧ 4 ≤ lamH / ε ∧ lamH / ε < 8) ∧
    (0 < (1 / 200 : ℝ) * (lamH / ε) ^ 2 * paperLog ((20 : ℝ) / δ)) ∧
    (|H.grad (hardRefState hn hα0 hα) (hardRefQ hn)| = 3 / 2 ∧
     |H.grad (hardRefState hn hα0 hα) (hardAltQ hn ⟨0, by decide⟩ ⟨0, by decide⟩)| = 0 ∧
     |H.grad (hardAltState hn hα0 hα ⟨0, by decide⟩ ⟨0, by decide⟩)
       (hardAltQ hn ⟨0, by decide⟩ ⟨0, by decide⟩)| = 3) ∧
    (let estRef : PauliString 20 → ℝ := fun Q => H.grad (hardRefState hn hα0 hα) Q + 3 / 4
     (∀ Q ∈ qubitPoolSet (evenSpin 20), |estRef Q - H.grad (hardRefState hn hα0 hα) Q| ≤ ε) ∧
     (ε / 2 < |estRef (hardRefQ hn) - H.grad (hardRefState hn hα0 hα) (hardRefQ hn)|) ∧
     qubitListDecode hn ε estRef = hardRefQ hn) ∧
    (∀ (B : ℕ) (P : AdaptiveBatchProtocol (QubitVec 20) (PauliString 20 → ℝ) B),
      (∀ ρ : MState (QubitVec 20),
        probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ∀ Q ∈ qubitPoolSet (evenSpin 20),
            |(AdaptiveBatchProtocol.transcriptOut t) Q - H.grad ρ Q| ≤ ε) ≥ 1 - δ) →
      ∃ ρ : MState (QubitVec 20),
        (1 / 200 : ℝ) * (lamH / ε) ^ 2 * paperLog ((20 : ℝ) / δ) ≤
          AdaptiveBatchProtocol.expectedCopies P ρ) ∧
    (∀ (P : CompleteGroupProtocol 20 (evenSpin 20) H (PauliString 20 → ℝ)),
      (∀ ρ : MState (QubitVec 20),
        probEvent (AdaptiveBatchProtocol.transcriptLaw P.toAdaptiveBatch (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ∀ Q ∈ qubitPoolSet (evenSpin 20),
            |(AdaptiveBatchProtocol.transcriptOut t) Q - H.grad ρ Q| ≤ ε) ≥ 1 - δ) →
      ∃ ρ : MState (QubitVec 20),
        (1 / 100000 : ℝ) * (20 : ℝ) * (lamH / ε) ^ 2 * paperLog ((20 : ℝ) / δ) ≤
          AdaptiveBatchProtocol.expectedCopies P.toAdaptiveBatch ρ) :=
  item18_regression_L4_aux (n := 20) le_rfl

/-! #### Genuine Complete-Group Eigenspace Resolution (`ResolvesCompleteGroup`, `app_qubits.tex:70–77`) -/

/-- **Genuine eigenspace resolution (`app_qubits.tex:70–75`):**
    A 1-copy POVM `Λ` resolves the complete commuting group `(qEx, isY)` at nonidentity pivot `a`
    with nonzero coefficient iff every effect `E_y` lies inside a definite `±1` eigenspace of every
    nonzero commutator `K_Q = i Q P_a` in the group (`E_y * K_Q = ± E_y`), allowing arbitrary POVM
    refinements inside each joint eigenspace while ruling out trivial non-resolving POVMs such as
    the 1-outcome identity POVM! -/
def ResolvesCompleteGroup {n : ℕ} (spin : Fin n → Bool) (H : PauliObjective n)
    (a : H.ι) (qEx : Fin n) (isY : Bool) {m : ℕ}
    (Λ : POVM (Fin m) (Fin 1 → QubitVec n)) : Prop :=
  H.coeff a ≠ 0 ∧ H.pauli a ≠ (fun _ => .I) ∧
  ∀ (Q : PauliString n), IsQubitGroupWord spin qEx isY Q →
    (hanti : pauliSymplectic Q (H.pauli a) = 1) →
    ∀ y : Fin m,
      let E := (Λ.mats y).mat.submatrix (equivFin1 (QubitVec n)).symm (equivFin1 (QubitVec n)).symm
      ∃ sgn : Bool, E * (pauliCommutatorHerm Q (H.pauli a) hanti).mat =
        (if sgn then (1 : ℂ) else -1) • E

/-- Every resolving POVM is `CompleteGroupCompatible` (since `E * K = ± E` with `E, K` Hermitian
    implies `K * E = ± E = E * K`). -/
lemma ResolvesCompleteGroup.toCompatible {n : ℕ} {spin : Fin n → Bool} {H : PauliObjective n}
    {a : H.ι} {qEx : Fin n} {isY : Bool} {m : ℕ}
    {Λ : POVM (Fin m) (Fin 1 → QubitVec n)}
    (hres : ResolvesCompleteGroup spin H a qEx isY Λ) :
    CompleteGroupCompatible spin H a qEx isY Λ := by
  refine ⟨hres.1, hres.2.1, fun Q hQ4 hanti y => ?_⟩
  rcases hres.2.2 Q hQ4.1 hanti y with ⟨sgn, heig⟩
  let E := (Λ.mats y).mat.submatrix (equivFin1 (QubitVec n)).symm (equivFin1 (QubitVec n)).symm
  let K := (pauliCommutatorHerm Q (H.pauli a) hanti).mat
  have hEH : Eᴴ = E := by
    ext u v
    change star ((Λ.mats y).mat ((equivFin1 (QubitVec n)).symm v) ((equivFin1 (QubitVec n)).symm u)) = _
    have hH := congrFun₂ (Λ.mats y).H.eq ((equivFin1 (QubitVec n)).symm u) ((equivFin1 (QubitVec n)).symm v)
    simpa [E, Matrix.conjTranspose_apply] using hH
  have hKH : Kᴴ = K := (pauliCommutatorHerm Q (H.pauli a) hanti).H.eq
  have hleft : K * E = (if sgn then (1 : ℂ) else -1) • E := by
    have h := congrArg Matrix.conjTranspose heig
    rw [Matrix.conjTranspose_mul, hKH, hEH, Matrix.conjTranspose_smul, hEH] at h
    have hs : star (if sgn then (1 : ℂ) else -1) = (if sgn then (1 : ℂ) else -1) := by
      cases sgn <;> simp
    rwa [hs] at h
  have hcommK : E * K = K * E := heig.trans hleft.symm
  change E * (Complex.I • (pauliMat Q * pauliMat (H.pauli a))) =
    (Complex.I • (pauliMat Q * pauliMat (H.pauli a))) * E at hcommK
  rw [Matrix.mul_smul, Matrix.smul_mul] at hcommK
  exact smul_right_injective _ Complex.I_ne_zero hcommK

/-- Trivial 1-outcome identity POVM on 1 copy (`Λ.mats 0 = 1`). -/
def trivialOneOutcomePOVM (n : ℕ) : POVM (Fin 1) (Fin 1 → QubitVec n) where
  mats := fun _ => (1 : HermitianMat (Fin 1 → QubitVec n) ℂ)
  nonneg := fun _ => HermitianMat.zero_le_iff.mpr Matrix.PosSemidef.one
  normalized := by simp

theorem trivialOneOutcomePOVM_compat_not_resolves_all {n : ℕ} (hn : 20 ≤ n) :
    let H := hardZ0Obj (by omega : 1 ≤ n) 1
    CompleteGroupCompatible (evenSpin n) H () (hardSpare1 hn) true (trivialOneOutcomePOVM n) ∧
    ¬ ResolvesCompleteGroup (evenSpin n) H () (hardSpare1 hn) true (trivialOneOutcomePOVM n) := by
  intro H
  constructor
  · refine ⟨by change (1 : ℝ) ≠ 0; norm_num, ?_, fun Q _ _ y => ?_⟩
    · intro h
      have h0 := congrFun h ⟨0, by omega⟩
      simp [H, hardZ0Obj, singleQubitPauli] at h0
    · have hE : ((trivialOneOutcomePOVM n).mats y).mat.submatrix
          (equivFin1 (QubitVec n)).symm (equivFin1 (QubitVec n)).symm = 1 := by
        ext u v; simp [trivialOneOutcomePOVM, Matrix.one_apply]
      dsimp only
      rw [hE, Matrix.one_mul, Matrix.mul_one]
  · intro hres
    have hQgrp : IsQubitGroupWord (evenSpin n) (hardSpare1 hn) true (hardRefQ hn) := by
      refine ⟨(Finset.mem_filter.mp (hardRefQ_mem_qubitPool hn)).2, ?_, ?_⟩
      · have h01 : hardSpare1 hn ≠ hardSite0 hn := by
          intro h; have := congrArg Fin.val h; simp [hardSpare1, hardSite0] at this
        simp [hardRefQ, h01]
      · intro q hq hne
        have hqI : hardRefQ hn q ≠ .I := (Finset.mem_filter.mp hq).2
        unfold hardRefQ at hqI ⊢
        simp only [hne, ↓reduceIte] at hqI ⊢
        split_ifs at hqI ⊢ <;> simp_all
    have hanti : pauliSymplectic (hardRefQ hn) (H.pauli ()) = 1 := by
      unfold pauliSymplectic
      rw [Finset.sum_eq_single (hardSite0 hn)]
      · simp [hardRefQ, H, hardZ0Obj, singleQubitPauli, hardSite0, pauli1Symplectic, pauli1X, pauli1Z]
      · intro r _ hr
        have hr0 : r ≠ ⟨0, by omega⟩ := hr
        simp [H, hardZ0Obj, singleQubitPauli, hr0, pauli1Symplectic, pauli1X, pauli1Z]
      · simp
    rcases hres.2.2 (hardRefQ hn) hQgrp hanti 0 with ⟨sgn, heig⟩
    have hE : ((trivialOneOutcomePOVM n).mats 0).mat.submatrix
        (equivFin1 (QubitVec n)).symm (equivFin1 (QubitVec n)).symm = 1 := by
      ext u v; simp [trivialOneOutcomePOVM, Matrix.one_apply]
    rw [hE, Matrix.one_mul] at heig
    have htr_lhs : (pauliCommutatorHerm (hardRefQ hn) (H.pauli ()) hanti).mat.trace = 0 := by
      change (Complex.I • (pauliMat (hardRefQ hn) * pauliMat (H.pauli ()))).trace = 0
      rw [Matrix.trace_smul, pauliMat_trace_mul]
      have hne : hardRefQ hn ≠ H.pauli () := by
        intro h; have h0 := congrFun h (hardSite0 hn)
        simp [hardRefQ, H, hardZ0Obj, singleQubitPauli, hardSite0] at h0
      simp [hne]
    have htr_eq := congrArg Matrix.trace heig
    rw [htr_lhs, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul] at htr_eq
    have hcard : (Fintype.card (QubitVec n) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_pos.ne')
    have hsgn_ne : (if sgn then (1 : ℂ) else -1) ≠ 0 := by cases sgn <;> norm_num
    exact mul_ne_zero hsgn_ne hcard htr_eq.symm

/-- **Separation counterexample (Item 18):**
    The trivial 1-outcome identity POVM satisfies `CompleteGroupCompatible` (it commutes with every
    commutator), yet STRICTLY FAILS `ResolvesCompleteGroup` because `Tr(K_Q) = 0 ≠ ± 2^n`! -/
theorem trivialOneOutcomePOVM_compat_not_resolves :
    let hn : 20 ≤ 20 := le_rfl
    let H := hardZ0Obj (by omega : 1 ≤ 20) 1
    CompleteGroupCompatible (evenSpin 20) H () (hardSpare1 hn) true (trivialOneOutcomePOVM 20) ∧
    ¬ ResolvesCompleteGroup (evenSpin 20) H () (hardSpare1 hn) true (trivialOneOutcomePOVM 20) :=
  trivialOneOutcomePOVM_compat_not_resolves_all (n := 20) le_rfl

/-- Helper: every effect `commutingInvolutionEffectMat A σ` is an eigen-operator of every `A r₀`
    with eigenvalue `if σ r₀ then 1 else -1`! -/
lemma commutingInvolutionEffectMat_mul_eq {d : Type} [Fintype d] [DecidableEq d] {k : ℕ}
    (A : Fin k → HermitianMat d ℂ)
    (hsq : ∀ r : Fin k, (A r).mat * (A r).mat = 1)
    (hcomm : ∀ r s : Fin k, (A r).mat * (A s).mat = (A s).mat * (A r).mat)
    (σ : Fin k → Bool) (r₀ : Fin k) :
    commutingInvolutionEffectMat A σ * (A r₀).mat =
      (if σ r₀ then (1 : ℂ) else -1) • commutingInvolutionEffectMat A σ := by
  let proj : Fin k → Matrix d d ℂ := fun r =>
    (1 / 2 : ℂ) • (1 + (if σ r then (1 : ℂ) else -1) • (A r).mat)
  have hproj_comm : ∀ r : Fin k, proj r * (A r₀).mat = (A r₀).mat * proj r := fun r => by
    dsimp only [proj]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, hcomm r r₀]
  have hproj_eig : proj r₀ * (A r₀).mat = (if σ r₀ then (1 : ℂ) else -1) • proj r₀ := by
    dsimp only [proj]
    rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, hsq r₀,
      smul_comm, smul_add, smul_smul]
    cases σ r₀ <;> simp [add_comm]
  have hgen : ∀ l : List (Fin k), r₀ ∈ l →
      matListProd (l.map proj) * (A r₀).mat =
        (if σ r₀ then (1 : ℂ) else -1) • matListProd (l.map proj) := by
    intro l hl
    induction l with
    | nil => simp at hl
    | cons r rs ih =>
        simp only [List.map_cons, matListProd]
        rcases List.mem_cons.mp hl with rfl | hmem
        · -- Move `(A r₀).mat` left across `matListProd (rs.map proj)` to hit `proj r₀`!
          have hcomm_rs : ∀ l' : List (Fin k),
              matListProd (l'.map proj) * (A r₀).mat = (A r₀).mat * matListProd (l'.map proj) := by
            intro l'
            induction l' with
            | nil => simp [matListProd]
            | cons a as iha =>
                simp only [List.map_cons, matListProd, Matrix.mul_assoc, iha]
                rw [← Matrix.mul_assoc, hproj_comm a, Matrix.mul_assoc]
          rw [Matrix.mul_assoc, hcomm_rs rs, ← Matrix.mul_assoc, hproj_eig, Matrix.smul_mul]
        · rw [Matrix.mul_assoc, ih hmem, Matrix.mul_smul]
  exact hgen (List.finRange k) (List.mem_finRange r₀)

/-- Our genuine 1-copy measurement `completeGroupStepPOVM` satisfies `ResolvesCompleteGroup`! -/
theorem completeGroupStepPOVM_resolves {n : ℕ} (spin : Fin n → Bool) (H : PauliObjective n)
    (a : H.ι) (hca : H.coeff a ≠ 0) (hpa : H.pauli a ≠ fun _ => .I)
    (qEx : Fin n) (isY : Bool) :
    ResolvesCompleteGroup spin H a qEx isY (completeGroupStepPOVM spin H a qEx isY) := by
  refine ⟨hca, hpa, fun Q hQ hanti y => ?_⟩
  let G := (qubitPoolSet spin).filter
    (fun Q' => IsQubitGroupWord spin qEx isY Q' ∧ pauliSymplectic Q' (H.pauli a) = 1)
  let eG : Fin G.card ≃ G := (Fintype.equivFinOfCardEq (Fintype.card_coe G)).symm
  let A : Fin G.card → HermitianMat (QubitVec n) ℂ :=
    fun r => pauliCommutatorHerm (eG r).1 (H.pauli a) (Finset.mem_filter.mp (eG r).2).2.2
  have hQG : Q ∈ G := Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ.1⟩, hQ, hanti⟩
  let r₀ : Fin G.card := eG.symm ⟨Q, hQG⟩
  let σ := (Fintype.equivFin (Fin G.card → Bool)).symm y
  refine ⟨σ r₀, ?_⟩
  have hE : ((completeGroupStepPOVM spin H a qEx isY).mats y).mat.submatrix
      (equivFin1 (QubitVec n)).symm (equivFin1 (QubitVec n)).symm =
      commutingInvolutionEffectMat A σ := by ext u v; rfl
  have hAr₀ : (A r₀).mat = (pauliCommutatorHerm Q (H.pauli a) hanti).mat := by
    change Complex.I • (pauliMat (eG (eG.symm ⟨Q, hQG⟩)).1 * pauliMat (H.pauli a)) = _
    rw [Equiv.apply_symm_apply]; rfl
  rw [hE, ← hAr₀]
  exact commutingInvolutionEffectMat_mul_eq A
    (fun r => pauliCommutatorHerm_sq_one _ _ _)
    (fun r s => pauliCommutatorHerm_comm
      (qubitGroupWord_comm (Finset.mem_filter.mp (eG r).2).2.1 (Finset.mem_filter.mp (eG s).2).2.1) _ _)
    σ r₀

/-- Any refinement of a resolving POVM inside each joint eigenspace (`E_y = Π_σ * F_y * Π_σ`, i.e.,
    left/right supported inside the same eigenspace projectors) ALSO satisfies `ResolvesCompleteGroup`! -/
lemma resolvesCompleteGroup_of_eigenspace_refinement {n : ℕ} {spin : Fin n → Bool}
    {H : PauliObjective n} {a : H.ι} {qEx : Fin n} {isY : Bool}
    {m₁ m₂ : ℕ} {Λ₁ : POVM (Fin m₁) (Fin 1 → QubitVec n)}
    (hres : ResolvesCompleteGroup spin H a qEx isY Λ₁)
    (Λ₂ : POVM (Fin m₂) (Fin 1 → QubitVec n))
    (href : ∀ y₂ : Fin m₂, ∃ (y₁ : Fin m₁) (F : Matrix (QubitVec n) (QubitVec n) ℂ),
      (Λ₂.mats y₂).mat.submatrix (equivFin1 (QubitVec n)).symm (equivFin1 (QubitVec n)).symm =
        F * ((Λ₁.mats y₁).mat.submatrix (equivFin1 (QubitVec n)).symm (equivFin1 (QubitVec n)).symm)) :
    ResolvesCompleteGroup spin H a qEx isY Λ₂ := by
  refine ⟨hres.1, hres.2.1, fun Q hQ hanti y₂ => ?_⟩
  rcases href y₂ with ⟨y₁, F, hF⟩
  rcases hres.2.2 Q hQ hanti y₁ with ⟨sgn, heig⟩
  refine ⟨sgn, ?_⟩
  rw [hF, Matrix.mul_assoc, heig, Matrix.mul_smul]

/-- Adaptive single-copy protocol whose EVERY quantum shot genuinely resolves a complete commuting
    group (`ResolvesCompleteGroup`, `app_qubits.tex:70–77`). -/
inductive ResolvingCompleteGroupProtocol (n : ℕ) (spin : Fin n → Bool) (H : PauliObjective n) (Out : Type) : Type
  | halt (out : Out) : ResolvingCompleteGroupProtocol n spin H Out
  | coin (m : ℕ) (hm : 0 < m) (p : ProbDistribution (Fin m))
      (next : Fin m → ResolvingCompleteGroupProtocol n spin H Out) : ResolvingCompleteGroupProtocol n spin H Out
  | step (a : H.ι) (qEx : Fin n) (isY : Bool) (m : ℕ) (hm : 0 < m)
      (Λ : POVM (Fin m) (Fin 1 → QubitVec n))
      (hres : ResolvesCompleteGroup spin H a qEx isY Λ)
      (next : Fin m → ResolvingCompleteGroupProtocol n spin H Out) : ResolvingCompleteGroupProtocol n spin H Out

/-- Forgetful embedding `ResolvingCompleteGroupProtocol → CompleteGroupProtocol` preserving the
    underlying `AdaptiveBatchProtocol` identically. -/
def ResolvingCompleteGroupProtocol.toCompleteGroup {n : ℕ} {spin : Fin n → Bool}
    {H : PauliObjective n} {Out : Type} :
    ResolvingCompleteGroupProtocol n spin H Out → CompleteGroupProtocol n spin H Out
  | .halt out => .halt out
  | .coin m hm p next => .coin m hm p (fun y => (next y).toCompleteGroup)
  | .step a qEx isY m hm Λ hres next =>
      .step a qEx isY m hm Λ hres.toCompatible (fun y => (next y).toCompleteGroup)

def ResolvingCompleteGroupProtocol.bind {n : ℕ} {spin : Fin n → Bool} {H : PauliObjective n}
    {O₁ O₂ : Type} :
    ResolvingCompleteGroupProtocol n spin H O₁ →
    (O₁ → ResolvingCompleteGroupProtocol n spin H O₂) →
    ResolvingCompleteGroupProtocol n spin H O₂
  | .halt o, f => f o
  | .coin m hm p next, f => .coin m hm p (fun y => (next y).bind f)
  | .step a qEx isY m hm Λ hr next, f => .step a qEx isY m hm Λ hr (fun y => (next y).bind f)

def ResolvingCompleteGroupProtocol.map {n : ℕ} {spin : Fin n → Bool} {H : PauliObjective n}
    {O₁ O₂ : Type} (g : O₁ → O₂) :
    ResolvingCompleteGroupProtocol n spin H O₁ → ResolvingCompleteGroupProtocol n spin H O₂
  | .halt o => .halt (g o)
  | .coin m hm p next => .coin m hm p (fun y => (next y).map g)
  | .step a qEx isY m hm Λ hr next => .step a qEx isY m hm Λ hr (fun y => (next y).map g)

def ResolvingCompleteGroupProtocol.seqFin {n : ℕ} {spin : Fin n → Bool} {H : PauliObjective n}
    {Out : Type} : ∀ {r : ℕ}, (Fin r → ResolvingCompleteGroupProtocol n spin H Out) →
      ResolvingCompleteGroupProtocol n spin H (Fin r → Out)
  | 0, _ => .halt (fun i => Fin.elim0 i)
  | _ + 1, P =>
      (P 0).bind fun o0 =>
        (ResolvingCompleteGroupProtocol.seqFin (fun k => P k.succ)).map
          (Fin.cons (α := fun _ => Out) o0)

lemma ResolvingCompleteGroupProtocol.bind_toCompleteGroup {n : ℕ} {spin : Fin n → Bool}
    {H : PauliObjective n} {O₁ O₂ : Type} (P : ResolvingCompleteGroupProtocol n spin H O₁)
    (f : O₁ → ResolvingCompleteGroupProtocol n spin H O₂) :
    (P.bind f).toCompleteGroup = P.toCompleteGroup.bind (fun o => (f o).toCompleteGroup) := by
  induction P with
  | halt o => rfl
  | coin m hm p next ih => simp only [bind, toCompleteGroup, CompleteGroupProtocol.bind]; congr 1; funext y; exact ih y
  | step a qEx isY m hm Λ hr next ih =>
      simp only [bind, toCompleteGroup, CompleteGroupProtocol.bind]; congr 1; funext y; exact ih y

lemma ResolvingCompleteGroupProtocol.map_toCompleteGroup {n : ℕ} {spin : Fin n → Bool}
    {H : PauliObjective n} {O₁ O₂ : Type} (g : O₁ → O₂)
    (P : ResolvingCompleteGroupProtocol n spin H O₁) :
    (P.map g).toCompleteGroup = P.toCompleteGroup.map g := by
  induction P with
  | halt o => rfl
  | coin m hm p next ih => simp only [map, toCompleteGroup, CompleteGroupProtocol.map]; congr 1; funext y; exact ih y
  | step a qEx isY m hm Λ hr next ih =>
      simp only [map, toCompleteGroup, CompleteGroupProtocol.map]; congr 1; funext y; exact ih y

lemma ResolvingCompleteGroupProtocol.seqFin_toCompleteGroup {n : ℕ} {spin : Fin n → Bool}
    {H : PauliObjective n} {Out : Type} :
    ∀ {r : ℕ} (P : Fin r → ResolvingCompleteGroupProtocol n spin H Out),
      (ResolvingCompleteGroupProtocol.seqFin P).toCompleteGroup =
        CompleteGroupProtocol.seqFin (fun i => (P i).toCompleteGroup)
  | 0, _ => rfl
  | _ + 1, P => by
      simp only [seqFin, bind_toCompleteGroup, map_toCompleteGroup, CompleteGroupProtocol.seqFin]
      congr 1; funext o0; congr 1
      exact seqFin_toCompleteGroup (fun k => P k.succ)

/-- Resolving single-shot complete-group protocol whose `.toCompleteGroup` equals
    `completeGroupShotProtocol` identically. -/
def resolvingCompleteGroupShot {n : ℕ} (spin : Fin n → Bool) (H : PauliObjective n)
    (hlam : 0 < H.lambdaH) (qEx : Fin n) (isY : Bool) :
    ResolvingCompleteGroupProtocol n spin H (PauliString n → ℝ) :=
  let mI := Fintype.card H.ι
  have hmI : 0 < mI := by
    have : Nonempty H.ι := H.nonempty_of_lambdaH_pos hlam
    exact Fintype.card_pos
  let eI : Fin mI ≃ H.ι := (Fintype.equivFin H.ι).symm
  let pI : ProbDistribution (Fin mI) := probMap eI.symm (H.termDist hlam)
  .coin mI hmI pI fun idx =>
    let a := eI idx
    if h : H.coeff a ≠ 0 ∧ H.pauli a ≠ (fun _ => .I) then
      let G := (qubitPoolSet spin).filter
        (fun Q => IsQubitGroupWord spin qEx isY Q ∧ pauliSymplectic Q (H.pauli a) = 1)
      let eG : Fin G.card ≃ G := (Fintype.equivFinOfCardEq (Fintype.card_coe G)).symm
      let eOut : Fin (Fintype.card (Fin G.card → Bool)) ≃ (Fin G.card → Bool) := (Fintype.equivFin _).symm
      .step a qEx isY (Fintype.card (Fin G.card → Bool)) Fintype.card_pos
        (completeGroupStepPOVM spin H a qEx isY)
        (completeGroupStepPOVM_resolves spin H a h.1 h.2 qEx isY)
        (fun y => .halt fun Q =>
          if hQG : Q ∈ G then
            FermionicObjective.coeffSign (H.coeff a) *
              (if eOut y (eG.symm ⟨Q, hQG⟩) then (1 : ℝ) else -1)
          else 0)
    else .halt (fun _ => 0)

lemma resolvingCompleteGroupShot_toCompleteGroup {n : ℕ} (spin : Fin n → Bool) (H : PauliObjective n)
    (hlam : 0 < H.lambdaH) (qEx : Fin n) (isY : Bool) :
    (resolvingCompleteGroupShot spin H hlam qEx isY).toCompleteGroup =
      completeGroupShotProtocol spin H hlam qEx isY := by
  unfold resolvingCompleteGroupShot completeGroupShotProtocol
  dsimp only [ResolvingCompleteGroupProtocol.toCompleteGroup]
  congr 1; funext idx
  split_ifs <;> rfl

/-- **Matching UB + exact-`ε` LB for `ResolvingCompleteGroupProtocol` (`app_qubits.tex:70–108`):**
    1. Upper bound: there is a genuine `ResolvingCompleteGroupProtocol` using `≤ 300 n L^2 log(n/δ)`
       copies achieving full-list accuracy `ε / 2` (hence both exact-`ε` list and `ε`-selection).
    2. Lower bound: EVERY `ResolvingCompleteGroupProtocol` solving exact-`ε` signed-list estimation
       for `4 ≤ L` requires `Ω(n L^2 log(n/δ))` expected copies. -/
theorem qubit_pool_resolving_complete_group_ub_lb {n : ℕ} (hn : 20 ≤ n) {lamH ε δ : ℝ}
    (hlamH : 0 < lamH) (hε : 0 < ε) (hL : 4 ≤ lamH / ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 3) :
    let H := hardZ0Obj (by omega) lamH
    let L := lamH / ε
    (∃ (N : ℕ) (P : ResolvingCompleteGroupProtocol n (evenSpin n) H (PauliString n → ℝ)),
      (N : ℝ) ≤ 300 * (n : ℝ) * L ^ 2 * paperLog ((n : ℝ) / δ) ∧
      (∀ t : AdaptiveBatchProtocol.Transcript P.toCompleteGroup.toAdaptiveBatch,
        AdaptiveBatchProtocol.transcriptCopies t ≤ N) ∧
      ∀ ρ : MState (QubitVec n),
        probEvent (AdaptiveBatchProtocol.transcriptLaw P.toCompleteGroup.toAdaptiveBatch
          (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ∀ Q ∈ qubitPoolSet (evenSpin n),
            |(AdaptiveBatchProtocol.transcriptOut t) Q - H.grad ρ Q| ≤ ε / 2) ≥ 1 - δ) ∧
    (∀ (P : ResolvingCompleteGroupProtocol n (evenSpin n) H (PauliString n → ℝ)),
      (∀ ρ : MState (QubitVec n),
        probEvent (AdaptiveBatchProtocol.transcriptLaw P.toCompleteGroup.toAdaptiveBatch
          (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ∀ Q ∈ qubitPoolSet (evenSpin n),
            |(AdaptiveBatchProtocol.transcriptOut t) Q - H.grad ρ Q| ≤ ε) ≥ 1 - δ) →
      ∃ ρ : MState (QubitVec n),
        (1 / 100000 : ℝ) * (n : ℝ) * L ^ 2 * paperLog ((n : ℝ) / δ) ≤
          AdaptiveBatchProtocol.expectedCopies P.toCompleteGroup.toAdaptiveBatch ρ) := by
  classical
  intro H L
  have hlam : 0 < H.lambdaH := by rw [hardZ0Obj_lambdaH _ hlamH]; exact hlamH
  have hL_ge1 : 1 ≤ H.lambdaH / ε := by rw [hardZ0Obj_lambdaH _ hlamH]; linarith
  constructor
  · -- Construct the resolving UB protocol explicitly (same tree as `qubit_pool_complete_group_ub`!)
    let Mg : ℕ := Nat.ceil (100 * (H.lambdaH / ε) ^ 2 * paperLog ((n : ℝ) / δ))
    let eGrp : Fin (2 * n) ≃ Fin n × Bool :=
      (Fintype.equivFinOfCardEq (by simp [mul_comm])).symm
    let grpProt (g : Fin (2 * n)) : ResolvingCompleteGroupProtocol n (evenSpin n) H (PauliString n → ℝ) :=
      (ResolvingCompleteGroupProtocol.seqFin (fun _ : Fin Mg =>
        resolvingCompleteGroupShot (evenSpin n) H hlam (eGrp g).1 (eGrp g).2)).map
        (fun outs Q => H.lambdaH * (Mg : ℝ)⁻¹ * ∑ t : Fin Mg, outs t Q)
    let grpOf (Q : PauliString n) : Fin (2 * n) :=
      if h : Q ∈ qubitPoolSet (evenSpin n) then
        eGrp.symm (Classical.choose (exists_qubitGroup_of_mem h),
          Classical.choose (Classical.choose_spec (exists_qubitGroup_of_mem h)))
      else ⟨0, by omega⟩
    let P : ResolvingCompleteGroupProtocol n (evenSpin n) H (PauliString n → ℝ) :=
      (ResolvingCompleteGroupProtocol.seqFin grpProt).map (fun allEst Q => allEst (grpOf Q) Q)
    -- Show `P.toCompleteGroup` agrees with the exact protocol built in `qubit_pool_complete_group_ub`
    -- via direct Hoeffding reuse of `completeGroupShot_bound_and_mean`!
    have hLpos : 0 < H.lambdaH / ε := div_pos hlam hε
    have hpl_ge : 1 ≤ paperLog ((n : ℝ) / δ) := paperLog_ge_one _
    have hMg_pos : 0 < Mg := Nat.ceil_pos.mpr
      (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hLpos)) (paperLog_pos _))
    have hMg_ge : 100 * (H.lambdaH / ε) ^ 2 * paperLog ((n : ℝ) / δ) ≤ (Mg : ℝ) := Nat.le_ceil _
    have hMg_le : (Mg : ℝ) ≤ 150 * (H.lambdaH / ε) ^ 2 * paperLog ((n : ℝ) / δ) := by
      have hlt := Nat.ceil_lt_add_one (show 0 ≤ 100 * (H.lambdaH / ε) ^ 2 * paperLog ((n : ℝ) / δ) from
        mul_nonneg (by positivity) (paperLog_pos _).le)
      have h1 : (1 : ℝ) ≤ (H.lambdaH / ε) ^ 2 * paperLog ((n : ℝ) / δ) := by
        nlinarith [one_le_pow₀ (n := 2) hL_ge1]
      linarith
    have hgrp_eq : ∀ g : Fin (2 * n), (grpProt g).toCompleteGroup =
        (CompleteGroupProtocol.seqFin (fun _ : Fin Mg =>
          completeGroupShotProtocol (evenSpin n) H hlam (eGrp g).1 (eGrp g).2)).map
          (fun outs Q => H.lambdaH * (Mg : ℝ)⁻¹ * ∑ t : Fin Mg, outs t Q) := fun g => by
      dsimp only [grpProt]
      rw [ResolvingCompleteGroupProtocol.map_toCompleteGroup,
        ResolvingCompleteGroupProtocol.seqFin_toCompleteGroup]
      congr 1; congr 1; funext _
      exact resolvingCompleteGroupShot_toCompleteGroup _ _ _ _ _
    have hP_to : P.toCompleteGroup.toAdaptiveBatch =
        protocolMap (fun allEst Q => allEst (grpOf Q) Q)
          (protocolSeqFin (fun g => (grpProt g).toCompleteGroup.toAdaptiveBatch)) := by
      dsimp only [P]
      rw [ResolvingCompleteGroupProtocol.map_toCompleteGroup,
        ResolvingCompleteGroupProtocol.seqFin_toCompleteGroup,
        CompleteGroupProtocol.map_toAdaptiveBatch, CompleteGroupProtocol.seqFin_toAdaptiveBatch]
    refine ⟨2 * n * Mg, P, ?_, ?_, ?_⟩
    · rw [hardZ0Obj_lambdaH (by omega) hlamH] at hMg_le
      push_cast
      have hm := mul_le_mul_of_nonneg_left hMg_le (show (0 : ℝ) ≤ 2 * (n : ℝ) by positivity)
      linarith [show 2 * (n : ℝ) * (150 * L ^ 2 * paperLog ((n : ℝ) / δ)) =
        300 * (n : ℝ) * L ^ 2 * paperLog ((n : ℝ) / δ) by ring]
    · intro t
      have hgrp_cap : ∀ (g : Fin (2 * n)) (tg : AdaptiveBatchProtocol.Transcript (grpProt g).toCompleteGroup.toAdaptiveBatch),
          AdaptiveBatchProtocol.transcriptCopies tg ≤ Mg := by
        intro g tg
        have h1 : (grpProt g).toCompleteGroup.toAdaptiveBatch =
            protocolMap (fun (outs : Fin Mg → PauliString n → ℝ) Q => H.lambdaH * (Mg : ℝ)⁻¹ * ∑ t : Fin Mg, outs t Q)
              (protocolSeqFin (fun _ : Fin Mg =>
                (completeGroupShotProtocol (evenSpin n) H hlam (eGrp g).1 (eGrp g).2).toAdaptiveBatch)) := by
          rw [hgrp_eq g, CompleteGroupProtocol.map_toAdaptiveBatch, CompleteGroupProtocol.seqFin_toAdaptiveBatch]
        have haux : ∀ (Q : AdaptiveBatchProtocol (QubitVec n) (PauliString n → ℝ) 1),
            Q = protocolMap (fun (outs : Fin Mg → PauliString n → ℝ) Q => H.lambdaH * (Mg : ℝ)⁻¹ * ∑ t : Fin Mg, outs t Q)
                  (protocolSeqFin (fun _ : Fin Mg =>
                    (completeGroupShotProtocol (evenSpin n) H hlam (eGrp g).1 (eGrp g).2).toAdaptiveBatch)) →
            ∀ ts : AdaptiveBatchProtocol.Transcript Q, AdaptiveBatchProtocol.transcriptCopies ts ≤ Mg := by
          rintro _ rfl ts
          refine transcriptCopies_map_le _ _ (N := Mg) (fun ts' => ?_) ts
          have h2 := transcriptCopies_seqFin_le
            (fun _ : Fin Mg => (completeGroupShotProtocol (evenSpin n) H hlam (eGrp g).1 (eGrp g).2).toAdaptiveBatch)
            (fun _ => 1) (fun _ => completeGroupShot_copies_le (evenSpin n) H hlam _ _) ts'
          simpa using h2
        exact haux _ h1 tg
      have hauxP : ∀ (Q : AdaptiveBatchProtocol (QubitVec n) (PauliString n → ℝ) 1),
          Q = protocolMap (fun allEst Q => allEst (grpOf Q) Q)
                (protocolSeqFin (fun g => (grpProt g).toCompleteGroup.toAdaptiveBatch)) →
          ∀ t' : AdaptiveBatchProtocol.Transcript Q, AdaptiveBatchProtocol.transcriptCopies t' ≤ 2 * n * Mg := by
        rintro _ rfl t'
        refine transcriptCopies_map_le _ _ (N := 2 * n * Mg) (fun ts' => ?_) t'
        have h1 := transcriptCopies_seqFin_le (fun g => (grpProt g).toCompleteGroup.toAdaptiveBatch)
          (fun _ => Mg) hgrp_cap ts'
        simpa [mul_comm] using h1
      exact hauxP _ hP_to t
    · intro ρ
      rw [ge_iff_le]
      have hcompl : 1 - probEvent (AdaptiveBatchProtocol.transcriptLaw P.toCompleteGroup.toAdaptiveBatch
            (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ∀ Q ∈ qubitPoolSet (evenSpin n),
            |(AdaptiveBatchProtocol.transcriptOut t) Q - H.grad ρ Q| ≤ ε / 2) =
          probEvent (AdaptiveBatchProtocol.transcriptLaw P.toCompleteGroup.toAdaptiveBatch
            (AdaptiveBatchProtocol.iidSupply ρ))
            (fun t => ∃ Q ∈ qubitPoolSet (evenSpin n),
              ε / 2 < |(AdaptiveBatchProtocol.transcriptOut t) Q - H.grad ρ Q|) := by
        rw [← probEvent_compl]
        refine probEvent_congr_iff_local _ fun t => ?_
        simp only [not_forall, not_le, exists_prop]
      suffices hbad : probEvent (AdaptiveBatchProtocol.transcriptLaw P.toCompleteGroup.toAdaptiveBatch
            (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ∃ Q ∈ qubitPoolSet (evenSpin n),
            ε / 2 < |(AdaptiveBatchProtocol.transcriptOut t) Q - H.grad ρ Q|) ≤ δ by linarith
      refine (probEvent_biUnion_le _ (qubitPoolSet (evenSpin n)) _).trans ?_
      have hperQ : ∀ Q ∈ qubitPoolSet (evenSpin n),
          probEvent (AdaptiveBatchProtocol.transcriptLaw P.toCompleteGroup.toAdaptiveBatch
            (AdaptiveBatchProtocol.iidSupply ρ))
            (fun t => ε / 2 < |(AdaptiveBatchProtocol.transcriptOut t) Q - H.grad ρ Q|) ≤
            δ / (32 * (n : ℝ) ^ 4) := by
        intro Q hQ
        set g := grpOf Q
        have hQgrp : IsQubitGroupWord (evenSpin n) (eGrp g).1 (eGrp g).2 Q := by
          dsimp only [g, grpOf]; simp only [hQ, ↓reduceDIte, Equiv.apply_symm_apply]
          exact Classical.choose_spec (Classical.choose_spec (exists_qubitGroup_of_mem hQ))
        have hpeq : ∀ (A B : AdaptiveBatchProtocol (QubitVec n) (PauliString n → ℝ) 1), A = B →
            probEvent (AdaptiveBatchProtocol.transcriptLaw A (AdaptiveBatchProtocol.iidSupply ρ))
              (fun t => ε / 2 < |(AdaptiveBatchProtocol.transcriptOut t) Q - H.grad ρ Q|) =
            probEvent (AdaptiveBatchProtocol.transcriptLaw B (AdaptiveBatchProtocol.iidSupply ρ))
              (fun t => ε / 2 < |(AdaptiveBatchProtocol.transcriptOut t) Q - H.grad ρ Q|) := by
          rintro _ _ rfl; rfl
        rw [hpeq _ _ hP_to,
          probEvent_protocolMap (E := fun est : PauliString n → ℝ => ε / 2 < |est Q - H.grad ρ Q|),
          probEvent_seqFin_coord (E := fun est : PauliString n → ℝ => ε / 2 < |est Q - H.grad ρ Q|)]
        have hge : (grpProt g).toCompleteGroup.toAdaptiveBatch =
            protocolMap (fun (outs : Fin Mg → PauliString n → ℝ) Q' => H.lambdaH * (Mg : ℝ)⁻¹ * ∑ t : Fin Mg, outs t Q')
              (protocolSeqFin (fun _ : Fin Mg =>
                (completeGroupShotProtocol (evenSpin n) H hlam (eGrp g).1 (eGrp g).2).toAdaptiveBatch)) := by
          rw [hgrp_eq g, CompleteGroupProtocol.map_toAdaptiveBatch, CompleteGroupProtocol.seqFin_toAdaptiveBatch]
        rw [hpeq _ _ hge,
          probEvent_protocolMap (E := fun est : PauliString n → ℝ => ε / 2 < |est Q - H.grad ρ Q|)]
        let Pshot := (completeGroupShotProtocol (evenSpin n) H hlam (eGrp g).1 (eGrp g).2).toAdaptiveBatch
        let lawShot := AdaptiveBatchProtocol.transcriptLaw Pshot (AdaptiveBatchProtocol.iidSupply ρ)
        have hseq_law : ∀ (r : ℕ) (E : (Fin r → PauliString n → ℝ) → Prop) [DecidablePred E],
            probEvent (AdaptiveBatchProtocol.transcriptLaw
              (protocolSeqFin (fun _ : Fin r => Pshot)) (AdaptiveBatchProtocol.iidSupply ρ))
              (fun t => E (AdaptiveBatchProtocol.transcriptOut t)) =
            probEvent (probProdPi (fun _ : Fin r => lawShot))
              (fun ts => E (fun i => AdaptiveBatchProtocol.transcriptOut (ts i))) := by
          intro r
          induction r with
          | zero =>
              intro E _
              rw [probEvent_eq_expect, probEvent_eq_expect]; unfold probExpect
              simp only [protocolSeqFin, AdaptiveBatchProtocol.transcriptLaw, AdaptiveBatchProtocol.transcriptOut]
              have h1 : ∑ t : PUnit, (ProbDistribution.constant PUnit.unit t : ℝ) *
                  (if E (fun i => Fin.elim0 i) then (1 : ℝ) else 0) =
                  if E (fun i => Fin.elim0 i) then 1 else 0 := by simp
              have h2 : ∑ ts : Fin 0 → AdaptiveBatchProtocol.Transcript Pshot,
                  (probProdPi (fun _ : Fin 0 => lawShot) ts : ℝ) *
                  (if E (fun i => AdaptiveBatchProtocol.transcriptOut (ts i)) then (1 : ℝ) else 0) =
                  if E (fun i => Fin.elim0 i) then 1 else 0 := by
                rw [Fintype.sum_unique]
                have hp1 : (probProdPi (fun _ : Fin 0 => lawShot) default : ℝ) = 1 := by
                  rw [probProdPi_apply]; simp
                have hf1 : (fun i : Fin 0 =>
                    AdaptiveBatchProtocol.transcriptOut ((default : Fin 0 → AdaptiveBatchProtocol.Transcript Pshot) i)) =
                    (fun i : Fin 0 => Fin.elim0 i) := funext fun i => Fin.elim0 i
                rw [hp1, one_mul, hf1]
              exact h1.trans h2.symm
          | succ r ihr =>
              intro E _
              rw [protocolSeqFin, probEvent_protocolBind]
              have hstep : ∀ o0 : PauliString n → ℝ,
                  probEvent (AdaptiveBatchProtocol.transcriptLaw
                    (protocolMap (Fin.cons (α := fun _ => PauliString n → ℝ) o0)
                      (protocolSeqFin (fun _ : Fin r => Pshot))) (AdaptiveBatchProtocol.iidSupply ρ))
                    (fun t => E (AdaptiveBatchProtocol.transcriptOut t)) =
                  probEvent (probProdPi (fun _ : Fin r => lawShot))
                    (fun ts => E (Fin.cons o0 (fun i => AdaptiveBatchProtocol.transcriptOut (ts i)))) := fun o0 => by
                rw [probEvent_protocolMap (E := E)]
                exact ihr (fun v => E (Fin.cons o0 v))
              simp_rw [hstep]
              let eS : (Fin (r + 1) → AdaptiveBatchProtocol.Transcript Pshot) ≃
                  AdaptiveBatchProtocol.Transcript Pshot × (Fin r → AdaptiveBatchProtocol.Transcript Pshot) :=
                { toFun := fun ts => (ts 0, fun i => ts i.succ)
                  invFun := fun pr => Fin.cons (α := fun _ => AdaptiveBatchProtocol.Transcript Pshot) pr.1 pr.2
                  left_inv := fun ts => by funext i; refine Fin.cases ?_ ?_ i <;> simp
                  right_inv := fun ⟨a, b⟩ => Prod.ext (by simp) (funext fun i => by simp) }
              rw [probEvent_eq_expect]; unfold probExpect
              conv_rhs => rw [← Equiv.sum_comp eS.symm, Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun t0 _ => ?_
              dsimp only
              rw [probEvent_eq_expect]; unfold probExpect; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun ts _ => ?_
              have hp : (probProdPi (fun _ : Fin (r + 1) => lawShot) (eS.symm (t0, ts)) : ℝ) =
                  (lawShot t0 : ℝ) * (probProdPi (fun _ : Fin r => lawShot) ts : ℝ) := by
                rw [probProdPi_apply, Fin.prod_univ_succ, probProdPi_apply]; rfl
              have hc : (fun i : Fin (r + 1) => AdaptiveBatchProtocol.transcriptOut (eS.symm (t0, ts) i)) =
                  Fin.cons (AdaptiveBatchProtocol.transcriptOut t0) (fun i => AdaptiveBatchProtocol.transcriptOut (ts i)) := by
                funext i; refine Fin.cases rfl (fun _ => rfl) i
              rw [hp, hc]; ring
        rw [hseq_law Mg (fun outs => ε / 2 < |H.lambdaH * (Mg : ℝ)⁻¹ * (∑ i : Fin Mg, outs i Q) - H.grad ρ Q|)]
        have hbm := completeGroupShot_bound_and_mean (evenSpin n) H hlam (eGrp g).1 (eGrp g).2 hQgrp ρ
        have hmono : probEvent (probProdPi (fun _ : Fin Mg => lawShot))
            (fun ts => ε / 2 < |H.lambdaH * (Mg : ℝ)⁻¹ * (∑ i : Fin Mg, (AdaptiveBatchProtocol.transcriptOut (ts i)) Q) - H.grad ρ Q|) ≤
            probEvent (probProdPi (fun _ : Fin Mg => lawShot))
              (fun ts => 1 / (2 * (H.lambdaH / ε)) ≤
                |(Mg : ℝ)⁻¹ * (∑ i : Fin Mg, (AdaptiveBatchProtocol.transcriptOut (ts i)) Q) - H.grad ρ Q / H.lambdaH|) := by
          refine probEvent_mono _ fun ts hts => ?_
          have hfac : H.lambdaH * (Mg : ℝ)⁻¹ * (∑ i : Fin Mg, (AdaptiveBatchProtocol.transcriptOut (ts i)) Q) - H.grad ρ Q =
              H.lambdaH * ((Mg : ℝ)⁻¹ * (∑ i : Fin Mg, (AdaptiveBatchProtocol.transcriptOut (ts i)) Q) - H.grad ρ Q / H.lambdaH) := by
            field_simp [hlam.ne']
          rw [hfac, abs_mul, abs_of_pos hlam] at hts
          have hdiv : (ε / 2) / H.lambdaH = 1 / (2 * (H.lambdaH / ε)) := by field_simp [hlam.ne', hε.ne']
          rw [← hdiv, div_le_iff₀' hlam]; linarith
        refine hmono.trans ?_
        have hhf := hoeffding_subset_avg (fun _ : Fin Mg => lawShot)
          (fun _ t => (AdaptiveBatchProtocol.transcriptOut t) Q)
          (Finset.univ : Finset (Fin Mg)) (by simpa using hMg_pos)
          (fun _ _ t => hbm.1 t) (fun _ _ => hbm.2) (by positivity : (0 : ℝ) ≤ 1 / (2 * (H.lambdaH / ε)))
        simp only [Finset.card_univ, Fintype.card_fin] at hhf
        refine hhf.trans ?_
        have hlog_bound : Real.log (64 * (n : ℝ) ^ 4 / δ) ≤ 8 * paperLog ((n : ℝ) / δ) := by
          have hnd : (2 : ℝ) ≤ (n : ℝ) / δ := by
            have : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            rw [le_div_iff₀ hδ0]; nlinarith
          have h1 : 64 * (n : ℝ) ^ 4 / δ ≤ ((n : ℝ) / δ) ^ 10 := by
            have h64 : (64 : ℝ) ≤ ((n : ℝ) / δ) ^ 6 := by
              calc (64 : ℝ) = 2 ^ 6 := by norm_num
                _ ≤ ((n : ℝ) / δ) ^ 6 := pow_le_pow_left₀ (by norm_num) hnd 6
            have h4 : (n : ℝ) ^ 4 / δ ≤ ((n : ℝ) / δ) ^ 4 := by
              rw [div_pow]
              apply div_le_div_of_nonneg_left (by positivity) (pow_pos hδ0 4)
              have hle1 : δ ^ 3 ≤ 1 := pow_le_one₀ hδ0.le (by linarith)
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
        have hexp_le : -(Mg : ℝ) * (1 / (2 * (H.lambdaH / ε))) ^ 2 / 2 ≤ -Real.log (64 * (n : ℝ) ^ 4 / δ) := by
          have h1 : (Mg : ℝ) * (1 / (2 * (H.lambdaH / ε))) ^ 2 / 2 = (Mg : ℝ) / (8 * (H.lambdaH / ε) ^ 2) := by
            field_simp [hLpos.ne']; ring
          rw [neg_mul, neg_div, h1, neg_le_neg_iff]
          have h2 : 8 * paperLog ((n : ℝ) / δ) ≤ (Mg : ℝ) / (8 * (H.lambdaH / ε) ^ 2) := by
            rw [le_div_iff₀ (by positivity)]
            have hnn : 0 ≤ (H.lambdaH / ε) ^ 2 * paperLog ((n : ℝ) / δ) :=
              mul_nonneg (sq_nonneg _) (paperLog_pos _).le
            linarith
          linarith [hlog_bound, h2]
        calc 2 * Real.exp (-(Mg : ℝ) * (1 / (2 * (H.lambdaH / ε))) ^ 2 / 2)
            ≤ 2 * Real.exp (-Real.log (64 * (n : ℝ) ^ 4 / δ)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) zero_le_two
          _ = 2 * (64 * (n : ℝ) ^ 4 / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
          _ = δ / (32 * (n : ℝ) ^ 4) := by field_simp [hδ0.ne', (show (0 : ℝ) < (n : ℝ) by positivity).ne']; ring
      have hcard_pool : ((qubitPoolSet (evenSpin n)).card : ℝ) ≤ 32 * (n : ℝ) ^ 4 := by
        exact_mod_cast card_qubitPoolSet_le (by omega) (evenSpin n)
      calc ∑ Q ∈ qubitPoolSet (evenSpin n), probEvent _ _
          ≤ ∑ _Q ∈ qubitPoolSet (evenSpin n), δ / (32 * (n : ℝ) ^ 4) := Finset.sum_le_sum hperQ
        _ = ((qubitPoolSet (evenSpin n)).card : ℝ) * (δ / (32 * (n : ℝ) ^ 4)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (32 * (n : ℝ) ^ 4) * (δ / (32 * (n : ℝ) ^ 4)) := mul_le_mul_of_nonneg_right hcard_pool (by positivity)
        _ = δ := mul_div_cancel₀ δ (by positivity)
  · intro P hP
    exact qubit_pool_complete_group_signed_list_lb_exact_eps hn hlamH hε hL hδ0 hδ1 P.toCompleteGroup hP

end Item18QubitPoolTight

/-! ## Section 2: Item 20 — Fixed-Accuracy Weyl Example at Size `M` on `⌈log₂ p⌉` Qubits -/

section Item20WeylFixedAccuracyM

/-- Exact adjoint-pair identity for Weyl operators (`app_batch.tex:27–28`):
    `W_{a, -b} = W_{a, b}ᴴ` with ZERO global phase! -/
lemma weylW_neg_eq_conjTranspose (p : ℕ) [Fact p.Prime] (hp_odd : p ≠ 2) (a b : ZMod p) :
    weylW p a (-b) = (weylW p a b)ᴴ := by
  ext x y
  rw [weylW_entry p hp_odd a (-b) x y, weylW_conjTranspose_entry p hp_odd a b x y]
  have hsub : y + (-b) = y - b := by ring
  rw [hsub]
  split_ifs
  · congr 1; ring
  · rfl

lemma weylReHerm_neg (p : ℕ) [Fact p.Prime] (hp_odd : p ≠ 2) (a b : ZMod p) :
    weylReHerm p a (-b) = weylReHerm p a b := by
  apply HermitianMat.ext
  change ((1 / 2 : ℝ) : ℂ) • (weylW p a (-b) + (weylW p a (-b))ᴴ) =
    ((1 / 2 : ℝ) : ℂ) • (weylW p a b + (weylW p a b)ᴴ)
  rw [weylW_neg_eq_conjTranspose p hp_odd a b, Matrix.conjTranspose_conjTranspose, add_comm]

lemma weylImHerm_neg (p : ℕ) [Fact p.Prime] (hp_odd : p ≠ 2) (a b : ZMod p) :
    weylImHerm p a (-b) = -weylImHerm p a b := by
  apply HermitianMat.ext
  change (-(Complex.I / 2)) • (weylW p a (-b) - (weylW p a (-b))ᴴ) =
    -((-(Complex.I / 2)) • (weylW p a b - (weylW p a b)ᴴ))
  rw [weylW_neg_eq_conjTranspose p hp_odd a b, Matrix.conjTranspose_conjTranspose,
    ← neg_sub (weylW p a b), smul_neg]

/-- Hermitian real and imaginary parts of pure clock powers `Z^c` (`1 ≤ c ≤ (p - 1)/2`). -/
def weylZReHerm (p : ℕ) [NeZero p] (c : ℕ) : HermitianMat (ZMod p) ℂ :=
  ⟨((1 / 2 : ℝ) : ℂ) • ((weylZ p) ^ c + ((weylZ p) ^ c)ᴴ), by
    change (((1 / 2 : ℝ) : ℂ) • ((weylZ p) ^ c + ((weylZ p) ^ c)ᴴ))ᴴ = _
    rw [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]⟩

def weylZImHerm (p : ℕ) [NeZero p] (c : ℕ) : HermitianMat (ZMod p) ℂ :=
  ⟨(-(Complex.I / 2)) • ((weylZ p) ^ c - ((weylZ p) ^ c)ᴴ), by
    change ((-(Complex.I / 2)) • ((weylZ p) ^ c - ((weylZ p) ^ c)ᴴ))ᴴ = _
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose, RCLike.star_def, map_neg, map_div₀, Complex.conj_I,
      map_ofNat]
    ext i j; simp; ring⟩

/-- Isometric embedding `V : ℂ^p → ℂ^{2^q}` (`q = Nat.clog 2 p`) mapping `|z⟩` (`z : ZMod p`) to
    the binary register state `|z.val⟩` on `Fin q → Bool`. -/
def weylIsometry (p : ℕ) [Fact p.Prime] : Matrix (Fin (Nat.clog 2 p) → Bool) (ZMod p) ℂ :=
  fun s z => if readReg 0 (Nat.clog 2 p) (by omega) s = z.val then 1 else 0

lemma weylIsometry_isometry (p : ℕ) [Fact p.Prime] :
    (weylIsometry p)ᴴ * weylIsometry p = 1 := by
  have hpw : p ≤ 2 ^ Nat.clog 2 p := Nat.le_pow_clog (by omega) p
  ext z₁ z₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  let s₁ : Fin (Nat.clog 2 p) → Bool := fun r => z₁.val.testBit r.val
  have hs₁ : readReg 0 (Nat.clog 2 p) (by omega) s₁ = z₁.val :=
    (readReg_eq_iff_bits 0 (Nat.clog 2 p) (by omega) s₁ (lt_of_lt_of_le z₁.val_lt hpw)).mpr (fun r => by simp [s₁])
  have huniq : ∀ s : Fin (Nat.clog 2 p) → Bool, readReg 0 (Nat.clog 2 p) (by omega) s = z₁.val ↔ s = s₁ := fun s => by
    constructor
    · intro h
      have hb := (readReg_eq_iff_bits 0 (Nat.clog 2 p) (by omega) s (lt_of_lt_of_le z₁.val_lt hpw)).mp h
      funext r; simpa [s₁] using hb r
    · rintro rfl; exact hs₁
  rw [Finset.sum_eq_single s₁]
  · simp only [Matrix.conjTranspose_apply, weylIsometry, hs₁, ↓reduceIte, star_one, one_mul]
    by_cases h : z₁ = z₂
    · subst h; simp
    · have hne : z₁.val ≠ z₂.val := fun hv => h (ZMod.val_injective p hv)
      simp [h, hne]
  · intro s _ hs
    have hne : readReg 0 (Nat.clog 2 p) (by omega) s ≠ z₁.val := mt (huniq s).mp hs
    simp [Matrix.conjTranspose_apply, weylIsometry, hne]
  · simp

/-- Extend ANY unitary `U` on `ZMod p` to `Fin (Nat.clog 2 p) → Bool` by acting as `U` on
    `readReg s < p` and as the **EXACT IDENTITY** on every unused basis state `p ≤ readReg s < 2^q`
    (`app_batch.tex:29–30`). -/
def embedWeylUnitary (p : ℕ) [Fact p.Prime] (U : Matrix (ZMod p) (ZMod p) ℂ) :
    Matrix (Fin (Nat.clog 2 p) → Bool) (Fin (Nat.clog 2 p) → Bool) ℂ :=
  weylIsometry p * U * (weylIsometry p)ᴴ +
    Matrix.diagonal (fun s => if readReg 0 (Nat.clog 2 p) (by omega) s < p then 0 else 1)

lemma embedWeylUnitary_apply (p : ℕ) [Fact p.Prime] (U : Matrix (ZMod p) (ZMod p) ℂ)
    (x y : Fin (Nat.clog 2 p) → Bool) :
    embedWeylUnitary p U x y =
      if readReg 0 (Nat.clog 2 p) (by omega) x < p ∧ readReg 0 (Nat.clog 2 p) (by omega) y < p then
        U (readReg 0 (Nat.clog 2 p) (by omega) x : ZMod p) (readReg 0 (Nat.clog 2 p) (by omega) y : ZMod p)
      else if ¬ (readReg 0 (Nat.clog 2 p) (by omega) x < p) ∧ x = y then 1 else 0 := by
  have h1 : (weylIsometry p * U * (weylIsometry p)ᴴ) x y =
      if readReg 0 (Nat.clog 2 p) (by omega) x < p ∧ readReg 0 (Nat.clog 2 p) (by omega) y < p then
        U (readReg 0 (Nat.clog 2 p) (by omega) x : ZMod p) (readReg 0 (Nat.clog 2 p) (by omega) y : ZMod p)
      else 0 := by
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply, weylIsometry]
    by_cases hy : readReg 0 (Nat.clog 2 p) (by omega) y < p
    · let zy : ZMod p := (readReg 0 (Nat.clog 2 p) (by omega) y : ZMod p)
      have hzy : zy.val = readReg 0 (Nat.clog 2 p) (by omega) y := by
        dsimp [zy]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hy]
      rw [Finset.sum_eq_single zy]
      · simp only [hzy, ↓reduceIte, star_one, mul_one]
        by_cases hx : readReg 0 (Nat.clog 2 p) (by omega) x < p
        · let zx : ZMod p := (readReg 0 (Nat.clog 2 p) (by omega) x : ZMod p)
          have hzx : zx.val = readReg 0 (Nat.clog 2 p) (by omega) x := by
            dsimp [zx]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hx]
          rw [Finset.sum_eq_single zx]
          · simp [hzx, hx, hy, zx, zy]
          · intro z _ hz
            have hne : readReg 0 (Nat.clog 2 p) (by omega) x ≠ z.val := fun h =>
              hz (ZMod.val_injective p (h.symm.trans hzx.symm))
            simp [hne]
          · simp
        · rw [ite_eq_right (fun h => hx h.1)]
          refine Finset.sum_eq_zero fun z _ => ?_
          have hne : readReg 0 (Nat.clog 2 p) (by omega) x ≠ z.val := fun h => hx (h ▸ z.val_lt)
          simp [hne]
      · intro z _ hz
        have hne : readReg 0 (Nat.clog 2 p) (by omega) y ≠ z.val := fun h =>
          hz (ZMod.val_injective p (h.symm.trans hzy.symm))
        simp [hne]
      · simp
    · rw [ite_eq_right (fun h => hy h.2)]
      refine Finset.sum_eq_zero fun z _ => ?_
      have hne : readReg 0 (Nat.clog 2 p) (by omega) y ≠ z.val := fun h => hy (h ▸ z.val_lt)
      simp [hne]
  change (weylIsometry p * U * (weylIsometry p)ᴴ) x y +
    Matrix.diagonal (fun s => if readReg 0 (Nat.clog 2 p) (by omega) s < p then 0 else 1) x y = _
  rw [h1, Matrix.diagonal_apply]
  by_cases hx : readReg 0 (Nat.clog 2 p) (by omega) x < p
  · by_cases hy : readReg 0 (Nat.clog 2 p) (by omega) y < p <;> simp [hx, hy]
  · by_cases hxy : x = y
    · subst hxy; simp [hx]
    · simp [hx, hxy]

lemma embedWeylUnitary_conjTranspose (p : ℕ) [Fact p.Prime] (U : Matrix (ZMod p) (ZMod p) ℂ) :
    (embedWeylUnitary p U)ᴴ = embedWeylUnitary p Uᴴ := by
  unfold embedWeylUnitary
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 1; congr 1; funext s
  by_cases h : readReg 0 (Nat.clog 2 p) (by omega) s < p <;> simp [h]

lemma embedWeylUnitary_mem_unitary (p : ℕ) [Fact p.Prime] {U : Matrix (ZMod p) (ZMod p) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (ZMod p) ℂ) :
    embedWeylUnitary p U ∈ Matrix.unitaryGroup (Fin (Nat.clog 2 p) → Bool) ℂ := by
  have hUU : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hU
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, embedWeylUnitary_conjTranspose]
  unfold embedWeylUnitary
  let D : Matrix (Fin (Nat.clog 2 p) → Bool) (Fin (Nat.clog 2 p) → Bool) ℂ :=
    Matrix.diagonal (fun s => if readReg 0 (Nat.clog 2 p) (by omega) s < p then 0 else 1)
  have hDV : D * weylIsometry p = 0 := by
    ext s z; rw [Matrix.diagonal_mul]; simp only [weylIsometry, Matrix.zero_apply]
    by_cases h : readReg 0 (Nat.clog 2 p) (by omega) s < p
    · simp [h]
    · have hne : readReg 0 (Nat.clog 2 p) (by omega) s ≠ z.val := fun he => h (he ▸ z.val_lt)
      simp [h, hne]
  have hVD : (weylIsometry p)ᴴ * D = 0 := by
    have h := congrArg Matrix.conjTranspose hDV
    have hDH : Dᴴ = D := by
      rw [Matrix.diagonal_conjTranspose]; congr 1; funext s
      by_cases hs : readReg 0 (Nat.clog 2 p) (by omega) s < p <;> simp [hs]
    simpa [Matrix.conjTranspose_mul, hDH] using h
  have hDD : D * D = D := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; funext s
    by_cases hs : readReg 0 (Nat.clog 2 p) (by omega) s < p <;> simp [hs]
  have hVproj : weylIsometry p * (weylIsometry p)ᴴ + D = 1 := by
    ext x y
    rw [Matrix.add_apply, Matrix.one_apply]
    have hVV : (weylIsometry p * (weylIsometry p)ᴴ) x y =
        if readReg 0 (Nat.clog 2 p) (by omega) x < p ∧ x = y then 1 else 0 := by
      have h1 := embedWeylUnitary_apply p 1 x y
      unfold embedWeylUnitary at h1
      rw [Matrix.mul_one] at h1
      have hsub := congrArg (fun c : ℂ => c - D x y) h1
      rw [Matrix.add_apply, add_sub_cancel_right] at hsub
      rw [hsub]
      dsimp only [D]; rw [Matrix.diagonal_apply]
      by_cases hx : readReg 0 (Nat.clog 2 p) (by omega) x < p
      · by_cases hxy : x = y
        · subst hxy; simp [hx]
        · by_cases hy : readReg 0 (Nat.clog 2 p) (by omega) y < p
          · have hne : (readReg 0 (Nat.clog 2 p) (by omega) x : ZMod p) ≠
                (readReg 0 (Nat.clog 2 p) (by omega) y : ZMod p) := by
              intro heq
              have hv := congrArg ZMod.val heq
              rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hv
              have hb := (readReg_eq_iff_bits 0 (Nat.clog 2 p) (by omega) x (readReg_lt 0 _ (by omega) y)).mp hv
              apply hxy; funext r
              simpa using (hb r).trans (readReg_testBit 0 (Nat.clog 2 p) (by omega) y r)
            simp [hx, hy, hxy, hne]
          · simp [hx, hy, hxy]
      · by_cases hxy : x = y
        · subst hxy; simp [hx]
        · simp [hx, hxy]
    rw [hVV]
    dsimp only [D]; rw [Matrix.diagonal_apply]
    by_cases hxy : x = y
    · subst hxy; by_cases hx : readReg 0 (Nat.clog 2 p) (by omega) x < p <;> simp [hx]
    · simp [hxy]
  calc (weylIsometry p * Uᴴ * (weylIsometry p)ᴴ + D) * (weylIsometry p * U * (weylIsometry p)ᴴ + D)
      = weylIsometry p * Uᴴ * ((weylIsometry p)ᴴ * weylIsometry p) * U * (weylIsometry p)ᴴ +
        weylIsometry p * Uᴴ * ((weylIsometry p)ᴴ * D) +
        (D * weylIsometry p) * U * (weylIsometry p)ᴴ + D * D := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
    _ = weylIsometry p * (Uᴴ * U) * (weylIsometry p)ᴴ + D := by
          rw [weylIsometry_isometry, hVD, hDV, hDD]
          simp [Matrix.mul_assoc]
    _ = weylIsometry p * (weylIsometry p)ᴴ + D := by rw [hUU, Matrix.mul_one]
    _ = 1 := hVproj

/-- **Exact `O(log p)`-gate circuit simulation of `embedWeylUnitary p (weylW p a b)` (`app_batch.tex:29–31`):**
    Our elementary `{H, X, Z, CNOT, Toffoli, P(θ), CP(θ)}` circuit `weylShiftPhaseCircuit p a b`
    (`≤ 250 * Nat.clog 2 p + 150` gates, `4 * q + 8` clean ancillas) realizes
    `embedWeylUnitary p (weylW p a b)` EXACTLY on ALL `y : Fin (Nat.clog 2 p) → Bool`
    (including exact identity on unused states `p ≤ readReg y < 2^q`)! -/
theorem evalShiftPhaseCircuit_weylShiftPhaseCircuit_eq_embed (p : ℕ) [Fact p.Prime]
    (hp_odd : p ≠ 2) (a b : ZMod p) (y : Fin (Nat.clog 2 p) → Bool)
    (s' : Fin (weylCircQubits (Nat.clog 2 p)) → Bool) :
    let q := Nat.clog 2 p
    evalShiftPhaseCircuit (weylShiftPhaseCircuit p a b) s' (embedBoolClean (4 * q + 8) y) =
      ∑ x : Fin q → Bool,
        if s' = embedBoolClean (4 * q + 8) x then embedWeylUnitary p (weylW p a b) x y else 0 := by
  intro q
  have hpw : p ≤ 2 ^ q := Nat.le_pow_clog (by omega) p
  rw [evalShiftPhaseCircuit_weylShiftPhaseCircuit p hp_odd a b y s']
  dsimp only
  set yVal := readReg 0 (Nat.clog 2 p) (by omega) y
  by_cases hlt : yVal < p
  · simp only [hlt, ↓reduceIte]
    let yNext : Fin (Nat.clog 2 p) → Bool := fun r => ((yVal + b.val) % p).testBit r.val
    have hyNext_val : readReg 0 (Nat.clog 2 p) (by omega) yNext = (yVal + b.val) % p :=
      (readReg_eq_iff_bits 0 (Nat.clog 2 p) (by omega) yNext
        (lt_of_lt_of_le (Nat.mod_lt _ (Fact.out : p.Prime).pos) hpw)).mpr (fun r => by simp [yNext])
    have hyNext_lt : readReg 0 (Nat.clog 2 p) (by omega) yNext < p := by
      rw [hyNext_val]; exact Nat.mod_lt _ (Fact.out : p.Prime).pos
    have hnext_zmod : (readReg 0 (Nat.clog 2 p) (by omega) yNext : ZMod p) = (yVal : ZMod p) + b := by
      rw [hyNext_val, ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val]
    rw [Finset.sum_eq_single yNext]
    · by_cases hsn : s' = embedBoolClean (4 * q + 8) yNext
      · simp only [hsn, ↓reduceIte, q, yNext]
        rw [embedWeylUnitary_apply, ite_eq_left ⟨hyNext_lt, hlt⟩, weylW_entry p hp_odd a b,
          ite_eq_left hnext_zmod]
      · simp [hsn, q, yNext]
    · intro x _ hne
      by_cases hsx : s' = embedBoolClean (4 * q + 8) x
      · rw [ite_eq_left hsx, embedWeylUnitary_apply]
        by_cases hx : readReg 0 (Nat.clog 2 p) (by omega) x < p
        · rw [ite_eq_left ⟨hx, hlt⟩, weylW_entry p hp_odd a b]
          have hneq : (readReg 0 (Nat.clog 2 p) (by omega) x : ZMod p) ≠ (yVal : ZMod p) + b := by
            intro heq
            rw [← hnext_zmod] at heq
            have hv := congrArg ZMod.val heq
            rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hyNext_lt] at hv
            have hb := (readReg_eq_iff_bits 0 (Nat.clog 2 p) (by omega) x (lt_of_lt_of_le hyNext_lt hpw)).mp hv
            apply hne; funext r
            simpa using (hb r).trans (readReg_testBit 0 (Nat.clog 2 p) (by omega) yNext r)
          rw [ite_eq_right hneq]
        · have hxy : x ≠ y := fun h => hx (by rwa [h])
          simp [hx, hxy]
      · rw [ite_eq_right hsx]
    · simp
  · simp only [hlt, ↓reduceIte]
    rw [Finset.sum_eq_single y]
    · by_cases hsy : s' = embedBoolClean (4 * q + 8) y
      · simp only [hsy, ↓reduceIte, q]
        rw [embedWeylUnitary_apply, ite_eq_right (fun h => hlt h.2), ite_eq_left ⟨hlt, rfl⟩]
      · simp [hsy, q]
    · intro x _ hne
      by_cases hsx : s' = embedBoolClean (4 * q + 8) x
      · rw [ite_eq_left hsx, embedWeylUnitary_apply, ite_eq_right (fun h => hlt h.2),
          ite_eq_right (fun h => hne h.2)]
      · rw [ite_eq_right hsx]
    · simp

/-- Explicit `O(log p)`-gate circuit for pure-clock powers `embedWeylUnitary p ((weylZ p) ^ c)`
    (`≤ 17 * Nat.clog 2 p + 2` gates, `4 * q + 8` clean ancillas). -/
def weylPureClockCircuit (p : ℕ) [Fact p.Prime] (c : ℕ) :
    List (ElemShiftPhaseGate (weylCircQubits (Nat.clog 2 p))) :=
  let q := Nat.clog 2 p
  let Q := weylCircQubits q
  let flag : Fin Q := ⟨q, by dsimp [Q, weylCircQubits]; omega⟩
  let L_lt := ltConstToggle (Q := Q) 0 (q + 1) q p flag (by dsimp [Q, weylCircQubits]; omega)
    (by dsimp [Q, weylCircQubits]; omega) (by omega) (by dsimp [flag]; omega) (by dsimp [flag]; omega)
  L_lt.map ElemShiftPhaseGate.real ++
  weylBitPhases flag p (c % p) q (by dsimp [Q, weylCircQubits]; omega) (by dsimp [flag]; omega) ++
  L_lt.reverse.map ElemShiftPhaseGate.real

lemma weylPureClockCircuit_length_le (p : ℕ) [Fact p.Prime] (c : ℕ) :
    (weylPureClockCircuit p c).length ≤ 17 * Nat.clog 2 p + 2 := by
  unfold weylPureClockCircuit
  simp only [List.length_append, List.length_map, List.length_reverse, weylBitPhases_length]
  have h1 := ltConstToggle_length_le (Q := weylCircQubits (Nat.clog 2 p))
    0 (Nat.clog 2 p + 1) (Nat.clog 2 p) p ⟨Nat.clog 2 p, by dsimp [weylCircQubits]; omega⟩
    (by dsimp [weylCircQubits]; omega) (by dsimp [weylCircQubits]; omega)
    (by omega) (by dsimp; omega) (by dsimp; omega)
  omega

/-- Exact `O(log p)`-gate circuit simulation of pure-clock powers `embedWeylUnitary p ((weylZ p) ^ c)`
    on ALL `y : Fin (Nat.clog 2 p) → Bool` (including exact identity on unused `p ≤ readReg y < 2^q`). -/
theorem evalShiftPhaseCircuit_weylPureClockCircuit_eq_embed (p : ℕ) [Fact p.Prime]
    (c : ℕ) (y : Fin (Nat.clog 2 p) → Bool)
    (s' : Fin (weylCircQubits (Nat.clog 2 p)) → Bool) :
    let q := Nat.clog 2 p
    evalShiftPhaseCircuit (weylPureClockCircuit p c) s' (embedBoolClean (4 * q + 8) y) =
      ∑ x : Fin q → Bool,
        if s' = embedBoolClean (4 * q + 8) x then embedWeylUnitary p ((weylZ p) ^ c) x y else 0 := by
  intro q
  let Q := weylCircQubits q
  let st0 := embedBoolClean (4 * q + 8) y
  set yVal := readReg 0 (Nat.clog 2 p) (by omega) y
  have hpw : p ≤ 2 ^ q := Nat.le_pow_clog (by omega) p
  have hst0_clean : ∀ k : Fin (4 * q + 8), st0 ⟨q + k.val, by omega⟩ = false := by
    intro k; simp [st0, embedBoolClean, q]
  have hst0_reg : readReg 0 q (by omega) st0 = yVal := by
    unfold yVal readReg
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [st0, embedBoolClean, q, r.isLt]
  let flag : Fin Q := ⟨q, by dsimp [Q, weylCircQubits]; omega⟩
  let L_lt := ltConstToggle (Q := Q) 0 (q + 1) q p flag
    (by dsimp [Q, weylCircQubits]; omega) (by dsimp [Q, weylCircQubits]; omega)
    (by omega) (by dsimp [flag]; omega) (by dsimp [flag]; omega)
  have hL_cl := ltConstToggle_classical (Q := Q) 0 (q + 1) q p flag
    (by dsimp [Q, weylCircQubits]; omega) (by dsimp [Q, weylCircQubits]; omega)
    (by omega) (by dsimp [flag]; omega) (by dsimp [flag]; omega)
  have hdiag : evalShiftPhaseCircuit (weylPureClockCircuit p c) s' st0 =
      if s' = st0 then
        if yVal < p then weylPhase p ((c : ZMod p) * (yVal : ZMod p)) else 1
      else 0 := by
    change evalShiftPhaseCircuit
      (L_lt.map ElemShiftPhaseGate.real ++
        weylBitPhases flag p (c % p) q (by dsimp [Q, weylCircQubits]; omega) (by dsimp [flag]; omega) ++
        L_lt.reverse.map ElemShiftPhaseGate.real) s' st0 = _
    simp only [evalShiftPhaseCircuit_append, evalShiftPhaseCircuit_map_real,
      evalRealCircuit_of_classical L_lt hL_cl,
      evalRealCircuit_of_classical L_lt.reverse (fun g hg => hL_cl g (List.mem_reverse.mp hg)),
      evalShiftPhaseCircuit_weylBitPhases]
    set sL := evalClassicalList L_lt st0
    have hsL : sL = Function.update st0 flag (decide (yVal < p)) := by
      have h := ltConstToggle_correct (Q := Q) 0 (q + 1) q p flag
        (by dsimp [Q, weylCircQubits]; omega) (by dsimp [Q, weylCircQubits]; omega)
        (by omega) (by dsimp [flag]; omega) (by dsimp [flag]; omega) hpw st0
        (fun k => by simpa [Nat.add_assoc] using hst0_clean ⟨1 + k.val, by omega⟩)
      have hf0 : st0 flag = false := by simpa [flag] using hst0_clean ⟨0, by omega⟩
      simpa [sL, hf0, hst0_reg] using h
    rw [Matrix.mul_apply]
    have hmul_inner : ∀ u : Fin Q → Bool,
        (Matrix.diagonal (fun st : Fin Q → Bool =>
            if st flag then
              Complex.exp (Complex.I * ((2 * Real.pi * (((c % p) * readReg 0 q (by dsimp [Q, weylCircQubits]; omega) st : ℕ) : ℝ) / (p : ℝ) : ℝ) : ℂ))
            else 1) *
          Matrix.of (fun s1 st : Fin Q → Bool => if s1 = evalClassicalList L_lt st then (1 : ℂ) else 0)) u st0 =
        if u = sL then
          if sL flag then
            Complex.exp (Complex.I * ((2 * Real.pi * (((c % p) * readReg 0 q (by dsimp [Q, weylCircQubits]; omega) sL : ℕ) : ℝ) / (p : ℝ) : ℝ) : ℂ))
          else 1
        else 0 := by
      intro u
      rw [Matrix.diagonal_mul]
      dsimp only [Matrix.of_apply]
      have hsL_def : evalClassicalList L_lt st0 = sL := rfl
      rw [hsL_def]
      by_cases hu : u = sL
      · subst hu; simp only [↓reduceIte, mul_one]
      · simp [hu]
    simp_rw [hmul_inner]
    rw [Finset.sum_eq_single sL]
    · simp only [↓reduceIte, Matrix.of_apply, show evalClassicalList L_lt.reverse sL = st0 from evalClassicalList_reverse L_lt st0]
      by_cases hss : s' = st0
      · subst hss; simp only [↓reduceIte, one_mul]
        have hsL_fl : sL flag = decide (yVal < p) := by rw [hsL, Function.update_self]
        have hsL_reg : readReg 0 q (by dsimp [Q, weylCircQubits]; omega) sL = yVal := by
          rw [← hst0_reg]
          exact readReg_eq_of_eq_on 0 q _ fun i h1 h2 => by
            rw [hsL, Function.update_of_ne (by intro h; subst h; dsimp [flag] at h2; omega)]
        rw [hsL_fl, hsL_reg]
        by_cases hlt : yVal < p
        · simp only [hlt, decide_true, ↓reduceIte]
          set m : ℕ := (c % p) * yVal
          have hnat : (m : ZMod p) = (c : ZMod p) * (yVal : ZMod p) := by
            dsimp only [m]; rw [Nat.cast_mul, ZMod.natCast_mod]
          rw [← hnat]
          unfold weylPhase
          have hmod : m = (m : ZMod p).val + p * (m / p) := by
            rw [ZMod.val_natCast]; exact (Nat.mod_add_div m p).symm
          have hcastC : (m : ℂ) = (((m : ZMod p).val : ℕ) : ℂ) + (p : ℂ) * (((m / p : ℕ) : ℤ) : ℂ) := by
            exact_mod_cast hmod
          have hp_neC : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
          have hexp_eq :
              Complex.I * ((2 * Real.pi * (m : ℝ) / (p : ℝ) : ℝ) : ℂ) =
              (2 * Real.pi * Complex.I * (((m : ZMod p).val : ℕ) : ℂ) / (p : ℂ)) +
                ((m / p : ℕ) : ℤ) * (2 * Real.pi * Complex.I) := by
            simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast, hcastC]
            field_simp [hp_neC]
          rw [hexp_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        · simp [hlt]
      · simp [hss]
    · intro u _ hu; simp [hu]
    · simp
  rw [hdiag, Finset.sum_eq_single y]
  · by_cases hsy : s' = embedBoolClean (4 * q + 8) y
    · simp only [hsy, st0, ↓reduceIte]
      rw [embedWeylUnitary_apply]
      by_cases hlt : yVal < p
      · rw [ite_eq_left hlt, ite_eq_left ⟨hlt, hlt⟩, weylZ_pow_entry, ite_eq_left rfl]
      · rw [ite_eq_right hlt, ite_eq_right (fun h => hlt h.1), ite_eq_left ⟨hlt, rfl⟩]
    · simp [hsy, st0]
  · intro x _ hne
    by_cases hsx : s' = embedBoolClean (4 * q + 8) x
    · rw [ite_eq_left hsx, embedWeylUnitary_apply]
      by_cases hx : readReg 0 (Nat.clog 2 p) (by omega) x < p
      · by_cases hy : yVal < p
        · rw [ite_eq_left ⟨hx, hy⟩, weylZ_pow_entry]
          have hneq : (readReg 0 (Nat.clog 2 p) (by omega) x : ZMod p) ≠ (yVal : ZMod p) := by
            intro heq
            have hv := congrArg ZMod.val heq
            rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hv
            have hb := (readReg_eq_iff_bits 0 (Nat.clog 2 p) (by omega) x (lt_of_lt_of_le hy hpw)).mp hv
            apply hne; funext r
            simpa using (hb r).trans (readReg_testBit 0 (Nat.clog 2 p) (by omega) y r)
          rw [ite_eq_right hneq]
        · rw [ite_eq_right (fun h => hy h.2), ite_eq_right (fun h => hne h.2)]
      · rw [ite_eq_right (fun h => hx h.1), ite_eq_right (fun h => hne h.2)]
    · rw [ite_eq_right hsx]
  · simp

/-- **1-ancilla LCU block-encoding of `Re(U) = (U + Uᴴ) / 2` and `Im(U) = (-i/2)(U - Uᴴ)`
    (`app_batch.tex:31–32`):**
    Averaging `U` and `Uᴴ` with phases `(1, 1)` (for `Re`) or `(-i, i)` (for `Im`) via one
    Hadamard ancilla qubit produces exact unitaries on `Bool × α` whose `(false, false)` block
    equals `Re(U)` and `Im(U)` respectively! -/
def lcuReUnitary {α : Type} [Fintype α] [DecidableEq α] (U : Matrix α α ℂ) :
    Matrix (Bool × α) (Bool × α) ℂ :=
  fun ⟨b₁, x⟩ ⟨b₂, y⟩ =>
    match b₁, b₂ with
    | false, false => ((1 / 2 : ℝ) : ℂ) * (U x y + Uᴴ x y)
    | false, true  => ((1 / 2 : ℝ) : ℂ) * (U x y - Uᴴ x y)
    | true,  false => ((1 / 2 : ℝ) : ℂ) * (U x y - Uᴴ x y)
    | true,  true  => ((1 / 2 : ℝ) : ℂ) * (U x y + Uᴴ x y)

def lcuImUnitary {α : Type} [Fintype α] [DecidableEq α] (U : Matrix α α ℂ) :
    Matrix (Bool × α) (Bool × α) ℂ :=
  fun ⟨b₁, x⟩ ⟨b₂, y⟩ =>
    match b₁, b₂ with
    | false, false => (-(Complex.I / 2)) * (U x y - Uᴴ x y)
    | false, true  => (-(Complex.I / 2)) * (U x y + Uᴴ x y)
    | true,  false => (-(Complex.I / 2)) * (U x y + Uᴴ x y)
    | true,  true  => (-(Complex.I / 2)) * (U x y - Uᴴ x y)

lemma lcuReUnitary_mem_unitary {α : Type} [Fintype α] [DecidableEq α] {U : Matrix α α ℂ}
    (hU : U ∈ Matrix.unitaryGroup α ℂ) :
    lcuReUnitary U ∈ Matrix.unitaryGroup (Bool × α) ℂ := by
  have h1 : Uᴴ * U = 1 := by simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hU
  have h2 : U * Uᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff).mp hU
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext ⟨b₁, x⟩ ⟨b₂, y⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool, Matrix.one_apply]
  have hU1 := congrFun₂ h1 x y
  have hU2 := congrFun₂ h2 x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hU1 hU2
  have hsum_add : ∑ z : α, (star (U z x) * U z y + U x z * star (U y z)) = 2 * (1 : Matrix α α ℂ) x y := by
    rw [Finset.sum_add_distrib, hU1, hU2]; ring
  have hsum_sub : ∑ z : α, (star (U z x) * U z y - U x z * star (U y z)) = 0 := by
    rw [Finset.sum_sub_distrib, hU1, hU2, sub_self]
  cases b₁ <;> cases b₂ <;> simp only [lcuReUnitary, Matrix.conjTranspose_apply, Prod.mk.injEq,
    reduceCtorEq, false_and, true_and, ↓reduceIte]
  · rw [← Finset.sum_add_distrib]
    trans ((1 / 2 : ℂ) * ∑ z : α, (star (U z x) * U z y + U x z * star (U y z)))
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => ?_; simp; ring
    · rw [hsum_add]; simp [Matrix.one_apply]
  · rw [← Finset.sum_add_distrib]
    trans ((1 / 2 : ℂ) * ∑ z : α, (star (U z x) * U z y - U x z * star (U y z)))
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => ?_; simp; ring
    · rw [hsum_sub, mul_zero]
  · rw [← Finset.sum_add_distrib]
    trans ((1 / 2 : ℂ) * ∑ z : α, (star (U z x) * U z y - U x z * star (U y z)))
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => ?_; simp; ring
    · rw [hsum_sub, mul_zero]
  · rw [← Finset.sum_add_distrib]
    trans ((1 / 2 : ℂ) * ∑ z : α, (star (U z x) * U z y + U x z * star (U y z)))
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => ?_; simp; ring
    · rw [hsum_add]; simp [Matrix.one_apply]

lemma lcuImUnitary_mem_unitary {α : Type} [Fintype α] [DecidableEq α] {U : Matrix α α ℂ}
    (hU : U ∈ Matrix.unitaryGroup α ℂ) :
    lcuImUnitary U ∈ Matrix.unitaryGroup (Bool × α) ℂ := by
  have h1 : Uᴴ * U = 1 := by simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hU
  have h2 : U * Uᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff).mp hU
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext ⟨b₁, x⟩ ⟨b₂, y⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool, Matrix.one_apply]
  have hU1 := congrFun₂ h1 x y
  have hU2 := congrFun₂ h2 x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hU1 hU2
  have hsum_add : ∑ z : α, (star (U z x) * U z y + U x z * star (U y z)) = 2 * (1 : Matrix α α ℂ) x y := by
    rw [Finset.sum_add_distrib, hU1, hU2]; ring
  have hsum_sub : ∑ z : α, (star (U z x) * U z y - U x z * star (U y z)) = 0 := by
    rw [Finset.sum_sub_distrib, hU1, hU2, sub_self]
  cases b₁ <;> cases b₂ <;> simp only [lcuImUnitary, Matrix.conjTranspose_apply, Prod.mk.injEq,
    reduceCtorEq, false_and, true_and, ↓reduceIte]
  · rw [← Finset.sum_add_distrib]
    trans ((1 / 2 : ℂ) * ∑ z : α, (star (U z x) * U z y + U x z * star (U y z)))
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => ?_; simp; ring_nf; rw [Complex.I_sq]; ring
    · rw [hsum_add]; simp [Matrix.one_apply]
  · rw [← Finset.sum_add_distrib]
    trans ((1 / 2 : ℂ) * ∑ z : α, (star (U z x) * U z y - U x z * star (U y z)))
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => ?_; simp; ring_nf; rw [Complex.I_sq]; ring
    · rw [hsum_sub, mul_zero]
  · rw [← Finset.sum_add_distrib]
    trans ((1 / 2 : ℂ) * ∑ z : α, (star (U z x) * U z y - U x z * star (U y z)))
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => ?_; simp; ring_nf; rw [Complex.I_sq]; ring
    · rw [hsum_sub, mul_zero]
  · rw [← Finset.sum_add_distrib]
    trans ((1 / 2 : ℂ) * ∑ z : α, (star (U z x) * U z y + U x z * star (U y z)))
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => ?_; simp; ring_nf; rw [Complex.I_sq]; ring
    · rw [hsum_add]; simp [Matrix.one_apply]

/-- Hermitian real and imaginary parts of `embedWeylUnitary p U` on `q = Nat.clog 2 p` qubits
    (exact `(false, false)` LCU blocks of `lcuReUnitary` / `lcuImUnitary`). -/
def embedWeylReHerm (p : ℕ) [Fact p.Prime] (U : Matrix (ZMod p) (ZMod p) ℂ) :
    HermitianMat (Fin (Nat.clog 2 p) → Bool) ℂ :=
  ⟨((1 / 2 : ℝ) : ℂ) • (embedWeylUnitary p U + (embedWeylUnitary p U)ᴴ), by
    change (((1 / 2 : ℝ) : ℂ) • (embedWeylUnitary p U + (embedWeylUnitary p U)ᴴ))ᴴ = _
    rw [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]⟩

def embedWeylImHerm (p : ℕ) [Fact p.Prime] (U : Matrix (ZMod p) (ZMod p) ℂ) :
    HermitianMat (Fin (Nat.clog 2 p) → Bool) ℂ :=
  ⟨(-(Complex.I / 2)) • (embedWeylUnitary p U - (embedWeylUnitary p U)ᴴ), by
    change ((-(Complex.I / 2)) • (embedWeylUnitary p U - (embedWeylUnitary p U)ᴴ))ᴴ = _
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose, RCLike.star_def, map_neg, map_div₀, Complex.conj_I,
      map_ofNat]
    ext i j; simp; ring⟩

lemma lcuReUnitary_block_eq (p : ℕ) [Fact p.Prime] (U : Matrix (ZMod p) (ZMod p) ℂ)
    (x y : Fin (Nat.clog 2 p) → Bool) :
    lcuReUnitary (embedWeylUnitary p U) (false, x) (false, y) = (embedWeylReHerm p U).mat x y := rfl

lemma lcuImUnitary_block_eq (p : ℕ) [Fact p.Prime] (U : Matrix (ZMod p) (ZMod p) ℂ)
    (x y : Fin (Nat.clog 2 p) → Bool) :
    lcuImUnitary (embedWeylUnitary p U) (false, x) (false, y) = (embedWeylImHerm p U).mat x y := rfl

/-- Embed a `ZMod p` density matrix into `q = Nat.clog 2 p` qubits via `weylIsometry p`. -/
def embedWeylState (p : ℕ) [Fact p.Prime] (ρ : MState (ZMod p)) :
    MState (Fin (Nat.clog 2 p) → Bool) where
  M := ρ.M.conj (weylIsometry p)
  nonneg := HermitianMat.conj_nonneg (weylIsometry p) ρ.nonneg
  tr := by
    rw [HermitianMat.trace_eq_re_trace, HermitianMat.conj_apply_mat, Matrix.trace_mul_cycle,
      weylIsometry_isometry, Matrix.one_mul]
    exact ρ.tr

lemma exp_val_embedWeylState_re (p : ℕ) [Fact p.Prime] (a b : ZMod p) (ρ : MState (ZMod p)) :
    (embedWeylState p ρ).exp_val (embedWeylReHerm p (weylW p a b)) =
      ρ.exp_val (weylReHerm p a b) := by
  have hconj : (weylIsometry p)ᴴ * (embedWeylReHerm p (weylW p a b)).mat * weylIsometry p =
      (weylReHerm p a b).mat := by
    change (weylIsometry p)ᴴ * (((1 / 2 : ℝ) : ℂ) •
      (embedWeylUnitary p (weylW p a b) + (embedWeylUnitary p (weylW p a b))ᴴ)) * weylIsometry p = _
    rw [embedWeylUnitary_conjTranspose, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
    have hV : ∀ W : Matrix (ZMod p) (ZMod p) ℂ,
        (weylIsometry p)ᴴ * embedWeylUnitary p W * weylIsometry p = W := fun W => by
      unfold embedWeylUnitary
      have hDV : Matrix.diagonal (fun s : Fin (Nat.clog 2 p) → Bool =>
          if readReg 0 (Nat.clog 2 p) (by omega) s < p then (0 : ℂ) else 1) * weylIsometry p = 0 := by
        ext s z; rw [Matrix.diagonal_mul]; simp only [weylIsometry, Matrix.zero_apply]
        by_cases h : readReg 0 (Nat.clog 2 p) (by omega) s < p
        · simp [h]
        · have hne : readReg 0 (Nat.clog 2 p) (by omega) s ≠ z.val := fun he => h (he ▸ z.val_lt)
          simp [h, hne]
      rw [Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_assoc (weylIsometry p)ᴴ (Matrix.diagonal _) (weylIsometry p), hDV,
        Matrix.mul_zero, add_zero]
      calc (weylIsometry p)ᴴ * (weylIsometry p * W * (weylIsometry p)ᴴ) * weylIsometry p
          = ((weylIsometry p)ᴴ * weylIsometry p) * W * ((weylIsometry p)ᴴ * weylIsometry p) := by
              simp only [Matrix.mul_assoc]
        _ = W := by rw [weylIsometry_isometry, Matrix.one_mul, Matrix.mul_one]
    rw [hV, hV]; rfl
  change ((weylIsometry p * ρ.m * (weylIsometry p)ᴴ) * (embedWeylReHerm p (weylW p a b)).mat).trace.re =
    (ρ.m * (weylReHerm p a b).mat).trace.re
  congr 1
  calc ((weylIsometry p * ρ.m * (weylIsometry p)ᴴ) * (embedWeylReHerm p (weylW p a b)).mat).trace
      = (weylIsometry p * (ρ.m * ((weylIsometry p)ᴴ * (embedWeylReHerm p (weylW p a b)).mat))).trace := by
          simp only [Matrix.mul_assoc]
    _ = (ρ.m * ((weylIsometry p)ᴴ * (embedWeylReHerm p (weylW p a b)).mat) * weylIsometry p).trace :=
          Matrix.trace_mul_comm _ _
    _ = (ρ.m * ((weylIsometry p)ᴴ * (embedWeylReHerm p (weylW p a b)).mat * weylIsometry p)).trace := by
          simp only [Matrix.mul_assoc]
    _ = (ρ.m * (weylReHerm p a b).mat).trace := by rw [hconj]

lemma exp_val_embedWeylState_im (p : ℕ) [Fact p.Prime] (a b : ZMod p) (ρ : MState (ZMod p)) :
    (embedWeylState p ρ).exp_val (embedWeylImHerm p (weylW p a b)) =
      ρ.exp_val (weylImHerm p a b) := by
  have hconj : (weylIsometry p)ᴴ * (embedWeylImHerm p (weylW p a b)).mat * weylIsometry p =
      (weylImHerm p a b).mat := by
    change (weylIsometry p)ᴴ * ((-(Complex.I / 2)) •
      (embedWeylUnitary p (weylW p a b) - (embedWeylUnitary p (weylW p a b))ᴴ)) * weylIsometry p = _
    rw [embedWeylUnitary_conjTranspose, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul]
    have hV : ∀ W : Matrix (ZMod p) (ZMod p) ℂ,
        (weylIsometry p)ᴴ * embedWeylUnitary p W * weylIsometry p = W := fun W => by
      unfold embedWeylUnitary
      have hDV : Matrix.diagonal (fun s : Fin (Nat.clog 2 p) → Bool =>
          if readReg 0 (Nat.clog 2 p) (by omega) s < p then (0 : ℂ) else 1) * weylIsometry p = 0 := by
        ext s z; rw [Matrix.diagonal_mul]; simp only [weylIsometry, Matrix.zero_apply]
        by_cases h : readReg 0 (Nat.clog 2 p) (by omega) s < p
        · simp [h]
        · have hne : readReg 0 (Nat.clog 2 p) (by omega) s ≠ z.val := fun he => h (he ▸ z.val_lt)
          simp [h, hne]
      rw [Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_assoc (weylIsometry p)ᴴ (Matrix.diagonal _) (weylIsometry p), hDV,
        Matrix.mul_zero, add_zero]
      calc (weylIsometry p)ᴴ * (weylIsometry p * W * (weylIsometry p)ᴴ) * weylIsometry p
          = ((weylIsometry p)ᴴ * weylIsometry p) * W * ((weylIsometry p)ᴴ * weylIsometry p) := by
              simp only [Matrix.mul_assoc]
        _ = W := by rw [weylIsometry_isometry, Matrix.one_mul, Matrix.mul_one]
    rw [hV, hV]; rfl
  change ((weylIsometry p * ρ.m * (weylIsometry p)ᴴ) * (embedWeylImHerm p (weylW p a b)).mat).trace.re =
    (ρ.m * (weylImHerm p a b).mat).trace.re
  congr 1
  calc ((weylIsometry p * ρ.m * (weylIsometry p)ᴴ) * (embedWeylImHerm p (weylW p a b)).mat).trace
      = (weylIsometry p * (ρ.m * ((weylIsometry p)ᴴ * (embedWeylImHerm p (weylW p a b)).mat))).trace := by
          simp only [Matrix.mul_assoc]
    _ = (ρ.m * ((weylIsometry p)ᴴ * (embedWeylImHerm p (weylW p a b)).mat) * weylIsometry p).trace :=
          Matrix.trace_mul_comm _ _
    _ = (ρ.m * ((weylIsometry p)ᴴ * (embedWeylImHerm p (weylW p a b)).mat * weylIsometry p)).trace := by
          simp only [Matrix.mul_assoc]
    _ = (ρ.m * (weylImHerm p a b).mat).trace := by rw [hconj]

/-- **Exact `M`-observable fixed-accuracy Weyl list on `q = Nat.clog 2 p` qubits (`app_batch.tex:26–32`):**
    - Indices `0 .. p*(p-1)-1`: `Re` and `Im` of the `p * ((p - 1)/2)` canonical shift-clock
      adjoint-pair representatives `(a, b)` with `1 ≤ b.val ≤ (p - 1)/2`.
    - Indices `p*(p-1) .. p^2-2`: `Re` and `Im` of the `(p - 1)/2` canonical pure-clock
      adjoint-pair representatives `Z^c` with `1 ≤ c ≤ (p - 1)/2`.
    - Indices `p^2 - 1 .. M - 1`: zero padding observables. -/
def weylPaddedObs (p M : ℕ) [Fact p.Prime] (_hp_odd : p ≠ 2) (_hM : p ^ 2 - 1 ≤ M) :
    Fin M → HermitianMat (Fin (Nat.clog 2 p) → Bool) ℂ :=
  let half := (p - 1) / 2
  fun idx =>
    if idx.val < 2 * (p * half) then
      let pairIdx := idx.val / 2
      let aVal := pairIdx / half
      let bVal := pairIdx % half + 1
      let a : ZMod p := (aVal : ZMod p)
      let b : ZMod p := (bVal : ZMod p)
      if idx.val % 2 = 0 then embedWeylReHerm p (weylW p a b)
      else embedWeylImHerm p (weylW p a b)
    else if idx.val < 2 * (p * half) + 2 * half then
      let c := (idx.val - 2 * (p * half)) / 2 + 1
      if idx.val % 2 = 0 then embedWeylReHerm p ((weylZ p) ^ c)
      else embedWeylImHerm p ((weylZ p) ^ c)
    else 0

lemma odd_prime_two_mul_half (p : ℕ) [Fact p.Prime] (hp_odd : p ≠ 2) :
    2 * ((p - 1) / 2) = p - 1 ∧ 2 * (p * ((p - 1) / 2)) + 2 * ((p - 1) / 2) = p ^ 2 - 1 := by
  have hp_prime : p.Prime := Fact.out
  have hodd : p % 2 = 1 := by
    rcases hp_prime.eq_two_or_odd with rfl | h
    · exact absurd rfl hp_odd
    · exact h
  have h2h : 2 * ((p - 1) / 2) = p - 1 := by omega
  refine ⟨h2h, ?_⟩
  have hp1 : 1 ≤ p := hp_prime.one_le
  have hsq : p * (p - 1) + (p - 1) = p ^ 2 - 1 := by
    zify [hp1, show 1 ≤ p ^ 2 by nlinarith]; ring
  calc 2 * (p * ((p - 1) / 2)) + 2 * ((p - 1) / 2)
      = p * (2 * ((p - 1) / 2)) + 2 * ((p - 1) / 2) := by ring
    _ = p * (p - 1) + (p - 1) := by rw [h2h]
    _ = p ^ 2 - 1 := hsq

private lemma zmod_val_neg_of_ne_zero {p : ℕ} [Fact p.Prime] {x : ZMod p} (hx : x ≠ 0) :
    (-x).val = p - x.val := by
  have hx0 : 0 < x.val := Nat.pos_of_ne_zero fun h => hx ((ZMod.val_eq_zero x).mp h)
  have h1 : x.val < p := x.val_lt
  have h2 : (-x).val < p := (-x).val_lt
  have hnz : (-x).val ≠ 0 := fun h => hx (neg_eq_zero.mp ((ZMod.val_eq_zero (-x)).mp h))
  have hsum : (x + (-x)).val = 0 := by simp
  rw [ZMod.val_add] at hsum
  rcases Nat.dvd_of_mod_eq_zero hsum with ⟨k, hk⟩
  have hk1 : k = 1 := by nlinarith
  subst hk1; simp only [mul_one] at hk; omega

/-- Exact conjugate-partner reconstruction mapping any `Fin M → ℝ` estimate list of
    `weylPaddedObs p M` back to all `p * (p - 1)` shift-clock pairs `(a, b)` (`b ≠ 0`). -/
def reconstructWeylAll (p M : ℕ) [Fact p.Prime] (hp_odd : p ≠ 2) (hM : p ^ 2 - 1 ≤ M)
    (est : Fin M → ℝ) (ab : ZMod p × {b : ZMod p // b ≠ 0}) : ℝ × ℝ :=
  let half := (p - 1) / 2
  have h2h := (odd_prime_two_mul_half p hp_odd).1
  have htot := (odd_prime_two_mul_half p hp_odd).2
  let a := ab.1
  let b := ab.2.1
  have hhalf_pos : 0 < half := by
    have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
    dsimp [half]; omega
  if hle : b.val ≤ half then
    let pairIdx := a.val * half + (b.val - 1)
    have hlt : 2 * pairIdx + 1 < M := by
      have ha : a.val < p := a.val_lt
      have hb0 : 1 ≤ b.val := Nat.pos_of_ne_zero fun h => ab.2.2 ((ZMod.val_eq_zero b).mp h)
      have hp1 : pairIdx < p * half := by
        calc a.val * half + (b.val - 1) < a.val * half + half := by omega
          _ = (a.val + 1) * half := by ring
          _ ≤ p * half := Nat.mul_le_mul_right half ha
      dsimp only [half] at hp1; omega
    (est ⟨2 * pairIdx, by omega⟩, est ⟨2 * pairIdx + 1, hlt⟩)
  else
    let b' := -b
    let pairIdx := a.val * half + (b'.val - 1)
    have hlt : 2 * pairIdx + 1 < M := by
      have ha : a.val < p := a.val_lt
      have hb_pos : 0 < b.val := Nat.pos_of_ne_zero fun h => ab.2.2 ((ZMod.val_eq_zero b).mp h)
      have hb_lt : b.val < p := b.val_lt
      have hb'v : b'.val = p - b.val := zmod_val_neg_of_ne_zero ab.2.2
      have hb'1 : 1 ≤ b'.val := by omega
      have hb'le : b'.val ≤ half := by omega
      have hp1 : pairIdx < p * half := by
        calc a.val * half + (b'.val - 1) < a.val * half + half := by omega
          _ = (a.val + 1) * half := by ring
          _ ≤ p * half := Nat.mul_le_mul_right half ha
      dsimp only [half] at hp1; omega
    (est ⟨2 * pairIdx, by omega⟩, -est ⟨2 * pairIdx + 1, hlt⟩)

/-- Exact accuracy transfer: if `est : Fin M → ℝ` estimates `weylPaddedObs p M` on `embedWeylState p ρ`
    to error `≤ η`, then `reconstructWeylAll` estimates EVERY `(weylReHerm p a b, weylImHerm p a b)`
    on `ρ` to error `≤ η`! -/
lemma reconstructWeylAll_err_le (p M : ℕ) [Fact p.Prime] (hp_odd : p ≠ 2) (hM : p ^ 2 - 1 ≤ M)
    (ρ : MState (ZMod p)) (est : Fin M → ℝ) (η : ℝ)
    (hok : ∀ idx : Fin M,
      |est idx - (embedWeylState p ρ).exp_val (weylPaddedObs p M hp_odd hM idx)| ≤ η)
    (ab : ZMod p × {b : ZMod p // b ≠ 0}) :
    |(reconstructWeylAll p M hp_odd hM est ab).1 - ρ.exp_val (weylReHerm p ab.1 ab.2.1)| ≤ η ∧
    |(reconstructWeylAll p M hp_odd hM est ab).2 - ρ.exp_val (weylImHerm p ab.1 ab.2.1)| ≤ η := by
  let half := (p - 1) / 2
  have h2h := (odd_prime_two_mul_half p hp_odd).1
  have htot := (odd_prime_two_mul_half p hp_odd).2
  have hhalf_pos : 0 < half := by
    have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
    dsimp [half]; omega
  rcases ab with ⟨a, ⟨b, hbne⟩⟩
  have hslot : ∀ (b' : ZMod p) (hb'1 : 1 ≤ b'.val) (hb'le : b'.val ≤ half),
      let pairIdx := a.val * half + (b'.val - 1)
      have hlt : 2 * pairIdx + 1 < M := by
        have ha : a.val < p := a.val_lt
        have hp1 : pairIdx < p * half := by
          calc a.val * half + (b'.val - 1) < a.val * half + half := by omega
            _ = (a.val + 1) * half := by ring
            _ ≤ p * half := Nat.mul_le_mul_right half ha
        dsimp only [half] at hp1; omega
      weylPaddedObs p M hp_odd hM ⟨2 * pairIdx, by omega⟩ = embedWeylReHerm p (weylW p a b') ∧
      weylPaddedObs p M hp_odd hM ⟨2 * pairIdx + 1, hlt⟩ = embedWeylImHerm p (weylW p a b') := by
    intro b' hb'1 hb'le pairIdx hlt
    have ha : a.val < p := a.val_lt
    have hp1 : pairIdx < p * half := by
      calc a.val * half + (b'.val - 1) < a.val * half + half := by omega
        _ = (a.val + 1) * half := by ring
        _ ≤ p * half := Nat.mul_le_mul_right half ha
    have hdiv_pair : pairIdx / half = a.val := by
      dsimp only [pairIdx]
      rw [mul_comm, Nat.mul_add_div hhalf_pos, Nat.div_eq_of_lt (by omega), add_zero]
    have hmod_pair : pairIdx % half + 1 = b'.val := by
      dsimp only [pairIdx]
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
    have ha_eq : ((pairIdx / half : ℕ) : ZMod p) = a := by rw [hdiv_pair, ZMod.natCast_zmod_val]
    have hb_eq : ((pairIdx % half + 1 : ℕ) : ZMod p) = b' := by rw [hmod_pair, ZMod.natCast_zmod_val]
    constructor
    · unfold weylPaddedObs
      dsimp only
      rw [ite_eq_left (by omega : 2 * pairIdx < 2 * (p * half))]
      have hdiv2 : (2 * pairIdx) / 2 = pairIdx := by omega
      have hmod2 : (2 * pairIdx) % 2 = 0 := by omega
      rw [hdiv2, hmod2, ite_eq_left rfl, ha_eq, hb_eq]
    · unfold weylPaddedObs
      dsimp only
      rw [ite_eq_left (by omega : 2 * pairIdx + 1 < 2 * (p * half))]
      have hdiv2 : (2 * pairIdx + 1) / 2 = pairIdx := by omega
      have hmod2 : (2 * pairIdx + 1) % 2 ≠ 0 := by omega
      rw [hdiv2, ite_eq_right hmod2, ha_eq, hb_eq]
  unfold reconstructWeylAll
  dsimp only
  by_cases hle : b.val ≤ half
  · rw [dite_eq_left hle]
    have hb1 : 1 ≤ b.val := Nat.pos_of_ne_zero fun h => hbne ((ZMod.val_eq_zero b).mp h)
    have hs := hslot b hb1 hle
    refine ⟨?_, ?_⟩
    · have h := hok ⟨2 * (a.val * half + (b.val - 1)), by
        have := a.val_lt
        have hp1 : a.val * half + (b.val - 1) < p * half := by
          calc a.val * half + (b.val - 1) < a.val * half + half := by omega
            _ = (a.val + 1) * half := by ring
            _ ≤ p * half := Nat.mul_le_mul_right half this
        dsimp only [half] at hp1 ⊢; omega⟩
      rw [hs.1, exp_val_embedWeylState_re] at h; exact h
    · have h := hok ⟨2 * (a.val * half + (b.val - 1)) + 1, by
        have := a.val_lt
        have hp1 : a.val * half + (b.val - 1) < p * half := by
          calc a.val * half + (b.val - 1) < a.val * half + half := by omega
            _ = (a.val + 1) * half := by ring
            _ ≤ p * half := Nat.mul_le_mul_right half this
        dsimp only [half] at hp1 ⊢; omega⟩
      rw [hs.2, exp_val_embedWeylState_im] at h; exact h
  · rw [dite_eq_right hle]
    have hb_pos : 0 < b.val := Nat.pos_of_ne_zero fun h => hbne ((ZMod.val_eq_zero b).mp h)
    have hb_lt : b.val < p := b.val_lt
    have hbv : (-b).val = p - b.val := zmod_val_neg_of_ne_zero hbne
    have hb'1 : 1 ≤ (-b).val := by omega
    have hb'le : (-b).val ≤ half := by omega
    have hs := hslot (-b) hb'1 hb'le
    have hre_neg : ρ.exp_val (weylReHerm p a b) = ρ.exp_val (weylReHerm p a (-b)) := by
      rw [weylReHerm_neg p hp_odd a b]
    have him_neg : ρ.exp_val (weylImHerm p a b) = -ρ.exp_val (weylImHerm p a (-b)) := by
      rw [weylImHerm_neg p hp_odd a b]
      change _ = -⟪ρ.M, -weylImHerm p a b⟫_ℝ
      rw [inner_neg_right, neg_neg]; rfl
    refine ⟨?_, ?_⟩
    · have h := hok ⟨2 * (a.val * half + ((-b).val - 1)), by
        have := a.val_lt
        have hp1 : a.val * half + ((-b).val - 1) < p * half := by
          calc a.val * half + ((-b).val - 1) < a.val * half + half := by omega
            _ = (a.val + 1) * half := by ring
            _ ≤ p * half := Nat.mul_le_mul_right half this
        dsimp only [half] at hp1 ⊢; omega⟩
      rw [hs.1, exp_val_embedWeylState_re, ← hre_neg] at h; exact h
    · have h := hok ⟨2 * (a.val * half + ((-b).val - 1)) + 1, by
        have := a.val_lt
        have hp1 : a.val * half + ((-b).val - 1) < p * half := by
          calc a.val * half + ((-b).val - 1) < a.val * half + half := by omega
            _ = (a.val + 1) * half := by ring
            _ ≤ p * half := Nat.mul_le_mul_right half this
        dsimp only [half] at hp1 ⊢; omega⟩
      rw [hs.2, exp_val_embedWeylState_im] at h
      rw [him_neg, show -est _ - -ρ.exp_val (weylImHerm p a (-b)) =
        -(est _ - ρ.exp_val (weylImHerm p a (-b))) by ring, abs_neg]
      exact h

/-- `k`-fold tensor power of `weylIsometry p` for exact batch-POVM pullback. -/
def weylIsometryPow (p k : ℕ) [Fact p.Prime] :
    Matrix (Fin k → Fin (Nat.clog 2 p) → Bool) (Fin k → ZMod p) ℂ :=
  fun x y => ∏ c : Fin k, weylIsometry p (x c) (y c)

lemma weylIsometryPow_isometry (p k : ℕ) [Fact p.Prime] :
    (weylIsometryPow p k)ᴴ * weylIsometryPow p k = 1 := by
  ext y₁ y₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ x : Fin k → Fin (Nat.clog 2 p) → Bool,
      (weylIsometryPow p k)ᴴ y₁ x * weylIsometryPow p k x y₂ =
        ∏ c : Fin k, (weylIsometry p)ᴴ (y₁ c) (x c) * weylIsometry p (x c) (y₂ c) := fun x => by
    simp only [Matrix.conjTranspose_apply, weylIsometryPow, star_prod, ← Finset.prod_mul_distrib]
  have hsum : ∑ x, (weylIsometryPow p k)ᴴ y₁ x * weylIsometryPow p k x y₂ =
      ∏ c : Fin k, ∑ u : Fin (Nat.clog 2 p) → Bool,
        (weylIsometry p)ᴴ (y₁ c) u * weylIsometry p u (y₂ c) := by
    rw [Fintype.prod_sum]; exact Finset.sum_congr rfl fun x _ => hterm x
  rw [hsum]
  have hfac : ∀ c : Fin k, ∑ u : Fin (Nat.clog 2 p) → Bool,
      (weylIsometry p)ᴴ (y₁ c) u * weylIsometry p u (y₂ c) = if y₁ c = y₂ c then 1 else 0 := fun c => by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun₂ (weylIsometry_isometry p) (y₁ c) (y₂ c)
  simp_rw [hfac]
  by_cases h : y₁ = y₂
  · subst h; simp
  · rw [ite_eq_right h]
    obtain ⟨c₀, hc₀⟩ : ∃ c, y₁ c ≠ y₂ c := by by_contra hall; push Not at hall; exact h (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ c₀) (ite_eq_right hc₀)

/-- Pull back any `k`-copy POVM on `q = Nat.clog 2 p` qubits to `ZMod p`. -/
def pullbackWeylPOVM {p k mOut : ℕ} [Fact p.Prime]
    (Λ : POVM (Fin mOut) (Fin k → Fin (Nat.clog 2 p) → Bool)) :
    POVM (Fin mOut) (Fin k → ZMod p) where
  mats y := (Λ.mats y).conj (weylIsometryPow p k)ᴴ
  nonneg y := HermitianMat.conj_nonneg (weylIsometryPow p k)ᴴ (Λ.nonneg y)
  normalized := by
    apply HermitianMat.ext
    rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
    have hterm : ∀ y : Fin mOut, ((Λ.mats y).conj (weylIsometryPow p k)ᴴ).mat =
        (weylIsometryPow p k)ᴴ * (Λ.mats y).mat * weylIsometryPow p k := fun y => by
      rw [HermitianMat.conj_apply_mat, Matrix.conjTranspose_conjTranspose]
    simp_rw [hterm]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum]
    have hsum : ∑ y : Fin mOut, (Λ.mats y).mat = 1 := by
      simpa [HermitianMat.mat_finset_sum, HermitianMat.mat_one] using congrArg HermitianMat.mat Λ.normalized
    rw [hsum, Matrix.mul_one, weylIsometryPow_isometry]

lemma pullbackWeylPOVM_measure_iid {p k mOut : ℕ} [Fact p.Prime]
    (Λ : POVM (Fin mOut) (Fin k → Fin (Nat.clog 2 p) → Bool)) (ρ : MState (ZMod p)) :
    (pullbackWeylPOVM Λ).measure (ρ ⊗ᴹ^ k) = Λ.measure ((embedWeylState p ρ) ⊗ᴹ^ k) := by
  ext y
  change ((((Λ.mats y).conj (weylIsometryPow p k)ᴴ).mat * (ρ ⊗ᴹ^ k).m).trace).re =
    (((Λ.mats y).mat * ((embedWeylState p ρ) ⊗ᴹ^ k).m).trace).re
  congr 1
  rw [HermitianMat.conj_apply_mat, Matrix.conjTranspose_conjTranspose]
  have hst : weylIsometryPow p k * (ρ ⊗ᴹ^ k).m * (weylIsometryPow p k)ᴴ =
      ((embedWeylState p ρ) ⊗ᴹ^ k).m := by
    ext x₁ x₂
    change ∑ z : Fin k → ZMod p,
        (∑ w : Fin k → ZMod p,
          (∏ c, weylIsometry p (x₁ c) (w c)) * (∏ c, ρ.m (w c) (z c))) *
        star (∏ c, weylIsometry p (x₂ c) (z c)) =
      ∏ c : Fin k, (weylIsometry p * ρ.m * (weylIsometry p)ᴴ) (x₁ c) (x₂ c)
    have hlhs : ∀ z : Fin k → ZMod p,
        (∑ w : Fin k → ZMod p, (∏ c, weylIsometry p (x₁ c) (w c)) * (∏ c, ρ.m (w c) (z c))) *
        star (∏ c, weylIsometry p (x₂ c) (z c)) =
        ∏ c : Fin k, (∑ w : ZMod p, weylIsometry p (x₁ c) w * ρ.m w (z c)) *
          star (weylIsometry p (x₂ c) (z c)) := fun z => by
      have h1 : (∑ w : Fin k → ZMod p, (∏ c, weylIsometry p (x₁ c) (w c)) * (∏ c, ρ.m (w c) (z c))) =
          ∏ c : Fin k, ∑ w : ZMod p, weylIsometry p (x₁ c) w * ρ.m w (z c) := by
        rw [Fintype.prod_sum]; exact Finset.sum_congr rfl fun w _ => (Finset.prod_mul_distrib).symm
      rw [h1, star_prod, ← Finset.prod_mul_distrib]
    have hsum2 : ∑ z : Fin k → ZMod p,
        (∑ w : Fin k → ZMod p, (∏ c, weylIsometry p (x₁ c) (w c)) * (∏ c, ρ.m (w c) (z c))) *
        star (∏ c, weylIsometry p (x₂ c) (z c)) =
        ∏ c : Fin k, ∑ z : ZMod p,
          (∑ w : ZMod p, weylIsometry p (x₁ c) w * ρ.m w z) * star (weylIsometry p (x₂ c) z) := by
      rw [Fintype.prod_sum]; exact Finset.sum_congr rfl fun z _ => hlhs z
    rw [hsum2]
    refine Finset.prod_congr rfl fun c _ => ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  calc (((weylIsometryPow p k)ᴴ * (Λ.mats y).mat * weylIsometryPow p k) * (ρ ⊗ᴹ^ k).m).trace
      = ((weylIsometryPow p k)ᴴ * ((Λ.mats y).mat * (weylIsometryPow p k * (ρ ⊗ᴹ^ k).m))).trace := by
          simp only [Matrix.mul_assoc]
    _ = (((Λ.mats y).mat * (weylIsometryPow p k * (ρ ⊗ᴹ^ k).m)) * (weylIsometryPow p k)ᴴ).trace :=
          Matrix.trace_mul_comm _ _
    _ = ((Λ.mats y).mat * (weylIsometryPow p k * (ρ ⊗ᴹ^ k).m * (weylIsometryPow p k)ᴴ)).trace := by
          simp only [Matrix.mul_assoc]
    _ = ((Λ.mats y).mat * ((embedWeylState p ρ) ⊗ᴹ^ k).m).trace := by rw [hst]

/-- Pull back an entire adaptive batch-`B` protocol from `q = Nat.clog 2 p` qubits to `ZMod p`. -/
def pullbackWeylProtocol {p B : ℕ} [Fact p.Prime] {Out : Type} :
    AdaptiveBatchProtocol (Fin (Nat.clog 2 p) → Bool) Out B → AdaptiveBatchProtocol (ZMod p) Out B
  | .halt o => .halt o
  | .step k hk mOut hmOut Λ next =>
      .step k hk mOut hmOut (pullbackWeylPOVM Λ) (fun y => pullbackWeylProtocol (next y))

lemma pullbackWeylProtocol_spec {p B : ℕ} [Fact p.Prime] {Out : Type}
    (P : AdaptiveBatchProtocol (Fin (Nat.clog 2 p) → Bool) Out B) :
    ∃ e : AdaptiveBatchProtocol.Transcript (pullbackWeylProtocol P) ≃
          AdaptiveBatchProtocol.Transcript P,
      (∀ τ, AdaptiveBatchProtocol.transcriptCopies (e τ) = AdaptiveBatchProtocol.transcriptCopies τ) ∧
      (∀ τ, AdaptiveBatchProtocol.transcriptOut (e τ) = AdaptiveBatchProtocol.transcriptOut τ) ∧
      (∀ (ρ : MState (ZMod p)) (τ : AdaptiveBatchProtocol.Transcript (pullbackWeylProtocol P)),
        (AdaptiveBatchProtocol.transcriptLaw (pullbackWeylProtocol P)
          (AdaptiveBatchProtocol.iidSupply ρ) τ : ℝ) =
        (AdaptiveBatchProtocol.transcriptLaw P
          (AdaptiveBatchProtocol.iidSupply (embedWeylState p ρ)) (e τ) : ℝ)) := by
  induction P with
  | halt o => exact ⟨Equiv.refl PUnit, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  | step k hk mOut hmOut Λ next ih =>
      choose e hcp hout hlaw using ih
      refine ⟨Equiv.sigmaCongrRight e, ?_, ?_, ?_⟩
      · rintro ⟨y, τ'⟩; change k + _ = k + _; rw [hcp y τ']
      · rintro ⟨y, τ'⟩; exact hout y τ'
      · intro ρ ⟨y, τ'⟩
        change ((pullbackWeylPOVM Λ).measure (ρ ⊗ᴹ^ k) y : ℝ) * _ =
          (Λ.measure ((embedWeylState p ρ) ⊗ᴹ^ k) y : ℝ) * _
        rw [pullbackWeylPOVM_measure_iid, hlaw y ρ τ']

lemma pullbackWeylProtocol_expectedCopies {p B : ℕ} [Fact p.Prime] {Out : Type}
    (P : AdaptiveBatchProtocol (Fin (Nat.clog 2 p) → Bool) Out B) (ρ : MState (ZMod p)) :
    AdaptiveBatchProtocol.expectedCopies (pullbackWeylProtocol P) ρ =
      AdaptiveBatchProtocol.expectedCopies P (embedWeylState p ρ) := by
  obtain ⟨e, hcp, _, hlaw⟩ := pullbackWeylProtocol_spec P
  unfold AdaptiveBatchProtocol.expectedCopies AdaptiveBatchProtocol.expectedCopiesSupply probExpect
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun τ _ => by dsimp only; rw [hlaw ρ τ, hcp τ]

lemma pullbackWeylProtocol_probEvent_out {p B : ℕ} [Fact p.Prime] {Out : Type}
    (P : AdaptiveBatchProtocol (Fin (Nat.clog 2 p) → Bool) Out B) (ρ : MState (ZMod p))
    (E : Out → Prop) [DecidablePred E] :
    probEvent (AdaptiveBatchProtocol.transcriptLaw (pullbackWeylProtocol P)
      (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ => E (AdaptiveBatchProtocol.transcriptOut τ)) =
    probEvent (AdaptiveBatchProtocol.transcriptLaw P
      (AdaptiveBatchProtocol.iidSupply (embedWeylState p ρ))) (fun τ => E (AdaptiveBatchProtocol.transcriptOut τ)) := by
  obtain ⟨e, _, hout, hlaw⟩ := pullbackWeylProtocol_spec P
  rw [probEvent_eq_expect, probEvent_eq_expect]; unfold probExpect
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun τ _ => by dsimp only; rw [hlaw ρ τ, hout τ]

/-- **Item 20 Master Theorem (`app_batch.tex:23–60`, U11 fixed-accuracy Weyl example at size `M`):**
    For EVERY `M ≥ 9`, there exists an odd prime `p` (`√M / 2 < p ≤ √M`, `p^2 - 1 ≤ M`) and a
    concrete list of **`M`** Hermitian observables `O := weylPaddedObs p M hp_odd hM` on
    `q = Nat.clog 2 p` qubits such that:
    1. Each nonidentity canonical Weyl unitary `embedWeylUnitary p (weylW p a b)` extends `W_{a, b}`
       by the **EXACT IDENTITY** on unused basis states `p ≤ y < 2^q`, is realized by an explicit
       `≤ 250 * q + 150`-gate `ElemShiftPhaseGate` circuit (`weylShiftPhaseCircuit`) with `4 * q + 8`
       clean ancillas, and each real/imaginary part is the exact `(false, false)` block of a
       1-ancilla LCU unitary (`lcuReUnitary` / `lcuImUnitary`).
    2. For ANY batch size `B ≥ 1` and ANY adaptive `B`-copy protocol `P` on `q` qubits estimating
       all `M` observables `O : Fin M → HermitianMat (Fin q → Bool) ℂ` to error `1/10` with
       probability `≥ 2/3` on `embedWeylState p uniform` and every `embedWeylState p (weylAltState a b)`:
       let `N := expectedCopies P (embedWeylState p uniform)`. Then
       - `p ≤ B ∨ (2 / 9 : ℝ) ≤ N * ((B : ℝ) ^ 2 * Real.exp (4 * (B : ℝ)) / ((p : ℝ) - 1))`, AND
       - For `M ≥ 16`: `Real.log (Real.sqrt (M : ℝ) / 2 - 1) - Real.log ((9 / 2 : ℝ) * max 1 N) ≤ 6 * (B : ℝ)`. -/
theorem weyl_fixed_accuracy_qubit_M_lb {M : ℕ} (hM : 9 ≤ M) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (hp_odd : p ≠ 2) (hpM : p ^ 2 - 1 ≤ M),
      let q := Nat.clog 2 p
      let O := weylPaddedObs p M hp_odd hpM
      Real.sqrt (M : ℝ) / 2 < (p : ℝ) ∧ (p : ℝ) ≤ Real.sqrt (M : ℝ) ∧
      (∀ (a b : ZMod p),
        (weylShiftPhaseCircuit p a b).length ≤ 250 * q + 150 ∧
        (∀ y s', evalShiftPhaseCircuit (weylShiftPhaseCircuit p a b) s' (embedBoolClean (4 * q + 8) y) =
          ∑ x : Fin q → Bool, if s' = embedBoolClean (4 * q + 8) x then
            embedWeylUnitary p (weylW p a b) x y else 0) ∧
        lcuReUnitary (embedWeylUnitary p (weylW p a b)) ∈ Matrix.unitaryGroup (Bool × (Fin q → Bool)) ℂ ∧
        lcuImUnitary (embedWeylUnitary p (weylW p a b)) ∈ Matrix.unitaryGroup (Bool × (Fin q → Bool)) ℂ) ∧
      ∀ (B : ℕ) (_hB : 1 ≤ B)
        (P : AdaptiveBatchProtocol (Fin q → Bool) (Fin M → ℝ) B),
        (2 / 3 : ℝ) ≤ probEvent
          (AdaptiveBatchProtocol.transcriptLaw P
            (AdaptiveBatchProtocol.iidSupply (embedWeylState p (MState.uniform (d := ZMod p)))))
          (fun τ => ∀ idx : Fin M,
            |AdaptiveBatchProtocol.transcriptOut τ idx -
              (embedWeylState p (MState.uniform (d := ZMod p))).exp_val (O idx)| ≤ 1 / 10) →
        (∀ ab : ZMod p × {b : ZMod p // b ≠ 0},
          (2 / 3 : ℝ) ≤ probEvent
            (AdaptiveBatchProtocol.transcriptLaw P
              (AdaptiveBatchProtocol.iidSupply (embedWeylState p (weylAltState p hp_odd ab.1 ab.2))))
            (fun τ => ∀ idx : Fin M,
              |AdaptiveBatchProtocol.transcriptOut τ idx -
                (embedWeylState p (weylAltState p hp_odd ab.1 ab.2)).exp_val (O idx)| ≤ 1 / 10)) →
        let N := AdaptiveBatchProtocol.expectedCopies P
          (embedWeylState p (MState.uniform (d := ZMod p)))
        (p ≤ B ∨ (2 / 9 : ℝ) ≤ N * ((B : ℝ) ^ 2 * Real.exp (4 * (B : ℝ)) / ((p : ℝ) - 1))) ∧
        (16 ≤ M → Real.log (Real.sqrt (M : ℝ) / 2 - 1) - Real.log ((9 / 2 : ℝ) * max 1 N) ≤ 6 * (B : ℝ)) := by
  classical
  obtain ⟨p, hp_fact, hp_odd, hgt, hle, hpM, hcore⟩ := weyl_fixed_accuracy_batch_lb hM
  refine ⟨p, hp_fact, hp_odd, hpM, hgt, hle, ?_, ?_⟩
  · intro a b
    exact ⟨weylShiftPhaseCircuit_length_le p a b,
      evalShiftPhaseCircuit_weylShiftPhaseCircuit_eq_embed p hp_odd a b,
      lcuReUnitary_mem_unitary (embedWeylUnitary_mem_unitary p (weylW_mem_unitary p hp_odd a b)),
      lcuImUnitary_mem_unitary (embedWeylUnitary_mem_unitary p (weylW_mem_unitary p hp_odd a b))⟩
  · intro B hB P h0 hW
    let P_pull : AdaptiveBatchProtocol (ZMod p) ((ZMod p × {b : ZMod p // b ≠ 0}) → ℝ × ℝ) B :=
      protocolMap (reconstructWeylAll p M hp_odd hpM) (pullbackWeylProtocol P)
    have hP0 : (2 / 3 : ℝ) ≤ probEvent
        (AdaptiveBatchProtocol.transcriptLaw P_pull
          (AdaptiveBatchProtocol.iidSupply (MState.uniform (d := ZMod p))))
        (fun τ => ∀ ab : ZMod p × {b : ZMod p // b ≠ 0},
          |(AdaptiveBatchProtocol.transcriptOut τ ab).1 -
            (MState.uniform (d := ZMod p)).exp_val (weylReHerm p ab.1 ab.2.1)| ≤ 1 / 10 ∧
          |(AdaptiveBatchProtocol.transcriptOut τ ab).2 -
            (MState.uniform (d := ZMod p)).exp_val (weylImHerm p ab.1 ab.2.1)| ≤ 1 / 10) := by
      dsimp only [P_pull]
      rw [probEvent_protocolMap (E := fun out : (ZMod p × {b : ZMod p // b ≠ 0}) → ℝ × ℝ =>
        ∀ ab : ZMod p × {b : ZMod p // b ≠ 0},
          |(out ab).1 - (MState.uniform (d := ZMod p)).exp_val (weylReHerm p ab.1 ab.2.1)| ≤ 1 / 10 ∧
          |(out ab).2 - (MState.uniform (d := ZMod p)).exp_val (weylImHerm p ab.1 ab.2.1)| ≤ 1 / 10)]
      rw [pullbackWeylProtocol_probEvent_out (E := fun est : Fin M → ℝ =>
        ∀ ab : ZMod p × {b : ZMod p // b ≠ 0},
          |(reconstructWeylAll p M hp_odd hpM est ab).1 -
            (MState.uniform (d := ZMod p)).exp_val (weylReHerm p ab.1 ab.2.1)| ≤ 1 / 10 ∧
          |(reconstructWeylAll p M hp_odd hpM est ab).2 -
            (MState.uniform (d := ZMod p)).exp_val (weylImHerm p ab.1 ab.2.1)| ≤ 1 / 10)]
      exact h0.trans (probEvent_mono _ fun τ hok ab =>
        reconstructWeylAll_err_le p M hp_odd hpM (MState.uniform (d := ZMod p)) _ (1 / 10) hok ab)
    have hPW : ∀ ab : ZMod p × {b : ZMod p // b ≠ 0},
        (2 / 3 : ℝ) ≤ probEvent
          (AdaptiveBatchProtocol.transcriptLaw P_pull
            (AdaptiveBatchProtocol.iidSupply (weylAltState p hp_odd ab.1 ab.2)))
          (fun τ =>
            |(AdaptiveBatchProtocol.transcriptOut τ ab).1 -
              (weylAltState p hp_odd ab.1 ab.2).exp_val (weylReHerm p ab.1 ab.2.1)| ≤ 1 / 10 ∧
            |(AdaptiveBatchProtocol.transcriptOut τ ab).2 -
              (weylAltState p hp_odd ab.1 ab.2).exp_val (weylImHerm p ab.1 ab.2.1)| ≤ 1 / 10) := by
      intro ab
      dsimp only [P_pull]
      rw [probEvent_protocolMap (E := fun out : (ZMod p × {b : ZMod p // b ≠ 0}) → ℝ × ℝ =>
        |(out ab).1 - (weylAltState p hp_odd ab.1 ab.2).exp_val (weylReHerm p ab.1 ab.2.1)| ≤ 1 / 10 ∧
        |(out ab).2 - (weylAltState p hp_odd ab.1 ab.2).exp_val (weylImHerm p ab.1 ab.2.1)| ≤ 1 / 10)]
      rw [pullbackWeylProtocol_probEvent_out (E := fun est : Fin M → ℝ =>
        |(reconstructWeylAll p M hp_odd hpM est ab).1 -
          (weylAltState p hp_odd ab.1 ab.2).exp_val (weylReHerm p ab.1 ab.2.1)| ≤ 1 / 10 ∧
        |(reconstructWeylAll p M hp_odd hpM est ab).2 -
          (weylAltState p hp_odd ab.1 ab.2).exp_val (weylImHerm p ab.1 ab.2.1)| ≤ 1 / 10)]
      exact (hW ab).trans (probEvent_mono _ fun τ hok =>
        reconstructWeylAll_err_le p M hp_odd hpM (weylAltState p hp_odd ab.1 ab.2) _ (1 / 10) hok ab)
    have hN_eq : AdaptiveBatchProtocol.expectedCopies P_pull (MState.uniform (d := ZMod p)) =
        AdaptiveBatchProtocol.expectedCopies P
          (embedWeylState p (MState.uniform (d := ZMod p))) := by
      dsimp only [P_pull]
      rw [expectedCopies_protocolMap_eq, pullbackWeylProtocol_expectedCopies]
    have hres := hcore B hB P_pull hP0 hPW
    rw [hN_eq] at hres
    refine ⟨hres, fun hM16 => ?_⟩
    set N := AdaptiveBatchProtocol.expectedCopies P (embedWeylState p (MState.uniform (d := ZMod p)))
    have hsqrt_ge4 : (4 : ℝ) ≤ Real.sqrt (M : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg M)]
      have : (16 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM16
      linarith
    have hpos_arg : 0 < Real.sqrt (M : ℝ) / 2 - 1 := by linarith
    have hp1_gt : Real.sqrt (M : ℝ) / 2 - 1 < (p : ℝ) - 1 := by linarith
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hlog_mono : Real.log (Real.sqrt (M : ℝ) / 2 - 1) ≤ Real.log ((p : ℝ) - 1) :=
      Real.log_le_log hpos_arg hp1_gt.le
    have hNmax_pos : (0 : ℝ) < (9 / 2 : ℝ) * max 1 N := by
      have : (1 : ℝ) ≤ max 1 N := le_max_left _ _; positivity
    have hlogN_nn : 0 ≤ Real.log ((9 / 2 : ℝ) * max 1 N) :=
      Real.log_nonneg (by have : (1 : ℝ) ≤ max 1 N := le_max_left _ _; linarith)
    rcases hres with hBp | hbound
    · have hp_le_B : (p : ℝ) ≤ (B : ℝ) := by exact_mod_cast hBp
      have hlogp : Real.log ((p : ℝ) - 1) ≤ (p : ℝ) := by
        have := Real.log_le_sub_one_of_pos hp1_pos; linarith
      linarith
    · have hB2_exp : (B : ℝ) ^ 2 ≤ Real.exp (2 * (B : ℝ)) := by
        have h1 := Real.add_one_le_exp (B : ℝ)
        have hsq := pow_le_pow_left₀ (Nat.cast_nonneg B) (by linarith : (B : ℝ) ≤ Real.exp (B : ℝ)) 2
        rw [sq, sq, ← Real.exp_add] at hsq
        rwa [← sq, show (B : ℝ) + (B : ℝ) = 2 * (B : ℝ) by ring] at hsq
      have hexp6 : (B : ℝ) ^ 2 * Real.exp (4 * (B : ℝ)) ≤ Real.exp (6 * (B : ℝ)) := by
        calc (B : ℝ) ^ 2 * Real.exp (4 * (B : ℝ))
            ≤ Real.exp (2 * (B : ℝ)) * Real.exp (4 * (B : ℝ)) :=
              mul_le_mul_of_nonneg_right hB2_exp (Real.exp_pos _).le
          _ = Real.exp (6 * (B : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      have hN_le : N ≤ max 1 N := le_max_right _ _
      have h1 : (p : ℝ) - 1 ≤ ((9 / 2 : ℝ) * max 1 N) * Real.exp (6 * (B : ℝ)) := by
        have h2 : (2 / 9 : ℝ) * ((p : ℝ) - 1) ≤ N * ((B : ℝ) ^ 2 * Real.exp (4 * (B : ℝ))) := by
          rw [mul_div_assoc', le_div_iff₀ hp1_pos] at hbound; linarith
        have h3 : N * ((B : ℝ) ^ 2 * Real.exp (4 * (B : ℝ))) ≤ max 1 N * Real.exp (6 * (B : ℝ)) := by
          have hN_nn : 0 ≤ N := Finset.sum_nonneg fun _ _ => mul_nonneg (prob_nonneg _ _) (Nat.cast_nonneg _)
          exact mul_le_mul hN_le hexp6 (by positivity) (by positivity)
        linarith
      have hlog_ineq := Real.log_le_log hp1_pos h1
      rw [Real.log_mul hNmax_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog_ineq
      linarith

/-- **Logarithmic batch consequence (`app_batch.tex:58–59`):**
    Whenever `N = expectedCopies ≤ C * (Real.log M)^k` (i.e., `N = polylog M`), for all
    sufficiently large `M` ANY batch size `B ≥ 1` solving the `M`-observable fixed-accuracy Weyl
    task on `⌈log₂ p⌉` qubits satisfies **`B ≥ (1 / 24) * Real.log M`** (`B = Ω(log M)`)! -/
theorem weyl_fixed_accuracy_polylog_batch_lb (C : ℝ) (hC : 1 ≤ C) (k : ℕ) :
    ∃ M₀ : ℕ, 16 ≤ M₀ ∧ ∀ {M : ℕ}, M₀ ≤ M →
      ∀ {B : ℕ} {N : ℝ}, 1 ≤ B → 0 ≤ N →
        (Real.log (Real.sqrt (M : ℝ) / 2 - 1) - Real.log ((9 / 2 : ℝ) * max 1 N) ≤ 6 * (B : ℝ)) →
        N ≤ C * (Real.log (M : ℝ)) ^ k →
        (1 / 24 : ℝ) * Real.log (M : ℝ) ≤ (B : ℝ) := by
  -- Choose `M₀` so that `Real.log (√M / 2 - 1) ≥ (3 / 8) * Real.log M` and
  -- `Real.log ((9/2) * C * (Real.log M)^k) ≤ (1 / 8) * Real.log M`!
  -- Using `Real.log x ≤ (4 * k) * x^(1 / (4 * k))` or elementary `Real.log u ≤ u`:
  -- Set `s := max 1 k`. For any `t ≥ 1`, `Real.log t = 4 * (k + 1) * Real.log (t^(1/(4*(k+1)))) ≤ 4 * (k + 1) * t^(1/(4*(k+1)))`,
  -- or even simpler: `Real.log ((9/2) * C * (Real.log M)^k) = Real.log ((9/2) * C) + k * Real.log (Real.log M)`.
  -- For `y := Real.log M ≥ 1`: `Real.log y ≤ √y`? Even simpler: `Real.log y ≤ y / (16 * (k + 1))`
  -- whenever `y ≥ (16 * (k + 1))^2` (since `log(u) = 2 * log(√u) ≤ 2 * √u ≤ u / A` when `√u ≥ 2 A`, i.e. `u ≥ 4 A^2`)!
  let A : ℝ := 16 * ((k : ℝ) + 1)
  let Y₀ : ℝ := max (16 * Real.log ((9 / 2 : ℝ) * C) + 32) (4 * A ^ 2)
  let M₀ : ℕ := max 64 (Nat.ceil (Real.exp Y₀))
  refine ⟨M₀, by dsimp [M₀]; omega, fun {M} hM {B N} _hB hN_nn hmain hN_poly => ?_⟩
  have hM64 : 64 ≤ M := le_trans (le_max_left _ _) hM
  have hMR : Real.exp Y₀ ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hM)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  set y : ℝ := Real.log (M : ℝ)
  have hy_ge : Y₀ ≤ y := by
    have h := Real.log_le_log (Real.exp_pos Y₀) hMR
    rwa [Real.log_exp] at h
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hY₀_ge32 : 32 ≤ Y₀ := by
    have hlogC_nn : 0 ≤ Real.log ((9 / 2 : ℝ) * C) := Real.log_nonneg (by linarith)
    exact le_trans (by linarith) (le_max_left _ _)
  have hy32 : 32 ≤ y := le_trans hY₀_ge32 hy_ge
  -- Lower bound `Real.log (√M / 2 - 1) ≥ (3 / 8) * y`:
  -- For `M ≥ 64`, `√M ≥ 8`, so `√M / 2 - 1 ≥ √M / 4` (since `√M / 4 ≥ 2 > 1`),
  -- hence `log(√M / 2 - 1) ≥ (1/2) y - log 4 ≥ (3/8) y` (since `y ≥ 32` and `log 4 ≤ 2 ≤ y / 8`)!
  have hsqrt_ge8 : (8 : ℝ) ≤ Real.sqrt (M : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg M)]
    have : (64 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM64
    linarith [show (8 : ℝ) ^ 2 = 64 by norm_num]
  have hlog_lhs : (3 / 8 : ℝ) * y ≤ Real.log (Real.sqrt (M : ℝ) / 2 - 1) := by
    have h1 : Real.sqrt (M : ℝ) / 4 ≤ Real.sqrt (M : ℝ) / 2 - 1 := by linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_div (by positivity) (by norm_num), Real.log_sqrt hM_pos.le] at h2
    have hlog4 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith [log_two_le_seven_tenths]
    linarith
  -- Upper bound `Real.log ((9/2) * max 1 N) ≤ (1 / 8) * y`:
  have hmaxN_le : max 1 N ≤ C * y ^ k := by
    refine max_le ?_ hN_poly
    have hy1 : (1 : ℝ) ≤ y ^ k := one_le_pow₀ (by linarith)
    nlinarith
  have hlog_rhs : Real.log ((9 / 2 : ℝ) * max 1 N) ≤ (1 / 8 : ℝ) * y := by
    have h1 : Real.log ((9 / 2 : ℝ) * max 1 N) ≤ Real.log ((9 / 2 : ℝ) * C * y ^ k) := by
      apply Real.log_le_log (by have : (1 : ℝ) ≤ max 1 N := le_max_left _ _; positivity)
      linarith [show (9 / 2 : ℝ) * (C * y ^ k) = (9 / 2 : ℝ) * C * y ^ k by ring,
        mul_le_mul_of_nonneg_left hmaxN_le (by norm_num : (0 : ℝ) ≤ 9 / 2)]
    have h1' : Real.log ((9 / 2 : ℝ) * C * y ^ k) = Real.log ((9 / 2 : ℝ) * C) + (k : ℝ) * Real.log y := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    rw [h1'] at h1
    have hlogC : Real.log ((9 / 2 : ℝ) * C) ≤ (1 / 16 : ℝ) * y := by
      have : 16 * Real.log ((9 / 2 : ℝ) * C) + 32 ≤ Y₀ := le_max_left _ _
      linarith
    have hklogy : (k : ℝ) * Real.log y ≤ (1 / 16 : ℝ) * y := by
      have hsq : 4 * A ^ 2 ≤ y := le_trans (le_max_right _ _) hy_ge
      have h2A : 2 * A ≤ Real.sqrt y := by
        rw [Real.le_sqrt (by positivity) (by linarith)]; linarith
      have hlogy : Real.log y ≤ 2 * Real.sqrt y := by
        have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : 0 < y))
        have h2 := Real.log_sqrt (by linarith : (0 : ℝ) ≤ y)
        linarith
      have hdiv : 2 * Real.sqrt y ≤ y / A := by
        rw [le_div_iff₀ hA_pos]
        have hsqy : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt (by linarith)
        nlinarith [Real.sqrt_nonneg y]
      have hkA : (k : ℝ) / A ≤ 1 / 16 := by
        dsimp [A]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      calc (k : ℝ) * Real.log y ≤ (k : ℝ) * (y / A) :=
            mul_le_mul_of_nonneg_left (hlogy.trans hdiv) (Nat.cast_nonneg k)
        _ = ((k : ℝ) / A) * y := by ring
        _ ≤ (1 / 16 : ℝ) * y := mul_le_mul_of_nonneg_right hkA (by linarith)
    linarith
  linarith

/-- **Item 20 concrete `p = 3, M = 9` shape/redundancy regression check:**
    Verifies exact `12 → 6 + 2 = 8 = 3^2 - 1 ≤ 9` adjoint-pair deduplication, exact conjugate
    identities `Re(a, 2) = Re(a, 1)` & `Im(a, 2) = -Im(a, 1)`, qubit width `q = Nat.clog 2 3 = 2`,
    zero padding at index `8`, and polynomial shift+phase circuit length `≤ 650`. -/
theorem item20_regression_p3_M9 :
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let half := (3 - 1) / 2
    let q := Nat.clog 2 3
    (q = 2 ∧ half = 1 ∧ 2 * (3 * half) = 6 ∧ 2 * half = 2 ∧ 2 * (3 * half) + 2 * half = 8 ∧
      Fintype.card (ZMod 3 × {b : ZMod 3 // b ≠ 0}) * 2 = 12) ∧
    (∀ a : ZMod 3, weylReHerm 3 a 2 = weylReHerm 3 a 1 ∧ weylImHerm 3 a 2 = -weylImHerm 3 a 1) ∧
    (weylPaddedObs 3 9 (by decide) (by decide) ⟨8, by decide⟩ = 0) ∧
    (∀ a b : ZMod 3, (weylShiftPhaseCircuit 3 a b).length ≤ 650 ∧ weylCircQubits q = 18) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
    have hcard0 : Fintype.card {b : ZMod 3 // b = 0} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨0, rfl⟩, fun ⟨x, hx⟩ => Subtype.ext hx⟩
    have hcard_nz : Fintype.card {b : ZMod 3 // b ≠ 0} = 2 := by
      have := Fintype.card_subtype_compl (fun b : ZMod 3 => b = 0)
      rw [ZMod.card 3, hcard0] at this; exact this
    rw [Fintype.card_prod, ZMod.card 3, hcard_nz]
  · intro a
    have hneg : (-1 : ZMod 3) = (2 : ZMod 3) := rfl
    rw [← hneg]
    exact ⟨weylReHerm_neg 3 (by decide) a 1, weylImHerm_neg 3 (by decide) a 1⟩
  · unfold weylPaddedObs; simp
  · intro a b
    have hlen := weylShiftPhaseCircuit_length_le 3 a b
    have hq : Nat.clog 2 3 = 2 := by decide
    exact ⟨by omega, by rw [hq]⟩

end Item20WeylFixedAccuracyM

/-! ## Section 3: Item 24 — All-State Star Uncertainty, Elementary Dicke Compilation & Rejection Sampling -/

section Item24StarAndElementaryDicke

/-! #### 3.1 All-State Star Uncertainty Inequality (`sec_applications.tex:208–217`, `app_pool_lower.tex:44–52`) -/

private def quarticMajAll {n : ℕ} (a₀ a₁ a₂ a₃ : Fin (2 * n)) : Matrix (QubitVec n) (QubitVec n) ℂ :=
  majoranaMat n a₀ * majoranaMat n a₁ * majoranaMat n a₂ * majoranaMat n a₃

private lemma maj_sq_all {n : ℕ} (a : Fin (2 * n)) : majoranaMat n a * majoranaMat n a = 1 :=
  pauliMat_sq_one (majoranaPauli n a)

private lemma maj_comm_sign_all {n : ℕ} (a b : Fin (2 * n)) :
    majoranaMat n a * majoranaMat n b =
      if a = b then majoranaMat n b * majoranaMat n a
      else -(majoranaMat n b * majoranaMat n a) := by
  by_cases h : a = b
  · subst h; simp
  · rw [ite_eq_right h]
    have hac := majoranaMat_anticomm n a b
    rw [ite_eq_right h] at hac
    exact eq_neg_of_add_eq_zero_left hac

private lemma quarticMajAll_hermitian {n : ℕ} {a₀ a₁ a₂ a₃ : Fin (2 * n)}
    (h01 : a₀ ≠ a₁) (h02 : a₀ ≠ a₂) (h03 : a₀ ≠ a₃)
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃) :
    (quarticMajAll a₀ a₁ a₂ a₃)ᴴ = quarticMajAll a₀ a₁ a₂ a₃ := by
  unfold quarticMajAll
  have hH : ∀ a : Fin (2 * n), (majoranaMat n a)ᴴ = majoranaMat n a := majoranaMat_hermitian n
  have hac : ∀ a b : Fin (2 * n), a ≠ b → majoranaMat n a * majoranaMat n b = -(majoranaMat n b * majoranaMat n a) :=
    fun a b hab => by simpa [hab] using maj_comm_sign_all a b
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hH, hH, hH, hH]
  calc majoranaMat n a₃ * (majoranaMat n a₂ * (majoranaMat n a₁ * majoranaMat n a₀))
      = -(majoranaMat n a₃ * (majoranaMat n a₂ * (majoranaMat n a₀ * majoranaMat n a₁))) := by
        rw [hac a₁ a₀ h01.symm, Matrix.mul_neg, Matrix.mul_neg]
    _ = majoranaMat n a₃ * (majoranaMat n a₀ * (majoranaMat n a₂ * majoranaMat n a₁)) := by
        rw [← Matrix.mul_assoc (majoranaMat n a₂), hac a₂ a₀ h02.symm, Matrix.neg_mul,
          Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    _ = -(majoranaMat n a₀ * (majoranaMat n a₃ * (majoranaMat n a₂ * majoranaMat n a₁))) := by
        rw [← Matrix.mul_assoc (majoranaMat n a₃), hac a₃ a₀ h03.symm, Matrix.neg_mul, Matrix.mul_assoc]
    _ = majoranaMat n a₀ * (majoranaMat n a₃ * (majoranaMat n a₁ * majoranaMat n a₂)) := by
        rw [hac a₂ a₁ h12.symm, Matrix.mul_neg, Matrix.mul_neg, neg_neg]
    _ = -(majoranaMat n a₀ * (majoranaMat n a₁ * (majoranaMat n a₃ * majoranaMat n a₂))) := by
        rw [← Matrix.mul_assoc (majoranaMat n a₃), hac a₃ a₁ h13.symm, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    _ = majoranaMat n a₀ * majoranaMat n a₁ * majoranaMat n a₂ * majoranaMat n a₃ := by
        rw [hac a₃ a₂ h23.symm]; simp only [Matrix.mul_neg, neg_neg, Matrix.mul_assoc]

private lemma quarticMajAll_sq_one {n : ℕ} {a₀ a₁ a₂ a₃ : Fin (2 * n)}
    (h01 : a₀ ≠ a₁) (h02 : a₀ ≠ a₂) (h03 : a₀ ≠ a₃)
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃) :
    quarticMajAll a₀ a₁ a₂ a₃ * quarticMajAll a₀ a₁ a₂ a₃ = 1 := by
  have hH := quarticMajAll_hermitian h01 h02 h03 h12 h13 h23
  nth_rw 2 [← hH]; unfold quarticMajAll
  have hHm : ∀ a : Fin (2 * n), (majoranaMat n a)ᴴ = majoranaMat n a := majoranaMat_hermitian n
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hHm, hHm, hHm, hHm]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (majoranaMat n a₃), maj_sq_all, Matrix.one_mul,
    ← Matrix.mul_assoc (majoranaMat n a₂), maj_sq_all, Matrix.one_mul,
    ← Matrix.mul_assoc (majoranaMat n a₁), maj_sq_all, Matrix.one_mul, maj_sq_all]

private lemma quarticMajAll_comm {n : ℕ}
    {a₀ a₁ a₂ a₃ c₀ c₁ c₂ c₃ : Fin (2 * n)}
    (ha01 : a₀ ≠ a₁) (ha02 : a₀ ≠ a₂) (ha03 : a₀ ≠ a₃)
    (ha12 : a₁ ≠ a₂) (ha13 : a₁ ≠ a₃) (ha23 : a₂ ≠ a₃)
    (hc01 : c₀ ≠ c₁) (hc02 : c₀ ≠ c₂) (hc03 : c₀ ≠ c₃)
    (hc12 : c₁ ≠ c₂) (hc13 : c₁ ≠ c₃) (hc23 : c₂ ≠ c₃) :
    quarticMajAll c₀ c₁ c₂ c₃ * quarticMajAll a₀ a₁ a₂ a₃ =
      ((-1 : ℂ) ^ (({a₀, a₁, a₂, a₃} : Finset (Fin (2 * n))) ∩ {c₀, c₁, c₂, c₃}).card) •
        (quarticMajAll a₀ a₁ a₂ a₃ * quarticMajAll c₀ c₁ c₂ c₃) := by
  let A : Finset (Fin (2 * n)) := {a₀, a₁, a₂, a₃}
  let Q := quarticMajAll a₀ a₁ a₂ a₃
  have hstep : ∀ (x y : Fin (2 * n)), majoranaMat n x * majoranaMat n y =
      (if x = y then (1 : ℂ) else -1) • (majoranaMat n y * majoranaMat n x) := fun x y => by
    rw [maj_comm_sign_all x y]; split_ifs <;> simp
  have hmc : ∀ c : Fin (2 * n), majoranaMat n c * Q =
      (if c ∈ A then (-1 : ℂ) else 1) • (Q * majoranaMat n c) := fun c => by
    calc majoranaMat n c * (majoranaMat n a₀ * majoranaMat n a₁ * majoranaMat n a₂ * majoranaMat n a₃)
        = (majoranaMat n c * majoranaMat n a₀) * (majoranaMat n a₁ * majoranaMat n a₂ * majoranaMat n a₃) := by
            simp [Matrix.mul_assoc]
      _ = (if c = a₀ then (1 : ℂ) else -1) •
            (majoranaMat n a₀ * ((majoranaMat n c * majoranaMat n a₁) * (majoranaMat n a₂ * majoranaMat n a₃))) := by
            rw [hstep c a₀, Matrix.smul_mul]; simp [Matrix.mul_assoc]
      _ = ((if c = a₀ then (1 : ℂ) else -1) * (if c = a₁ then (1 : ℂ) else -1)) •
            (majoranaMat n a₀ * majoranaMat n a₁ * ((majoranaMat n c * majoranaMat n a₂) * majoranaMat n a₃)) := by
            rw [hstep c a₁, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; simp [Matrix.mul_assoc]
      _ = ((if c = a₀ then (1 : ℂ) else -1) * (if c = a₁ then (1 : ℂ) else -1) * (if c = a₂ then (1 : ℂ) else -1)) •
            (majoranaMat n a₀ * majoranaMat n a₁ * majoranaMat n a₂ * (majoranaMat n c * majoranaMat n a₃)) := by
            rw [hstep c a₂, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; simp [Matrix.mul_assoc]
      _ = ((if c = a₀ then (1 : ℂ) else -1) * (if c = a₁ then (1 : ℂ) else -1) *
            (if c = a₂ then (1 : ℂ) else -1) * (if c = a₃ then (1 : ℂ) else -1)) • (Q * majoranaMat n c) := by
            rw [hstep c a₃, Matrix.mul_smul, smul_smul]; simp [Q, quarticMajAll, Matrix.mul_assoc]
      _ = (if c ∈ A then (-1 : ℂ) else 1) • (Q * majoranaMat n c) := by
            congr 1; dsimp [A]
            by_cases hc0 : c = a₀
            · subst hc0; simp [ha01, ha02, ha03]
            · by_cases hc1 : c = a₁
              · subst hc1; simp [ha01.symm, ha12, ha13]
              · by_cases hc2 : c = a₂
                · subst hc2; simp [ha02.symm, ha12.symm, ha23]
                · by_cases hc3 : c = a₃
                  · subst hc3; simp [ha03.symm, ha13.symm, ha23.symm]
                  · simp [hc0, hc1, hc2, hc3]
  have hprod : quarticMajAll c₀ c₁ c₂ c₃ * Q =
      ((if c₀ ∈ A then (-1 : ℂ) else 1) * (if c₁ ∈ A then (-1 : ℂ) else 1) *
       (if c₂ ∈ A then (-1 : ℂ) else 1) * (if c₃ ∈ A then (-1 : ℂ) else 1)) • (Q * quarticMajAll c₀ c₁ c₂ c₃) := by
    unfold quarticMajAll
    calc majoranaMat n c₀ * majoranaMat n c₁ * majoranaMat n c₂ * majoranaMat n c₃ * Q
        = majoranaMat n c₀ * majoranaMat n c₁ * majoranaMat n c₂ * (majoranaMat n c₃ * Q) := by simp [Matrix.mul_assoc]
      _ = (if c₃ ∈ A then (-1 : ℂ) else 1) •
            (majoranaMat n c₀ * majoranaMat n c₁ * (majoranaMat n c₂ * Q) * majoranaMat n c₃) := by
            rw [hmc c₃, Matrix.mul_smul]; simp [Matrix.mul_assoc]
      _ = ((if c₃ ∈ A then (-1 : ℂ) else 1) * (if c₂ ∈ A then (-1 : ℂ) else 1)) •
            (majoranaMat n c₀ * (majoranaMat n c₁ * Q) * majoranaMat n c₂ * majoranaMat n c₃) := by
            rw [hmc c₂, Matrix.mul_smul, Matrix.smul_mul, smul_smul]; simp [Matrix.mul_assoc]
      _ = ((if c₃ ∈ A then (-1 : ℂ) else 1) * (if c₂ ∈ A then (-1 : ℂ) else 1) * (if c₁ ∈ A then (-1 : ℂ) else 1)) •
            ((majoranaMat n c₀ * Q) * majoranaMat n c₁ * majoranaMat n c₂ * majoranaMat n c₃) := by
            rw [hmc c₁, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul]; simp [Matrix.mul_assoc]
      _ = ((if c₀ ∈ A then (-1 : ℂ) else 1) * (if c₁ ∈ A then (-1 : ℂ) else 1) *
            (if c₂ ∈ A then (-1 : ℂ) else 1) * (if c₃ ∈ A then (-1 : ℂ) else 1)) •
            (Q * (majoranaMat n c₀ * majoranaMat n c₁ * majoranaMat n c₂ * majoranaMat n c₃)) := by
            rw [hmc c₀, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, smul_smul]
            simp only [Matrix.mul_assoc]; congr 1; ring1
  rw [hprod]
  refine congrArg (· • (Q * quarticMajAll c₀ c₁ c₂ c₃)) ?_
  have hcard : (A ∩ ({c₀, c₁, c₂, c₃} : Finset (Fin (2 * n)))).card =
      (if c₀ ∈ A then 1 else 0) + (if c₁ ∈ A then 1 else 0) +
      (if c₂ ∈ A then 1 else 0) + (if c₃ ∈ A then 1 else 0) := by
    have hfilt : A ∩ ({c₀, c₁, c₂, c₃} : Finset (Fin (2 * n))) =
        ({c₀, c₁, c₂, c₃} : Finset (Fin (2 * n))).filter (· ∈ A) := by ext x; simp [and_comm]
    rw [hfilt, Finset.card_filter, Finset.sum_insert (by simp [hc01, hc02, hc03]),
      Finset.sum_insert (by simp [hc12, hc13]), Finset.sum_insert (by simp [hc23]), Finset.sum_singleton]
    ring1
  have hite_pow : ∀ (P : Prop) [Decidable P], ((-1 : ℂ) ^ (if P then 1 else 0)) = if P then (-1 : ℂ) else 1 :=
    fun P _ => by split_ifs <;> simp
  rw [hcard, pow_add, pow_add, pow_add, hite_pow, hite_pow, hite_pow, hite_pow]

private lemma anticomm_sum_sq_le_one_all {α ι : Type} [Fintype α] [DecidableEq α] [DecidableEq ι]
    (S : Finset ι) (Q : ι → HermitianMat α ℂ)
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
      refine Finset.sum_congr rfl fun a _ => by ext x y; simp [Matrix.smul_apply, Complex.real_smul]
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
              ∑ a ∈ S, ∑ b ∈ S.erase a, f a b = ∑ a ∈ S, ∑ b ∈ S, if a ≠ b then f a b else 0 := fun f =>
            Finset.sum_congr rfl fun a _ => by
              rw [← Finset.sum_filter]; congr 1; ext b; simp only [Finset.mem_erase, Finset.mem_filter]; tauto
          rw [hite, hite, Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          by_cases hab : a = b
          · subst hab; simp
          · simp [hab, Ne.symm hab, mul_comm]
        nth_rw 2 [hswap]; rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun a ha => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun b hb => ?_
        rw [← smul_add, hac a ha b (Finset.mem_erase.mp hb).2 (Finset.mem_erase.mp hb).1.symm, smul_zero]
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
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
    change ⟪τ.M, ∑ a ∈ S, c a • Q a⟫_ℝ = _
    rw [inner_sum]
    refine Finset.sum_congr rfl fun a _ => by rw [real_inner_smul_right]; change c a * c a = c a ^ 2; ring1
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
        Complex.real_smul, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring1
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

/-- Hastings cubic-square unit-weight uncertainty bound for ANY `n`-qubit mixed state `σ`. -/
private lemma hastings_unit_triple_all {n : ℕ}
    {ι : Type} [Fintype ι] [DecidableEq ι]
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
  have hvertex_bound : ∀ (v : Fin (2 * n)) (τ : MState (QubitVec n)),
      ∑ e ∈ Finset.univ.filter (fun e : ι => v ∈ supp e), (τ.exp_val (Q e)) ^ 2 ≤ (n : ℝ) := by
    intro v τ
    have hpair_ac : ∀ u : Fin (2 * n), u ≠ v →
        ∑ e ∈ Finset.univ.filter (fun e : ι => v ∈ supp e ∧ u ∈ supp e), (τ.exp_val (Q e)) ^ 2 ≤ 1 := by
      intro u huv
      refine anticomm_sum_sq_le_one_all _ Q (fun e _ => hsq e) ?_ τ
      intro e₁ he₁ e₂ he₂ hne
      have h1 := (Finset.mem_filter.mp he₁).2
      have h2 := (Finset.mem_filter.mp he₂).2
      have hsub : ({v, u} : Finset (Fin (2 * n))) ⊆ supp e₁ ∩ supp e₂ := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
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
        exact hne (hinj ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hcard3 e₁, heq3])).symm.trans
          (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hcard3 e₂, heq3]))))
      have hint2 : (supp e₁ ∩ supp e₂).card = 2 := by omega
      have hc := hcomm e₁ e₂; rw [hint2] at hc; norm_num at hc; rw [hc, neg_add_cancel]
    have hdc : 2 * ∑ e ∈ Finset.univ.filter (fun e : ι => v ∈ supp e), (τ.exp_val (Q e)) ^ 2 =
        ∑ u ∈ Finset.univ.erase v,
          ∑ e ∈ Finset.univ.filter (fun e : ι => v ∈ supp e ∧ u ∈ supp e), (τ.exp_val (Q e)) ^ 2 := by
      have hrew : ∀ u ∈ Finset.univ.erase v,
          ∑ e ∈ Finset.univ.filter (fun e : ι => v ∈ supp e ∧ u ∈ supp e), (τ.exp_val (Q e)) ^ 2 =
          ∑ e ∈ Finset.univ.filter (fun e : ι => v ∈ supp e),
            if u ∈ supp e then (τ.exp_val (Q e)) ^ 2 else 0 := fun u _ => by
        rw [← Finset.sum_filter]; congr 1; ext e; simp
      rw [Finset.sum_congr rfl hrew, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard2 : ((Finset.univ.erase v).filter fun u => u ∈ supp e).card = 2 := by
        have heq : ((Finset.univ.erase v).filter fun u => u ∈ supp e) = (supp e).erase v := by
          ext u; simp [Finset.mem_erase, and_comm]
        rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mp he).2, hcard3 e]
      rw [hcard2]; norm_num
    have hsum_le : ∑ u ∈ Finset.univ.erase v,
        ∑ e ∈ Finset.univ.filter (fun e : ι => v ∈ supp e ∧ u ∈ supp e), (τ.exp_val (Q e)) ^ 2 ≤ (2 * n : ℝ) := by
      calc _ ≤ ∑ _u ∈ Finset.univ.erase v, (1 : ℝ) := Finset.sum_le_sum fun u hu => hpair_ac u (Finset.mem_erase.mp hu).1
        _ = ((Finset.univ.erase v).card : ℝ) := by simp
        _ ≤ (2 * n : ℝ) := by
            have hle : (Finset.univ.erase v).card ≤ 2 * n :=
              (Finset.card_le_card (Finset.erase_subset _ _)).trans_eq (by simp)
            exact_mod_cast hle
    linarith
  let b : ι → ℝ := fun e => σ.exp_val (Q e)
  let K : HermitianMat (QubitVec n) ℂ := ∑ e : ι, b e • Q e
  let Kv : Fin (2 * n) → HermitianMat (QubitVec n) ℂ :=
    fun v => ∑ e ∈ Finset.univ.filter (fun e : ι => v ∈ supp e), b e • Q e
  have hK_mat : K.mat = ∑ e : ι, ((b e : ℝ) : ℂ) • (Q e).mat := by
    rw [HermitianMat.mat_finset_sum]
    refine Finset.sum_congr rfl fun e _ => by ext x y; simp [Matrix.smul_apply, Complex.real_smul]
  have hKv_mat : ∀ v : Fin (2 * n),
      (Kv v).mat = ∑ e ∈ Finset.univ.filter (fun e : ι => v ∈ supp e), ((b e : ℝ) : ℂ) • (Q e).mat := fun v => by
    rw [HermitianMat.mat_finset_sum]
    refine Finset.sum_congr rfl fun e _ => by ext x y; simp [Matrix.smul_apply, Complex.real_smul]
  have hcubic : (K ^ 2).mat =
      (∑ v : Fin (2 * n), (Kv v ^ 2).mat) -
        ((2 * ∑ e : ι, (b e) ^ 2 : ℝ) : ℂ) • (1 : Matrix (QubitVec n) (QubitVec n) ℂ) := by
    have hsq_exp : ∀ (T : Finset ι),
        (∑ e ∈ T, ((b e : ℝ) : ℂ) • (Q e).mat) * (∑ e ∈ T, ((b e : ℝ) : ℂ) • (Q e).mat) =
        ∑ e₁ ∈ T, ∑ e₂ ∈ T,
          if (supp e₁ ∩ supp e₂).card = 1 ∨ e₁ = e₂ then
            (((b e₁ : ℝ) : ℂ) * ((b e₂ : ℝ) : ℂ)) • ((Q e₁).mat * (Q e₂).mat) else 0 := by
      intro T
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hsym_zero : (∑ e₁ ∈ T, ∑ e₂ ∈ T,
          if ¬ ((supp e₁ ∩ supp e₂).card = 1 ∨ e₁ = e₂) then
            (((b e₁ : ℝ) : ℂ) * ((b e₂ : ℝ) : ℂ)) • ((Q e₁).mat * (Q e₂).mat) else 0) = 0 := by
        have h2 : (2 : ℂ) • (∑ e₁ ∈ T, ∑ e₂ ∈ T,
            if ¬ ((supp e₁ ∩ supp e₂).card = 1 ∨ e₁ = e₂) then
              (((b e₁ : ℝ) : ℂ) * ((b e₂ : ℝ) : ℂ)) • ((Q e₁).mat * (Q e₂).mat) else 0) = 0 := by
          rw [two_smul]
          nth_rw 2 [Finset.sum_comm]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun e₁ _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun e₂ _ => ?_
          have hcond_sym : (¬ ((supp e₁ ∩ supp e₂).card = 1 ∨ e₁ = e₂)) ↔
              (¬ ((supp e₂ ∩ supp e₁).card = 1 ∨ e₂ = e₁)) := by rw [Finset.inter_comm, eq_comm (a := e₁)]
          by_cases hc : ¬ ((supp e₁ ∩ supp e₂).card = 1 ∨ e₁ = e₂)
          · rw [ite_eq_left hc, ite_eq_left (hcond_sym.mp hc)]
            have hne : e₁ ≠ e₂ := fun h => hc (Or.inr h)
            have hne1 : (supp e₁ ∩ supp e₂).card ≠ 1 := fun h => hc (Or.inl h)
            have hlt3 : (supp e₁ ∩ supp e₂).card < 3 := by
              by_contra hge3
              have hle3 : (supp e₁ ∩ supp e₂).card ≤ 3 :=
                (Finset.card_le_card Finset.inter_subset_left).trans_eq (hcard3 e₁)
              have heq3 : (supp e₁ ∩ supp e₂).card = 3 := by omega
              exact hne (hinj ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hcard3 e₁, heq3])).symm.trans
                (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hcard3 e₂, heq3]))))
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
        (∑ e₁ ∈ T, ∑ e₂ ∈ T, if (supp e₁ ∩ supp e₂).card = 1 ∨ e₁ = e₂ then
            (((b e₁ : ℝ) : ℂ) * ((b e₂ : ℝ) : ℂ)) • ((Q e₁).mat * (Q e₂).mat) else 0) +
        (∑ e₁ ∈ T, ∑ e₂ ∈ T, if ¬ ((supp e₁ ∩ supp e₂).card = 1 ∨ e₁ = e₂) then
            (((b e₁ : ℝ) : ℂ) * ((b e₂ : ℝ) : ℂ)) • ((Q e₁).mat * (Q e₂).mat) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e₁ _ => ?_
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun e₂ _ => by split_ifs <;> simp
      rw [hdecomp, hsym_zero, add_zero]
    rw [HermitianMat.mat_pow, sq, hK_mat, hsq_exp Finset.univ]
    have hsum_Kv : ∑ v : Fin (2 * n), (Kv v ^ 2).mat =
        ∑ e₁ : ι, ∑ e₂ : ι, (((supp e₁ ∩ supp e₂).card : ℕ) : ℂ) •
          (if (supp e₁ ∩ supp e₂).card = 1 ∨ e₁ = e₂ then
            (((b e₁ : ℝ) : ℂ) * ((b e₂ : ℝ) : ℂ)) • ((Q e₁).mat * (Q e₂).mat) else 0) := by
      have hterm : ∀ v : Fin (2 * n), (Kv v ^ 2).mat =
          ∑ e₁ : ι, ∑ e₂ : ι, if v ∈ supp e₁ ∩ supp e₂ then
            (if (supp e₁ ∩ supp e₂).card = 1 ∨ e₁ = e₂ then
              (((b e₁ : ℝ) : ℂ) * ((b e₂ : ℝ) : ℂ)) • ((Q e₁).mat * (Q e₂).mat) else 0) else 0 := fun v => by
        rw [HermitianMat.mat_pow, sq, hKv_mat v, hsq_exp, Finset.sum_filter]
        refine Finset.sum_congr rfl fun e₁ _ => ?_
        by_cases h1 : v ∈ supp e₁
        · rw [ite_eq_left h1, Finset.sum_filter]
          refine Finset.sum_congr rfl fun e₂ _ => by by_cases h2 : v ∈ supp e₂ <;> simp [h1, h2]
        · rw [ite_eq_right h1]; symm; refine Finset.sum_eq_zero fun e₂ _ => by simp [h1]
      simp_rw [hterm]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e₁ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e₂ _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const]
      have hf : (Finset.univ.filter fun v : Fin (2 * n) => v ∈ supp e₁ ∩ supp e₂) = supp e₁ ∩ supp e₂ := by ext v; simp
      rw [hf, ← Nat.cast_smul_eq_nsmul ℂ]
    rw [hsum_Kv]
    have hdiag_diff : ((2 * ∑ e : ι, (b e) ^ 2 : ℝ) : ℂ) • (1 : Matrix (QubitVec n) (QubitVec n) ℂ) =
        ∑ e₁ : ι, ∑ e₂ : ι, if e₁ = e₂ then
            (((2 : ℂ) * (((b e₁ : ℝ) : ℂ) * ((b e₂ : ℝ) : ℂ))) • ((Q e₁).mat * (Q e₂).mat)) else 0 := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hsq]
      rw [← Finset.sum_smul]; congr 1; push_cast [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => by ring1
    rw [hdiag_diff, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun e₂ _ => ?_
    by_cases heq : e₁ = e₂
    · subst heq; simp only [or_true, ↓reduceIte, Finset.inter_self, hcard3 e₁]
      ext x y; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring1
    · by_cases h1 : (supp e₁ ∩ supp e₂).card = 1 <;> simp [heq, h1]
  have hKv_sq_le : ∀ v : Fin (2 * n),
      σ.exp_val (Kv v ^ 2) ≤ (n : ℝ) * ∑ e ∈ Finset.univ.filter (fun e : ι => v ∈ supp e), (b e) ^ 2 := by
    intro v
    set S_v := Finset.univ.filter fun e : ι => v ∈ supp e
    set C_v := (n : ℝ) * ∑ e ∈ S_v, (b e) ^ 2
    have hle_op : Kv v ^ 2 ≤ C_v • (1 : HermitianMat (QubitVec n) ℂ) := by
      rw [HermitianMat.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨(C_v • (1 : HermitianMat (QubitVec n) ℂ) - Kv v ^ 2).H.eq, fun w => ?_⟩
      let U := (Kv v).H.eigenvectorUnitary
      have heig_sq : ∀ k : QubitVec n, ((Kv v).H.eigenvalues k) ^ 2 ≤ C_v := fun k => by
        let φ : Ket (QubitVec n) :=
          { vec := fun x => U.val x k
            normalized' := by
              have hU : U.valᴴ * U.val = 1 := (Matrix.mem_unitaryGroup_iff').mp U.2
              have hkk := congrFun₂ hU k k
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hkk
              have hre := congrArg Complex.re hkk
              simp only [Complex.re_sum, Complex.one_re] at hre
              rw [← hre]; refine Finset.sum_congr rfl fun x _ => ?_
              rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re] }
        have hexp_eig : (MState.pure φ).exp_val (Kv v) = (Kv v).H.eigenvalues k := by
          have hspec : (Kv v).mat = U.val * Matrix.diagonal (fun j => ((Kv v).H.eigenvalues j : ℂ)) * U.valᴴ := by
            simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
              (Kv v).H.spectral_theorem
          have hUU : U.valᴴ * U.val = 1 := (Matrix.mem_unitaryGroup_iff').mp U.2
          change ((MState.pure φ).m * (Kv v).mat).trace.re = _
          have hmat : (MState.pure φ).m = U.val * Matrix.single k k 1 * U.valᴴ := by
            ext x y; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
            rw [Finset.sum_eq_single k]
            · rw [Finset.sum_eq_single k]
              · rw [ite_eq_left ⟨rfl, rfl⟩, mul_one]; rfl
              · intro l _ hl; simp [hl.symm]
              · simp
            · intro j _ hj; exact mul_eq_zero_of_left (Finset.sum_eq_zero fun l _ => by simp [hj.symm]) _
            · simp
          rw [hmat]; conv_lhs => rw [hspec]
          have hcyc : (U.val * Matrix.single k k 1 * U.valᴴ *
              (U.val * Matrix.diagonal (fun j => ((Kv v).H.eigenvalues j : ℂ)) * U.valᴴ)).trace =
              (Matrix.single k k 1 * Matrix.diagonal (fun j => ((Kv v).H.eigenvalues j : ℂ))).trace := by
            calc _ = (U.val * Matrix.single k k 1 * (U.valᴴ * U.val) *
                    Matrix.diagonal (fun j => ((Kv v).H.eigenvalues j : ℂ)) * U.valᴴ).trace := by simp [Matrix.mul_assoc]
              _ = (U.valᴴ * (U.val * Matrix.single k k 1 *
                    Matrix.diagonal (fun j => ((Kv v).H.eigenvalues j : ℂ)))).trace := by
                  rw [hUU, Matrix.mul_one, Matrix.trace_mul_cycle]; simp [Matrix.mul_assoc]
              _ = ((U.valᴴ * U.val) * (Matrix.single k k 1 *
                    Matrix.diagonal (fun j => ((Kv v).H.eigenvalues j : ℂ)))).trace := by simp [Matrix.mul_assoc]
              _ = _ := by rw [hUU, Matrix.one_mul]
          rw [hcyc]; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single, Complex.re_sum]
          rw [Finset.sum_eq_single k]
          · rw [Finset.sum_eq_single k]
            · simp
            · intro i _ hi; simp [hi.symm]
            · simp
          · intro x _ hx; refine Finset.sum_eq_zero fun i _ => by simp [hx.symm]
          · simp
        have hcs : ((MState.pure φ).exp_val (Kv v)) ^ 2 ≤ C_v := by
          have hlin : (MState.pure φ).exp_val (Kv v) = ∑ e ∈ S_v, b e * (MState.pure φ).exp_val (Q e) := by
            change ⟪(MState.pure φ).M, ∑ e ∈ S_v, b e • Q e⟫_ℝ = _
            rw [inner_sum]; refine Finset.sum_congr rfl fun e _ => by rw [real_inner_smul_right]; rfl
          rw [hlin]
          calc (∑ e ∈ S_v, b e * (MState.pure φ).exp_val (Q e)) ^ 2
              ≤ (∑ e ∈ S_v, (b e) ^ 2) * ∑ e ∈ S_v, ((MState.pure φ).exp_val (Q e)) ^ 2 :=
                Finset.sum_mul_sq_le_sq_mul_sq S_v b (fun e => (MState.pure φ).exp_val (Q e))
            _ ≤ (∑ e ∈ S_v, (b e) ^ 2) * (n : ℝ) :=
                mul_le_mul_of_nonneg_left (hvertex_bound v (MState.pure φ)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            _ = C_v := mul_comm _ _
        rwa [hexp_eig] at hcs
      have hspec : (Kv v).mat = U.val * Matrix.diagonal (fun j => ((Kv v).H.eigenvalues j : ℂ)) * U.valᴴ := by
        simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
          (Kv v).H.spectral_theorem
      have hUU : U.valᴴ * U.val = 1 := (Matrix.mem_unitaryGroup_iff').mp U.2
      have hUUt : U.val * U.valᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp U.2
      have hspec2 : (Kv v ^ 2).mat = U.val * Matrix.diagonal (fun j => (((Kv v).H.eigenvalues j) ^ 2 : ℂ)) * U.valᴴ := by
        let D := Matrix.diagonal (fun j => ((Kv v).H.eigenvalues j : ℂ))
        rw [HermitianMat.mat_pow, sq]; conv_lhs => rw [hspec]
        calc U.val * D * U.valᴴ * (U.val * D * U.valᴴ)
            = U.val * D * (U.valᴴ * U.val) * D * U.valᴴ := by simp [Matrix.mul_assoc]
          _ = U.val * (D * D) * U.valᴴ := by rw [hUU, Matrix.mul_one]; simp [Matrix.mul_assoc]
          _ = _ := by dsimp [D]; rw [Matrix.diagonal_mul_diagonal]; congr 2; congr 1; funext j; ring1
      have hdiff_mat : (C_v • (1 : HermitianMat (QubitVec n) ℂ) - Kv v ^ 2).mat =
          U.val * Matrix.diagonal (fun j => ((C_v - ((Kv v).H.eigenvalues j) ^ 2 : ℝ) : ℂ)) * U.valᴴ := by
        have h1 : (C_v • (1 : HermitianMat (QubitVec n) ℂ)).mat =
            U.val * Matrix.diagonal (fun _ : QubitVec n => (C_v : ℂ)) * U.valᴴ := by
          rw [show Matrix.diagonal (fun _ : QubitVec n => (C_v : ℂ)) = (C_v : ℂ) • (1 : Matrix _ _ ℂ) by
            ext x y; by_cases h : x = y <;> simp [h]]
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUUt]
          ext x y; simp [Matrix.smul_apply, Complex.real_smul]
        rw [HermitianMat.mat_sub, h1, hspec2, ← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 2; ext x y; by_cases hxy : x = y <;> simp [hxy]
      rw [hdiff_mat]
      let y := U.valᴴ *ᵥ w
      have hquad : star w ⬝ᵥ ((U.val * Matrix.diagonal (fun j => ((C_v - ((Kv v).H.eigenvalues j) ^ 2 : ℝ) : ℂ)) * U.valᴴ) *ᵥ w) =
          ∑ j : QubitVec n, ((C_v - ((Kv v).H.eigenvalues j) ^ 2 : ℝ) : ℂ) * (star (y j) * y j) := by
        have hmv : (U.val * Matrix.diagonal (fun j => ((C_v - ((Kv v).H.eigenvalues j) ^ 2 : ℝ) : ℂ)) * U.valᴴ) *ᵥ w =
            U.val *ᵥ (Matrix.diagonal (fun j => ((C_v - ((Kv v).H.eigenvalues j) ^ 2 : ℝ) : ℂ)) *ᵥ y) := by
          simp only [y, ← Matrix.mulVec_mulVec]
        rw [hmv, Matrix.dotProduct_mulVec]
        have hst : star w ᵥ* U.val = star y := by
          ext j; simp only [y, Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply,
            Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
          refine Finset.sum_congr rfl fun x _ => by ring1
        rw [hst]; simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
        refine Finset.sum_congr rfl fun j _ => by ring1
      rw [hquad]
      refine Finset.sum_nonneg fun j _ => mul_nonneg
        (by exact_mod_cast sub_nonneg.mpr (heig_sq j))
        (by rw [mul_comm, Complex.star_def, Complex.mul_conj]; exact_mod_cast Complex.normSq_nonneg _)
    have hnn := MState.exp_val_nonneg σ (sub_nonneg.mpr hle_op)
    change 0 ≤ ⟪σ.M, C_v • (1 : HermitianMat (QubitVec n) ℂ) - Kv v ^ 2⟫_ℝ at hnn
    rw [inner_sub_right, real_inner_smul_right] at hnn
    have h1 : ⟪σ.M, (1 : HermitianMat (QubitVec n) ℂ)⟫_ℝ = 1 := by simp [MState.tr]
    rw [h1, mul_one] at hnn; change ⟪σ.M, Kv v ^ 2⟫_ℝ ≤ C_v; linarith
  have hK_sq_exp : σ.exp_val (K ^ 2) = (∑ v : Fin (2 * n), σ.exp_val (Kv v ^ 2)) - 2 * ∑ e : ι, (b e) ^ 2 := by
    change (σ.m * (K ^ 2).mat).trace.re = _
    rw [hcubic, Matrix.mul_sub, Matrix.mul_sum, Matrix.mul_smul, Matrix.mul_one,
      Matrix.trace_sub, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
      Complex.sub_re, Complex.re_sum, Complex.re_ofReal_mul]
    have htr : σ.m.trace.re = 1 := σ.tr; rw [htr, mul_one]; rfl
  have hK_exp : σ.exp_val K = ∑ e : ι, (b e) ^ 2 := by
    change ⟪σ.M, ∑ e : ι, b e • Q e⟫_ℝ = _
    rw [inner_sum]; refine Finset.sum_congr rfl fun e _ => by rw [real_inner_smul_right]; change b e * b e = b e ^ 2; ring1
  have hvar : (σ.exp_val K) ^ 2 ≤ σ.exp_val (K ^ 2) := by
    have hnn : 0 ≤ σ.exp_val ((K - σ.exp_val K • (1 : HermitianMat (QubitVec n) ℂ)) ^ 2) := by
      refine MState.exp_val_nonneg σ ?_
      rw [HermitianMat.zero_le_iff, HermitianMat.mat_pow, sq]
      nth_rw 1 [← (K - σ.exp_val K • 1).H]; exact Matrix.posSemidef_conjTranspose_mul_self _
    have hexp : σ.exp_val ((K - σ.exp_val K • (1 : HermitianMat (QubitVec n) ℂ)) ^ 2) =
        σ.exp_val (K ^ 2) - (σ.exp_val K) ^ 2 := by
      have hmat : ((K - σ.exp_val K • (1 : HermitianMat (QubitVec n) ℂ)) ^ 2).mat =
          (K ^ 2).mat - ((2 * σ.exp_val K : ℝ) : ℂ) • K.mat +
            (((σ.exp_val K) ^ 2 : ℝ) : ℂ) • (1 : Matrix (QubitVec n) (QubitVec n) ℂ) := by
        ext x y
        simp only [HermitianMat.mat_pow, sq, HermitianMat.mat_sub, HermitianMat.mat_smul,
          HermitianMat.mat_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          Complex.real_smul, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring1
      change (σ.m * ((K - σ.exp_val K • 1) ^ 2).mat).trace.re = _
      rw [hmat, Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub,
        Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_smul,
        smul_eq_mul, smul_eq_mul, Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      have htr : σ.m.trace.re = 1 := σ.tr
      change σ.exp_val (K ^ 2) - 2 * σ.exp_val K * σ.exp_val K + (σ.exp_val K) ^ 2 * σ.m.trace.re = _
      rw [htr]; ring1
    linarith
  have hsum_Kv_le : ∑ v : Fin (2 * n), σ.exp_val (Kv v ^ 2) ≤ 3 * (n : ℝ) * ∑ e : ι, (b e) ^ 2 := by
    calc _ ≤ ∑ v : Fin (2 * n), (n : ℝ) * ∑ e ∈ Finset.univ.filter (fun e : ι => v ∈ supp e), (b e) ^ 2 :=
            Finset.sum_le_sum fun v _ => hKv_sq_le v
      _ = (n : ℝ) * ∑ v : Fin (2 * n), ∑ e : ι, if v ∈ supp e then (b e) ^ 2 else 0 := by
            rw [← Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun v _ => Finset.sum_filter _ _
      _ = (n : ℝ) * ∑ e : ι, ∑ v : Fin (2 * n), if v ∈ supp e then (b e) ^ 2 else 0 := by rw [Finset.sum_comm]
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

private lemma sum_smul_mul_four_all {α ι₁ ι₂ ι₃ ι₄ : Type}
    [Fintype α] [DecidableEq α] [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄]
    (c₁ : ι₁ → ℂ) (A₁ : ι₁ → Matrix α α ℂ) (c₂ : ι₂ → ℂ) (A₂ : ι₂ → Matrix α α ℂ)
    (c₃ : ι₃ → ℂ) (A₃ : ι₃ → Matrix α α ℂ) (c₄ : ι₄ → ℂ) (A₄ : ι₄ → Matrix α α ℂ) :
    (∑ p, c₁ p • A₁ p) * (∑ q, c₂ q • A₂ q) * (∑ i, c₃ i • A₃ i) * (∑ z, c₄ z • A₄ z) =
    ∑ z, ∑ i, ∑ p, ∑ q, (c₁ p * c₂ q * c₃ i * c₄ z) • (A₁ p * A₂ q * A₃ i * A₄ z) := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; ring1

/-- **Item 24 All-State Star Uncertainty Bound (`sec_applications.tex:208–217`, `app_pool_lower.tex:44–52`):**
    Holds for **EVERY `n`-qubit mixed state `τ : MState (QubitVec n)`** — NOT restricted to the
    half-filled particle sector `HalfFilled n`! -/
theorem star_uncertainty_doubles_all_states {n : ℕ} (τ : MState (QubitVec n)) :
    ∑ s : StarDouble n, (τ.exp_val (starGFull n s)) ^ 2 ≤ (3 / 4 : ℝ) * (n : ℝ) := by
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
      ⟨quarticMajAll (maj s.p bp) (maj s.q bq) (maj s.i bi) (maj m0 b0),
        quarticMajAll_hermitian
          (fun h => hpq (hmaj_inj _ _ _ _ h).1) (fun h => hip.symm (hmaj_inj _ _ _ _ h).1)
          (fun h => h0p.symm (hmaj_inj _ _ _ _ h).1) (fun h => hiq.symm (hmaj_inj _ _ _ _ h).1)
          (fun h => h0q.symm (hmaj_inj _ _ _ _ h).1) (fun h => h0i.symm (hmaj_inj _ _ _ _ h).1)⟩
  let coeffC : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ := fun b0 bi bp bq =>
    (-Complex.I) ^ bp.val * (-Complex.I) ^ bq.val * Complex.I ^ bi.val * Complex.I ^ b0.val
  let coeffR : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ := fun b0 bi bp bq => (coeffC b0 bi bp bq).re
  have hcoeff_sum : ∀ b0 bi bp bq : Fin 2,
      coeffC b0 bi bp bq + star (coeffC b0 bi bp bq) = ((2 * coeffR b0 bi bp bq : ℝ) : ℂ) := by
    intro b0 bi bp bq; dsimp [coeffR]
    change coeffC b0 bi bp bq + starRingEnd ℂ (coeffC b0 bi bp bq) = _; rw [Complex.add_conj]
  have hcoeff_sq : ∀ b0 bi bp bq : Fin 2,
      (coeffR b0 bi bp bq) ^ 2 = if (b0.val + bi.val + bp.val + bq.val) % 2 = 0 then (1 : ℝ) else 0 := by
    intro b0 bi bp bq; fin_cases b0 <;> fin_cases bi <;> fin_cases bp <;> fin_cases bq <;> simp [coeffR, coeffC]
  have hexp_G : ∀ s : StarDouble n,
      (starGFull n s).mat =
        ∑ b0 : Fin 2, ∑ bi : Fin 2, ∑ bp : Fin 2, ∑ bq : Fin 2,
          (((1 / 8 : ℝ) * coeffR b0 bi bp bq : ℝ) : ℂ) • (quartOf s b0 bi bp bq).mat := by
    intro s
    let m0 : Fin n := ⟨0, s.zero_lt⟩
    have hAnn : ∀ m : Fin n, fermiAnn n m =
        ∑ b : Fin 2, (((1 / 2 : ℂ) * Complex.I ^ b.val)) • majoranaMat n (maj m b) := fun m => by
      rw [Fin.sum_univ_two]; unfold fermiAnn
      simp only [maj, Fin.val_zero, Fin.val_one, add_zero, pow_zero, pow_one, mul_one, smul_add, smul_smul]
    have hCre : ∀ m : Fin n, fermiCre n m =
        ∑ b : Fin 2, (((1 / 2 : ℂ) * (-Complex.I) ^ b.val)) • majoranaMat n (maj m b) := fun m => by
      rw [Fin.sum_univ_two, fermiCre_eq]
      simp only [maj, Fin.val_zero, Fin.val_one, add_zero, pow_zero, pow_one, mul_one,
        sub_eq_add_neg, smul_add, mul_neg, neg_smul, smul_neg, smul_smul]
    have hF : poolF n s.toPoolGate =
        ∑ b0 : Fin 2, ∑ bi : Fin 2, ∑ bp : Fin 2, ∑ bq : Fin 2,
          ((1 / 16 : ℂ) * coeffC b0 bi bp bq) • (quartOf s b0 bi bp bq).mat := by
      change fermiCre n s.p * fermiCre n s.q * fermiAnn n s.i * fermiAnn n m0 = _
      rw [hCre s.p, hCre s.q, hAnn s.i, hAnn m0, sum_smul_mul_four_all]
      refine Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun bi _ =>
        Finset.sum_congr rfl fun bp _ => Finset.sum_congr rfl fun bq _ => ?_
      refine congrArg (· • (quartOf s b0 bi bp bq).mat) ?_; dsimp [coeffC]; ring1
    change poolF n s.toPoolGate + (poolF n s.toPoolGate)ᴴ = _
    rw [hF, Matrix.conjTranspose_sum]
    simp_rw [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, (quartOf s _ _ _ _).H.eq]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun b0 _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun bi _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun bp _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun bq _ => ?_
    rw [← add_smul]; refine congrArg (· • (quartOf s b0 bi bp bq).mat) ?_
    have h16 : star (1 / 16 : ℂ) = (1 / 16 : ℂ) := by simp
    rw [star_mul', h16, ← mul_add, hcoeff_sum]; push_cast; ring1
  let matchBq : Fin 2 → Fin 2 → Fin 2 → Fin 2 := fun b0 bi bp =>
    if (b0.val + bi.val + bp.val) % 2 = 0 then 0 else 1
  have hmatch_even : ∀ b0 bi bp : Fin 2, (b0.val + bi.val + bp.val + (matchBq b0 bi bp).val) % 2 = 0 := by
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
        have hodd : (b0.val + bi.val + bp.val + bq.val) % 2 ≠ 0 := mt (hmatch_uniq b0 bi bp bq).mp hne
        have h0 : coeffR b0 bi bp bq = 0 := by
          have hsq0 := hcoeff_sq b0 bi bp bq; rw [ite_eq_right hodd] at hsq0; exact sq_eq_zero_iff.mp hsq0
        simp [h0]
      · simp
    rw [hlin]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 2 × Fin 2 × Fin 2))
      (fun p => (1 / 8 : ℝ) * coeffR p.1 p.2.1 p.2.2 (matchBq p.1 p.2.1 p.2.2))
      (fun p => τ.exp_val (quartOf s p.1 p.2.1 p.2.2 (matchBq p.1 p.2.1 p.2.2)))
    have hwt : ∑ p : Fin 2 × Fin 2 × Fin 2,
        ((1 / 8 : ℝ) * coeffR p.1 p.2.1 p.2.2 (matchBq p.1 p.2.1 p.2.2)) ^ 2 = 1 / 8 := by
      have hterm : ∀ p : Fin 2 × Fin 2 × Fin 2,
          ((1 / 8 : ℝ) * coeffR p.1 p.2.1 p.2.2 (matchBq p.1 p.2.1 p.2.2)) ^ 2 = 1 / 64 := fun p => by
        rw [mul_pow, hcoeff_sq, ite_eq_left (hmatch_even p.1 p.2.1 p.2.2)]; norm_num
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; norm_num
    rw [hwt] at hcs; simpa only [Fintype.sum_prod_type] using hcs
  have hfixed_b0 : ∀ b0 : Fin 2,
      ∑ s : StarDouble n, ∑ bi : Fin 2, ∑ bp : Fin 2,
        (τ.exp_val (quartOf s b0 bi bp (matchBq b0 bi bp))) ^ 2 ≤ 3 * (n : ℝ) := by
    intro b0
    by_cases hn0 : n = 0
    · subst hn0; have : IsEmpty (StarDouble 0) := ⟨fun s => Fin.elim0 s.i⟩; simp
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
        · rcases hq_cases with hq | hq <;> (have := s₁.hpq; have := s₂.hpq; rw [h, hq] at *; omega)
      have hq_eq : s₁.q = s₂.q := by
        rcases hq_cases with hq | hq
        · have := s₁.hpq; rw [hp_eq.1, hq] at *; omega
        · exact hq
      have hs_eq : s₁ = s₂ := by
        cases s₁; cases s₂; simp only at hi_eq hp_eq hq_eq
        rcases hi_eq with ⟨rfl, _⟩; rcases hp_eq with ⟨rfl, _⟩; subst hq_eq; rfl
      exact Prod.ext hs_eq (Prod.ext hi_eq.2 hp_eq.2)
    let Q : Idx → HermitianMat (QubitVec n) ℂ := fun ⟨s, bi, bp⟩ => quartOf s b0 bi bp (matchBq b0 bi bp)
    have hsq : ∀ e : Idx, (Q e).mat * (Q e).mat = 1 := by
      rintro ⟨s, bi, bp⟩
      exact quarticMajAll_sq_one
        (fun h => s.hpq.ne (congrArg Fin.val (hmaj_inj _ _ _ _ h).1))
        (fun h => s.i_lt_p.ne' (congrArg Fin.val (hmaj_inj _ _ _ _ h).1))
        (fun h => s.zero_lt_p.ne' (congrArg Fin.val (hmaj_inj _ _ _ _ h).1))
        (fun h => s.i_lt_q.ne' (congrArg Fin.val (hmaj_inj _ _ _ _ h).1))
        (fun h => s.zero_lt_q.ne' (congrArg Fin.val (hmaj_inj _ _ _ _ h).1))
        (fun h => s.hi_pos.ne' (congrArg Fin.val (hmaj_inj _ _ _ _ h).1))
    have hcomm : ∀ e₁ e₂ : Idx,
        (Q e₁).mat * (Q e₂).mat =
          ((-1 : ℂ) ^ (1 + (supp e₁ ∩ supp e₂).card)) • ((Q e₂).mat * (Q e₁).mat) := by
      rintro ⟨s₁, bi₁, bp₁⟩ ⟨s₂, bi₂, bp₂⟩
      let m0 : Fin n := ⟨0, hnpos⟩
      have hne : ∀ (s : StarDouble n) (bi bp : Fin 2),
          maj s.p bp ≠ maj s.q (matchBq b0 bi bp) ∧ maj s.p bp ≠ maj s.i bi ∧
          maj s.p bp ≠ maj m0 b0 ∧ maj s.q (matchBq b0 bi bp) ≠ maj s.i bi ∧
          maj s.q (matchBq b0 bi bp) ≠ maj m0 b0 ∧ maj s.i bi ≠ maj m0 b0 := fun s bi bp =>
        ⟨fun h => s.hpq.ne (congrArg Fin.val (hmaj_inj _ _ _ _ h).1),
         fun h => s.i_lt_p.ne' (congrArg Fin.val (hmaj_inj _ _ _ _ h).1),
         fun h => s.zero_lt_p.ne' (congrArg Fin.val (hmaj_inj _ _ _ _ h).1),
         fun h => s.i_lt_q.ne' (congrArg Fin.val (hmaj_inj _ _ _ _ h).1),
         fun h => s.zero_lt_q.ne' (congrArg Fin.val (hmaj_inj _ _ _ _ h).1),
         fun h => s.hi_pos.ne' (congrArg Fin.val (hmaj_inj _ _ _ _ h).1)⟩
      have h1 := hne s₁ bi₁ bp₁; have h2 := hne s₂ bi₂ bp₂
      have hc := quarticMajAll_comm h2.1 h2.2.1 h2.2.2.1 h2.2.2.2.1 h2.2.2.2.2.1 h2.2.2.2.2.2
        h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1 h1.2.2.2.2.2
      have hinter_eq : (({maj s₂.p bp₂, maj s₂.q (matchBq b0 bi₂ bp₂), maj s₂.i bi₂, b0_idx} : Finset (Fin (2 * n))) ∩
          {maj s₁.p bp₁, maj s₁.q (matchBq b0 bi₁ bp₁), maj s₁.i bi₁, b0_idx}).card =
          1 + (supp (s₁, bi₁, bp₁) ∩ supp (s₂, bi₂, bp₂)).card := by
        have hset1 : ({maj s₁.p bp₁, maj s₁.q (matchBq b0 bi₁ bp₁), maj s₁.i bi₁, b0_idx} : Finset (Fin (2 * n))) =
            insert b0_idx (supp (s₁, bi₁, bp₁)) := by ext x; simp [supp]; tauto
        have hset2 : ({maj s₂.p bp₂, maj s₂.q (matchBq b0 bi₂ bp₂), maj s₂.i bi₂, b0_idx} : Finset (Fin (2 * n))) =
            insert b0_idx (supp (s₂, bi₂, bp₂)) := by ext x; simp [supp]; tauto
        have hins : (insert b0_idx (supp (s₂, bi₂, bp₂))) ∩ (insert b0_idx (supp (s₁, bi₁, bp₁))) =
            insert b0_idx (supp (s₂, bi₂, bp₂) ∩ supp (s₁, bi₁, bp₁)) := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert]; tauto
        rw [hset1, hset2, hins, Finset.card_insert_of_notMem, Finset.inter_comm, add_comm]
        exact fun hmem => hb0_not (s₂, bi₂, bp₂) (Finset.mem_inter.mp hmem).1
      change quarticMajAll (maj s₁.p bp₁) (maj s₁.q (matchBq b0 bi₁ bp₁)) (maj s₁.i bi₁) (maj m0 b0) *
          quarticMajAll (maj s₂.p bp₂) (maj s₂.q (matchBq b0 bi₂ bp₂)) (maj s₂.i bi₂) (maj m0 b0) = _
      rw [hc]
      refine congrArg (· • _) ?_
      change (-1 : ℂ) ^ (({maj s₂.p bp₂, maj s₂.q (matchBq b0 bi₂ bp₂), maj s₂.i bi₂, b0_idx} : Finset (Fin (2 * n))) ∩
          {maj s₁.p bp₁, maj s₁.q (matchBq b0 bi₁ bp₁), maj s₁.i bi₁, b0_idx}).card = _
      rw [hinter_eq]
    have hbound := hastings_unit_triple_all supp hcard3 hinj Q hsq hcomm τ
    dsimp only [Idx, Q] at hbound
    rw [Fintype.sum_prod_type] at hbound; simp_rw [Fintype.sum_prod_type] at hbound
    exact hbound
  calc ∑ s : StarDouble n, (τ.exp_val (starGFull n s)) ^ 2
      ≤ ∑ s : StarDouble n, (1 / 8 : ℝ) * ∑ b0 : Fin 2, ∑ bi : Fin 2, ∑ bp : Fin 2,
          (τ.exp_val (quartOf s b0 bi bp (matchBq b0 bi bp))) ^ 2 := Finset.sum_le_sum fun s _ => hexp_val_G s
    _ = (1 / 8 : ℝ) * ∑ b0 : Fin 2, ∑ s : StarDouble n, ∑ bi : Fin 2, ∑ bp : Fin 2,
          (τ.exp_val (quartOf s b0 bi bp (matchBq b0 bi bp))) ^ 2 := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (1 / 8 : ℝ) * ∑ _b0 : Fin 2, (3 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b0 _ => hfixed_b0 b0) (by norm_num)
    _ = (3 / 4 : ℝ) * (n : ℝ) := by simp; ring1

/-- Derivative form of the all-state star uncertainty bound (`sec_applications.tex:208–217`):
    `∑_s (poolDeriv n lamH s.toPoolGate τ / lamH)^2 ≤ 3 n` for EVERY `n`-qubit state `τ`. -/
theorem star_uncertainty_poolDeriv_all_states {n : ℕ} (hn : 0 < n) {lamH : ℝ} (hlam : lamH ≠ 0)
    (τ : MState (QubitVec n)) :
    ∑ s : StarDouble n, (poolDeriv n lamH s.toPoolGate τ / lamH) ^ 2 ≤ 3 * (n : ℝ) := by
  have hterm : ∀ s : StarDouble n,
      (poolDeriv n lamH s.toPoolGate τ / lamH) ^ 2 = 4 * (τ.exp_val (starGFull n s)) ^ 2 := fun s => by
    have hmat : (poolGradOp n lamH s.toPoolGate).mat = ((2 * lamH : ℝ) : ℂ) • (starGFull n s).mat := by
      have h := poolGradOp_eq hn lamH s.toPoolGate
      simp only [StarDouble.toPoolGate, ↓reduceIte] at h
      exact h
    have hexp : poolDeriv n lamH s.toPoolGate τ = (2 * lamH) * τ.exp_val (starGFull n s) := by
      change (τ.m * (poolGradOp n lamH s.toPoolGate).mat).trace.re = _
      rw [hmat, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]; rfl
    rw [hexp, show (2 * lamH) * τ.exp_val (starGFull n s) / lamH = 2 * τ.exp_val (starGFull n s) by
      field_simp [hlam]]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  linarith [star_uncertainty_doubles_all_states τ]

/-- Specialization of `star_uncertainty_doubles_all_states` back to `HalfFilled n`. -/
theorem star_uncertainty_doubles_of_all_states {n : ℕ} (σ : MState (HalfFilled n)) :
    ∑ s : StarDouble n, (σ.exp_val (starG n s)) ^ 2 ≤ (3 / 4 : ℝ) * (n : ℝ) := by
  have h := star_uncertainty_doubles_all_states (embedHalfFilledState σ)
  simp_rw [exp_val_embedHalfFilledState] at h
  exact h

/-- **Item 24 concrete regression check outside `HalfFilled n` (`n = 4`):**
    Tests `star_uncertainty_doubles_all_states` and `star_uncertainty_poolDeriv_all_states` on
    four concrete states strictly outside `HalfFilled 4`: `|0000⟩` (`occCount = 0`),
    `|1111⟩` (`occCount = 4`), `|1000⟩` (`occCount = 1`), and the coherent cross-sector
    superposition `(|0000⟩ + |1111⟩) / √2`! -/
theorem item24_regression_outside_halffilled :
    let x0000 : QubitVec 4 := fun _ => 0
    let x1111 : QubitVec 4 := fun _ => 1
    let x1000 : QubitVec 4 := fun i => if i = 0 then 1 else 0
    let ketOf : QubitVec 4 → Ket (QubitVec 4) := fun x =>
      { vec := fun y => if y = x then 1 else 0
        normalized' := by
          rw [Finset.sum_eq_single x]
          · simp
          · intro y _ hy; simp [hy]
          · simp }
    let ketSup : Ket (QubitVec 4) :=
      { vec := fun y => if y = x0000 ∨ y = x1111 then (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) else 0
        normalized' := by
          have hne : x0000 ≠ x1111 := fun h => by
            have := congrFun h 0; exact absurd this (by decide)
          have hsum : ∑ y : QubitVec 4, ‖(if y = x0000 ∨ y = x1111 then (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) else 0)‖ ^ 2 =
              ‖(((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ)‖ ^ 2 + ‖(((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ)‖ ^ 2 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x0000)]
            have hmem : x1111 ∈ Finset.univ.erase x0000 := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
            rw [← Finset.add_sum_erase _ _ hmem]
            have h0 : ∑ y ∈ (Finset.univ.erase x0000).erase x1111,
                ‖(if y = x0000 ∨ y = x1111 then (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) else 0)‖ ^ 2 = 0 := by
              refine Finset.sum_eq_zero fun y hy => ?_
              have h1 : y ≠ x1111 := (Finset.mem_erase.mp hy).1
              have h2 : y ≠ x0000 := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
              simp [h1, h2]
            rw [h0, add_zero, ite_eq_left (Or.inl rfl), ite_eq_left (Or.inr rfl)]
          rw [hsum, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)),
            inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num }
    (occCount x0000 ≠ 4 / 2 ∧ occCount x1111 ≠ 4 / 2 ∧ occCount x1000 ≠ 4 / 2) ∧
    (∑ s : StarDouble 4, ((MState.pure (ketOf x0000)).exp_val (starGFull 4 s)) ^ 2 ≤ 3) ∧
    (∑ s : StarDouble 4, ((MState.pure (ketOf x1111)).exp_val (starGFull 4 s)) ^ 2 ≤ 3) ∧
    (∑ s : StarDouble 4, ((MState.pure (ketOf x1000)).exp_val (starGFull 4 s)) ^ 2 ≤ 3) ∧
    (∑ s : StarDouble 4, ((MState.pure ketSup).exp_val (starGFull 4 s)) ^ 2 ≤ 3) ∧
    (∑ s : StarDouble 4, (poolDeriv 4 2 s.toPoolGate (MState.pure ketSup) / 2) ^ 2 ≤ 12) := by
  intro x0000 x1111 x1000 ketOf ketSup
  refine ⟨⟨by decide, by decide, by decide⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using star_uncertainty_doubles_all_states (MState.pure (ketOf x0000))
  · simpa using star_uncertainty_doubles_all_states (MState.pure (ketOf x1111))
  · simpa using star_uncertainty_doubles_all_states (MState.pure (ketOf x1000))
  · simpa using star_uncertainty_doubles_all_states (MState.pure ketSup)
  · linarith [star_uncertainty_poolDeriv_all_states (n := 4) (by omega) (by norm_num : (2 : ℝ) ≠ 0) (MState.pure ketSup)]

/-! #### 3.2 Unified Elementary `{H, X, Z, CNOT, Toffoli, Ry(θ)}` Preparation Circuits (ZERO Macros) -/

/-- Lift an elementary `ElemRealRyGate Q₁` along any injective qubit map `f : Fin Q₁ → Fin Q₂`. -/
def liftRealRyGate {Q₁ Q₂ : ℕ} (f : Fin Q₁ → Fin Q₂) (hf : Function.Injective f) :
    ElemRealRyGate Q₁ → ElemRealRyGate Q₂
  | .real g => .real (liftRealGate f hf g)
  | .ry t θ => .ry (f t) θ

lemma evalRealRyGate_lift {Q₁ Q₂ : ℕ} (f : Fin Q₁ → Fin Q₂) (hf : Function.Injective f)
    (g : ElemRealRyGate Q₁) (s' s : Fin Q₂ → Bool) :
    evalRealRyGate (liftRealRyGate f hf g) s' s =
      if ∀ i : Fin Q₂, (∀ j : Fin Q₁, f j ≠ i) → s' i = s i then
        evalRealRyGate g (s' ∘ f) (s ∘ f)
      else 0 := by
  have houtside : ∀ (t : Fin Q₁),
      (∀ i : Fin Q₂, i ≠ f t → s' i = s i) ↔
        ((∀ i : Fin Q₂, (∀ j : Fin Q₁, f j ≠ i) → s' i = s i) ∧ ∀ j : Fin Q₁, j ≠ t → s' (f j) = s (f j)) := by
    intro t
    constructor
    · intro h; exact ⟨fun i hi => h i (hi t).symm, fun j hj => h (f j) (hf.ne hj)⟩
    · rintro ⟨hout, hin⟩ i hi
      by_cases hex : ∃ j : Fin Q₁, f j = i
      · rcases hex with ⟨j, rfl⟩
        exact hin j (fun hjt => hi (congrArg f hjt))
      · push Not at hex; exact hout i hex
  have hact_eq : ∀ (g₀ : RealGate Q₁) (hg₀ : g₀.isClassical),
      (s' = (liftRealGate f hf g₀).classicalAct s) ↔
        ((∀ i : Fin Q₂, (∀ j : Fin Q₁, f j ≠ i) → s' i = s i) ∧ s' ∘ f = g₀.classicalAct (s ∘ f)) := by
    intro g₀ hg₀
    have hstep : ((liftRealGate f hf g₀).classicalAct s) ∘ f = g₀.classicalAct (s ∘ f) := by
      funext k
      cases g₀ with
      | gateH _ => exact False.elim hg₀
      | gateZ _ => exact False.elim hg₀
      | gateX t =>
          dsimp only [Function.comp_def, liftRealGate, RealGate.classicalAct]
          by_cases h : k = t <;> simp [h, hf.ne]
      | gateCNOT c t _ =>
          dsimp only [Function.comp_def, liftRealGate, RealGate.classicalAct]
          by_cases h : k = t <;> simp [h, hf.ne]
      | gateToffoli c₁ c₂ t _ _ =>
          dsimp only [Function.comp_def, liftRealGate, RealGate.classicalAct]
          by_cases h : k = t <;> simp [h, hf.ne]
    have hpres : ∀ i : Fin Q₂, (∀ j : Fin Q₁, f j ≠ i) → (liftRealGate f hf g₀).classicalAct s i = s i := by
      intro i hi
      cases g₀ with
      | gateH _ => exact False.elim hg₀
      | gateZ _ => exact False.elim hg₀
      | gateX t => simp [liftRealGate, RealGate.classicalAct, (hi t).symm]
      | gateCNOT c t _ => simp [liftRealGate, RealGate.classicalAct, (hi t).symm]
      | gateToffoli c₁ c₂ t _ _ => simp [liftRealGate, RealGate.classicalAct, (hi t).symm]
    constructor
    · rintro rfl; exact ⟨hpres, hstep⟩
    · rintro ⟨hout, hin⟩
      funext i
      by_cases hex : ∃ j : Fin Q₁, f j = i
      · rcases hex with ⟨j, rfl⟩
        have hj := congrFun hin j; rw [← hstep] at hj; exact hj
      · push Not at hex; rw [hout i hex, hpres i hex]
  cases g with
  | ry t θ =>
      simp only [liftRealRyGate, evalRealRyGate, Matrix.of_apply, Function.comp_apply]
      by_cases hout : ∀ i : Fin Q₂, (∀ j : Fin Q₁, f j ≠ i) → s' i = s i
      · by_cases hin : ∀ j : Fin Q₁, j ≠ t → s' (f j) = s (f j)
        · rw [ite_eq_left ((houtside t).mpr ⟨hout, hin⟩), ite_eq_left hout, ite_eq_left hin]
        · have hno : ¬ ∀ i : Fin Q₂, i ≠ f t → s' i = s i := fun h => hin ((houtside t).mp h).2
          rw [ite_eq_right hno, ite_eq_left hout, ite_eq_right hin]
      · have hno : ¬ ∀ i : Fin Q₂, i ≠ f t → s' i = s i := fun h => hout ((houtside t).mp h).1
        rw [ite_eq_right hno, ite_eq_right hout]
  | real g₀ =>
      cases g₀ with
      | gateH t =>
          simp only [liftRealRyGate, liftRealGate, evalRealRyGate, evalRealGate, Matrix.of_apply, Function.comp_apply]
          by_cases hout : ∀ i : Fin Q₂, (∀ j : Fin Q₁, f j ≠ i) → s' i = s i
          · by_cases hin : ∀ j : Fin Q₁, j ≠ t → s' (f j) = s (f j)
            · rw [ite_eq_left ((houtside t).mpr ⟨hout, hin⟩), ite_eq_left hout, ite_eq_left hin]
            · have hno : ¬ ∀ i : Fin Q₂, i ≠ f t → s' i = s i := fun h => hin ((houtside t).mp h).2
              rw [ite_eq_right hno, ite_eq_left hout, ite_eq_right hin]
          · have hno : ¬ ∀ i : Fin Q₂, i ≠ f t → s' i = s i := fun h => hout ((houtside t).mp h).1
            rw [ite_eq_right hno, ite_eq_right hout]
      | gateZ t =>
          simp only [liftRealRyGate, liftRealGate, evalRealRyGate, evalRealGate, Matrix.diagonal_apply, Function.comp_apply]
          have heq : (s' = s) ↔ ((∀ i : Fin Q₂, (∀ j : Fin Q₁, f j ≠ i) → s' i = s i) ∧ s' ∘ f = s ∘ f) := by
            constructor
            · rintro rfl; exact ⟨fun _ _ => rfl, rfl⟩
            · rintro ⟨hout, hin⟩; funext i
              by_cases hex : ∃ j : Fin Q₁, f j = i
              · rcases hex with ⟨j, rfl⟩; exact congrFun hin j
              · push Not at hex; exact hout i hex
          by_cases hout : ∀ i : Fin Q₂, (∀ j : Fin Q₁, f j ≠ i) → s' i = s i
          · by_cases hin : s' ∘ f = s ∘ f
            · rw [ite_eq_left (heq.mpr ⟨hout, hin⟩), ite_eq_left hout, ite_eq_left hin]
            · have hno : s' ≠ s := fun h => hin (heq.mp h).2
              rw [ite_eq_right hno, ite_eq_left hout, ite_eq_right hin]
          · have hno : s' ≠ s := fun h => hout (heq.mp h).1
            rw [ite_eq_right hno, ite_eq_right hout]
      | gateX t =>
          simp only [liftRealRyGate, evalRealRyGate]
          rw [evalRealGate_classical _ (by simp [liftRealGate, RealGate.isClassical]),
            evalRealGate_classical _ (by simp [RealGate.isClassical])]
          simp only [Matrix.of_apply]
          by_cases hout : ∀ i : Fin Q₂, (∀ j : Fin Q₁, f j ≠ i) → s' i = s i
          · by_cases hin : s' ∘ f = (RealGate.gateX t).classicalAct (s ∘ f)
            · rw [ite_eq_left ((hact_eq (.gateX t) trivial).mpr ⟨hout, hin⟩), ite_eq_left hout, ite_eq_left hin]
            · have hno : s' ≠ (liftRealGate f hf (.gateX t)).classicalAct s := fun h =>
                hin ((hact_eq (.gateX t) trivial).mp h).2
              rw [ite_eq_right hno, ite_eq_left hout, ite_eq_right hin]
          · have hno : s' ≠ (liftRealGate f hf (.gateX t)).classicalAct s := fun h =>
              hout ((hact_eq (.gateX t) trivial).mp h).1
            rw [ite_eq_right hno, ite_eq_right hout]
      | gateCNOT c t hct =>
          simp only [liftRealRyGate, evalRealRyGate]
          rw [evalRealGate_classical _ (by simp [liftRealGate, RealGate.isClassical]),
            evalRealGate_classical _ (by simp [RealGate.isClassical])]
          simp only [Matrix.of_apply]
          by_cases hout : ∀ i : Fin Q₂, (∀ j : Fin Q₁, f j ≠ i) → s' i = s i
          · by_cases hin : s' ∘ f = (RealGate.gateCNOT c t hct).classicalAct (s ∘ f)
            · rw [ite_eq_left ((hact_eq (.gateCNOT c t hct) trivial).mpr ⟨hout, hin⟩), ite_eq_left hout, ite_eq_left hin]
            · have hno : s' ≠ (liftRealGate f hf (.gateCNOT c t hct)).classicalAct s := fun h =>
                hin ((hact_eq (.gateCNOT c t hct) trivial).mp h).2
              rw [ite_eq_right hno, ite_eq_left hout, ite_eq_right hin]
          · have hno : s' ≠ (liftRealGate f hf (.gateCNOT c t hct)).classicalAct s := fun h =>
              hout ((hact_eq (.gateCNOT c t hct) trivial).mp h).1
            rw [ite_eq_right hno, ite_eq_right hout]
      | gateToffoli c₁ c₂ t h1 h2 =>
          simp only [liftRealRyGate, evalRealRyGate]
          rw [evalRealGate_classical _ (by simp [liftRealGate, RealGate.isClassical]),
            evalRealGate_classical _ (by simp [RealGate.isClassical])]
          simp only [Matrix.of_apply]
          by_cases hout : ∀ i : Fin Q₂, (∀ j : Fin Q₁, f j ≠ i) → s' i = s i
          · by_cases hin : s' ∘ f = (RealGate.gateToffoli c₁ c₂ t h1 h2).classicalAct (s ∘ f)
            · rw [ite_eq_left ((hact_eq (.gateToffoli c₁ c₂ t h1 h2) trivial).mpr ⟨hout, hin⟩), ite_eq_left hout, ite_eq_left hin]
            · have hno : s' ≠ (liftRealGate f hf (.gateToffoli c₁ c₂ t h1 h2)).classicalAct s := fun h =>
                hin ((hact_eq (.gateToffoli c₁ c₂ t h1 h2) trivial).mp h).2
              rw [ite_eq_right hno, ite_eq_left hout, ite_eq_right hin]
          · have hno : s' ≠ (liftRealGate f hf (.gateToffoli c₁ c₂ t h1 h2)).classicalAct s := fun h =>
              hout ((hact_eq (.gateToffoli c₁ c₂ t h1 h2) trivial).mp h).1
            rw [ite_eq_right hno, ite_eq_right hout]

/-- Full-circuit unitary lifting theorem for `ElemRealRyGate`: lifting any circuit `L` along an
    injection `f : Fin Q₁ → Fin Q₂` acts as `evalRealRyCircuit L` on `range f` and exact identity
    on every qubit outside `range f`! -/
theorem evalRealRyCircuit_lift {Q₁ Q₂ : ℕ} (f : Fin Q₁ → Fin Q₂) (hf : Function.Injective f)
    (L : List (ElemRealRyGate Q₁)) (s' s : Fin Q₂ → Bool) :
    evalRealRyCircuit (L.map (liftRealRyGate f hf)) s' s =
      if ∀ i : Fin Q₂, (∀ j : Fin Q₁, f j ≠ i) → s' i = s i then
        evalRealRyCircuit L (s' ∘ f) (s ∘ f)
      else 0 := by
  classical
  induction L generalizing s' s with
  | nil =>
      simp only [List.map_nil, evalRealRyCircuit, Matrix.one_apply]
      have heq : (s' = s) ↔ ((∀ i : Fin Q₂, (∀ j : Fin Q₁, f j ≠ i) → s' i = s i) ∧ s' ∘ f = s ∘ f) := by
        constructor
        · rintro rfl; exact ⟨fun _ _ => rfl, rfl⟩
        · rintro ⟨hout, hin⟩; funext i
          by_cases hex : ∃ j : Fin Q₁, f j = i
          · rcases hex with ⟨j, rfl⟩; exact congrFun hin j
          · push Not at hex; exact hout i hex
      by_cases hout : ∀ i : Fin Q₂, (∀ j : Fin Q₁, f j ≠ i) → s' i = s i
      · by_cases hin : s' ∘ f = s ∘ f
        · rw [ite_eq_left (heq.mpr ⟨hout, hin⟩), ite_eq_left hout, ite_eq_left hin]
        · have hno : s' ≠ s := fun h => hin (heq.mp h).2
          rw [ite_eq_right hno, ite_eq_left hout, ite_eq_right hin]
      · have hno : s' ≠ s := fun h => hout (heq.mp h).1
        rw [ite_eq_right hno, ite_eq_right hout]
  | cons g gs ih =>
      rw [List.map_cons, evalRealRyCircuit, evalRealRyCircuit, Matrix.mul_apply, Matrix.mul_apply]
      simp_rw [ih, evalRealRyGate_lift f hf g]
      by_cases hout : ∀ i : Fin Q₂, (∀ j : Fin Q₁, f j ≠ i) → s' i = s i
      · rw [ite_eq_left hout]
        let splice : (Fin Q₁ → Bool) → (Fin Q₂ → Bool) := fun v i =>
          if h : ∃ j : Fin Q₁, f j = i then v (Classical.choose h) else s i
        have hsplice_in : ∀ v, splice v ∘ f = v := fun v => by
          funext j
          have hex : ∃ j' : Fin Q₁, f j' = f j := ⟨j, rfl⟩
          simp only [Function.comp_apply, splice, hex, ↓reduceDIte]
          exact congrArg v (hf (Classical.choose_spec hex))
        have hsplice_out : ∀ v i, (∀ j : Fin Q₁, f j ≠ i) → splice v i = s i := fun v i hi => by
          have hno : ¬ ∃ j : Fin Q₁, f j = i := by push Not; exact hi
          simp [splice, hno]
        have hsplice_inj : Function.Injective splice := fun v₁ v₂ h => by
          rw [← hsplice_in v₁, ← hsplice_in v₂, h]
        have hsum_img : ∑ u : Fin Q₂ → Bool,
            (if ∀ i, (∀ j, f j ≠ i) → s' i = u i then evalRealRyCircuit gs (s' ∘ f) (u ∘ f) else 0) *
            (if ∀ i, (∀ j, f j ≠ i) → u i = s i then evalRealRyGate g (u ∘ f) (s ∘ f) else 0) =
            ∑ v : Fin Q₁ → Bool, evalRealRyCircuit gs (s' ∘ f) v * evalRealRyGate g v (s ∘ f) := by
          have hfil : ∑ u : Fin Q₂ → Bool,
              (if ∀ i, (∀ j, f j ≠ i) → s' i = u i then evalRealRyCircuit gs (s' ∘ f) (u ∘ f) else 0) *
              (if ∀ i, (∀ j, f j ≠ i) → u i = s i then evalRealRyGate g (u ∘ f) (s ∘ f) else 0) =
              ∑ u ∈ Finset.univ.image splice,
                (if ∀ i, (∀ j, f j ≠ i) → s' i = u i then evalRealRyCircuit gs (s' ∘ f) (u ∘ f) else 0) *
                (if ∀ i, (∀ j, f j ≠ i) → u i = s i then evalRealRyGate g (u ∘ f) (s ∘ f) else 0) := by
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun u _ hnot => ?_
            have hno_out : ¬ ∀ i, (∀ j, f j ≠ i) → u i = s i := by
              intro hu; apply hnot; refine Finset.mem_image.mpr ⟨u ∘ f, Finset.mem_univ _, ?_⟩
              funext i
              by_cases hex : ∃ j, f j = i
              · rcases hex with ⟨j, rfl⟩; exact congrFun (hsplice_in (u ∘ f)) j
              · push Not at hex; rw [hsplice_out _ i hex, hu i hex]
            simp [hno_out]
          rw [hfil, Finset.sum_image (fun _ _ _ _ h => hsplice_inj h)]
          refine Finset.sum_congr rfl fun v _ => ?_
          have h1 : ∀ i, (∀ j, f j ≠ i) → s' i = splice v i := fun i hi =>
            (hout i hi).trans (hsplice_out v i hi).symm
          have h2 : ∀ i, (∀ j, f j ≠ i) → splice v i = s i := hsplice_out v
          rw [ite_eq_left h1, ite_eq_left h2, hsplice_in v]
        exact hsum_img
      · rw [ite_eq_right hout]
        refine Finset.sum_eq_zero fun u _ => ?_
        by_cases h1 : ∀ i, (∀ j, f j ≠ i) → s' i = u i
        · have h2 : ¬ ∀ i, (∀ j, f j ≠ i) → u i = s i := fun hu =>
            hout fun i hi => (h1 i hi).trans (hu i hi)
          simp [h2]
        · simp [h1]

/-- Number of elementary Dicke ancillas (`5 * Nat.clog 2 (n + 1) + 8 = dickeElemQubits n - n`). -/
abbrev dickeElemAncillas (n : ℕ) : ℕ := 5 * Nat.clog 2 (n + 1) + 8

/-- Combine a `List (DickeGate n)` and a `List (RealGate (n + a_work))` into ONE SINGLE
    macro-free elementary `{H, X, Z, CNOT, Toffoli, Ry(θ)}` circuit on
    `n + (dickeElemAncillas n + a_work)` qubits! -/
def combinedElemPrepCircuit {n a_work : ℕ} (dickeCirc : List (DickeGate n))
    (phaseCirc : List (RealGate (n + a_work))) :
    List (ElemRealRyGate (n + (dickeElemAncillas n + a_work))) :=
  let Q := n + (dickeElemAncillas n + a_work)
  let fDicke : Fin (dickeElemQubits n) → Fin Q :=
    fun i => ⟨i.val, by have := i.isLt; dsimp [Q, dickeElemQubits, dickeElemAncillas] at this ⊢; omega⟩
  have hfDicke : Function.Injective fDicke := fun a b h => Fin.ext (by simpa [fDicke] using congrArg Fin.val h)
  let fPhase : Fin (n + a_work) → Fin Q := fun i =>
    if hi : i.val < n then ⟨i.val, by dsimp [Q]; omega⟩
    else ⟨i.val + dickeElemAncillas n, by have := i.isLt; dsimp [Q, dickeElemAncillas] at this ⊢; omega⟩
  have hfPhase : Function.Injective fPhase := by
    intro a b h
    have hv := congrArg Fin.val h; dsimp only [fPhase] at hv
    by_cases ha : a.val < n <;> by_cases hb : b.val < n
    · simp only [ha, hb, ↓reduceDIte] at hv; exact Fin.ext hv
    · simp only [ha, hb, ↓reduceDIte, dickeElemAncillas] at hv; omega
    · simp only [ha, hb, ↓reduceDIte, dickeElemAncillas] at hv; omega
    · simp only [ha, hb, ↓reduceDIte, dickeElemAncillas] at hv; exact Fin.ext (by omega)
  (compileDickeCircuit n dickeCirc).map (liftRealRyGate fDicke hfDicke) ++
    (phaseCirc.map ElemRealRyGate.real).map (liftRealRyGate fPhase hfPhase)

lemma combinedElemPrepCircuit_length_le {n a_work : ℕ} (dickeCirc : List (DickeGate n))
    (phaseCirc : List (RealGate (n + a_work))) :
    (combinedElemPrepCircuit dickeCirc phaseCirc).length ≤
      dickeCirc.length * (233 * Nat.clog 2 (n + 1) + 140) + phaseCirc.length := by
  unfold combinedElemPrepCircuit
  simp only [List.length_append, List.length_map]
  exact Nat.add_le_add_right (compileDickeCircuit_length_le n dickeCirc) _

/-- **Exact end-to-end state preparation theorem for `combinedElemPrepCircuit` (ZERO macros):**
    Executing `combinedElemPrepCircuit dickeCirc phaseCirc` directly from `|0^{n + a_tot}⟩`
    prepares `∑_{x : HalfFilled n} ψ_x |x, 0^{a_tot}⟩` with ALL `a_tot` ancillas cleanly reset
    to `|0⟩`! -/
theorem evalRealRyCircuit_combinedElemPrep {n a_work : ℕ} (ψ : Ket (HalfFilled n))
    (dickeCirc : List (DickeGate n)) (phaseCirc : List (RealGate (n + a_work)))
    (hdicke : evalDickeCircuit dickeCirc *ᵥ basisZeroState n =
      fun ⟨x, r⟩ =>
        if occCount x = n / 2 ∧ r = 0 then
          (((Real.sqrt (Fintype.card (HalfFilled n) : ℝ))⁻¹ : ℝ) : ℂ)
        else 0)
    (hphase : ∀ x : HalfFilled n, ∀ s' : Fin (n + a_work) → Bool,
      evalRealCircuit phaseCirc s' (embedQubitClean a_work x.1) =
        if s' = embedQubitClean a_work x.1 then
          ((Real.sqrt (Fintype.card (HalfFilled n) : ℝ) : ℝ) : ℂ) * ψ.vec x
        else 0)
    (s' : Fin (n + (dickeElemAncillas n + a_work)) → Bool) :
    evalRealRyCircuit (combinedElemPrepCircuit dickeCirc phaseCirc) s' (fun _ => false) =
      ∑ x : HalfFilled n,
        if s' = embedQubitClean (dickeElemAncillas n + a_work) x.1 then ψ.vec x else 0 := by
  let a_tot := dickeElemAncillas n + a_work
  let Q := n + a_tot
  let fDicke : Fin (dickeElemQubits n) → Fin Q :=
    fun i => ⟨i.val, by have := i.isLt; dsimp [Q, a_tot, dickeElemQubits, dickeElemAncillas] at this ⊢; omega⟩
  have hfDicke : Function.Injective fDicke := fun a b h => Fin.ext (by simpa [fDicke] using congrArg Fin.val h)
  let fPhase : Fin (n + a_work) → Fin Q := fun i =>
    if hi : i.val < n then ⟨i.val, by dsimp [Q]; omega⟩
    else ⟨i.val + dickeElemAncillas n, by have := i.isLt; dsimp [Q, a_tot, dickeElemAncillas] at this ⊢; omega⟩
  have hfPhase : Function.Injective fPhase := by
    intro a b h
    have hv := congrArg Fin.val h; dsimp only [fPhase] at hv
    by_cases ha : a.val < n <;> by_cases hb : b.val < n
    · simp only [ha, hb, ↓reduceDIte] at hv; exact Fin.ext hv
    · simp only [ha, hb, ↓reduceDIte, dickeElemAncillas] at hv; omega
    · simp only [ha, hb, ↓reduceDIte, dickeElemAncillas] at hv; omega
    · simp only [ha, hb, ↓reduceDIte, dickeElemAncillas] at hv; exact Fin.ext (by omega)
  have hD_pos : (0 : ℝ) < (Fintype.card (HalfFilled n) : ℝ) := Nat.cast_pos.mpr (card_halfFilled_pos n)
  have hsqrt_ne : Real.sqrt (Fintype.card (HalfFilled n) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hD_pos).ne'
  -- Step 1: Evaluate the Dicke stage on `|0^Q⟩`:
  have hzero_dicke : ((fun _ : Fin Q => false) ∘ fDicke) = embedDickeState n (fun _ => 0) (0 : Fin (n + 1)).val := by
    funext i; simp only [Function.comp_apply, embedDickeState]
    split_ifs <;> simp [qubitEquivBool_zero]
  have hdicke_col : ∀ (x : QubitVec n) (r : Fin (n + 1)),
      evalDickeCircuit dickeCirc (x, r) (fun _ => 0, 0) =
        if occCount x = n / 2 ∧ r = 0 then (((Real.sqrt (Fintype.card (HalfFilled n) : ℝ))⁻¹ : ℝ) : ℂ) else 0 := by
    intro x r
    have h := congrFun hdicke (x, r)
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type] at h
    rw [Finset.sum_eq_single (fun _ : Fin n => (0 : Qubit))] at h
    · rw [Finset.sum_eq_single (0 : Fin (n + 1))] at h
      · simpa [basisZeroState] using h
      · intro r' _ hr'; simp [basisZeroState, hr']
      · simp
    · intro y _ hy; refine Finset.sum_eq_zero fun r' _ => by simp [basisZeroState, hy]
    · simp
  have hstage1 : ∀ u : Fin Q → Bool,
      evalRealRyCircuit ((compileDickeCircuit n dickeCirc).map (liftRealRyGate fDicke hfDicke)) u (fun _ => false) =
        ∑ x : HalfFilled n,
          if u = embedQubitClean a_tot x.1 then
            (((Real.sqrt (Fintype.card (HalfFilled n) : ℝ))⁻¹ : ℝ) : ℂ)
          else 0 := by
    intro u
    rw [evalRealRyCircuit_lift fDicke hfDicke, hzero_dicke,
      (evalRealRyCircuit_compileDickeCircuit n dickeCirc).1]
    simp_rw [hdicke_col]
    have hmatch : ∀ (x : QubitVec n),
        (u ∘ fDicke = embedDickeState n x 0 ∧ ∀ i : Fin Q, (∀ j : Fin (dickeElemQubits n), fDicke j ≠ i) → u i = false) ↔
        u = embedQubitClean a_tot x := fun x => by
      constructor
      · rintro ⟨hin, hout⟩; funext i
        by_cases hi : i.val < dickeElemQubits n
        · have hj := congrFun hin ⟨i.val, hi⟩
          have hfi : fDicke ⟨i.val, hi⟩ = i := Fin.ext rfl
          rw [Function.comp_apply, hfi] at hj; rw [hj]
          unfold embedDickeState embedQubitClean
          by_cases h1 : i.val < n
          · simp [h1]
          · simp only [h1, ↓reduceDIte]; split_ifs <;> simp
        · rw [hout i (fun j h => hi (by have := congrArg Fin.val h; dsimp [fDicke] at this; rw [← this]; exact j.isLt))]
          have h1 : ¬ (i.val < n) := by dsimp [dickeElemQubits] at hi; omega
          simp [embedQubitClean, h1]
      · rintro rfl; refine ⟨funext fun j => ?_, fun i hi => ?_⟩
        · simp only [Function.comp_apply, fDicke, embedQubitClean, embedDickeState]
          by_cases h1 : j.val < n
          · simp [h1]
          · simp only [h1, ↓reduceDIte]; split_ifs <;> simp
        · have h1 : ¬ (i.val < n) := fun hlt =>
            hi ⟨i.val, by dsimp [dickeElemQubits]; omega⟩ (Fin.ext rfl)
          simp [embedQubitClean, h1]
    by_cases hout : ∀ i : Fin Q, (∀ j : Fin (dickeElemQubits n), fDicke j ≠ i) → u i = false
    · rw [ite_eq_left hout]
      -- Collapse `r' = 0` and restrict `y` to `occCount y = n / 2`!
      have hcoll : ∀ y : QubitVec n,
          (∑ r' : Fin (n + 1), if u ∘ fDicke = embedDickeState n y r'.val then
            (if occCount y = n / 2 ∧ r' = 0 then (((Real.sqrt (Fintype.card (HalfFilled n) : ℝ))⁻¹ : ℝ) : ℂ) else 0) else 0) =
          if occCount y = n / 2 ∧ u = embedQubitClean a_tot y then
            (((Real.sqrt (Fintype.card (HalfFilled n) : ℝ))⁻¹ : ℝ) : ℂ) else 0 := fun y => by
        rw [Finset.sum_eq_single (0 : Fin (n + 1))]
        · simp only [Fin.val_zero, and_true]
          have hiff : (u ∘ fDicke = embedDickeState n y 0) ↔ (u = embedQubitClean a_tot y) :=
            ⟨fun h => (hmatch y).mp ⟨h, hout⟩, fun h => ((hmatch y).mpr h).1⟩
          by_cases ho : occCount y = n / 2
          · by_cases hu : u = embedQubitClean a_tot y
            · rw [ite_eq_left (hiff.mpr hu), ite_eq_left ho, ite_eq_left ⟨ho, hu⟩]
            · rw [ite_eq_right (mt hiff.mp hu), ite_eq_right (fun h => hu h.2)]
          · by_cases hu : u = embedQubitClean a_tot y
            · rw [ite_eq_left (hiff.mpr hu), ite_eq_right ho, ite_eq_right (fun h => ho h.1)]
            · rw [ite_eq_right (mt hiff.mp hu), ite_eq_right (fun h => hu h.2)]
        · intro r' _ hr'; simp [hr']
        · simp
      simp_rw [hcoll]
      symm
      change (∑ x : {y : QubitVec n // occCount y = n / 2},
        if u = embedQubitClean a_tot x.1 then
          (((Real.sqrt (Fintype.card (HalfFilled n) : ℝ))⁻¹ : ℝ) : ℂ) else 0) = _
      rw [← Finset.sum_subtype (Finset.univ.filter fun y : QubitVec n => occCount y = n / 2)
        (by intro y; simp) (fun y => if u = embedQubitClean a_tot y then
          (((Real.sqrt (Fintype.card (HalfFilled n) : ℝ))⁻¹ : ℝ) : ℂ) else 0), Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases ho : occCount y = n / 2 <;> simp [ho]
    · rw [ite_eq_right hout]
      symm; refine Finset.sum_eq_zero fun x _ => ?_
      have hne : u ≠ embedQubitClean a_tot x.1 := fun h => hout ((hmatch x.1).mpr h).2
      simp [hne]
  -- Step 2: Compose with the lifted phase stage!
  unfold combinedElemPrepCircuit
  rw [evalRealRyCircuit_append, Matrix.mul_apply]
  change ∑ u : Fin Q → Bool,
    evalRealRyCircuit ((phaseCirc.map ElemRealRyGate.real).map (liftRealRyGate fPhase hfPhase)) s' u *
    evalRealRyCircuit ((compileDickeCircuit n dickeCirc).map (liftRealRyGate fDicke hfDicke)) u (fun _ => false) = _
  simp_rw [hstage1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (embedQubitClean a_tot x.1)]
  · simp only [↓reduceIte]
    rw [evalRealRyCircuit_lift fPhase hfPhase, evalRealRyCircuit_map_real]
    have hcomp : embedQubitClean a_tot x.1 ∘ fPhase = embedQubitClean a_work x.1 := by
      funext i; simp only [Function.comp_apply, fPhase, embedQubitClean]
      by_cases hi : i.val < n
      · simp [hi]
      · simp only [hi, ↓reduceDIte]
        have hge : ¬ (i.val + dickeElemAncillas n < n) := by omega
        simp [hge]
    rw [hcomp, hphase x (s' ∘ fPhase)]
    have hiff_s' : ((∀ i : Fin Q, (∀ j : Fin (n + a_work), fPhase j ≠ i) → s' i = embedQubitClean a_tot x.1 i) ∧
        s' ∘ fPhase = embedQubitClean a_work x.1) ↔ s' = embedQubitClean a_tot x.1 := by
      constructor
      · rintro ⟨hout, hin⟩; funext i
        by_cases h1 : i.val < n
        · have hj := congrFun hin ⟨i.val, by omega⟩
          simp only [Function.comp_apply, fPhase, h1, ↓reduceDIte, embedQubitClean] at hj ⊢; exact hj
        · by_cases h2 : i.val < n + dickeElemAncillas n
          · exact hout i fun j h => by
              have hv := congrArg Fin.val h; dsimp only [fPhase] at hv
              split_ifs at hv <;> (dsimp at hv; omega)
          · have hj := congrFun hin ⟨i.val - dickeElemAncillas n, by have := i.isLt; omega⟩
            have hnotn : ¬ (i.val - dickeElemAncillas n < n) := by omega
            have hfi : fPhase ⟨i.val - dickeElemAncillas n, by have := i.isLt; omega⟩ = i := by
              apply Fin.ext; simp only [fPhase, hnotn, ↓reduceDIte]; omega
            rw [Function.comp_apply, hfi] at hj
            rw [hj]; simp [embedQubitClean, h1, hnotn]
      · rintro rfl; exact ⟨fun _ _ => rfl, hcomp⟩
    by_cases hs' : s' = embedQubitClean a_tot x.1
    · have hp := hiff_s'.mpr hs'
      rw [ite_eq_left hp.1, ite_eq_left hp.2, ite_eq_left hs']
      rw [mul_comm, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hsqrt_ne, Complex.ofReal_one, one_mul]
    · rw [ite_eq_right hs']
      by_cases h1 : ∀ i : Fin Q, (∀ j : Fin (n + a_work), fPhase j ≠ i) → s' i = embedQubitClean a_tot x.1 i
      · have h2 : s' ∘ fPhase ≠ embedQubitClean a_work x.1 := fun h => hs' (hiff_s'.mp ⟨h1, h⟩)
        rw [ite_eq_left h1, ite_eq_right h2, zero_mul]
      · rw [ite_eq_right h1, zero_mul]
  · intro u _ hu; simp [hu]
  · simp

/-- **Macro-free elementary uniform half-filled real pure-state family (`ElemShortCircuitUniformHF`):**
    EVERY state `ψ ∈ ElemShortCircuitUniformHF n G_max` is prepared directly from `|0^{n + a_tot}⟩`
    by ONE single elementary `{H, X, Z, CNOT, Toffoli, Ry(θ)}` circuit `prepCirc` with `a_tot ≤ G_max`
    clean ancillas and `prepCirc.length ≤ G_max` unit-cost elementary gates (ZERO `DickeGate` macros!). -/
def ElemShortCircuitUniformHF (n G_max : ℕ) : Set (Ket (HalfFilled n)) :=
  {ψ : Ket (HalfFilled n) |
    IsRealKet ψ ∧
    (∀ x : HalfFilled n, ‖ψ.vec x‖ ^ 2 = (Fintype.card (HalfFilled n) : ℝ)⁻¹) ∧
    ∃ (a_tot : ℕ) (prepCirc : List (ElemRealRyGate (n + a_tot))),
      a_tot ≤ G_max ∧
      prepCirc.length ≤ G_max ∧
      ∀ s' : Fin (n + a_tot) → Bool,
        evalRealRyCircuit prepCirc s' (fun _ => false) =
          ∑ x : HalfFilled n, if s' = embedQubitClean a_tot x.1 then ψ.vec x else 0}

/-- Every state in `ShortCircuitUniformHF n G` compiles into `ElemShortCircuitUniformHF n (375 * G + 5 * n + 13)`
    with ZERO `DickeGate` macros! -/
theorem shortCircuitUniformHF_subset_elem {n G : ℕ} (hn : 1 ≤ n) :
    ShortCircuitUniformHF n G ⊆ ElemShortCircuitUniformHF n (375 * G + 5 * n + 13) := by
  intro ψ ⟨hreal, hunif, dickeCirc, a_work, phaseCirc, hanc, hgate, hdicke, hphase⟩
  refine ⟨hreal, hunif, dickeElemAncillas n + a_work, combinedElemPrepCircuit dickeCirc phaseCirc, ?_, ?_,
    evalRealRyCircuit_combinedElemPrep ψ dickeCirc phaseCirc hdicke hphase⟩
  · have hclog : Nat.clog 2 (n + 1) ≤ n + 1 :=
      (Nat.clog_le_iff_le_pow (by omega)).mpr (Nat.lt_two_pow_self.le)
    dsimp only [dickeElemAncillas]; omega
  · have hlen := combinedElemPrepCircuit_length_le dickeCirc phaseCirc
    have hcost_eq : totalDickeCost dickeCirc = dickeCirc.length * (n + 1) := by
      have haux : ∀ l : List (DickeGate n), totalDickeCost l = l.length * (n + 1) := fun l => by
        induction l with
        | nil => simp [totalDickeCost]
        | cons g gs ih =>
            have hg : g.cost = n + 1 := by cases g <;> rfl
            rw [totalDickeCost, List.map_cons, List.sum_cons, hg]
            change n + 1 + totalDickeCost gs = (g :: gs).length * (n + 1)
            rw [ih, List.length_cons]; ring
      exact haux dickeCirc
    have hclog : Nat.clog 2 (n + 1) ≤ n + 1 :=
      (Nat.clog_le_iff_le_pow (by omega)).mpr (Nat.lt_two_pow_self.le)
    have hfac : 233 * Nat.clog 2 (n + 1) + 140 ≤ 375 * (n + 1) := by omega
    have h1 : dickeCirc.length * (233 * Nat.clog 2 (n + 1) + 140) ≤ 375 * totalDickeCost dickeCirc := by
      rw [hcost_eq]
      calc dickeCirc.length * (233 * Nat.clog 2 (n + 1) + 140)
          ≤ dickeCirc.length * (375 * (n + 1)) := Nat.mul_le_mul_left _ hfac
        _ = 375 * (dickeCirc.length * (n + 1)) := by ring
    omega

/-- Explicit unused-counter-encoding identity guarantee for the compiled elementary Dicke stage:
    `compileDickeCircuit n (dickePrepCircuit n)` acts as the EXACT IDENTITY on every unused binary
    counter encoding `n + 1 ≤ r < 2 ^ Nat.clog 2 (n + 1)` and has `O(n^2 log n)` elementary gates. -/
theorem dickePrepCircuit_elementary_unused_id (n : ℕ) :
    (compileDickeCircuit n (dickePrepCircuit n)).length ≤
      (n * (n / 2 + 1) + 1) * (233 * Nat.clog 2 (n + 1) + 140) ∧
    (∀ (x : QubitVec n) (r : ℕ), n + 1 ≤ r → r < 2 ^ Nat.clog 2 (n + 1) →
      ∀ s' : Fin (dickeElemQubits n) → Bool,
        evalRealRyCircuit (compileDickeCircuit n (dickePrepCircuit n)) s' (embedDickeState n x r) =
          if s' = embedDickeState n x r then 1 else 0) :=
  ⟨(compileDickeCircuit_length_le n (dickePrepCircuit n)).trans
      (Nat.mul_le_mul_right _ (dickePrepCircuit_length_le n)),
   (evalRealRyCircuit_compileDickeCircuit n (dickePrepCircuit n)).2⟩

/-- **Item 24 Master Lower-Bound Theorem (`pool_short_prep_circuits_elementary`):**
    ALL six lower bounds of Proposition K.2 / Table 3 / `eq:block-converse` persist on the
    macro-free elementary circuit family `ElemShortCircuitUniformHF n (C_circ * n ^ K_circ)`
    (single `{H, X, Z, CNOT, Toffoli, Ry(θ)}` circuit directly from `|0^{n + a_tot}⟩`, clean
    ancillas, polynomial gate count & ancilla count)! -/
theorem pool_short_prep_circuits_elementary (C_poly : ℝ) (hC : 0 ≤ C_poly) :
    ∃ (n₀ C_circ K_circ : ℕ) (c_pool : ℝ), 0 < c_pool ∧
      ∀ {n B : ℕ}, n₀ ≤ n → Even n → 1 ≤ B →
        ∀ {lamH ε δ N : ℝ},
          0 < lamH → 0 < ε → 192 ≤ lamH / ε → 0 < δ → δ ≤ 1 / 3 →
          lamH / ε ≤ (n : ℝ) ^ C_poly → δ⁻¹ ≤ (n : ℝ) ^ C_poly → 0 ≤ N →
          let L := lamH / ε
          let s := min (n : ℝ) L
          let ElemFam := ElemShortCircuitUniformHF n (C_circ * n ^ K_circ)
          (∀ P : AdaptiveBatchProtocol (QubitVec n) (PoolGate n → ℝ) B,
            IsPoolListMagProtocol n B lamH ε δ N ElemFam P →
            c_pool * L ^ 2 * Real.log ((n : ℝ) / δ) ≤ N ∧
            (B = 1 → c_pool * (n : ℝ) ^ 2 * L ^ 2 * Real.log (s / δ) ≤ N) ∧
            c_pool * (L ^ 2 * Real.log ((n : ℝ) / δ) + s ^ 2 * L ^ 2 * Real.log ((n : ℝ) / δ) / (B : ℝ)) ≤ N) ∧
          (∀ P : AdaptiveBatchProtocol (QubitVec n) (PoolGate n) B,
            IsPoolGapSelectProtocol n B lamH ε δ N ElemFam P →
            c_pool * L ^ 2 * Real.log ((n : ℝ) / δ) ≤ N ∧
            (B = 1 → c_pool * (n : ℝ) ^ 2 * L ^ 2 * Real.log (1 / δ) ≤ N) ∧
            c_pool * (L ^ 2 * Real.log ((n : ℝ) / δ) + s ^ 2 * L ^ 2 * Real.log ((n : ℝ) / (s * δ)) / (B : ℝ)) ≤ N) := by
  obtain ⟨n₀, C_circ, K_circ, c_pool, hc_pos, hmain⟩ := pool_short_prep_circuits C_poly hC
  refine ⟨max n₀ 2, 375 * C_circ + 18, max K_circ 1, c_pool, hc_pos, ?_⟩
  intro n B hn heven hB1 lamH ε δ N hlam hε hL hδ0 hδ1 hL_poly hδ_poly hN_nn
  have hn₀ : n₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hsub : ShortCircuitUniformHF n (C_circ * n ^ K_circ) ⊆
      ElemShortCircuitUniformHF n ((375 * C_circ + 18) * n ^ max K_circ 1) := by
    intro ψ hψ
    have h1 := shortCircuitUniformHF_subset_elem (by omega : 1 ≤ n) hψ
    rcases h1 with ⟨hreal, hunif, a_tot, prep, ha, hlen, hev⟩
    have hpow1 : n ^ K_circ ≤ n ^ max K_circ 1 := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have hpow2 : n ≤ n ^ max K_circ 1 := by
      calc n = n ^ 1 := (pow_one n).symm
        _ ≤ n ^ max K_circ 1 := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have hbud : 375 * (C_circ * n ^ K_circ) + 5 * n + 13 ≤ (375 * C_circ + 18) * n ^ max K_circ 1 := by
      have h1' : 375 * (C_circ * n ^ K_circ) ≤ 375 * C_circ * n ^ max K_circ 1 := by
        calc 375 * (C_circ * n ^ K_circ) = (375 * C_circ) * n ^ K_circ := by ring
          _ ≤ (375 * C_circ) * n ^ max K_circ 1 := Nat.mul_le_mul_left _ hpow1
      nlinarith
    exact ⟨hreal, hunif, a_tot, prep, ha.trans hbud, hlen.trans hbud, hev⟩
  have hbase := hmain hn₀ heven hB1 hlam hε hL hδ0 hδ1 hL_poly hδ_poly hN_nn
  exact ⟨fun P hP => hbase.1 P (fun ψ hψ => hP ψ (hsub hψ)),
    fun P hP => hbase.2 P (fun ψ hψ => hP ψ (hsub hψ))⟩

/-! #### 3.3 Alternative Finite-Gate-Set Rejection-Sampling Dicke Preparation (`app_pool_lower.tex:328–335`) -/

/-- Exact `m`-qubit Hadamard layer `H^{⊗ m}` in `RealGate m` (`m` gates, finite gate set). -/
def hadamardLayer (m : ℕ) : List (RealGate m) :=
  (List.finRange m).map RealGate.gateH

lemma hadamardLayer_length (m : ℕ) : (hadamardLayer m).length = m := by
  simp [hadamardLayer]

/-- Applying `hadamardLayer m` to `|0^m⟩` produces the exact uniform superposition
    `2^{-m/2} ∑_{s : Fin m → Bool} |s⟩`! -/
theorem evalRealCircuit_hadamardLayer (m : ℕ) (s : Fin m → Bool) :
    evalRealCircuit (hadamardLayer m) s (fun _ => false) =
      (((Real.sqrt 2 : ℝ)⁻¹ ^ m : ℝ) : ℂ) := by
  have hprefix : ∀ (k : ℕ) (hk : k ≤ m) (s : Fin m → Bool),
      evalRealCircuit (((List.finRange k).map fun i =>
          RealGate.gateH (⟨i.val, lt_of_lt_of_le i.isLt hk⟩ : Fin m))) s (fun _ => false) =
        if ∀ i : Fin m, k ≤ i.val → s i = false then (((Real.sqrt 2 : ℝ)⁻¹ ^ k : ℝ) : ℂ) else 0 := by
    intro k
    induction k with
    | zero =>
        intro hk s
        simp only [List.finRange_zero, List.map_nil, evalRealCircuit, Matrix.one_apply, pow_zero,
          Complex.ofReal_one]
        have hiff : (s = fun _ => false) ↔ (∀ i : Fin m, 0 ≤ i.val → s i = false) :=
          ⟨fun h i _ => congrFun h i, fun h => funext fun i => h i (Nat.zero_le _)⟩
        by_cases h : s = fun _ => false
        · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
        · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
    | succ k ih =>
        intro hk s
        have hlist : ((List.finRange (k + 1)).map fun i =>
              RealGate.gateH (⟨i.val, lt_of_lt_of_le i.isLt hk⟩ : Fin m)) =
            ((List.finRange k).map fun i =>
              RealGate.gateH (⟨i.val, lt_of_lt_of_le i.isLt (by omega)⟩ : Fin m)) ++
              [RealGate.gateH ⟨k, hk⟩] := by
          rw [List.finRange_succ_last, List.map_append, List.map_map, List.map_singleton]; rfl
        rw [hlist, evalRealCircuit_append]
        simp only [evalRealCircuit, Matrix.one_mul]
        rw [Matrix.mul_apply]
        simp_rw [ih (by omega)]
        let qk : Fin m := ⟨k, hk⟩
        let s0 : Fin m → Bool := Function.update s qk false
        rw [Finset.sum_eq_single s0]
        · have hall_s0 : ∀ i : Fin m, i ≠ qk → s i = s0 i := fun i hi => by simp [s0, hi]
          have hs0_k : s0 qk = false := by simp [s0]
          rw [evalRealGate, Matrix.of_apply, ite_eq_left hall_s0, hs0_k]
          have hcond : (∀ i : Fin m, k ≤ i.val → s0 i = false) ↔ (∀ i : Fin m, k + 1 ≤ i.val → s i = false) := by
            constructor
            · intro h i hi
              have hne : i ≠ qk := fun hc => by subst hc; dsimp [qk] at hi; omega
              simpa [s0, hne] using h i (by omega)
            · intro h i hi
              by_cases hik : i = qk
              · subst hik; exact hs0_k
              · have hgt : k + 1 ≤ i.val := by
                  have hne : i.val ≠ k := fun hc => hik (Fin.ext hc); omega
                simpa [s0, hik] using h i hgt
          by_cases hc : ∀ i : Fin m, k + 1 ≤ i.val → s i = false
          · rw [ite_eq_left (hcond.mpr hc), ite_eq_left hc]
            cases s qk <;> (simp only [bitPairSign, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; push_cast; ring)
          · rw [ite_eq_right (mt hcond.mp hc), ite_eq_right hc, mul_zero]
        · intro u _ hu
          by_cases h1 : ∀ i : Fin m, k ≤ i.val → u i = false
          · have h2 : ¬ ∀ i : Fin m, i ≠ qk → s i = u i := fun hall => by
              apply hu; funext i
              by_cases hik : i = qk
              · subst hik; simp [s0, h1 qk le_rfl]
              · simp [s0, hik, hall i hik]
            rw [evalRealGate, Matrix.of_apply, ite_eq_right h2, zero_mul]
          · rw [ite_eq_right h1, mul_zero]
        · simp
  have h := hprefix m le_rfl s
  have hmap : ((List.finRange m).map fun i => RealGate.gateH (⟨i.val, i.isLt⟩ : Fin m)) = hadamardLayer m := by
    rfl
  rw [hmap] at h
  rw [h, ite_eq_left (fun i hi => absurd hi (not_le_of_gt i.isLt))]

/-- **Alternative finite-gate-set rejection-sampling Dicke preparation (`app_pool_lower.tex:328–335`):**
    With `D := Nat.choose n (n / 2)` and `m := Nat.clog 2 D` Hadamards:
    1. `H^{⊗ m} |0^m⟩` has uniform Born probability `2^{-m}` on every `s : Fin m → Bool`.
    2. Measuring whether `readReg 0 m le_rfl s < D` accepts with exact probability
       `p_acc = (D : ℝ) / (2 ^ m : ℝ)` satisfying **`1 / 2 < p_acc ≤ 1`**.
    3. Conditioned on acceptance, the outcome index is uniform on `Fin D`, which bijects with
       `HalfFilled n` (`Nonempty (Fin D ≃ HalfFilled n)`).
    4. The exact geometric expected number of trials until acceptance is
       `∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * (1 - p_acc) ^ k * p_acc = p_acc⁻¹ < 2`! -/
theorem dicke_rejection_sampling_spec (n : ℕ) :
    let D := Nat.choose n (n / 2)
    let m := Nat.clog 2 D
    let p_acc : ℝ := (D : ℝ) / ((2 : ℝ) ^ m)
    (hadamardLayer m).length = m ∧
    (∀ s : Fin m → Bool, ‖evalRealCircuit (hadamardLayer m) s (fun _ => false)‖ ^ 2 = ((2 : ℝ) ^ m)⁻¹) ∧
    ((Finset.univ.filter (fun s : Fin m → Bool => readReg 0 m (by omega) s < D)).card : ℝ) * ((2 : ℝ) ^ m)⁻¹ = p_acc ∧
    (1 / 2 : ℝ) < p_acc ∧ p_acc ≤ 1 ∧
    Nonempty (Fin D ≃ HalfFilled n) ∧
    HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * (1 - p_acc) ^ k * p_acc) p_acc⁻¹ ∧
    p_acc⁻¹ < 2 := by
  intro D m p_acc
  have hD_pos : 0 < D := Nat.choose_pos (Nat.div_le_self n 2)
  have hD_le : D ≤ 2 ^ m := Nat.le_pow_clog (by omega) D
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hp_le1 : p_acc ≤ 1 := (div_le_one h2m_pos).mpr (by exact_mod_cast hD_le)
  have hp_gt_half : (1 / 2 : ℝ) < p_acc := by
    by_cases hD1 : D = 1
    · have hm0 : m = 0 := by dsimp [m]; rw [hD1]; decide
      dsimp only [p_acc]; rw [hD1, hm0]; norm_num
    · have hm_pos : 0 < m := Nat.clog_pos (by omega) (by omega)
      have hlt : 2 ^ (m - 1) < D := by
        have h := Nat.pow_pred_clog_lt_self (by omega : 1 < 2) (by omega : 1 < D)
        simpa [m] using h
      have h2 : 2 ^ m < 2 * D := by
        calc 2 ^ m = 2 ^ ((m - 1) + 1) := by rw [Nat.sub_add_cancel hm_pos]
          _ = 2 * 2 ^ (m - 1) := by rw [pow_succ']
          _ < 2 * D := by omega
      have h2R : (2 : ℝ) ^ m < 2 * (D : ℝ) := by exact_mod_cast h2
      dsimp only [p_acc]; rw [div_lt_div_iff₀ (by norm_num) h2m_pos]; linarith
  have hcard_acc : (Finset.univ.filter (fun s : Fin m → Bool => readReg (Q := m) 0 m (by omega) s < D)).card = D := by
    trans (Finset.univ : Finset (Fin D)).card
    · refine Finset.card_bij (fun (s : Fin m → Bool) hs => (⟨readReg (Q := m) 0 m (by omega) s, (Finset.mem_filter.mp hs).2⟩ : Fin D)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro s₁ _ s₂ _ heq
        have hv : readReg (Q := m) 0 m (by omega) s₁ = readReg (Q := m) 0 m (by omega) s₂ := congrArg Fin.val heq
        have hb := (readReg_eq_iff_bits (Q := m) 0 m (by omega) s₁ (readReg_lt 0 m (by omega) s₂)).mp hv
        funext r; simpa using (hb r).trans (readReg_testBit (Q := m) 0 m (by omega) s₂ r)
      · intro idx _
        refine ⟨fun r => idx.val.testBit r.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · have hval := (readReg_eq_iff_bits (Q := m) 0 m (by omega) (fun r => idx.val.testBit r.val)
            (lt_of_lt_of_le idx.isLt hD_le)).mpr (fun r => by simp)
          rw [hval]; exact idx.isLt
        · apply Fin.ext; dsimp only
          exact (readReg_eq_iff_bits (Q := m) 0 m (by omega) (fun r => idx.val.testBit r.val)
            (lt_of_lt_of_le idx.isLt hD_le)).mpr (fun r => by simp)
    · simp
  have hborn : ∀ s : Fin m → Bool,
      ‖evalRealCircuit (hadamardLayer m) s (fun _ => false)‖ ^ 2 = ((2 : ℝ) ^ m)⁻¹ := fun s => by
    rw [evalRealCircuit_hadamardLayer, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)) m),
      ← pow_mul, mul_comm m 2, pow_mul, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), inv_pow]
  have hbij : Nonempty (Fin D ≃ HalfFilled n) :=
    ⟨(Fintype.equivFinOfCardEq (card_halfFilled n)).symm⟩
  -- Exact geometric sum `∑ (k + 1) * r^k * (1 - r) = (1 - r)⁻¹` for `r = 1 - p_acc ∈ [0, 1/2)`:
  let r : ℝ := 1 - p_acc
  have hr0 : 0 ≤ r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hnorm_r : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1
  have hsum0 : HasSum (fun k : ℕ => r ^ k) (1 - r)⁻¹ := hasSum_geometric_of_lt_one hr0 hr1
  have hsum1 : HasSum (fun k : ℕ => (k : ℝ) * r ^ k) (r / (1 - r) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hnorm_r
  have hsum_add : HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * r ^ k) (r / (1 - r) ^ 2 + (1 - r)⁻¹) := by
    have h := hsum1.add hsum0
    convert h using 1; ext k; push_cast; ring
  have hsum_scaled := hsum_add.mul_right p_acc
  have h1mr : 1 - r = p_acc := by dsimp [r]; ring
  have hp_pos : 0 < p_acc := by linarith
  have hval_eq : (r / (1 - r) ^ 2 + (1 - r)⁻¹) * p_acc = p_acc⁻¹ := by
    rw [h1mr]; dsimp [r]; field_simp [hp_pos.ne']; ring
  rw [hval_eq] at hsum_scaled
  have hinv_lt2 : p_acc⁻¹ < 2 := by
    rw [inv_lt_comm₀ hp_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  refine ⟨hadamardLayer_length m, hborn, ?_, hp_gt_half, hp_le1, hbij, hsum_scaled, hinv_lt2⟩
  rw [hcard_acc]; rfl

end Item24StarAndElementaryDicke

end WUP.FermionicPool
