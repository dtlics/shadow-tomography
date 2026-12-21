import WUP.GeneralTomography.CompiledPeelingRealized

/-!
# Coherent Address-Indexed Compiled Effects (`WUP.GeneralTomography.IndexedCoherentEffect`)

Closes **`INDEX`** (Lemma H.1 coherent indexed block encoding, `sec_general_st.tex:9–19`,
`app_general_circuits.tex:101–117`):

1. **Coherent Label-Retaining Circuit (`coherentIndexedEffectWord`):**
   Retains the `q_M = ⌈log₂ M⌉`-qubit label register `|i⟩` coherently as part of the system
   register `Fin (2 ^ q_M) × (Fin K → QubitVec n)` (including arbitrary superpositions over `|i⟩`
   and unused padded addresses `i ≥ M` for non-power-of-two `M`), copies `|i⟩` via `q_M` CNOTs
   (`cnotLayerWord`) into the shared sampler's address register, invokes the **SINGLE** shared
   Clifford+T sampler `compiledIndexedPhaseSamplerWord` ONCE forward and ONCE backward (NEVER
   repeating the sampler per label `i`), coherently looks up any joint dyadic table
   `acc : Fin M → Fin (2 ^ q_D) → ℕ` (`≤ 2 ^ b_acc`) on `(i, y)` via reversible MCX + exact
   comparator against a `b_acc`-bit uniform register, flips a clean rejection/acceptance flag,
   and uncomputes all ancillas cleanly.
2. **Exact Zero-Block Theorem (`evalCliffordTWord_coherentIndexedEffectWord`):**
   Proves exact (`scale = 1, error = 0`) `IsBlockEncoding` of BOTH
   `paddedIndexedBlockDiag M hqM (fun i => E_i) 0` (`flipOnReject = true`) AND
   `paddedIndexedBlockDiag M hqM (fun i => 1 - E_i) 1` (`flipOnReject = false`) directly against
   the ACTUAL compiled effects `E_i` of the shared sampler `w_at i`, together with exact action
   on arbitrary superpositions `ψ : Fin (2 ^ q_M) × d_sys → ℂ` and exact `0` / `I` blocks on
   unused padded addresses `i ≥ M`.
3. **Full Asymptotic Lemma H.1 & Peeling-Level Wrapper:**
   - `lem_h1_coherent_indexed_effect` & `lem_h1_coherent_indexed_effect_asymptotic`: unconditional
     Clifford+T gate count `Õ(K n + √K M S)` (absorbing the `O(M D (q_M + q_D + b_acc))` joint
     table lookup into `√K M S`) and `O(S + log(M / ε))` total clean ancillas.
   - `CoherentRealizedLevelSampler` & `compiled_peeling_level_sampler_coherent`: ready-to-import
     peeling-level witness for `KEEP`, `FRESH`, `SPACE`, and `SWEEP`.
4. **Concrete `M = 3` Superposition & Padded-Address Regression
   (`indexed_coherent_effect_M3_superposition_regression`):**
   Exercises `M = 3` (`q_M = 2`, padded address `3`), two valid labels (`0, 1`) with identical
   observable `Z` and opposite table decisions (`2` vs `0`), a half-acceptance label (`2`,
   entry `1`), a 4-branch superposition input covering `0, 1, 2, 3`, and single-call sharing of
   `w_idx`.
-/

noncomputable section

namespace WUP.GeneralTomography

open BigOperators Matrix WUP.Foundations WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator

private lemma ite_pos_ice {α : Type} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := by simp [h]

private lemma ite_neg_ice {α : Type} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by simp [h]

private lemma dite_pos_ice {α : Type} {P : Prop} [Decidable P] {a : P → α} {b : ¬ P → α} (h : P) :
    (if h' : P then a h' else b h') = a h := by simp [h]

private lemma dite_neg_ice {α : Type} {P : Prop} [Decidable P] {a : P → α} {b : ¬ P → α} (h : ¬ P) :
    (if h' : P then a h' else b h') = b h := by simp [h]

private lemma qbit_cases_ice (b : Qubit) : b = 0 ∨ b = 1 := by
  fin_cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma pow_clog_le_two_mul {M : ℕ} (hM : 1 ≤ M) : 2 ^ Nat.clog 2 M ≤ 2 * M := by
  by_cases h1 : M ≤ 1
  · have hMeq : M = 1 := by omega
    subst hMeq
    have hc : Nat.clog 2 1 = 0 := by decide
    rw [hc]; omega
  · have hM2 : 2 ≤ M := by omega
    have hpos : 1 ≤ Nat.clog 2 M := by
      by_contra h0
      have hc0 : Nat.clog 2 M = 0 := by omega
      have hle := Nat.le_pow_clog (by norm_num : 1 < 2) M
      rw [hc0, pow_zero] at hle; omega
    have hlt : 2 ^ (Nat.clog 2 M - 1) < M :=
      Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) (by omega : 1 < M)
    have hpow : 2 ^ Nat.clog 2 M = 2 * 2 ^ (Nat.clog 2 M - 1) := by
      conv_lhs => rw [show Nat.clog 2 M = (Nat.clog 2 M - 1) + 1 by omega, pow_succ]
      ring
    omega

/-! ## Section 1: CNOT-Copy Layer, Joint Wire Layout & Padded Block-Diagonal Target -/

section CoherentEffectLayout

/-- `k`-gate CNOT layer copying every source qubit `src r` into disjoint target qubit `dst r`. -/
def cnotLayerWord {N k : ℕ} (src dst : Fin k ↪ Fin N)
    (hdisj : ∀ r s, src r ≠ dst s) : List (CliffordTGate N) :=
  (List.finRange k).map fun r => .CNOT (src r) (dst r) (hdisj r r)

lemma cnotLayerWord_length {N k : ℕ} (src dst : Fin k ↪ Fin N)
    (hdisj : ∀ r s, src r ≠ dst s) :
    (cnotLayerWord src dst hdisj).length = k := by
  simp [cnotLayerWord]

/-- Basis permutation implemented by `cnotLayerWord src dst hdisj`:
    for every `r : Fin k`, XORs `x (src r)` into `x (dst r)`, leaving all other wires fixed. -/
def cnotLayerEquiv {N k : ℕ} (src dst : Fin k ↪ Fin N)
    (hdisj : ∀ r s, src r ≠ dst s) : QubitVec N ≃ QubitVec N where
  toFun := fun x u =>
    if h : ∃ r : Fin k, dst r = u then
      if x (src h.choose) = 1 then 1 - x u else x u
    else x u
  invFun := fun x u =>
    if h : ∃ r : Fin k, dst r = u then
      if x (src h.choose) = 1 then 1 - x u else x u
    else x u
  left_inv := fun x => funext fun u => by
    by_cases h : ∃ r : Fin k, dst r = u
    · simp only [h, ↓reduceDIte]
      have hns : ¬ ∃ s : Fin k, dst s = src h.choose := fun ⟨s, hs⟩ => hdisj h.choose s hs.symm
      simp only [hns, ↓reduceDIte]
      rcases qbit_cases_ice (x (src h.choose)) with hs | hs <;>
        rcases qbit_cases_ice (x u) with hu | hu <;> simp [hs, hu]
    · simp [h]
  right_inv := fun x => funext fun u => by
    by_cases h : ∃ r : Fin k, dst r = u
    · simp only [h, ↓reduceDIte]
      have hns : ¬ ∃ s : Fin k, dst s = src h.choose := fun ⟨s, hs⟩ => hdisj h.choose s hs.symm
      simp only [hns, ↓reduceDIte]
      rcases qbit_cases_ice (x (src h.choose)) with hs | hs <;>
        rcases qbit_cases_ice (x u) with hu | hu <;> simp [hs, hu]
    · simp [h]

lemma cnotLayerEquiv_apply_dst {N k : ℕ} (src dst : Fin k ↪ Fin N)
    (hdisj : ∀ r s, src r ≠ dst s) (x : QubitVec N) (r : Fin k) :
    cnotLayerEquiv src dst hdisj x (dst r) =
      if x (src r) = 1 then 1 - x (dst r) else x (dst r) := by
  have h : ∃ s : Fin k, dst s = dst r := ⟨r, rfl⟩
  have hch : h.choose = r := dst.injective h.choose_spec
  dsimp only [cnotLayerEquiv, Equiv.coe_fn_mk]
  rw [dite_pos_ice h, hch]

lemma cnotLayerEquiv_apply_out {N k : ℕ} (src dst : Fin k ↪ Fin N)
    (hdisj : ∀ r s, src r ≠ dst s) (x : QubitVec N) {u : Fin N}
    (hu : u ∉ Set.range dst) :
    cnotLayerEquiv src dst hdisj x u = x u := by
  have h : ¬ ∃ r : Fin k, dst r = u := fun ⟨r, hr⟩ => hu ⟨r, hr⟩
  dsimp only [cnotLayerEquiv, Equiv.coe_fn_mk]
  rw [dite_neg_ice h]

lemma cnotLayerEquiv_symm {N k : ℕ} (src dst : Fin k ↪ Fin N)
    (hdisj : ∀ r s, src r ≠ dst s) :
    (cnotLayerEquiv src dst hdisj).symm = cnotLayerEquiv src dst hdisj := rfl

lemma evalCliffordTWord_cnotLayer {N k : ℕ} (src dst : Fin k ↪ Fin N)
    (hdisj : ∀ r s, src r ≠ dst s) :
    evalCliffordTWord (cnotLayerWord src dst hdisj) = permMat (cnotLayerEquiv src dst hdisj) := by
  have hlist : ∀ (L : List (Fin k)), L.Nodup →
      ∃ π : QubitVec N ≃ QubitVec N,
        evalCliffordTWord (L.map fun r => CliffordTGate.CNOT (src r) (dst r) (hdisj r r)) = permMat π ∧
        ∀ x u, π x u =
          if h : ∃ r : Fin k, r ∈ L ∧ dst r = u then
            if x (src h.choose) = 1 then 1 - x u else x u
          else x u := by
    intro L hnd
    induction L with
    | nil =>
        refine ⟨Equiv.refl _, by simp [evalCliffordTWord, permMat_one], fun x u => by simp⟩
    | cons r0 rest ih =>
        rw [List.nodup_cons] at hnd
        obtain ⟨π_r, hπr_eval, hπr_app⟩ := ih hnd.2
        refine ⟨π_r.trans (cnotEquiv (src r0) (dst r0) (hdisj r0 r0)), ?_, ?_⟩
        · simp only [List.map_cons, evalCliffordTWord, evalCliffordTGate]
          rw [cnotQubitGate_eq_permMat (src r0) (dst r0) (hdisj r0 r0), hπr_eval, permMat_mul]
        · intro x u
          dsimp only [Equiv.trans_apply, cnotEquiv, Equiv.coe_fn_mk]
          have hsrc_out : π_r x (src r0) = x (src r0) := by
            rw [hπr_app]
            have hn : ¬ ∃ r : Fin k, r ∈ rest ∧ dst r = src r0 :=
              fun ⟨r, _, hr⟩ => hdisj r0 r hr.symm
            rw [dite_neg_ice hn]
          by_cases hu : u = dst r0
          · subst hu
            have hnot_rest : ¬ ∃ r : Fin k, r ∈ rest ∧ dst r = dst r0 :=
              fun ⟨r, hr, heq⟩ => hnd.1 ((dst.injective heq) ▸ hr)
            have hmem : ∃ r : Fin k, r ∈ r0 :: rest ∧ dst r = dst r0 := ⟨r0, List.mem_cons_self, rfl⟩
            have hch : hmem.choose = r0 := dst.injective hmem.choose_spec.2
            simp only [↓reduceIte, hsrc_out, hπr_app x (dst r0), dite_neg_ice hnot_rest, dite_pos_ice hmem, hch]
          · simp only [hu, ↓reduceIte, hπr_app x u]
            by_cases hrest : ∃ r : Fin k, r ∈ rest ∧ dst r = u
            · have hcons : ∃ r : Fin k, r ∈ r0 :: rest ∧ dst r = u :=
                ⟨hrest.choose, List.mem_cons_of_mem _ hrest.choose_spec.1, hrest.choose_spec.2⟩
              have hch : hcons.choose = hrest.choose :=
                dst.injective (hcons.choose_spec.2.trans hrest.choose_spec.2.symm)
              rw [dite_pos_ice hrest, dite_pos_ice hcons, hch]
            · have hcons : ¬ ∃ r : Fin k, r ∈ r0 :: rest ∧ dst r = u := by
                rintro ⟨r, hr, hru⟩
                rcases List.mem_cons.mp hr with rfl | hr'
                · exact hu hru.symm
                · exact hrest ⟨r, hr', hru⟩
              rw [dite_neg_ice hrest, dite_neg_ice hcons]
  obtain ⟨π, hπ_eval, hπ_app⟩ := hlist (List.finRange k) (List.nodup_finRange k)
  rw [cnotLayerWord, hπ_eval]
  congr 1; ext x u
  rw [hπ_app]
  by_cases h : ∃ r : Fin k, dst r = u
  · have h' : ∃ r : Fin k, r ∈ List.finRange k ∧ dst r = u := ⟨h.choose, List.mem_finRange _, h.choose_spec⟩
    have hch : h'.choose = h.choose := dst.injective (h'.choose_spec.2.trans h.choose_spec.symm)
    rw [dite_pos_ice h']; dsimp only [cnotLayerEquiv, Equiv.coe_fn_mk]; rw [dite_pos_ice h, hch]
  · have h' : ¬ ∃ r : Fin k, r ∈ List.finRange k ∧ dst r = u := fun ⟨r, _, hr⟩ => h ⟨r, hr⟩
    rw [dite_neg_ice h']; dsimp only [cnotLayerEquiv, Equiv.coe_fn_mk]; rw [dite_neg_ice h]

/-- Total qubits of `coherentIndexedEffectWord`:
    `N_s` (shared sampler) + `q_M` (coherent external label `|a⟩`) +
    `effExtraWidth (q_M + q_D) b_acc` (`= 3 * b_acc + q_M + q_D + 6` clean ancillas). -/
abbrev cohEffTotal (N_s q_M q_D b_acc : ℕ) : ℕ :=
  effTotal (N_s + q_M) (q_M + q_D) b_acc

/-- Embedding of the `N_s` shared-sampler wires into `N_s + q_M`. -/
abbrev cohSampEmb (N_s q_M : ℕ) : Fin N_s ↪ Fin (N_s + q_M) :=
  offsetEmb (N_s + q_M) 0 N_s (by omega)

/-- Embedding of the `q_M` coherent external label wires into `N_s + q_M`. -/
abbrev cohIdxInEmb (N_s q_M : ℕ) : Fin q_M ↪ Fin (N_s + q_M) :=
  offsetEmb (N_s + q_M) N_s q_M (by omega)

/-- Joint `(idxIn, yReg)` embedding `Fin (q_M + q_D) ↪ Fin (N_s + q_M)` used for coherent
    table lookup on `(a, y)`. -/
def cohJointYEmb {N_s q_M q_D : ℕ} (yEmb : Fin q_D ↪ Fin N_s) :
    Fin (q_M + q_D) ↪ Fin (N_s + q_M) where
  toFun r :=
    if h : r.val < q_M then cohIdxInEmb N_s q_M ⟨r.val, h⟩
    else cohSampEmb N_s q_M (yEmb ⟨r.val - q_M, by omega⟩)
  inj' r₁ r₂ heq := by
    by_cases h1 : r₁.val < q_M <;> by_cases h2 : r₂.val < q_M
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hv := congrArg Fin.val heq
      simp only [offsetEmb_apply] at hv
      exact Fin.ext (by omega)
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hv := congrArg Fin.val heq
      simp only [offsetEmb_apply] at hv
      have := (yEmb ⟨r₂.val - q_M, by omega⟩).isLt
      omega
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hv := congrArg Fin.val heq
      simp only [offsetEmb_apply] at hv
      have := (yEmb ⟨r₁.val - q_M, by omega⟩).isLt
      omega
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hy := yEmb.injective ((cohSampEmb N_s q_M).injective heq)
      have hv := congrArg Fin.val hy
      dsimp only at hv
      exact Fin.ext (by omega)

/-- Equivalence packing `(a : Fin (2 ^ q_M), y : Fin (2 ^ q_D))` into `Fin (2 ^ (q_M + q_D))`
    aligned with `splitAddEquiv q_M q_D` and `cohJointYEmb`. -/
def jointIdxEquiv (q_M q_D : ℕ) : Fin (2 ^ q_M) × Fin (2 ^ q_D) ≃ Fin (2 ^ (q_M + q_D)) :=
  (Equiv.prodCongr (qubitVecEquivFin q_M).symm (qubitVecEquivFin q_D).symm).trans
    ((splitAddEquiv q_M q_D).trans (qubitVecEquivFin (q_M + q_D)))

/-- Basis equivalence for `coherentIndexedEffectWord`:
    separates ALL clean ancillas `(QubitVec w_anc × Fin (2 ^ q_D)) × QubitVec (effExtraWidth (q_M + q_D) b_acc)`
    from the coherent system register `Fin (2 ^ q_M) × d_sys` (retaining `|a⟩` coherently!). -/
def cohEffSplitEquiv {w_anc q_M q_D N_s b_acc : ℕ} {d_sys : Type}
    (e_s : (QubitVec w_anc × Fin (2 ^ q_D)) × d_sys ≃ QubitVec N_s) :
    ((QubitVec w_anc × Fin (2 ^ q_D)) × QubitVec (effExtraWidth (q_M + q_D) b_acc)) ×
      (Fin (2 ^ q_M) × d_sys) ≃
    QubitVec (cohEffTotal N_s q_M q_D b_acc) where
  toFun := fun p =>
    splitAddEquiv (N_s + q_M) (effExtraWidth (q_M + q_D) b_acc)
      (splitAddEquiv N_s q_M (e_s (p.1.1, p.2.2), (qubitVecEquivFin q_M).symm p.2.1), p.1.2)
  invFun := fun v =>
    let sv := (splitAddEquiv (N_s + q_M) (effExtraWidth (q_M + q_D) b_acc)).symm v
    let sj := (splitAddEquiv N_s q_M).symm sv.1
    let s := e_s.symm sj.1
    ((s.1, sv.2), (qubitVecEquivFin q_M sj.2, s.2))
  left_inv := fun ⟨⟨wy, ex⟩, ⟨a, x⟩⟩ => by simp
  right_inv := fun v => by simp

/-- Zero-pad any table `acc : Fin M → Fin (2 ^ q_D) → ℕ` to all `2 ^ q_M` addresses (`a ≥ M ↦ 0`). -/
def padAccTable (M : ℕ) {q_M q_D : ℕ} (_hqM : M ≤ 2 ^ q_M)
    (acc : Fin M → Fin (2 ^ q_D) → ℕ) : Fin (2 ^ q_M) → Fin (2 ^ q_D) → ℕ :=
  fun a y => if h : a.val < M then acc ⟨a.val, h⟩ y else 0

lemma padAccTable_le {M q_M q_D b_acc : ℕ} (hqM : M ≤ 2 ^ q_M)
    (acc : Fin M → Fin (2 ^ q_D) → ℕ) (hacc : ∀ i y, acc i y ≤ 2 ^ b_acc)
    (a : Fin (2 ^ q_M)) (y : Fin (2 ^ q_D)) :
    padAccTable M hqM acc a y ≤ 2 ^ b_acc := by
  unfold padAccTable
  split_ifs with h
  · exact hacc ⟨a.val, h⟩ y
  · exact Nat.zero_le _

/-- Exact padded block-diagonal matrix on `Fin (2 ^ q_M) × d_sys`:
    equals `E ⟨a, h⟩` on valid labels `a < M`, `padMat` on unused padded addresses `a ≥ M`,
    and `0` on all off-diagonal label pairs `a' ≠ a`. -/
def paddedIndexedBlockDiag {d_sys : Type} (M : ℕ) {q_M : ℕ} (_hqM : M ≤ 2 ^ q_M)
    (E : Fin M → Matrix d_sys d_sys ℂ) (padMat : Matrix d_sys d_sys ℂ) :
    Matrix (Fin (2 ^ q_M) × d_sys) (Fin (2 ^ q_M) × d_sys) ℂ :=
  fun p q =>
    if p.1 = q.1 then
      if h : p.1.val < M then E ⟨p.1.val, h⟩ p.2 q.2 else padMat p.2 q.2
    else 0

/-- Exact action of `paddedIndexedBlockDiag` on any superposition vector `ψ : Fin (2 ^ q_M) × d_sys → ℂ`. -/
lemma paddedIndexedBlockDiag_mulVec {d_sys : Type} [Fintype d_sys]
    (M : ℕ) {q_M : ℕ} (hqM : M ≤ 2 ^ q_M)
    (E : Fin M → Matrix d_sys d_sys ℂ) (padMat : Matrix d_sys d_sys ℂ)
    (ψ : Fin (2 ^ q_M) × d_sys → ℂ) (a : Fin (2 ^ q_M)) (x : d_sys) :
    (paddedIndexedBlockDiag M hqM E padMat *ᵥ ψ) (a, x) =
      if h : a.val < M then
        (E ⟨a.val, h⟩ *ᵥ (fun y => ψ (a, y))) x
      else
        (padMat *ᵥ (fun y => ψ (a, y))) x := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · by_cases h : a.val < M
    · rw [dite_pos_ice h]
      refine Finset.sum_congr rfl fun y _ => by
        simp [paddedIndexedBlockDiag, h]
    · rw [dite_neg_ice h]
      refine Finset.sum_congr rfl fun y _ => by
        simp [paddedIndexedBlockDiag, h]
  · intro a' _ ha'
    refine Finset.sum_eq_zero fun y _ => by
      simp [paddedIndexedBlockDiag, ha'.symm]
  · simp

end CoherentEffectLayout

/-! ## Section 2: `coherentIndexedEffectWord` & Exact Zero-Block Proof -/

section CoherentIndexedEffectCore

/-- **Coherent Address-Indexed Compiled-Effect Clifford+T Word (`coherentIndexedEffectWord`):**
    Retains the `q_M`-qubit label register `|a⟩` coherently, copies `|a⟩` via `q_M` CNOTs into
    `addrEmb`, runs the **SINGLE** shared sampler word `w_idx` ONCE forward and ONCE backward
    (never repeating `w_idx` per label!), coherently compares a `b_acc`-bit uniform register
    against the joint `(a, y)` entry `acc a y`, flips a clean flag bit, and uncomputes cleanly. -/
def coherentIndexedEffectWord {N_s q_M q_D b_acc : ℕ}
    (addrEmb : Fin q_M ↪ Fin N_s) (yEmb : Fin q_D ↪ Fin N_s)
    (w_idx : List (CliffordTGate N_s))
    (acc : Fin (2 ^ q_M) → Fin (2 ^ q_D) → ℕ) (flipOnReject : Bool) :
    List (CliffordTGate (cohEffTotal N_s q_M q_D b_acc)) :=
  let w_copy : List (CliffordTGate (N_s + q_M)) :=
    cnotLayerWord (cohIdxInEmb N_s q_M) (addrEmb.trans (cohSampEmb N_s q_M))
      (fun r s h => by
        have hv := congrArg Fin.val h
        simp only [Function.Embedding.trans_apply, offsetEmb_apply] at hv
        have := (addrEmb s).isLt; omega)
  let w_samp_joint : List (CliffordTGate (N_s + q_M)) :=
    embedCliffordTWord (cohSampEmb N_s q_M) w_idx ++ w_copy
  let acc_joint : Fin (2 ^ (q_M + q_D)) → ℕ :=
    fun ay => acc ((jointIdxEquiv q_M q_D).symm ay).1 ((jointIdxEquiv q_M q_D).symm ay).2
  compiledEffectWord (b_acc := b_acc) (cohJointYEmb yEmb) w_samp_joint acc_joint flipOnReject

lemma coherentIndexedEffectWord_length_le {N_s q_M q_D b_acc : ℕ}
    (addrEmb : Fin q_M ↪ Fin N_s) (yEmb : Fin q_D ↪ Fin N_s)
    (w_idx : List (CliffordTGate N_s))
    (acc : Fin (2 ^ q_M) → Fin (2 ^ q_D) → ℕ) (flipOnReject : Bool) :
    (coherentIndexedEffectWord (b_acc := b_acc) addrEmb yEmb w_idx acc flipOnReject).length ≤
      2 * w_idx.length + 2 * q_M + 2 * b_acc +
        2 ^ q_M * 2 ^ q_D * (108 * (q_M + q_D) + 120 * b_acc + 51) := by
  dsimp only [coherentIndexedEffectWord]
  have h1 := compiledEffectWord_length_le (b_acc := b_acc) (cohJointYEmb yEmb)
    (embedCliffordTWord (cohSampEmb N_s q_M) w_idx ++
      cnotLayerWord (cohIdxInEmb N_s q_M) (addrEmb.trans (cohSampEmb N_s q_M))
        (fun r s h => by
          have hv := congrArg Fin.val h
          simp only [Function.Embedding.trans_apply, offsetEmb_apply] at hv
          have := (addrEmb s).isLt; omega))
    (fun ay => acc ((jointIdxEquiv q_M q_D).symm ay).1 ((jointIdxEquiv q_M q_D).symm ay).2)
    flipOnReject
  simp only [List.length_append, embedCliffordTWord_length, cnotLayerWord_length, pow_add] at h1
  omega

/-- Clean-scratch specification of `effFlipYWord` on arbitrary `(N_s, q_D, b_acc)`. -/
private lemma evalCliffordTWord_effFlipYWord_coh {N_s q_D b_acc : ℕ} (yEmb : Fin q_D ↪ Fin N_s)
    (acc : Fin (2 ^ q_D) → ℕ) (hacc : ∀ y, acc y ≤ 2 ^ b_acc) (flipOnReject : Bool) (y : Fin (2 ^ q_D)) :
    ∃ π : QubitVec (effTotal N_s q_D b_acc) ≃ QubitVec (effTotal N_s q_D b_acc),
      evalCliffordTWord (effFlipYWord (b_acc := b_acc) yEmb acc flipOnReject y) = permMat π ∧
      ∀ x : QubitVec (effTotal N_s q_D b_acc), effScratchClean x →
        let cond_y : Prop := qubitVecEquivFin q_D (fun r => x ((yEmb.trans (effSampEmb N_s q_D b_acc)) r)) = y
        let u_val : ℕ := qubitVecToNat (fun r => x (effURegEmb N_s q_D b_acc r))
        let cond_u : Prop := if flipOnReject then acc y ≤ u_val else u_val < acc y
        π x = Function.update x (effFlag N_s q_D b_acc)
          (if cond_y ∧ cond_u then 1 - x (effFlag N_s q_D b_acc) else x (effFlag N_s q_D b_acc)) := by
  let yReg : Fin q_D ↪ Fin (effTotal N_s q_D b_acc) := yEmb.trans (effSampEmb N_s q_D b_acc)
  obtain ⟨π_y, hπy_eval, hπy_clean⟩ := evalCliffordTWord_mcxPattern q_D yReg
    (effYAncEmb N_s q_D b_acc) (effYMatch N_s q_D b_acc)
    (fun r s h => by
      have hv := congrArg Fin.val h
      simp only [Function.Embedding.trans_apply, offsetEmb_apply, yReg] at hv
      have hr := (yEmb r).isLt; omega)
    (effYAncEmb N_s q_D b_acc).injective
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (fun r h => by
      have hv := congrArg Fin.val h
      simp only [Function.Embedding.trans_apply, offsetEmb_apply, yReg] at hv
      have hr := (yEmb r).isLt; omega)
    ((qubitVecEquivFin q_D).symm y)
  have hw_u : ∃ π_u : QubitVec (effTotal N_s q_D b_acc) ≃ QubitVec (effTotal N_s q_D b_acc),
      evalCliffordTWord (if acc y < 2 ^ b_acc then
        let w_k := xorPatternWord (effKRegEmb N_s q_D b_acc) (natToQubitVec b_acc (acc y))
        w_k ++ ltCmpWord b_acc (effURegEmb N_s q_D b_acc) (effKRegEmb N_s q_D b_acc)
          (effCmpOut N_s q_D b_acc) (effBorEmb N_s q_D b_acc)
          (effS1 N_s q_D b_acc) (effS2 N_s q_D b_acc)
          (effBorEmb N_s q_D b_acc).injective
          (offsetEmb_disj _ _ (Or.inl (by omega)))
          (offsetEmb_disj _ _ (Or.inl (by omega)))
          (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
          (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
          (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
          (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
          (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
          (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
          (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
          (offsetEmb_ne_wire _ _ (Or.inl (by omega))) ++ w_k
      else pauliXWord (effCmpOut N_s q_D b_acc)) = permMat π_u ∧
      ∀ z : QubitVec (effTotal N_s q_D b_acc),
        (∀ r, z (effKRegEmb N_s q_D b_acc r) = 0) →
        (∀ r, z (effBorEmb N_s q_D b_acc r) = 0) →
        z (effS1 N_s q_D b_acc) = 0 → z (effS2 N_s q_D b_acc) = 0 →
        π_u z = Function.update z (effCmpOut N_s q_D b_acc)
          (if qubitVecToNat (fun r => z (effURegEmb N_s q_D b_acc r)) < acc y then
            1 - z (effCmpOut N_s q_D b_acc) else z (effCmpOut N_s q_D b_acc)) := by
    by_cases hlt : acc y < 2 ^ b_acc
    · rw [ite_pos_ice hlt]
      let pat := natToQubitVec b_acc (acc y)
      let π_k := xorPatternEquiv (effKRegEmb N_s q_D b_acc) pat
      obtain ⟨π_c, hπc_eval, hπc_clean⟩ := evalCliffordTWord_ltCmp b_acc
        (effURegEmb N_s q_D b_acc) (effKRegEmb N_s q_D b_acc)
        (effCmpOut N_s q_D b_acc) (effBorEmb N_s q_D b_acc)
        (effS1 N_s q_D b_acc) (effS2 N_s q_D b_acc)
        (effBorEmb N_s q_D b_acc).injective
        (offsetEmb_disj _ _ (Or.inl (by omega)))
        (offsetEmb_disj _ _ (Or.inl (by omega)))
        (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
        (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
        (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
        (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
        (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
        (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
        (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
        (offsetEmb_ne_wire _ _ (Or.inl (by omega)))
        (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
        (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
        (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
        (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
      refine ⟨(π_k.trans π_c).trans π_k, ?_, ?_⟩
      · simp only [evalCliffordTWord_append, evalCliffordTWord_xorPattern _ (effKRegEmb N_s q_D b_acc).injective,
          hπc_eval, permMat_mul]
        rfl
      · intro z hk hbor hs1 hs2
        have hkz_u : ∀ r, π_k z (effURegEmb N_s q_D b_acc r) = z (effURegEmb N_s q_D b_acc r) := fun r =>
          xorPatternEquiv_apply_out _ _ z fun ⟨s, hs⟩ =>
            offsetEmb_disj _ _ (Or.inl (by omega)) r s hs.symm
        have hkz_k : ∀ r, π_k z (effKRegEmb N_s q_D b_acc r) = pat r := fun r => by
          rw [xorPatternEquiv_apply_reg _ (effKRegEmb N_s q_D b_acc).injective, hk r]
          rcases qbit_cases_ice (pat r) with h | h <;> simp [h]
        have hkz_bor : ∀ r, π_k z (effBorEmb N_s q_D b_acc r) = 0 := fun r => by
          rw [xorPatternEquiv_apply_out _ _ z (fun ⟨s, hs⟩ =>
            offsetEmb_disj _ _ (Or.inl (by omega)) s r hs), hbor r]
        have hkz_s1 : π_k z (effS1 N_s q_D b_acc) = 0 := by
          rw [xorPatternEquiv_apply_out _ _ z (fun ⟨s, hs⟩ =>
            offsetEmb_ne_wire _ _ (Or.inr (by omega)) s hs.symm), hs1]
        have hkz_s2 : π_k z (effS2 N_s q_D b_acc) = 0 := by
          rw [xorPatternEquiv_apply_out _ _ z (fun ⟨s, hs⟩ =>
            offsetEmb_ne_wire _ _ (Or.inr (by omega)) s hs.symm), hs2]
        have hkz_cmp : π_k z (effCmpOut N_s q_D b_acc) = z (effCmpOut N_s q_D b_acc) :=
          xorPatternEquiv_apply_out _ _ z (fun ⟨s, hs⟩ =>
            offsetEmb_ne_wire _ _ (Or.inr (by omega)) s hs.symm)
        have hnat_k : qubitVecToNat (fun r => π_k z (effKRegEmb N_s q_D b_acc r)) = acc y := by
          simp_rw [hkz_k]
          dsimp only [pat]
          rw [qubitVecToNat_natToQubitVec, Nat.mod_eq_of_lt hlt]
        have hstep := hπc_clean (π_k z) hkz_bor hkz_s1 hkz_s2
        dsimp only [Equiv.trans_apply]
        rw [hstep, hnat_k, hkz_cmp]
        simp_rw [hkz_u]
        funext u
        by_cases hu : u = effCmpOut N_s q_D b_acc
        · subst hu
          rw [xorPatternEquiv_apply_out _ _ _ (fun ⟨s, hs⟩ =>
            offsetEmb_ne_wire _ _ (Or.inr (by omega)) s hs.symm), Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hu]
          by_cases hku : u ∈ Set.range (effKRegEmb N_s q_D b_acc)
          · obtain ⟨r, rfl⟩ := hku
            rw [xorPatternEquiv_apply_reg _ (effKRegEmb N_s q_D b_acc).injective,
              Function.update_of_ne hu, hkz_k r, hk r]
            rcases qbit_cases_ice (pat r) with h | h <;> simp [h]
          · rw [xorPatternEquiv_apply_out _ _ _ hku, Function.update_of_ne hu,
              xorPatternEquiv_apply_out _ _ _ hku]
    · rw [ite_neg_ice hlt]
      have heq : acc y = 2 ^ b_acc := le_antisymm (hacc y) (not_lt.mp hlt)
      refine ⟨flipBitEquiv (effCmpOut N_s q_D b_acc), evalCliffordTWord_pauliX _, fun z _ _ _ _ => ?_⟩
      have hlt_u : qubitVecToNat (fun r => z (effURegEmb N_s q_D b_acc r)) < acc y := by
        rw [heq]; exact qubitVecToNat_lt _
      rw [ite_pos_ice hlt_u]
      funext u
      by_cases hu : u = effCmpOut N_s q_D b_acc
      · subst hu; simp [flipBitEquiv]
      · simp [flipBitEquiv, hu]
  obtain ⟨π_u, hπu_eval, hπu_clean⟩ := hw_u
  have hw_t : ∃ π_t : QubitVec (effTotal N_s q_D b_acc) ≃ QubitVec (effTotal N_s q_D b_acc),
      evalCliffordTWord (if flipOnReject then
        pauliXWord (effCmpOut N_s q_D b_acc) ++
          toffoliWord (effYMatch N_s q_D b_acc) (effCmpOut N_s q_D b_acc) (effFlag N_s q_D b_acc)
            (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
            (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
            (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega) ++
          pauliXWord (effCmpOut N_s q_D b_acc)
      else
        toffoliWord (effYMatch N_s q_D b_acc) (effCmpOut N_s q_D b_acc) (effFlag N_s q_D b_acc)
          (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
          (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
          (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)) = permMat π_t ∧
      ∀ z : QubitVec (effTotal N_s q_D b_acc),
        π_t z = Function.update z (effFlag N_s q_D b_acc)
          (if z (effYMatch N_s q_D b_acc) = 1 ∧
              (if flipOnReject then z (effCmpOut N_s q_D b_acc) = 0 else z (effCmpOut N_s q_D b_acc) = 1) then
            1 - z (effFlag N_s q_D b_acc) else z (effFlag N_s q_D b_acc)) := by
    let π_tof := toffoliEquiv (effYMatch N_s q_D b_acc) (effCmpOut N_s q_D b_acc) (effFlag N_s q_D b_acc)
      (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
      (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
    have hne_ym_cmp : effYMatch N_s q_D b_acc ≠ effCmpOut N_s q_D b_acc := by
      intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
    have hne_fl_cmp : effFlag N_s q_D b_acc ≠ effCmpOut N_s q_D b_acc := by
      intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
    cases flipOnReject with
    | false =>
        refine ⟨π_tof, by simpa using evalCliffordTWord_toffoli _ _ _ _ _ _, fun z => ?_⟩
        funext u
        by_cases hu : u = effFlag N_s q_D b_acc
        · subst hu; simp [π_tof, toffoliEquiv]
        · simp [π_tof, toffoliEquiv, hu]
    | true =>
        let π_x := flipBitEquiv (effCmpOut N_s q_D b_acc)
        refine ⟨(π_x.trans π_tof).trans π_x, ?_, fun z => ?_⟩
        · simp only [↓reduceIte, evalCliffordTWord_append, evalCliffordTWord_pauliX,
            evalCliffordTWord_toffoli, permMat_mul]
          rfl
        · funext u
          dsimp only [Equiv.trans_apply]
          by_cases hu : u = effFlag N_s q_D b_acc
          · subst hu
            simp only [π_x, π_tof, flipBitEquiv, toffoliEquiv, Equiv.coe_fn_mk,
              ↓reduceIte, Function.update_self, Function.update_of_ne hne_ym_cmp,
              Function.update_of_ne hne_fl_cmp]
            rcases qbit_cases_ice (z (effCmpOut N_s q_D b_acc)) with hc | hc <;> simp [hc]
          · simp only [Function.update_of_ne hu]
            by_cases huc : u = effCmpOut N_s q_D b_acc
            · subst huc
              simp only [π_x, π_tof, flipBitEquiv, toffoliEquiv, Equiv.coe_fn_mk, hne_fl_cmp.symm,
                ↓reduceIte]
              rcases qbit_cases_ice (z (effCmpOut N_s q_D b_acc)) with hc | hc <;> simp [hc]
            · simp [π_x, π_tof, flipBitEquiv, toffoliEquiv, hu, huc]
  obtain ⟨π_t, hπt_eval, hπt_clean⟩ := hw_t
  refine ⟨(((π_y.trans π_u).trans π_t).trans π_u.symm).trans π_y.symm, ?_, ?_⟩
  · dsimp only [effFlipYWord]
    rw [evalCliffordTWord_append, evalCliffordTWord_append, evalCliffordTWord_append,
      evalCliffordTWord_append, evalCliffordTWord_adjoint, evalCliffordTWord_adjoint,
      hπy_eval, hπu_eval, hπt_eval, permMat_conjTranspose, permMat_conjTranspose,
      permMat_mul, permMat_mul, permMat_mul, permMat_mul]
    congr 1
  · intro x ⟨hyA, hyM, hkR, hcmp, hbor, hs1, hs2⟩
    let cond_y : Prop := qubitVecEquivFin q_D (fun r => x (yReg r)) = y
    let u_val : ℕ := qubitVecToNat (fun r => x (effURegEmb N_s q_D b_acc r))
    let cond_u : Prop := if flipOnReject then acc y ≤ u_val else u_val < acc y
    let x' := Function.update x (effFlag N_s q_D b_acc)
      (if cond_y ∧ cond_u then 1 - x (effFlag N_s q_D b_acc) else x (effFlag N_s q_D b_acc))
    have hne_fl_yAnc : ∀ r, effFlag N_s q_D b_acc ≠ effYAncEmb N_s q_D b_acc r :=
      offsetEmb_ne_wire _ _ (Or.inl (by omega))
    have hne_fl_yM : effFlag N_s q_D b_acc ≠ effYMatch N_s q_D b_acc := by
      intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
    have hne_fl_k : ∀ r, effFlag N_s q_D b_acc ≠ effKRegEmb N_s q_D b_acc r :=
      offsetEmb_ne_wire _ _ (Or.inl (by omega))
    have hne_fl_cmp : effFlag N_s q_D b_acc ≠ effCmpOut N_s q_D b_acc := by
      intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
    have hne_fl_bor : ∀ r, effFlag N_s q_D b_acc ≠ effBorEmb N_s q_D b_acc r :=
      offsetEmb_ne_wire _ _ (Or.inl (by omega))
    have hne_fl_s1 : effFlag N_s q_D b_acc ≠ effS1 N_s q_D b_acc := by
      intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
    have hne_fl_s2 : effFlag N_s q_D b_acc ≠ effS2 N_s q_D b_acc := by
      intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
    have hne_fl_u : ∀ r, effFlag N_s q_D b_acc ≠ effURegEmb N_s q_D b_acc r :=
      offsetEmb_ne_wire _ _ (Or.inr (by omega))
    have hne_fl_yReg : ∀ r, effFlag N_s q_D b_acc ≠ yReg r := fun r h => by
      have hv := congrArg Fin.val h
      simp only [Function.Embedding.trans_apply, offsetEmb_apply, yReg] at hv
      have hr := (yEmb r).isLt; omega
    have hne_yM_k : ∀ r, effYMatch N_s q_D b_acc ≠ effKRegEmb N_s q_D b_acc r :=
      offsetEmb_ne_wire _ _ (Or.inl (by omega))
    have hne_yM_cmp : effYMatch N_s q_D b_acc ≠ effCmpOut N_s q_D b_acc := by
      intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
    have hne_yM_bor : ∀ r, effYMatch N_s q_D b_acc ≠ effBorEmb N_s q_D b_acc r :=
      offsetEmb_ne_wire _ _ (Or.inl (by omega))
    have hne_yM_s1 : effYMatch N_s q_D b_acc ≠ effS1 N_s q_D b_acc := by
      intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
    have hne_yM_s2 : effYMatch N_s q_D b_acc ≠ effS2 N_s q_D b_acc := by
      intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
    have hne_yM_u : ∀ r, effYMatch N_s q_D b_acc ≠ effURegEmb N_s q_D b_acc r :=
      offsetEmb_ne_wire _ _ (Or.inr (by omega))
    have hpat_iff : ∀ z : QubitVec (effTotal N_s q_D b_acc),
        (∀ r : Fin q_D, z (yReg r) = (qubitVecEquivFin q_D).symm y r) ↔
        qubitVecEquivFin q_D (fun r => z (yReg r)) = y := fun z => by
      constructor
      · intro h; exact (qubitVecEquivFin q_D).eq_symm_apply.mp (funext h)
      · intro h r; exact congrFun ((qubitVecEquivFin q_D).eq_symm_apply.mpr h) r
    have hpy_x : π_y x = Function.update x (effYMatch N_s q_D b_acc) (if cond_y then 1 else 0) := by
      rw [hπy_clean x hyA, hyM]
      by_cases hc : cond_y
      · rw [ite_pos_ice ((hpat_iff x).mpr hc), ite_pos_ice hc]; simp
      · rw [ite_neg_ice (mt (hpat_iff x).mp hc), ite_neg_ice hc]
    have hpy_x' : π_y x' = Function.update x' (effYMatch N_s q_D b_acc) (if cond_y then 1 else 0) := by
      rw [hπy_clean x' (fun r => by simp [x', (hne_fl_yAnc r).symm, hyA r])]
      have hyM' : x' (effYMatch N_s q_D b_acc) = 0 := by simp [x', hne_fl_yM.symm, hyM]
      have hyR' : (fun r => x' (yReg r)) = fun r => x (yReg r) :=
        funext fun r => by simp [x', (hne_fl_yReg r).symm]
      rw [hyM']
      by_cases hc : cond_y
      · rw [ite_pos_ice (by rw [hpat_iff, hyR']; exact hc), ite_pos_ice hc]; simp
      · rw [ite_neg_ice (by rw [hpat_iff, hyR']; exact hc), ite_neg_ice hc]
    have hpu_x : π_u (π_y x) = Function.update (π_y x) (effCmpOut N_s q_D b_acc)
        (if u_val < acc y then 1 else 0) := by
      rw [hπu_clean (π_y x)
        (fun r => by rw [hpy_x, Function.update_of_ne (hne_yM_k r).symm, hkR r])
        (fun r => by rw [hpy_x, Function.update_of_ne (hne_yM_bor r).symm, hbor r])
        (by rw [hpy_x, Function.update_of_ne hne_yM_s1.symm, hs1])
        (by rw [hpy_x, Function.update_of_ne hne_yM_s2.symm, hs2])]
      have hu_eq : (fun r => π_y x (effURegEmb N_s q_D b_acc r)) = fun r => x (effURegEmb N_s q_D b_acc r) :=
        funext fun r => by rw [hpy_x, Function.update_of_ne (hne_yM_u r).symm]
      have hcmp_eq : π_y x (effCmpOut N_s q_D b_acc) = 0 := by
        rw [hpy_x, Function.update_of_ne hne_yM_cmp.symm, hcmp]
      rw [hu_eq, hcmp_eq]; rfl
    have hpu_x' : π_u (π_y x') = Function.update (π_y x') (effCmpOut N_s q_D b_acc)
        (if u_val < acc y then 1 else 0) := by
      rw [hπu_clean (π_y x')
        (fun r => by rw [hpy_x', Function.update_of_ne (hne_yM_k r).symm]; simp [x', (hne_fl_k r).symm, hkR r])
        (fun r => by rw [hpy_x', Function.update_of_ne (hne_yM_bor r).symm]; simp [x', (hne_fl_bor r).symm, hbor r])
        (by rw [hpy_x', Function.update_of_ne hne_yM_s1.symm]; simp [x', hne_fl_s1.symm, hs1])
        (by rw [hpy_x', Function.update_of_ne hne_yM_s2.symm]; simp [x', hne_fl_s2.symm, hs2])]
      have hu_eq : (fun r => π_y x' (effURegEmb N_s q_D b_acc r)) = fun r => x (effURegEmb N_s q_D b_acc r) :=
        funext fun r => by rw [hpy_x', Function.update_of_ne (hne_yM_u r).symm]; simp [x', (hne_fl_u r).symm]
      have hcmp_eq : π_y x' (effCmpOut N_s q_D b_acc) = 0 := by
        rw [hpy_x', Function.update_of_ne hne_yM_cmp.symm]; simp [x', hne_fl_cmp.symm, hcmp]
      rw [hu_eq, hcmp_eq]; rfl
    have hact : π_t (π_u (π_y x)) = π_u (π_y x') := by
      rw [hπt_clean (π_u (π_y x)), hpu_x, hpu_x', hpy_x, hpy_x']
      funext u
      by_cases hu : u = effFlag N_s q_D b_acc
      · subst hu
        simp only [Function.update_self, Function.update_of_ne hne_fl_cmp,
          Function.update_of_ne hne_fl_yM, Function.update_of_ne hne_yM_cmp, x']
        have hcond_iff :
            ((if cond_y then (1 : Qubit) else 0) = 1 ∧
              (if flipOnReject then (if u_val < acc y then (1 : Qubit) else 0) = 0
               else (if u_val < acc y then (1 : Qubit) else 0) = 1)) ↔ (cond_y ∧ cond_u) := by
          dsimp only [cond_u]
          cases flipOnReject with
          | true =>
              simp only [↓reduceIte]
              by_cases hc : cond_y <;> by_cases hlt : u_val < acc y
              · simp [hc, hlt, show ¬ acc y ≤ u_val by omega]
              · simp [hc, hlt, show acc y ≤ u_val by omega]
              · simp [hc]
              · simp [hc]
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases hc : cond_y <;> by_cases hlt : u_val < acc y <;> simp [hc, hlt]
        by_cases hcc : cond_y ∧ cond_u
        · rw [ite_pos_ice (hcond_iff.mpr hcc), ite_pos_ice hcc]
        · rw [ite_neg_ice (mt hcond_iff.mp hcc), ite_neg_ice hcc]
      · simp only [Function.update_of_ne hu]
        by_cases huc : u = effCmpOut N_s q_D b_acc
        · subst huc; simp
        · simp only [Function.update_of_ne huc]
          by_cases huy : u = effYMatch N_s q_D b_acc
          · subst huy; simp
          · simp [x', hu, huy]
    change π_y.symm (π_u.symm (π_t (π_u (π_y x)))) = x'
    rw [hact, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- Step 1 helper for `evalCliffordTWord_coherentIndexedEffectWord`:
    composes `effFlipYWord` over a nodup list of joint `(a, y)` labels. -/
private lemma cohEff_flipList {N_j q_j b_acc : ℕ}
    (yEmb_j : Fin q_j ↪ Fin N_j) (acc_j : Fin (2 ^ q_j) → ℕ)
    (hacc_j : ∀ ay, acc_j ay ≤ 2 ^ b_acc) (flipOnReject : Bool)
    (L : List (Fin (2 ^ q_j))) (hnd : L.Nodup) :
    ∃ π : QubitVec (effTotal N_j q_j b_acc) ≃ QubitVec (effTotal N_j q_j b_acc),
      evalCliffordTWord (L.flatMap (effFlipYWord (b_acc := b_acc) yEmb_j acc_j flipOnReject)) = permMat π ∧
      ∀ x : QubitVec (effTotal N_j q_j b_acc), effScratchClean x →
        let ay_x := qubitVecEquivFin q_j (fun r => x ((yEmb_j.trans (effSampEmb N_j q_j b_acc)) r))
        let u_x := qubitVecToNat (fun r => x (effURegEmb N_j q_j b_acc r))
        let cond_u : Prop := if flipOnReject then acc_j ay_x ≤ u_x else u_x < acc_j ay_x
        π x = Function.update x (effFlag N_j q_j b_acc)
          (if ay_x ∈ L ∧ cond_u then 1 - x (effFlag N_j q_j b_acc) else x (effFlag N_j q_j b_acc)) := by
  let yReg_j : Fin q_j ↪ Fin (effTotal N_j q_j b_acc) := yEmb_j.trans (effSampEmb N_j q_j b_acc)
  induction L with
  | nil =>
      refine ⟨Equiv.refl _, by simp [evalCliffordTWord, permMat_one], fun x _ => by simp⟩
  | cons y0 rest ih =>
      rw [List.nodup_cons] at hnd
      obtain ⟨π_r, hπr_eval, hπr_clean⟩ := ih hnd.2
      obtain ⟨π_0, hπ0_eval, hπ0_clean⟩ :=
        evalCliffordTWord_effFlipYWord_coh yEmb_j acc_j hacc_j flipOnReject y0
      refine ⟨π_r.trans π_0, ?_, ?_⟩
      · rw [List.flatMap_cons, evalCliffordTWord_append, hπ0_eval, hπr_eval, permMat_mul]
      · intro x hcl
        dsimp only [Equiv.trans_apply]
        have hxr := hπr_clean x hcl
        have hne_fl_yAnc : ∀ r, effFlag N_j q_j b_acc ≠ effYAncEmb N_j q_j b_acc r :=
          offsetEmb_ne_wire _ _ (Or.inl (by omega))
        have hne_fl_yM : effFlag N_j q_j b_acc ≠ effYMatch N_j q_j b_acc := by
          intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
        have hne_fl_k : ∀ r, effFlag N_j q_j b_acc ≠ effKRegEmb N_j q_j b_acc r :=
          offsetEmb_ne_wire _ _ (Or.inl (by omega))
        have hne_fl_cmp : effFlag N_j q_j b_acc ≠ effCmpOut N_j q_j b_acc := by
          intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
        have hne_fl_bor : ∀ r, effFlag N_j q_j b_acc ≠ effBorEmb N_j q_j b_acc r :=
          offsetEmb_ne_wire _ _ (Or.inl (by omega))
        have hne_fl_s1 : effFlag N_j q_j b_acc ≠ effS1 N_j q_j b_acc := by
          intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
        have hne_fl_s2 : effFlag N_j q_j b_acc ≠ effS2 N_j q_j b_acc := by
          intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
        have hne_fl_u : ∀ r, effFlag N_j q_j b_acc ≠ effURegEmb N_j q_j b_acc r :=
          offsetEmb_ne_wire _ _ (Or.inr (by omega))
        have hne_fl_yReg : ∀ r, effFlag N_j q_j b_acc ≠ yReg_j r := fun r h => by
          have hv := congrArg Fin.val h
          simp only [Function.Embedding.trans_apply, offsetEmb_apply, yReg_j] at hv
          have hr := (yEmb_j r).isLt; omega
        have hcl_r : effScratchClean (π_r x) := by
          rcases hcl with ⟨h1, h2, h3, h4, h5, h6, h7⟩
          rw [hxr]
          exact ⟨fun r => by simp [(hne_fl_yAnc r).symm, h1 r],
            by simp [hne_fl_yM.symm, h2],
            fun r => by simp [(hne_fl_k r).symm, h3 r],
            by simp [hne_fl_cmp.symm, h4],
            fun r => by simp [(hne_fl_bor r).symm, h5 r],
            by simp [hne_fl_s1.symm, h6],
            by simp [hne_fl_s2.symm, h7]⟩
        rw [hπ0_clean (π_r x) hcl_r, hxr]
        have hy_same : ∀ v : Qubit, (fun r => Function.update x (effFlag N_j q_j b_acc) v (yReg_j r)) =
            fun r => x (yReg_j r) := fun v => funext fun r => Function.update_of_ne (hne_fl_yReg r).symm v x
        have hu_same : ∀ v : Qubit, (fun r => Function.update x (effFlag N_j q_j b_acc) v (effURegEmb N_j q_j b_acc r)) =
            fun r => x (effURegEmb N_j q_j b_acc r) := fun v => funext fun r => Function.update_of_ne (hne_fl_u r).symm v x
        rw [hy_same, hu_same, Function.update_idem, Function.update_self]
        congr 1
        set ay_x := qubitVecEquivFin q_j (fun r => x (yReg_j r))
        by_cases hy0 : ay_x = y0
        · subst hy0
          simp only [hnd.1, false_and, ↓reduceIte, List.mem_cons_self, true_and]
        · simp only [hy0, false_and, ↓reduceIte, List.mem_cons, false_or]

/-- Step 2 helper for `evalCliffordTWord_coherentIndexedEffectWord`:
    exact column of the forward unitary `F = (embed w_idx ++ w_copy) ⊗ H^{⊗ b_acc}` on `|0, (a, x)⟩`. -/
private lemma cohEff_F_col0 {w_anc q_M q_D N_s b_acc : ℕ} {d_sys : Type}
    [Fintype d_sys] [DecidableEq d_sys]
    (e_s : (QubitVec w_anc × Fin (2 ^ q_D)) × d_sys ≃ QubitVec N_s)
    (addrEmb : Fin q_M ↪ Fin N_s)
    (hAddrZero : ∀ (x : d_sys) (r : Fin q_M), e_s ((0, 0), x) (addrEmb r) = 0)
    (w_idx : List (CliffordTGate N_s))
    (hcopy_disj : ∀ r s : Fin q_M, cohIdxInEmb N_s q_M r ≠ (addrEmb.trans (cohSampEmb N_s q_M)) s)
    (a : Fin (2 ^ q_M)) (x : d_sys) (v : QubitVec (cohEffTotal N_s q_M q_D b_acc)) :
    let N_j := N_s + q_M
    let q_j := q_M + q_D
    let w_copy : List (CliffordTGate N_j) :=
      cnotLayerWord (cohIdxInEmb N_s q_M) (addrEmb.trans (cohSampEmb N_s q_M)) hcopy_disj
    let w_samp_j : List (CliffordTGate N_j) := embedCliffordTWord (cohSampEmb N_s q_M) w_idx ++ w_copy
    let w_F := embedCliffordTWord (effSampEmb N_j q_j b_acc) w_samp_j ++
      hadamardLayerWord (effURegEmb N_j q_j b_acc)
    let sv := (splitAddEquiv N_j (effExtraWidth q_j b_acc)).symm v
    let sj := (splitAddEquiv N_s q_M).symm sv.1
    let a_vec := (qubitVecEquivFin q_M).symm a
    evalCliffordTWord w_F v (cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s (((0, 0), 0), (a, x))) =
      if v (effFlag N_j q_j b_acc) = 0 ∧ effScratchClean v ∧ sj.2 = a_vec then
        evalCliffordTWord w_idx sj.1 (xorPatternEquiv addrEmb a_vec (e_s ((0, 0), x))) *
          (((Real.sqrt ((2 ^ b_acc : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)
      else 0 := by
  intro N_j q_j w_copy w_samp_j w_F sv sj a_vec
  have hwsamp_j_col : ∀ (w : QubitVec N_j),
      let sw := (splitAddEquiv N_s q_M).symm w
      evalCliffordTWord w_samp_j w (splitAddEquiv N_s q_M (e_s ((0, 0), x), a_vec)) =
        if sw.2 = a_vec then
          evalCliffordTWord w_idx sw.1 (xorPatternEquiv addrEmb a_vec (e_s ((0, 0), x)))
        else 0 := by
    intro w sw
    dsimp only [w_samp_j]
    rw [evalCliffordTWord_append, evalCliffordTWord_embed, evalCliffordTWord_cnotLayer]
    let z_in := splitAddEquiv N_s q_M (e_s ((0, 0), x), a_vec)
    let π_cp := cnotLayerEquiv (cohIdxInEmb N_s q_M) (addrEmb.trans (cohSampEmb N_s q_M)) hcopy_disj
    change (liftSubsetMat (cohSampEmb N_s q_M) (evalCliffordTWord w_idx) * permMat π_cp) w z_in = _
    rw [Matrix.mul_apply, Finset.sum_eq_single (π_cp z_in)]
    · rw [show permMat π_cp (π_cp z_in) z_in = 1 by simp [permMat], mul_one]
      have hcp_eq : π_cp z_in = splitAddEquiv N_s q_M (xorPatternEquiv addrEmb a_vec (e_s ((0, 0), x)), a_vec) := by
        funext u
        by_cases hlt : u.val < N_s
        · let u_s : Fin N_s := ⟨u.val, hlt⟩
          have hu_eq : u = cohSampEmb N_s q_M u_s := Fin.ext (by rw [offsetEmb_apply]; simp [u_s])
          by_cases haddr : u_s ∈ Set.range addrEmb
          · obtain ⟨r, hr⟩ := haddr
            have hu_dst : u = (addrEmb.trans (cohSampEmb N_s q_M)) r := by
              rw [hu_eq, Function.Embedding.trans_apply, hr]
            rw [hu_dst, cnotLayerEquiv_apply_dst]
            have hsrc : z_in (cohIdxInEmb N_s q_M r) = a_vec r := by
              dsimp only [z_in, splitAddEquiv, Equiv.coe_fn_mk]
              have hval : (cohIdxInEmb N_s q_M r).val = N_s + r.val := offsetEmb_apply _ _ _ _ _
              have hnl : ¬ (cohIdxInEmb N_s q_M r).val < N_s := by omega
              rw [dite_neg_ice hnl]; exact congrArg a_vec (Fin.ext (by dsimp only; omega))
            have hdst : z_in ((addrEmb.trans (cohSampEmb N_s q_M)) r) = 0 := by
              dsimp only [z_in, splitAddEquiv, Equiv.coe_fn_mk]
              have hval : ((addrEmb.trans (cohSampEmb N_s q_M)) r).val = (addrEmb r).val := by
                simp only [Function.Embedding.trans_apply, offsetEmb_apply, zero_add]
              have hl : ((addrEmb.trans (cohSampEmb N_s q_M)) r).val < N_s := by
                rw [hval]; exact (addrEmb r).isLt
              rw [dite_pos_ice hl]
              have hfin : (⟨((addrEmb.trans (cohSampEmb N_s q_M)) r).val, hl⟩ : Fin N_s) = addrEmb r :=
                Fin.ext hval
              rw [hfin]; exact hAddrZero x r
            rw [hsrc, hdst]
            dsimp only [splitAddEquiv, Equiv.coe_fn_mk]
            have hval : ((addrEmb.trans (cohSampEmb N_s q_M)) r).val = (addrEmb r).val := by
              simp only [Function.Embedding.trans_apply, offsetEmb_apply, zero_add]
            have hl : ((addrEmb.trans (cohSampEmb N_s q_M)) r).val < N_s := by
              rw [hval]; exact (addrEmb r).isLt
            rw [dite_pos_ice hl]
            have hfin : (⟨((addrEmb.trans (cohSampEmb N_s q_M)) r).val, hl⟩ : Fin N_s) = addrEmb r :=
              Fin.ext hval
            rw [hfin, xorPatternEquiv_apply_reg _ addrEmb.injective, hAddrZero x r]
          · have hout : u ∉ Set.range (addrEmb.trans (cohSampEmb N_s q_M)) := fun ⟨r, hr⟩ =>
              haddr ⟨r, (cohSampEmb N_s q_M).injective (hr.trans hu_eq)⟩
            rw [cnotLayerEquiv_apply_out _ _ _ _ hout]
            dsimp only [z_in, splitAddEquiv, Equiv.coe_fn_mk]
            rw [dite_pos_ice hlt, dite_pos_ice hlt, xorPatternEquiv_apply_out _ _ _ haddr]
        · have hout : u ∉ Set.range (addrEmb.trans (cohSampEmb N_s q_M)) := fun ⟨r, hr⟩ => by
            have hv := congrArg Fin.val hr
            simp only [Function.Embedding.trans_apply, offsetEmb_apply] at hv
            have := (addrEmb r).isLt; omega
          rw [cnotLayerEquiv_apply_out _ _ _ _ hout]
          dsimp only [z_in, splitAddEquiv, Equiv.coe_fn_mk]
          rw [dite_neg_ice hlt, dite_neg_ice hlt]
      rw [hcp_eq]
      simp only [liftSubsetMat]
      have hout_iff : (∀ u : Fin N_j, u ∉ Set.range (cohSampEmb N_s q_M) →
            w u = splitAddEquiv N_s q_M (xorPatternEquiv addrEmb a_vec (e_s ((0, 0), x)), a_vec) u) ↔
          sw.2 = a_vec := by
        constructor
        · intro h; funext r
          have hnot : cohIdxInEmb N_s q_M r ∉ Set.range (cohSampEmb N_s q_M) := fun ⟨s, hs⟩ => by
            have hv := congrArg Fin.val hs; simp only [offsetEmb_apply] at hv; have := s.isLt; omega
          have h1 := h _ hnot
          have hval : (cohIdxInEmb N_s q_M r).val = N_s + r.val := offsetEmb_apply _ _ _ _ _
          have hnl : ¬ (cohIdxInEmb N_s q_M r).val < N_s := by omega
          dsimp only [splitAddEquiv, Equiv.coe_fn_mk] at h1
          rw [dite_neg_ice hnl] at h1
          have hr_eq : (⟨(cohIdxInEmb N_s q_M r).val - N_s, by omega⟩ : Fin q_M) = r :=
            Fin.ext (by dsimp only; omega)
          rw [hr_eq] at h1
          have hw_eq : sw.2 r = w (cohIdxInEmb N_s q_M r) := by
            dsimp only [sw, splitAddEquiv, Equiv.coe_fn_symm_mk]
            exact congrArg w (Fin.ext hval.symm)
          rw [hw_eq, h1]
        · intro h u hu
          have hnl : ¬ u.val < N_s := fun hlt => hu ⟨⟨u.val, hlt⟩, Fin.ext (by rw [offsetEmb_apply]; simp)⟩
          dsimp only [splitAddEquiv, Equiv.coe_fn_mk]
          rw [dite_neg_ice hnl, ← h]
          dsimp only [sw, splitAddEquiv, Equiv.coe_fn_symm_mk]
          exact congrArg w (Fin.ext (by dsimp only; omega))
      by_cases hsw : sw.2 = a_vec
      · rw [ite_pos_ice (hout_iff.mpr hsw), ite_pos_ice hsw]
        have hw1 : (fun r : Fin N_s => w (cohSampEmb N_s q_M r)) = sw.1 := funext fun r => by
          dsimp only [sw, splitAddEquiv, Equiv.coe_fn_symm_mk]
          exact congrArg w (Fin.ext (by rw [offsetEmb_apply]; simp))
        have hw2 : (fun r : Fin N_s =>
            splitAddEquiv N_s q_M (xorPatternEquiv addrEmb a_vec (e_s ((0, 0), x)), a_vec) (cohSampEmb N_s q_M r)) =
            xorPatternEquiv addrEmb a_vec (e_s ((0, 0), x)) := funext fun r => by
          dsimp only [splitAddEquiv, Equiv.coe_fn_mk]
          have hval : (cohSampEmb N_s q_M r).val = r.val := by rw [offsetEmb_apply]; simp
          have hl : (cohSampEmb N_s q_M r).val < N_s := by rw [hval]; exact r.isLt
          rw [dite_pos_ice hl]
          exact congrArg (xorPatternEquiv addrEmb a_vec (e_s ((0, 0), x))) (Fin.ext hval)
        rw [hw1, hw2]
      · rw [ite_neg_ice (mt hout_iff.mp hsw), ite_neg_ice hsw]
    · intro u _ hu
      rw [show permMat π_cp u z_in = 0 by simp [permMat, hu], mul_zero]
    · simp
  let z0 := cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s (((0, 0), 0), (a, x))
  have hF_mul : evalCliffordTWord w_F = liftSubsetMat (effSampEmb N_j q_j b_acc) (evalCliffordTWord w_samp_j) *
      evalCliffordTWord (hadamardLayerWord (effURegEmb N_j q_j b_acc)) := by
    dsimp only [w_F]; rw [evalCliffordTWord_append, evalCliffordTWord_embed]
  rw [hF_mul, Matrix.mul_apply]
  let w_mid : QubitVec (effTotal N_j q_j b_acc) :=
    fun u => if u.val < N_j then z0 u else v u
  have hmid_only : ∀ w : QubitVec (effTotal N_j q_j b_acc), w ≠ w_mid →
      liftSubsetMat (effSampEmb N_j q_j b_acc) (evalCliffordTWord w_samp_j) v w *
        evalCliffordTWord (hadamardLayerWord (effURegEmb N_j q_j b_acc)) w z0 = 0 := by
    intro w hw
    by_cases h1 : ∀ u, u ∉ Set.range (effSampEmb N_j q_j b_acc) → v u = w u
    · by_cases h2 : ∀ u, u ∉ Set.range (effURegEmb N_j q_j b_acc) → w u = z0 u
      · exfalso; apply hw; funext u
        by_cases hlt : u.val < N_j
        · simp only [w_mid, hlt, ↓reduceIte]
          exact h2 u fun ⟨r, hr⟩ => by
            have hv := congrArg Fin.val hr; rw [offsetEmb_apply] at hv; omega
        · simp only [w_mid, hlt, ↓reduceIte]
          exact (h1 u fun ⟨r, hr⟩ => by
            have hv := congrArg Fin.val hr; rw [offsetEmb_apply] at hv; have := r.isLt; omega).symm
      · rw [evalCliffordTWord_hadamardLayer _ (effURegEmb N_j q_j b_acc).injective, ite_neg_ice h2, mul_zero]
    · simp only [liftSubsetMat, ite_neg_ice h1, zero_mul]
  rw [Finset.sum_eq_single w_mid (fun w _ hw => hmid_only w hw) (by simp)]
  have h1_out : ∀ u, u ∉ Set.range (effSampEmb N_j q_j b_acc) → v u = w_mid u := fun u hu => by
    have hnl : ¬ u.val < N_j := fun hlt => hu ⟨⟨u.val, hlt⟩, Fin.ext (by rw [offsetEmb_apply]; simp)⟩
    simp [w_mid, hnl]
  have hz0_ge : ∀ u : Fin (effTotal N_j q_j b_acc), ¬ u.val < N_j → z0 u = 0 := fun u hu => by
    have hu' : ¬ u.val < N_s + q_M := hu
    change (if h : u.val < N_s + q_M then _ else (0 : QubitVec _) _) = 0
    rw [dite_neg_ice hu']; rfl
  have h2_out_iff : (∀ u, u ∉ Set.range (effURegEmb N_j q_j b_acc) → w_mid u = z0 u) ↔
      (v (effFlag N_j q_j b_acc) = 0 ∧ effScratchClean v) := by
    constructor
    · intro h
      have hget : ∀ u : Fin (effTotal N_j q_j b_acc), N_j + b_acc ≤ u.val → v u = 0 := fun u hu => by
        have hnotu : u ∉ Set.range (effURegEmb N_j q_j b_acc) := fun ⟨r, hr⟩ => by
          have hv := congrArg Fin.val hr; rw [offsetEmb_apply] at hv; have := r.isLt; omega
        have h1 := h u hnotu
        have hnl : ¬ u.val < N_j := by omega
        rw [show w_mid u = v u by simp [w_mid, hnl], hz0_ge u hnl] at h1
        exact h1
      exact ⟨hget _ (by simp),
        ⟨fun r => hget _ (by rw [offsetEmb_apply]; omega),
         hget _ (by simp; omega),
         fun r => hget _ (by rw [offsetEmb_apply]; omega),
         hget _ (by simp; omega),
         fun r => hget _ (by rw [offsetEmb_apply]; omega),
         hget _ (by simp; omega),
         hget _ (by simp; omega)⟩⟩
    · rintro ⟨hfl, ⟨hyA, hyM, hkR, hcmp, hbor, hs1, hs2⟩⟩ u hu
      by_cases hlt : u.val < N_j
      · simp [w_mid, hlt]
      · rw [show w_mid u = v u by simp [w_mid, hlt], hz0_ge u hlt]
        have hge : N_j + b_acc ≤ u.val := by
          by_contra hlt2
          apply hu; refine ⟨⟨u.val - N_j, by omega⟩, Fin.ext ?_⟩
          rw [offsetEmb_apply]; dsimp only; omega
        by_cases h1 : u.val = N_j + b_acc
        · exact (show u = effFlag N_j q_j b_acc from Fin.ext h1) ▸ hfl
        · by_cases h2 : u.val < N_j + b_acc + 1 + q_j
          · exact (show u = effYAncEmb N_j q_j b_acc ⟨u.val - (N_j + b_acc + 1), by omega⟩ from
              Fin.ext (by rw [offsetEmb_apply]; dsimp only; omega)) ▸ hyA _
          · by_cases h3 : u.val = N_j + b_acc + 1 + q_j
            · exact (show u = effYMatch N_j q_j b_acc from Fin.ext h3) ▸ hyM
            · by_cases h4 : u.val < N_j + b_acc + 1 + q_j + 1 + b_acc
              · exact (show u = effKRegEmb N_j q_j b_acc ⟨u.val - (N_j + b_acc + 1 + q_j + 1), by omega⟩ from
                  Fin.ext (by rw [offsetEmb_apply]; dsimp only; omega)) ▸ hkR _
              · by_cases h5 : u.val = N_j + b_acc + 1 + q_j + 1 + b_acc
                · exact (show u = effCmpOut N_j q_j b_acc from Fin.ext h5) ▸ hcmp
                · by_cases h6 : u.val < N_j + b_acc + 1 + q_j + 1 + b_acc + 1 + (b_acc + 1)
                  · exact (show u = effBorEmb N_j q_j b_acc ⟨u.val - (N_j + b_acc + 1 + q_j + 1 + b_acc + 1), by omega⟩ from
                      Fin.ext (by rw [offsetEmb_apply]; dsimp only; omega)) ▸ hbor _
                  · by_cases h7 : u.val = N_j + b_acc + 1 + q_j + 1 + b_acc + 1 + (b_acc + 1)
                    · exact (show u = effS1 N_j q_j b_acc from Fin.ext h7) ▸ hs1
                    · have hu_lt := u.isLt; unfold effTotal effExtraWidth at hu_lt
                      exact (show u = effS2 N_j q_j b_acc from Fin.ext (by dsimp only [effS2]; omega)) ▸ hs2
  rw [evalCliffordTWord_hadamardLayer _ (effURegEmb N_j q_j b_acc).injective]
  by_cases hclean : v (effFlag N_j q_j b_acc) = 0 ∧ effScratchClean v
  · rw [ite_pos_ice (h2_out_iff.mpr hclean)]
    simp only [liftSubsetMat, ite_pos_ice h1_out]
    have hz0_u : ∀ r : Fin b_acc, z0 (effURegEmb N_j q_j b_acc r) = 0 := fun r => by
      have hnl : ¬ (effURegEmb N_j q_j b_acc r).val < N_j := by rw [offsetEmb_apply]; omega
      exact hz0_ge _ hnl
    have hpow0 : ∑ r : Fin b_acc, (w_mid (effURegEmb N_j q_j b_acc r)).val *
        (z0 (effURegEmb N_j q_j b_acc r)).val = 0 :=
      Finset.sum_eq_zero fun r _ => by rw [hz0_u r]; simp
    rw [hpow0, pow_zero, mul_one]
    have hv_samp : (fun r : Fin N_j => v (effSampEmb N_j q_j b_acc r)) = sv.1 := funext fun r => by
      dsimp only [sv, splitAddEquiv, Equiv.coe_fn_symm_mk]
      exact congrArg v (Fin.ext (by rw [offsetEmb_apply]; simp))
    have hw_samp : (fun r : Fin N_j => w_mid (effSampEmb N_j q_j b_acc r)) =
        splitAddEquiv N_s q_M (e_s ((0, 0), x), a_vec) := funext fun r => by
      have hval : (effSampEmb N_j q_j b_acc r).val = r.val := by rw [offsetEmb_apply]; simp
      have hlt : (effSampEmb N_j q_j b_acc r).val < N_j := by rw [hval]; exact r.isLt
      have hlt' : (effSampEmb (N_s + q_M) (q_M + q_D) b_acc r).val < N_s + q_M := hlt
      dsimp only [w_mid]
      rw [ite_pos_ice hlt]
      change (if h : (effSampEmb (N_s + q_M) (q_M + q_D) b_acc r).val < N_s + q_M then
        splitAddEquiv N_s q_M (e_s ((0, 0), x), a_vec) ⟨(effSampEmb (N_s + q_M) (q_M + q_D) b_acc r).val, h⟩
        else _) = _
      rw [dite_pos_ice hlt']
      exact congrArg (splitAddEquiv N_s q_M (e_s ((0, 0), x), a_vec)) (Fin.ext hval)
    rw [hv_samp, hw_samp, hwsamp_j_col sv.1]
    by_cases hsj : sj.2 = a_vec
    · rw [ite_pos_ice hsj, ite_pos_ice ⟨hclean.1, hclean.2, hsj⟩]
    · rw [ite_neg_ice hsj, ite_neg_ice (fun h => hsj h.2.2), zero_mul]
  · rw [ite_neg_ice (mt h2_out_iff.mp hclean), ite_neg_ice (fun h => hclean ⟨h.1, h.2.1⟩), mul_zero]

/-- Shared single-`v` summand for `cohEff_term` and `cohEff_collapse`, keeping `Decidable`
    instances syntactically identical across the boundary. -/
private noncomputable def cohEffTermVal {w_anc q_M q_D N_s b_acc : ℕ} {d_sys : Type}
    [Fintype d_sys] [DecidableEq d_sys]
    (e_s : (QubitVec w_anc × Fin (2 ^ q_D)) × d_sys ≃ QubitVec N_s)
    (addrEmb : Fin q_M ↪ Fin N_s) (yEmb : Fin q_D ↪ Fin N_s)
    (w_idx : List (CliffordTGate N_s))
    (acc_j : Fin (2 ^ (q_M + q_D)) → ℕ) (flipOnReject : Bool)
    (a₁ a₂ : Fin (2 ^ q_M)) (x₁ x₂ : d_sys) (v : QubitVec (cohEffTotal N_s q_M q_D b_acc)) : ℂ :=
  let N_j := N_s + q_M
  let q_j := q_M + q_D
  let yReg_j := (cohJointYEmb yEmb).trans (effSampEmb N_j q_j b_acc)
  let sv := (splitAddEquiv N_j (effExtraWidth q_j b_acc)).symm v
  let sj := (splitAddEquiv N_s q_M).symm sv.1
  if a₁ = a₂ ∧ v (effFlag N_j q_j b_acc) = 0 ∧ effScratchClean v ∧
      sj.2 = (qubitVecEquivFin q_M).symm a₁ ∧
      (let ay_v := qubitVecEquivFin q_j (fun r => v (yReg_j r))
       let u_v := qubitVecToNat (fun r => v (effURegEmb N_j q_j b_acc r))
       if flipOnReject then u_v < acc_j ay_v else acc_j ay_v ≤ u_v) then
    let a_vec := (qubitVecEquivFin q_M).symm a₁
    star (evalCliffordTWord w_idx sj.1 (xorPatternEquiv addrEmb a_vec (e_s ((0, 0), x₁)))) *
      evalCliffordTWord w_idx sj.1 (xorPatternEquiv addrEmb a_vec (e_s ((0, 0), x₂))) *
      (((2 ^ b_acc : ℕ) : ℝ)⁻¹ : ℂ)
  else 0

private lemma cohEffTermVal_of_ne {w_anc q_M q_D N_s b_acc : ℕ} {d_sys : Type}
    [Fintype d_sys] [DecidableEq d_sys]
    (e_s : (QubitVec w_anc × Fin (2 ^ q_D)) × d_sys ≃ QubitVec N_s)
    (addrEmb : Fin q_M ↪ Fin N_s) (yEmb : Fin q_D ↪ Fin N_s)
    (w_idx : List (CliffordTGate N_s))
    (acc_j : Fin (2 ^ (q_M + q_D)) → ℕ) (flipOnReject : Bool)
    {a₁ a₂ : Fin (2 ^ q_M)} (hne : a₁ ≠ a₂) (x₁ x₂ : d_sys)
    (v : QubitVec (cohEffTotal N_s q_M q_D b_acc)) :
    cohEffTermVal e_s addrEmb yEmb w_idx acc_j flipOnReject a₁ a₂ x₁ x₂ v = 0 := by
  dsimp only [cohEffTermVal]
  exact ite_neg_ice (fun h => hne h.1)

/-- Step 3b helper for `evalCliffordTWord_coherentIndexedEffectWord`:
    collapses the `(ex, a_z, z)` sum at fixed `(av, y)` to the dyadic acceptance fraction times the
    unprojected `z` sum. -/
private lemma cohEff_collapse {M w_anc q_M q_D N_s b_acc : ℕ} {d_sys : Type}
    [Fintype d_sys] [DecidableEq d_sys]
    (hqM : M ≤ 2 ^ q_M)
    (e_s : (QubitVec w_anc × Fin (2 ^ q_D)) × d_sys ≃ QubitVec N_s)
    (addrEmb : Fin q_M ↪ Fin N_s) (yEmb : Fin q_D ↪ Fin N_s)
    (hyEmb : ∀ av y x r, e_s ((av, y), x) (yEmb r) = (qubitVecEquivFin q_D).symm y r)
    (w_idx : List (CliffordTGate N_s))
    (acc : Fin M → Fin (2 ^ q_D) → ℕ) (hacc : ∀ i y, acc i y ≤ 2 ^ b_acc) (flipOnReject : Bool)
    (a₁ : Fin (2 ^ q_M)) (x₁ x₂ : d_sys) (av : QubitVec w_anc) (y : Fin (2 ^ q_D)) :
    let q_j := q_M + q_D
    let acc_pad : Fin (2 ^ q_M) → Fin (2 ^ q_D) → ℕ := padAccTable M hqM acc
    let acc_j : Fin (2 ^ q_j) → ℕ :=
      fun ay => acc_pad ((jointIdxEquiv q_M q_D).symm ay).1 ((jointIdxEquiv q_M q_D).symm ay).2
    let a1_vec := (qubitVecEquivFin q_M).symm a₁
    (∑ ex : QubitVec (effExtraWidth q_j b_acc), ∑ a_z : Fin (2 ^ q_M), ∑ z : d_sys,
      cohEffTermVal e_s addrEmb yEmb w_idx acc_j flipOnReject a₁ a₁ x₁ x₂
        (cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s (((av, y), ex), (a_z, z)))) =
    (((if flipOnReject then (acc_pad a₁ y : ℝ) else ((2 ^ b_acc - acc_pad a₁ y : ℕ) : ℝ)) /
        ((2 ^ b_acc : ℕ) : ℝ) : ℝ) : ℂ) *
      ∑ z : d_sys,
        star (evalCliffordTWord w_idx (e_s ((av, y), z)) (xorPatternEquiv addrEmb a1_vec (e_s ((0, 0), x₁)))) *
          evalCliffordTWord w_idx (e_s ((av, y), z)) (xorPatternEquiv addrEmb a1_vec (e_s ((0, 0), x₂))) := by
  intro q_j acc_pad acc_j a1_vec
  let N_j := N_s + q_M
  let yEmb_j : Fin q_j ↪ Fin N_j := cohJointYEmb yEmb
  let yReg_j : Fin q_j ↪ Fin (effTotal N_j q_j b_acc) := yEmb_j.trans (effSampEmb N_j q_j b_acc)
  dsimp only [cohEffTermVal]
  let mkEx : QubitVec b_acc → QubitVec (effExtraWidth q_j b_acc) :=
    fun uv r => if h : r.val < b_acc then uv ⟨r.val, h⟩ else 0
  have hclean_ex_iff : ∀ (ex : QubitVec (effExtraWidth q_j b_acc)) (a_z : Fin (2 ^ q_M)) (z : d_sys),
      let v := cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s (((av, y), ex), (a_z, z))
      (v (effFlag N_j q_j b_acc) = 0 ∧ effScratchClean v) ↔
        ex = mkEx (fun r => ex ⟨r.val, by unfold effExtraWidth; have := r.isLt; omega⟩) := by
    intro ex a_z z v
    have hv_ex : ∀ r : Fin (effExtraWidth q_j b_acc),
        v ⟨N_j + r.val, by dsimp only [N_j, q_j]; unfold cohEffTotal effTotal; omega⟩ = ex r := fun r => by
      have hnl : ¬ (N_s + q_M + r.val) < N_s + q_M := by omega
      change (if h : (N_s + q_M + r.val) < N_s + q_M then _ else ex ⟨N_s + q_M + r.val - (N_s + q_M), _⟩) = ex r
      rw [dite_neg_ice hnl]
      exact congrArg ex (Fin.ext (by dsimp only; omega))
    constructor
    · rintro ⟨hfl, ⟨hyA, hyM, hkR, hcmp, hbor, hs1, hs2⟩⟩
      funext r
      by_cases hlt : r.val < b_acc
      · simp only [mkEx, hlt, ↓reduceDIte]
      · simp only [mkEx, hlt, ↓reduceDIte]
        rw [← hv_ex r]
        by_cases h1 : r.val = b_acc
        · exact (show (⟨N_j + r.val, _⟩ : Fin (effTotal N_j q_j b_acc)) = effFlag N_j q_j b_acc from
            Fin.ext (by dsimp only; omega)) ▸ hfl
        · by_cases h2 : r.val < b_acc + 1 + q_j
          · exact (show (⟨N_j + r.val, _⟩ : Fin (effTotal N_j q_j b_acc)) =
              effYAncEmb N_j q_j b_acc ⟨r.val - (b_acc + 1), by omega⟩ from
              Fin.ext (by rw [offsetEmb_apply]; dsimp only; omega)) ▸ hyA _
          · by_cases h3 : r.val = b_acc + 1 + q_j
            · exact (show (⟨N_j + r.val, _⟩ : Fin (effTotal N_j q_j b_acc)) = effYMatch N_j q_j b_acc from
                Fin.ext (by dsimp only; omega)) ▸ hyM
            · by_cases h4 : r.val < b_acc + 1 + q_j + 1 + b_acc
              · exact (show (⟨N_j + r.val, _⟩ : Fin (effTotal N_j q_j b_acc)) =
                  effKRegEmb N_j q_j b_acc ⟨r.val - (b_acc + 1 + q_j + 1), by omega⟩ from
                  Fin.ext (by rw [offsetEmb_apply]; dsimp only; omega)) ▸ hkR _
              · by_cases h5 : r.val = b_acc + 1 + q_j + 1 + b_acc
                · exact (show (⟨N_j + r.val, _⟩ : Fin (effTotal N_j q_j b_acc)) = effCmpOut N_j q_j b_acc from
                    Fin.ext (by dsimp only; omega)) ▸ hcmp
                · by_cases h6 : r.val < b_acc + 1 + q_j + 1 + b_acc + 1 + (b_acc + 1)
                  · exact (show (⟨N_j + r.val, _⟩ : Fin (effTotal N_j q_j b_acc)) =
                      effBorEmb N_j q_j b_acc ⟨r.val - (b_acc + 1 + q_j + 1 + b_acc + 1), by omega⟩ from
                      Fin.ext (by rw [offsetEmb_apply]; dsimp only; omega)) ▸ hbor _
                  · by_cases h7 : r.val = b_acc + 1 + q_j + 1 + b_acc + 1 + (b_acc + 1)
                    · exact (show (⟨N_j + r.val, _⟩ : Fin (effTotal N_j q_j b_acc)) = effS1 N_j q_j b_acc from
                        Fin.ext (by dsimp only; omega)) ▸ hs1
                    · have hr_lt := r.isLt; unfold effExtraWidth at hr_lt
                      exact (show (⟨N_j + r.val, _⟩ : Fin (effTotal N_j q_j b_acc)) = effS2 N_j q_j b_acc from
                        Fin.ext (by dsimp only; omega)) ▸ hs2
    · intro hex
      have hget : ∀ (u : Fin (effTotal N_j q_j b_acc)), N_j + b_acc ≤ u.val → v u = 0 := fun u hu => by
        have hk : u.val - N_j < effExtraWidth q_j b_acc := by
          have := u.isLt; unfold effTotal at this; omega
        have heq_u : u = ⟨N_j + (u.val - N_j), by unfold effTotal; omega⟩ := Fin.ext (by dsimp only; omega)
        rw [heq_u, hv_ex ⟨u.val - N_j, hk⟩, hex]
        simp [mkEx, show ¬ u.val - N_j < b_acc by omega]
      exact ⟨hget _ (by simp),
        ⟨fun r => hget _ (by rw [offsetEmb_apply]; omega),
         hget _ (by simp; omega),
         fun r => hget _ (by rw [offsetEmb_apply]; omega),
         hget _ (by simp; omega),
         fun r => hget _ (by rw [offsetEmb_apply]; omega),
         hget _ (by simp; omega),
         hget _ (by simp; omega)⟩⟩
  have hmkEx_inj : Function.Injective mkEx := fun u1 u2 h => funext fun r => by
    have hr := congrFun h ⟨r.val, by unfold effExtraWidth; have := r.isLt; omega⟩
    simpa [mkEx, r.isLt] using hr
  have hyReg_eval : ∀ (ex : QubitVec (effExtraWidth q_j b_acc)) (a_z : Fin (2 ^ q_M)) (z : d_sys),
      let v := cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s (((av, y), ex), (a_z, z))
      qubitVecEquivFin q_j (fun r => v (yReg_j r)) = jointIdxEquiv q_M q_D (a_z, y) := by
    intro ex a_z z v
    dsimp only [jointIdxEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map]
    congr 1; funext r
    have hval_j : (effSampEmb (N_s + q_M) (q_M + q_D) b_acc (yEmb_j r)).val = (yEmb_j r).val := by
      rw [offsetEmb_apply]; simp
    have hlt_j : (effSampEmb (N_s + q_M) (q_M + q_D) b_acc (yEmb_j r)).val < N_s + q_M := by
      rw [hval_j]; exact (yEmb_j r).isLt
    change (if h : (effSampEmb (N_s + q_M) (q_M + q_D) b_acc (yEmb_j r)).val < N_s + q_M then
        splitAddEquiv N_s q_M (e_s ((av, y), z), (qubitVecEquivFin q_M).symm a_z)
          ⟨(effSampEmb (N_s + q_M) (q_M + q_D) b_acc (yEmb_j r)).val, h⟩
      else ex _) = splitAddEquiv q_M q_D ((qubitVecEquivFin q_M).symm a_z, (qubitVecEquivFin q_D).symm y) r
    rw [dite_pos_ice hlt_j]
    have hfin_j : (⟨(effSampEmb (N_s + q_M) (q_M + q_D) b_acc (yEmb_j r)).val, hlt_j⟩ : Fin (N_s + q_M)) = yEmb_j r :=
      Fin.ext hval_j
    rw [hfin_j]
    dsimp only [splitAddEquiv, Equiv.coe_fn_mk]
    by_cases hr : r.val < q_M
    · have hy_r : yEmb_j r = cohIdxInEmb N_s q_M ⟨r.val, hr⟩ := by
        change (if h : r.val < q_M then cohIdxInEmb N_s q_M ⟨r.val, h⟩ else _) = _
        rw [dite_pos_ice hr]
      rw [hy_r]
      have hval_i : (cohIdxInEmb N_s q_M ⟨r.val, hr⟩).val = N_s + r.val := offsetEmb_apply _ _ _ _ _
      have hnl : ¬ (cohIdxInEmb N_s q_M ⟨r.val, hr⟩).val < N_s := by omega
      rw [dite_neg_ice hnl, dite_pos_ice hr]
      exact congrArg ((qubitVecEquivFin q_M).symm a_z) (Fin.ext (by dsimp only; omega))
    · have hy_r : yEmb_j r = cohSampEmb N_s q_M (yEmb ⟨r.val - q_M, by omega⟩) := by
        change (if h : r.val < q_M then _ else cohSampEmb N_s q_M (yEmb ⟨r.val - q_M, _⟩)) = _
        rw [dite_neg_ice hr]
      rw [hy_r]
      have hval_s : (cohSampEmb N_s q_M (yEmb ⟨r.val - q_M, by omega⟩)).val = (yEmb ⟨r.val - q_M, by omega⟩).val := by
        rw [offsetEmb_apply]; simp
      have hls : (cohSampEmb N_s q_M (yEmb ⟨r.val - q_M, by omega⟩)).val < N_s := by
        rw [hval_s]; exact (yEmb ⟨r.val - q_M, by omega⟩).isLt
      rw [dite_pos_ice hls, dite_neg_ice hr]
      have hfin_s : (⟨(cohSampEmb N_s q_M (yEmb ⟨r.val - q_M, by omega⟩)).val, hls⟩ : Fin N_s) =
          yEmb ⟨r.val - q_M, by omega⟩ := Fin.ext hval_s
      rw [hfin_s, hyEmb av y z]
  have ha_only : ∀ (ex : QubitVec (effExtraWidth q_j b_acc)),
      (∑ a_z : Fin (2 ^ q_M), ∑ z : d_sys,
        let v := cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s (((av, y), ex), (a_z, z))
        let sv := (splitAddEquiv N_j (effExtraWidth q_j b_acc)).symm v
        let sj := (splitAddEquiv N_s q_M).symm sv.1
        if a₁ = a₁ ∧ v (effFlag N_j q_j b_acc) = 0 ∧ effScratchClean v ∧
            sj.2 = a1_vec ∧
            (let ay_v := qubitVecEquivFin q_j (fun r => v (yReg_j r))
             let u_v := qubitVecToNat (fun r => v (effURegEmb N_j q_j b_acc r))
             if flipOnReject then u_v < acc_j ay_v else acc_j ay_v ≤ u_v) then
          star (evalCliffordTWord w_idx sj.1 (xorPatternEquiv addrEmb a1_vec (e_s ((0, 0), x₁)))) *
            evalCliffordTWord w_idx sj.1 (xorPatternEquiv addrEmb a1_vec (e_s ((0, 0), x₂))) *
            (((2 ^ b_acc : ℕ) : ℝ)⁻¹ : ℂ)
        else 0) =
      ∑ z : d_sys,
        let v := cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s (((av, y), ex), (a₁, z))
        if v (effFlag N_j q_j b_acc) = 0 ∧ effScratchClean v ∧
            (let u_v := qubitVecToNat (fun r => v (effURegEmb N_j q_j b_acc r))
             if flipOnReject then u_v < acc_pad a₁ y else acc_pad a₁ y ≤ u_v) then
          star (evalCliffordTWord w_idx (e_s ((av, y), z)) (xorPatternEquiv addrEmb a1_vec (e_s ((0, 0), x₁)))) *
            evalCliffordTWord w_idx (e_s ((av, y), z)) (xorPatternEquiv addrEmb a1_vec (e_s ((0, 0), x₂))) *
            (((2 ^ b_acc : ℕ) : ℝ)⁻¹ : ℂ)
        else 0 := by
    intro ex
    rw [Finset.sum_eq_single a₁]
    · refine Finset.sum_congr rfl fun z _ => ?_
      have hsj : (splitAddEquiv N_s q_M).symm
          ((splitAddEquiv N_j (effExtraWidth q_j b_acc)).symm
            (cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s (((av, y), ex), (a₁, z)))).1 =
          (e_s ((av, y), z), a1_vec) := by
        dsimp only [cohEffSplitEquiv, Equiv.coe_fn_mk, N_j, q_j, a1_vec]
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      have hay : acc_j (qubitVecEquivFin q_j (fun r =>
          (cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s (((av, y), ex), (a₁, z))) (yReg_j r))) =
          acc_pad a₁ y := by
        rw [hyReg_eval]; simp [acc_j]
      simp only [hsj, hay, true_and]
    · intro a_z _ haz
      refine Finset.sum_eq_zero fun z _ => ?_
      have hsj2 : ((splitAddEquiv N_s q_M).symm
          ((splitAddEquiv N_j (effExtraWidth q_j b_acc)).symm
            (cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s (((av, y), ex), (a_z, z)))).1).2 ≠
          a1_vec := by
        dsimp only [cohEffSplitEquiv, Equiv.coe_fn_mk, N_j, q_j, a1_vec]
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        exact fun h => haz ((qubitVecEquivFin q_M).symm.injective h)
      rw [ite_neg_ice (fun h => hsj2 h.2.2.2.1)]
    · simp
  refine (Finset.sum_congr rfl fun ex _ => ha_only ex).trans ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hsub : ∀ ex ∈ Finset.univ, ex ∉ Finset.univ.image mkEx →
      (let v := cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s (((av, y), ex), (a₁, z))
       if v (effFlag N_j q_j b_acc) = 0 ∧ effScratchClean v ∧
           (let u_v := qubitVecToNat (fun r => v (effURegEmb N_j q_j b_acc r))
            if flipOnReject then u_v < acc_pad a₁ y else acc_pad a₁ y ≤ u_v) then
         star (evalCliffordTWord w_idx (e_s ((av, y), z)) (xorPatternEquiv addrEmb a1_vec (e_s ((0, 0), x₁)))) *
           evalCliffordTWord w_idx (e_s ((av, y), z)) (xorPatternEquiv addrEmb a1_vec (e_s ((0, 0), x₂))) *
           (((2 ^ b_acc : ℕ) : ℝ)⁻¹ : ℂ)
       else 0) = 0 := by
    intro ex _ hnot
    let v := cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s (((av, y), ex), (a₁, z))
    have hnc : ¬ (v (effFlag N_j q_j b_acc) = 0 ∧ effScratchClean v) := by
      intro hc
      exact hnot (Finset.mem_image.mpr
        ⟨fun r => ex ⟨r.val, by unfold effExtraWidth; have := r.isLt; omega⟩,
          Finset.mem_univ _, ((hclean_ex_iff ex a₁ z).mp hc).symm⟩)
    exact ite_neg_ice fun h => hnc ⟨h.1, h.2.1⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image mkEx)) hsub,
    Finset.sum_image (fun _ _ _ _ h => hmkEx_inj h)]
  have huv_eq : ∀ uv : QubitVec b_acc,
      (fun r => (cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s (((av, y), mkEx uv), (a₁, z)))
        (effURegEmb N_j q_j b_acc r)) = uv := fun uv => funext fun r => by
    have hval_u : (effURegEmb (N_s + q_M) (q_M + q_D) b_acc r).val = (N_s + q_M) + r.val :=
      offsetEmb_apply _ _ _ _ _
    have hnl : ¬ (effURegEmb (N_s + q_M) (q_M + q_D) b_acc r).val < N_s + q_M := by omega
    change (if h : (effURegEmb (N_s + q_M) (q_M + q_D) b_acc r).val < N_s + q_M then _ else
      mkEx uv ⟨(effURegEmb (N_s + q_M) (q_M + q_D) b_acc r).val - (N_s + q_M), _⟩) = uv r
    rw [dite_neg_ice hnl]
    have hlt : (effURegEmb (N_s + q_M) (q_M + q_D) b_acc r).val - (N_s + q_M) < b_acc := by
      have := r.isLt; omega
    simp only [mkEx, hlt, ↓reduceDIte]
    exact congrArg uv (Fin.ext (by dsimp only; omega))
  have hcl_mk : ∀ uv : QubitVec b_acc,
      (cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s (((av, y), mkEx uv), (a₁, z)))
        (effFlag N_j q_j b_acc) = 0 ∧
      effScratchClean (cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s (((av, y), mkEx uv), (a₁, z))) :=
    fun uv => (hclean_ex_iff (mkEx uv) a₁ z).mpr (by
      funext r; by_cases hlt : r.val < b_acc <;> simp [mkEx, hlt])
  have hsum_u : (∑ uv : QubitVec b_acc,
      if (if flipOnReject then qubitVecToNat uv < acc_pad a₁ y else acc_pad a₁ y ≤ qubitVecToNat uv) then
        star (evalCliffordTWord w_idx (e_s ((av, y), z)) (xorPatternEquiv addrEmb a1_vec (e_s ((0, 0), x₁)))) *
          evalCliffordTWord w_idx (e_s ((av, y), z)) (xorPatternEquiv addrEmb a1_vec (e_s ((0, 0), x₂))) *
          (((2 ^ b_acc : ℕ) : ℝ)⁻¹ : ℂ)
      else 0) =
      (((if flipOnReject then (acc_pad a₁ y : ℝ) else ((2 ^ b_acc - acc_pad a₁ y : ℕ) : ℝ)) /
          ((2 ^ b_acc : ℕ) : ℝ) : ℝ) : ℂ) *
        (star (evalCliffordTWord w_idx (e_s ((av, y), z)) (xorPatternEquiv addrEmb a1_vec (e_s ((0, 0), x₁)))) *
          evalCliffordTWord w_idx (e_s ((av, y), z)) (xorPatternEquiv addrEmb a1_vec (e_s ((0, 0), x₂)))) := by
    rw [← Equiv.sum_comp (qubitVecEquivFin b_acc).symm]
    have hcard : ((Finset.univ.filter (fun u : Fin (2 ^ b_acc) =>
        if flipOnReject then u.val < acc_pad a₁ y else acc_pad a₁ y ≤ u.val)).card : ℕ) =
        if flipOnReject then acc_pad a₁ y else 2 ^ b_acc - acc_pad a₁ y := by
      have hle := padAccTable_le hqM acc hacc a₁ y
      cases flipOnReject with
      | true =>
          simp only [↓reduceIte]
          rw [show (Finset.univ.filter (fun u : Fin (2 ^ b_acc) => u.val < acc_pad a₁ y)) =
              (Finset.range (acc_pad a₁ y)).attach.image
                (fun k => (⟨k.1, lt_of_lt_of_le (Finset.mem_range.mp k.2) hle⟩ : Fin (2 ^ b_acc))) from by
            ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Subtype.exists, Finset.mem_range]
            constructor
            · intro hu; exact ⟨u.val, hu, Fin.ext rfl⟩
            · rintro ⟨k, hk, rfl⟩; exact hk]
          rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
            Finset.card_attach, Finset.card_range]
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hcompl : (Finset.univ.filter (fun u : Fin (2 ^ b_acc) => acc_pad a₁ y ≤ u.val)).card +
              (Finset.univ.filter (fun u : Fin (2 ^ b_acc) => u.val < acc_pad a₁ y)).card = 2 ^ b_acc := by
            have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 ^ b_acc))))
              (fun u => acc_pad a₁ y ≤ u.val)
            simp only [Finset.card_univ, Fintype.card_fin, not_le] at h1
            exact h1
          have hlt_c : (Finset.univ.filter (fun u : Fin (2 ^ b_acc) => u.val < acc_pad a₁ y)).card = acc_pad a₁ y := by
            rw [show (Finset.univ.filter (fun u : Fin (2 ^ b_acc) => u.val < acc_pad a₁ y)) =
                (Finset.range (acc_pad a₁ y)).attach.image
                  (fun k => (⟨k.1, lt_of_lt_of_le (Finset.mem_range.mp k.2) hle⟩ : Fin (2 ^ b_acc))) from by
              ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_attach, Subtype.exists, Finset.mem_range]
              constructor
              · intro hu; exact ⟨u.val, hu, Fin.ext rfl⟩
              · rintro ⟨k, hk, rfl⟩; exact hk]
            rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
              Finset.card_attach, Finset.card_range]
          omega
    have hconv : ∀ u : Fin (2 ^ b_acc), qubitVecToNat ((qubitVecEquivFin b_acc).symm u) = u.val := fun u => by
      dsimp only [qubitVecEquivFin, Equiv.coe_fn_symm_mk]
      rw [qubitVecToNat_natToQubitVec, Nat.mod_eq_of_lt u.isLt]
    simp_rw [hconv]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard]
    cases flipOnReject <;>
      simp only [↓reduceIte, Bool.false_eq_true, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv,
        Complex.ofReal_natCast] <;>
      ring
  refine (Finset.sum_congr rfl fun uv _ => ?_).trans hsum_u
  dsimp only
  rw [huv_eq uv]
  by_cases hc : if flipOnReject then qubitVecToNat uv < acc_pad a₁ y else acc_pad a₁ y ≤ qubitVecToNat uv
  · rw [ite_pos_ice ⟨(hcl_mk uv).1, (hcl_mk uv).2, hc⟩, ite_pos_ice hc]
  · rw [ite_neg_ice (fun h => hc h.2.2), ite_neg_ice hc]

/-- Step 3a helper for `evalCliffordTWord_coherentIndexedEffectWord`:
    evaluates a single `v`-term of `Fᴴ * permMat π_flip * F` at `(a₁, x₁), (a₂, x₂)`. -/
private lemma cohEff_term {w_anc q_M q_D N_s b_acc : ℕ} {d_sys : Type}
    [Fintype d_sys] [DecidableEq d_sys]
    (e_s : (QubitVec w_anc × Fin (2 ^ q_D)) × d_sys ≃ QubitVec N_s)
    (addrEmb : Fin q_M ↪ Fin N_s) (yEmb : Fin q_D ↪ Fin N_s)
    (w_idx : List (CliffordTGate N_s))
    (acc_j : Fin (2 ^ (q_M + q_D)) → ℕ) (flipOnReject : Bool)
    (π_flip : QubitVec (cohEffTotal N_s q_M q_D b_acc) ≃ QubitVec (cohEffTotal N_s q_M q_D b_acc))
    (hπflip_clean : ∀ x : QubitVec (cohEffTotal N_s q_M q_D b_acc), effScratchClean x →
      let yReg_j := (cohJointYEmb yEmb).trans (effSampEmb (N_s + q_M) (q_M + q_D) b_acc)
      let ay_x := qubitVecEquivFin (q_M + q_D) (fun r => x (yReg_j r))
      let u_x := qubitVecToNat (fun r => x (effURegEmb (N_s + q_M) (q_M + q_D) b_acc r))
      let cond_u : Prop := if flipOnReject then acc_j ay_x ≤ u_x else u_x < acc_j ay_x
      π_flip x = Function.update x (effFlag (N_s + q_M) (q_M + q_D) b_acc)
        (if ay_x ∈ List.finRange (2 ^ (q_M + q_D)) ∧ cond_u then
          1 - x (effFlag (N_s + q_M) (q_M + q_D) b_acc)
        else x (effFlag (N_s + q_M) (q_M + q_D) b_acc)))
    (F : Matrix (QubitVec (cohEffTotal N_s q_M q_D b_acc)) (QubitVec (cohEffTotal N_s q_M q_D b_acc)) ℂ)
    (hF_col0 : ∀ (a : Fin (2 ^ q_M)) (x : d_sys) (v : QubitVec (cohEffTotal N_s q_M q_D b_acc)),
      let sv := (splitAddEquiv (N_s + q_M) (effExtraWidth (q_M + q_D) b_acc)).symm v
      let sj := (splitAddEquiv N_s q_M).symm sv.1
      let a_vec := (qubitVecEquivFin q_M).symm a
      F v (cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s (((0, 0), 0), (a, x))) =
        if v (effFlag (N_s + q_M) (q_M + q_D) b_acc) = 0 ∧ effScratchClean v ∧ sj.2 = a_vec then
          evalCliffordTWord w_idx sj.1 (xorPatternEquiv addrEmb a_vec (e_s ((0, 0), x))) *
            (((Real.sqrt ((2 ^ b_acc : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)
        else 0)
    (a₁ a₂ : Fin (2 ^ q_M)) (x₁ x₂ : d_sys) (v : QubitVec (cohEffTotal N_s q_M q_D b_acc)) :
    Fᴴ (cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s (((0, 0), 0), (a₁, x₁))) v *
      (permMat π_flip * F) v (cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s (((0, 0), 0), (a₂, x₂))) =
    cohEffTermVal e_s addrEmb yEmb w_idx acc_j flipOnReject a₁ a₂ x₁ x₂ v := by
  dsimp only [cohEffTermVal]
  let N_j := N_s + q_M
  let q_j := q_M + q_D
  let yReg_j := (cohJointYEmb yEmb).trans (effSampEmb N_j q_j b_acc)
  let sv := (splitAddEquiv N_j (effExtraWidth q_j b_acc)).symm v
  let sj := (splitAddEquiv N_s q_M).symm sv.1
  rw [Matrix.conjTranspose_apply, hF_col0 a₁ x₁ v]
  have hpf : (permMat π_flip * F) v
        (cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s (((0, 0), 0), (a₂, x₂))) =
      F (π_flip.symm v)
        (cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s (((0, 0), 0), (a₂, x₂))) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (π_flip.symm v)]
    · simp [permMat]
    · intro w _ hw; have hne : v ≠ π_flip w := fun h => hw (by rw [h, Equiv.symm_apply_apply])
      simp [permMat, hne]
    · simp
  rw [hpf]
  by_cases hcl : v (effFlag N_j q_j b_acc) = 0 ∧ effScratchClean v ∧ sj.2 = (qubitVecEquivFin q_M).symm a₁
  · rw [ite_pos_ice hcl]
    have hflip_v := hπflip_clean v hcl.2.1
    simp only [List.mem_finRange, true_and] at hflip_v
    set ay_v := qubitVecEquivFin q_j (fun r => v (yReg_j r))
    set u_v := qubitVecToNat (fun r => v (effURegEmb N_j q_j b_acc r))
    by_cases hkeep : if flipOnReject then u_v < acc_j ay_v else acc_j ay_v ≤ u_v
    · have hnot_flip : ¬ (if flipOnReject then acc_j ay_v ≤ u_v else u_v < acc_j ay_v) := by
        cases flipOnReject
        · simp only [Bool.false_eq_true, ↓reduceIte] at hkeep ⊢; omega
        · simp only [↓reduceIte] at hkeep ⊢; omega
      have hfix : π_flip v = v := by
        rw [hflip_v, ite_neg_ice hnot_flip]; exact Function.update_eq_self _ _
      have hsymm_fix : π_flip.symm v = v := by
        conv_lhs => rw [← hfix]
        exact Equiv.symm_apply_apply π_flip v
      rw [hsymm_fix, hF_col0 a₂ x₂ v]
      by_cases ha12 : a₁ = a₂
      · subst ha12
        rw [ite_pos_ice hcl, ite_pos_ice ⟨rfl, hcl.1, hcl.2.1, hcl.2.2, hkeep⟩]
        have hsq : star ((((Real.sqrt ((2 ^ b_acc : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)) *
            (((Real.sqrt ((2 ^ b_acc : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) = (((2 ^ b_acc : ℕ) : ℝ)⁻¹ : ℂ) := by
          rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
            Real.mul_self_sqrt (by positivity), Complex.ofReal_inv]
        rw [star_mul, ← hsq]; ring
      · have hne2 : sj.2 ≠ (qubitVecEquivFin q_M).symm a₂ := fun heq =>
          ha12 ((qubitVecEquivFin q_M).symm.injective (hcl.2.2.symm.trans heq))
        rw [ite_neg_ice (fun h => hne2 h.2.2), ite_neg_ice (fun h => ha12 h.1), mul_zero]
    · have hdo_flip : if flipOnReject then acc_j ay_v ≤ u_v else u_v < acc_j ay_v := by
        cases flipOnReject
        · simp only [Bool.false_eq_true, ↓reduceIte] at hkeep ⊢; omega
        · simp only [↓reduceIte] at hkeep ⊢; omega
      let v1 := Function.update v (effFlag N_j q_j b_acc) 1
      have hv1_cl : effScratchClean v1 := by
        rcases hcl.2.1 with ⟨h1, h2, h3, h4, h5, h6, h7⟩
        have hne_yAnc : ∀ r, effFlag (N_s + q_M) (q_M + q_D) b_acc ≠ effYAncEmb (N_s + q_M) (q_M + q_D) b_acc r :=
          offsetEmb_ne_wire _ _ (Or.inl (by omega))
        have hne_yM : effFlag (N_s + q_M) (q_M + q_D) b_acc ≠ effYMatch (N_s + q_M) (q_M + q_D) b_acc := by
          intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
        have hne_k : ∀ r, effFlag (N_s + q_M) (q_M + q_D) b_acc ≠ effKRegEmb (N_s + q_M) (q_M + q_D) b_acc r :=
          offsetEmb_ne_wire _ _ (Or.inl (by omega))
        have hne_cmp : effFlag (N_s + q_M) (q_M + q_D) b_acc ≠ effCmpOut (N_s + q_M) (q_M + q_D) b_acc := by
          intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
        have hne_bor : ∀ r, effFlag (N_s + q_M) (q_M + q_D) b_acc ≠ effBorEmb (N_s + q_M) (q_M + q_D) b_acc r :=
          offsetEmb_ne_wire _ _ (Or.inl (by omega))
        have hne_s1 : effFlag (N_s + q_M) (q_M + q_D) b_acc ≠ effS1 (N_s + q_M) (q_M + q_D) b_acc := by
          intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
        have hne_s2 : effFlag (N_s + q_M) (q_M + q_D) b_acc ≠ effS2 (N_s + q_M) (q_M + q_D) b_acc := by
          intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
        exact ⟨fun r => by simp [v1, N_j, q_j, (hne_yAnc r).symm, h1 r],
          by simp [v1, N_j, q_j, hne_yM.symm, h2],
          fun r => by simp [v1, N_j, q_j, (hne_k r).symm, h3 r],
          by simp [v1, N_j, q_j, hne_cmp.symm, h4],
          fun r => by simp [v1, N_j, q_j, (hne_bor r).symm, h5 r],
          by simp [v1, N_j, q_j, hne_s1.symm, h6],
          by simp [v1, N_j, q_j, hne_s2.symm, h7]⟩
      have hflip_v1 : π_flip v1 = v := by
        have hf1 := hπflip_clean v1 hv1_cl
        simp only [List.mem_finRange, true_and] at hf1
        have hy1 : (fun r => v1 (yReg_j r)) = fun r => v (yReg_j r) := funext fun r => by
          have hne : effFlag N_j q_j b_acc ≠ yReg_j r := fun h => by
            have hv := congrArg Fin.val h
            simp only [Function.Embedding.trans_apply, offsetEmb_apply, yReg_j] at hv
            have hr := (cohJointYEmb yEmb r).isLt; omega
          simp [v1, hne.symm]
        have hu1 : (fun r => v1 (effURegEmb N_j q_j b_acc r)) = fun r => v (effURegEmb N_j q_j b_acc r) :=
          funext fun r => by
            have hne : effFlag N_j q_j b_acc ≠ effURegEmb N_j q_j b_acc r := fun h => by
              have hv := congrArg Fin.val h; rw [offsetEmb_apply] at hv; dsimp only at hv
              have := r.isLt; omega
            simp [v1, hne.symm]
        rw [hf1, hy1, hu1, ite_pos_ice hdo_flip]
        dsimp only [v1]
        rw [Function.update_self, Function.update_idem, show (1 : Qubit) - 1 = 0 by decide, ← hcl.1]
        exact Function.update_eq_self _ _
      have hsymm_v : π_flip.symm v = v1 := by
        conv_lhs => rw [← hflip_v1]
        exact Equiv.symm_apply_apply π_flip v1
      have hfl1 : v1 (effFlag N_j q_j b_acc) ≠ 0 := by simp [v1]
      rw [hsymm_v, hF_col0 a₂ x₂ v1, ite_neg_ice (fun h => hfl1 h.1),
        ite_neg_ice (fun h => hkeep h.2.2.2.2), mul_zero]
  · rw [ite_neg_ice hcl, ite_neg_ice (fun h => hcl ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩), star_zero, zero_mul]

/-- Step 4 helper for `evalCliffordTWord_coherentIndexedEffectWord`:
    reindexes the `av` sum via `σ_a1` to match `xorPatternWord ++ w_idx ++ xorPatternWord`. -/
private lemma cohEff_sumY {w_anc q_M q_D N_s : ℕ} {d_sys : Type}
    [Fintype d_sys] [DecidableEq d_sys]
    (e_s : (QubitVec w_anc × Fin (2 ^ q_D)) × d_sys ≃ QubitVec N_s)
    (addrEmb : Fin q_M ↪ Fin N_s)
    (w_idx : List (CliffordTGate N_s)) (a1_vec : QubitVec q_M)
    (σ_a1 : QubitVec w_anc ≃ QubitVec w_anc)
    (hσ_a1 : ∀ av y x, xorPatternEquiv addrEmb a1_vec (e_s ((av, y), x)) = e_s ((σ_a1 av, y), x))
    (x₁ x₂ : d_sys) (y : Fin (2 ^ q_D)) (coeff : ℂ) :
    (∑ av : QubitVec w_anc,
      coeff * ∑ z : d_sys,
        star (evalCliffordTWord w_idx (e_s ((av, y), z)) (xorPatternEquiv addrEmb a1_vec (e_s ((0, 0), x₁)))) *
          evalCliffordTWord w_idx (e_s ((av, y), z)) (xorPatternEquiv addrEmb a1_vec (e_s ((0, 0), x₂)))) =
    coeff * ∑ av : QubitVec w_anc, ∑ z : d_sys,
      star (reindexMat e_s (evalCliffordTWord (xorPatternWord addrEmb a1_vec ++ w_idx ++ xorPatternWord addrEmb a1_vec))
          ((av, y), z) ((0, 0), x₁)) *
        reindexMat e_s (evalCliffordTWord (xorPatternWord addrEmb a1_vec ++ w_idx ++ xorPatternWord addrEmb a1_vec))
          ((av, y), z) ((0, 0), x₂) := by
  rw [← Finset.mul_sum]
  congr 1
  rw [← Equiv.sum_comp σ_a1]
  have hpinv : (xorPatternEquiv addrEmb a1_vec).symm = xorPatternEquiv addrEmb a1_vec := by
    apply Equiv.ext; intro u; funext r
    by_cases hr : r ∈ Set.range addrEmb
    · obtain ⟨k, rfl⟩ := hr
      have h1 := xorPatternEquiv_apply_reg addrEmb addrEmb.injective a1_vec
        ((xorPatternEquiv addrEmb a1_vec).symm u) k
      rw [Equiv.apply_symm_apply] at h1
      have h2 := xorPatternEquiv_apply_reg addrEmb addrEmb.injective a1_vec u k
      rw [h2]
      rcases qbit_cases_ice (a1_vec k) with ha | ha <;>
        rcases qbit_cases_ice (((xorPatternEquiv addrEmb a1_vec).symm u) (addrEmb k)) with hu | hu <;>
        · simp only [ha, hu, ↓reduceIte] at h1 ⊢
          rw [h1]; decide
    · have h1 := xorPatternEquiv_apply_out addrEmb a1_vec ((xorPatternEquiv addrEmb a1_vec).symm u) hr
      rw [Equiv.apply_symm_apply] at h1
      rw [xorPatternEquiv_apply_out addrEmb a1_vec u hr, h1]
  refine Finset.sum_congr rfl fun av _ => Finset.sum_congr rfl fun z _ => ?_
  have hconj : ∀ x_in : d_sys,
      reindexMat e_s (evalCliffordTWord (xorPatternWord addrEmb a1_vec ++ w_idx ++ xorPatternWord addrEmb a1_vec))
        ((av, y), z) ((0, 0), x_in) =
      evalCliffordTWord w_idx (e_s ((σ_a1 av, y), z)) (xorPatternEquiv addrEmb a1_vec (e_s ((0, 0), x_in))) := by
    intro x_in
    dsimp only [reindexMat]
    rw [evalCliffordTWord_append, evalCliffordTWord_append,
      evalCliffordTWord_xorPattern addrEmb addrEmb.injective a1_vec]
    rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single (xorPatternEquiv addrEmb a1_vec (e_s ((av, y), z)))]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (xorPatternEquiv addrEmb a1_vec (e_s ((0, 0), x_in)))]
      · have hrev : xorPatternEquiv addrEmb a1_vec (xorPatternEquiv addrEmb a1_vec (e_s ((av, y), z))) =
            e_s ((av, y), z) := by
          conv_lhs => rw [← hpinv]
          exact Equiv.symm_apply_apply _ _
        have hp1 : permMat (xorPatternEquiv addrEmb a1_vec) (e_s ((av, y), z))
            (xorPatternEquiv addrEmb a1_vec (e_s ((av, y), z))) = 1 := by
          simp [permMat, hrev]
        have hp2 : permMat (xorPatternEquiv addrEmb a1_vec)
            (xorPatternEquiv addrEmb a1_vec (e_s ((0, 0), x_in))) (e_s ((0, 0), x_in)) = 1 := by
          simp [permMat]
        rw [hp1, hp2, one_mul, mul_one, hσ_a1 av y z]
      · intro w _ hw; simp [permMat, hw]
      · simp
    · intro w _ hw
      have hinv_w : xorPatternEquiv addrEmb a1_vec (xorPatternEquiv addrEmb a1_vec w) = w := by
        conv_lhs => rw [← hpinv]
        exact Equiv.symm_apply_apply _ _
      have hne : e_s ((av, y), z) ≠ xorPatternEquiv addrEmb a1_vec w := fun h => hw (by
        rw [h, hinv_w])
      simp [permMat, hne]
    · simp
  rw [hconj x₁, hconj x₂]

/-- Step 5 helper for `evalCliffordTWord_coherentIndexedEffectWord`:
    matches the `y`-sum against `paddedIndexedBlockDiag` on both valid (`a₁ < M`) and padded (`a₁ ≥ M`) addresses. -/
private lemma cohEff_step5 {M w_anc q_M q_D N_s b_acc : ℕ} {d_sys : Type}
    [Fintype d_sys] [DecidableEq d_sys]
    (hqM : M ≤ 2 ^ q_M)
    (e_s : (QubitVec w_anc × Fin (2 ^ q_D)) × d_sys ≃ QubitVec N_s)
    (addrEmb : Fin q_M ↪ Fin N_s) (w_idx : List (CliffordTGate N_s))
    (acc : Fin M → Fin (2 ^ q_D) → ℕ) (hacc : ∀ i y, acc i y ≤ 2 ^ b_acc) (flipOnReject : Bool)
    (a₁ : Fin (2 ^ q_M)) (x₁ x₂ : d_sys) :
    let w_at : Fin M → List (CliffordTGate N_s) := fun i =>
      let w_x := xorPatternWord addrEmb (natToQubitVec q_M i.val)
      w_x ++ w_idx ++ w_x
    let V_real : Fin M → Matrix ((QubitVec w_anc × Fin (2 ^ q_D)) × d_sys)
        ((QubitVec w_anc × Fin (2 ^ q_D)) × d_sys) ℂ := fun i =>
      reindexMat e_s (evalCliffordTWord (w_at i))
    have hV_real : ∀ i, V_real i ∈ Matrix.unitaryGroup ((QubitVec w_anc × Fin (2 ^ q_D)) × d_sys) ℂ :=
      fun i => reindexMat_mem_unitary e_s (evalCliffordTWord_mem_unitary (w_at i))
    let a1_vec := (qubitVecEquivFin q_M).symm a₁
    let acc_pad := padAccTable M hqM acc
    (∑ y : Fin (2 ^ q_D),
      (((if flipOnReject then (acc_pad a₁ y : ℝ) else ((2 ^ b_acc - acc_pad a₁ y : ℕ) : ℝ)) /
          ((2 ^ b_acc : ℕ) : ℝ) : ℝ) : ℂ) *
        ∑ av : QubitVec w_anc, ∑ z : d_sys,
          star (reindexMat e_s (evalCliffordTWord (xorPatternWord addrEmb a1_vec ++ w_idx ++ xorPatternWord addrEmb a1_vec))
              ((av, y), z) ((0, 0), x₁)) *
            reindexMat e_s (evalCliffordTWord (xorPatternWord addrEmb a1_vec ++ w_idx ++ xorPatternWord addrEmb a1_vec))
              ((av, y), z) ((0, 0), x₂)) =
    paddedIndexedBlockDiag M hqM
      (fun i => if flipOnReject then (compiledEffect (b := b_acc) V_real hV_real acc i).mat
        else 1 - (compiledEffect (b := b_acc) V_real hV_real acc i).mat)
      (if flipOnReject then 0 else 1) (a₁, x₁) (a₁, x₂) := by
  intro w_at V_real hV_real a1_vec acc_pad
  dsimp only [paddedIndexedBlockDiag]
  rw [ite_pos_ice rfl]
  by_cases haM : a₁.val < M
  · rw [dite_pos_ice haM]
    let i : Fin M := ⟨a₁.val, haM⟩
    change _ = (if flipOnReject then (compiledEffect (b := b_acc) V_real hV_real acc i).mat
      else 1 - (compiledEffect (b := b_acc) V_real hV_real acc i).mat) x₁ x₂
    have ha1_eq : a1_vec = natToQubitVec q_M i.val := rfl
    have hacc_eq : ∀ y, acc_pad a₁ y = acc i y := fun y => by simp [acc_pad, padAccTable, haM, i]
    have hV_match : reindexMat e_s
          (evalCliffordTWord (xorPatternWord addrEmb a1_vec ++ w_idx ++ xorPatternWord addrEmb a1_vec)) =
        V_real i := by
      dsimp only [V_real, w_at]; rw [ha1_eq]
    simp_rw [hV_match, hacc_eq]
    have hprob_sum : ∀ y : Fin (2 ^ q_D),
        ∑ av : QubitVec w_anc, ∑ z : d_sys,
          star (V_real i ((av, y), z) ((0, 0), x₁)) * V_real i ((av, y), z) ((0, 0), x₂) =
        ((samplerPOVM (V_real i) (hV_real i)).mats y).mat x₁ x₂ := fun y => by
      dsimp only [samplerPOVM, HermitianMat.mat, samplerPOVMMat, samplerKraus]
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    simp_rw [hprob_sum]
    cases flipOnReject with
    | true =>
        simp only [↓reduceIte, compiledEffect, HermitianMat.mat_finset_sum, HermitianMat.mat_smul,
          Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul]
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Matrix.sub_apply]
        have hcomp_id : (1 : Matrix d_sys d_sys ℂ) x₁ x₂ =
            ∑ y : Fin (2 ^ q_D), ((samplerPOVM (V_real i) (hV_real i)).mats y).mat x₁ x₂ := by
          have h1 := samplerPOVMMat_sum_one (hV_real i)
          have h2 := congrFun₂ h1.symm x₁ x₂
          dsimp only [samplerPOVM, HermitianMat.mat]
          simpa only [Matrix.sum_apply] using h2
        rw [hcomp_id]
        simp only [compiledEffect, HermitianMat.mat_finset_sum, HermitianMat.mat_smul,
          Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hle := hacc i y
        have h2pos : ((2 ^ b_acc : ℕ) : ℝ) ≠ 0 := by positivity
        have hsubR : (((2 ^ b_acc - acc i y : ℕ) : ℝ) / ((2 ^ b_acc : ℕ) : ℝ)) =
            1 - (acc i y : ℝ) / ((2 ^ b_acc : ℕ) : ℝ) := by
          rw [Nat.cast_sub hle, sub_div, div_self h2pos]
        rw [hsubR, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div,
          Complex.ofReal_natCast, Complex.ofReal_natCast]
        ring
  · rw [dite_neg_ice haM]
    have hacc0 : ∀ y, acc_pad a₁ y = 0 := fun y => by simp [acc_pad, padAccTable, haM]
    simp_rw [hacc0]
    cases flipOnReject with
    | true =>
        simp only [↓reduceIte, Nat.cast_zero, zero_div, Complex.ofReal_zero, zero_mul,
          Finset.sum_const_zero, Matrix.zero_apply]
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero]
        have hdiv1 : ((2 ^ b_acc : ℕ) : ℝ) / ((2 ^ b_acc : ℕ) : ℝ) = 1 :=
          div_self (by positivity)
        simp only [hdiv1, Complex.ofReal_one, one_mul]
        let V_pad := reindexMat e_s
          (evalCliffordTWord (xorPatternWord addrEmb a1_vec ++ w_idx ++ xorPatternWord addrEmb a1_vec))
        have hV_pad_u : V_pad ∈ Matrix.unitaryGroup ((QubitVec w_anc × Fin (2 ^ q_D)) × d_sys) ℂ :=
          reindexMat_mem_unitary e_s (evalCliffordTWord_mem_unitary _)
        have hunit : (V_padᴴ * V_pad) ((0, 0), x₁) ((0, 0), x₂) =
            (1 : Matrix ((QubitVec w_anc × Fin (2 ^ q_D)) × d_sys)
              ((QubitVec w_anc × Fin (2 ^ q_D)) × d_sys) ℂ) ((0, 0), x₁) ((0, 0), x₂) := by
          have hu : V_padᴴ * V_pad = 1 := (Matrix.mem_unitaryGroup_iff').mp hV_pad_u
          rw [hu]
        have h1eq : (1 : Matrix ((QubitVec w_anc × Fin (2 ^ q_D)) × d_sys)
            ((QubitVec w_anc × Fin (2 ^ q_D)) × d_sys) ℂ) ((0, 0), x₁) ((0, 0), x₂) =
            (1 : Matrix d_sys d_sys ℂ) x₁ x₂ := by
          simp only [Matrix.one_apply, Prod.mk.injEq, true_and]
        change (∑ y : Fin (2 ^ q_D), ∑ av : QubitVec w_anc, ∑ z : d_sys,
          star (V_pad ((av, y), z) ((0, 0), x₁)) * V_pad ((av, y), z) ((0, 0), x₂)) =
          (1 : Matrix d_sys d_sys ℂ) x₁ x₂
        rw [← h1eq, ← hunit, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun av _ =>
          Finset.sum_congr rfl fun z _ => by simp [Matrix.conjTranspose_apply]

/-- **Exact Coherent Address-Indexed Compiled-Effect Theorem (`evalCliffordTWord_coherentIndexedEffectWord`):**
    For ANY shared address-indexed sampler Clifford+T word `w_idx : List (CliffordTGate N_s)`
    whose sampler address register `addrEmb : Fin q_M ↪ Fin N_s` lives inside the `w_anc` wires of
    `e_s` (`hAddrPerm`, `hAddrZero`), ANY `M ≤ 2 ^ q_M` (arbitrary non-power-of-two `M`), ANY
    joint dyadic table `acc : Fin M → Fin (2 ^ q_D) → ℕ` (`∀ i y, acc i y ≤ 2 ^ b_acc`), and
    `flipOnReject ∈ {true, false}`:
    1. `coherentIndexedEffectWord` calls `w_idx` ONCE forward + ONCE backward (total length
       `≤ 2 * w_idx.length + 2 * q_M + 2 * b_acc + 2 ^ q_M * 2 ^ q_D * (108 * (q_M + q_D) + 120 * b_acc + 51)`),
    2. Uses `effExtraWidth (q_M + q_D) b_acc = 3 * b_acc + q_M + q_D + 6` clean extra ancillas,
    3. Realizes an **EXACT (`scale = 1, error = 0`) `IsBlockEncoding`** of
       `paddedIndexedBlockDiag M hqM (fun i => if flipOnReject then E_i else 1 - E_i) (if flipOnReject then 0 else 1)`
       where `E_i` are the ACTUAL compiled effects of `V_real i = reindexMat e_s (evalCliffordTWord (w_at i))`,
    4. Acts on ANY coherent superposition `ψ : Fin (2 ^ q_M) × d_sys → ℂ` block-by-block with exact
       `E_i` / `1 - E_i` on valid labels `i < M` and exact `0` / `I` on unused padded addresses `i ≥ M`! -/
theorem evalCliffordTWord_coherentIndexedEffectWord {M w_anc q_M q_D N_s b_acc : ℕ} {d_sys : Type}
    [Fintype d_sys] [DecidableEq d_sys]
    (hqM : M ≤ 2 ^ q_M)
    (e_s : (QubitVec w_anc × Fin (2 ^ q_D)) × d_sys ≃ QubitVec N_s)
    (addrEmb : Fin q_M ↪ Fin N_s)
    (yEmb : Fin q_D ↪ Fin N_s)
    (hyEmb : ∀ av y x r, e_s ((av, y), x) (yEmb r) = (qubitVecEquivFin q_D).symm y r)
    (hAddrPerm : ∀ a : QubitVec q_M, ∃ σ_a : QubitVec w_anc ≃ QubitVec w_anc,
      ∀ av y x, xorPatternEquiv addrEmb a (e_s ((av, y), x)) = e_s ((σ_a av, y), x))
    (hAddrZero : ∀ x r, e_s ((0, 0), x) (addrEmb r) = 0)
    (w_idx : List (CliffordTGate N_s))
    (acc : Fin M → Fin (2 ^ q_D) → ℕ) (hacc : ∀ i y, acc i y ≤ 2 ^ b_acc) (flipOnReject : Bool) :
    let w_at : Fin M → List (CliffordTGate N_s) := fun i =>
      let w_x := xorPatternWord addrEmb (natToQubitVec q_M i.val)
      w_x ++ w_idx ++ w_x
    let V_real : Fin M → Matrix ((QubitVec w_anc × Fin (2 ^ q_D)) × d_sys)
        ((QubitVec w_anc × Fin (2 ^ q_D)) × d_sys) ℂ := fun i =>
      reindexMat e_s (evalCliffordTWord (w_at i))
    have hV_real : ∀ i, V_real i ∈ Matrix.unitaryGroup ((QubitVec w_anc × Fin (2 ^ q_D)) × d_sys) ℂ :=
      fun i => reindexMat_mem_unitary e_s (evalCliffordTWord_mem_unitary (w_at i))
    let w_coh := coherentIndexedEffectWord (b_acc := b_acc) addrEmb yEmb w_idx
      (padAccTable M hqM acc) flipOnReject
    let U_coh := reindexMat (cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s) (evalCliffordTWord w_coh)
    let E_target := paddedIndexedBlockDiag M hqM
      (fun i => if flipOnReject then (compiledEffect (b := b_acc) V_real hV_real acc i).mat
        else 1 - (compiledEffect (b := b_acc) V_real hV_real acc i).mat)
      (if flipOnReject then 0 else 1)
    w_coh.length ≤ 2 * w_idx.length + 2 * q_M + 2 * b_acc +
        2 ^ q_M * 2 ^ q_D * (108 * (q_M + q_D) + 120 * b_acc + 51) ∧
    effExtraWidth (q_M + q_D) b_acc = 3 * b_acc + q_M + q_D + 6 ∧
    IsBlockEncoding U_coh E_target 1 0 ∧
    (∀ (ψ : Fin (2 ^ q_M) × d_sys → ℂ) (a : Fin (2 ^ q_M)) (x : d_sys),
      (zeroBlock U_coh *ᵥ ψ) (a, x) =
        if h : a.val < M then
          ((if flipOnReject then (compiledEffect (b := b_acc) V_real hV_real acc ⟨a.val, h⟩).mat
            else 1 - (compiledEffect (b := b_acc) V_real hV_real acc ⟨a.val, h⟩).mat) *ᵥ
            (fun y => ψ (a, y))) x
        else
          ((if flipOnReject then (0 : Matrix d_sys d_sys ℂ) else 1) *ᵥ (fun y => ψ (a, y))) x) := by
  intro w_at V_real hV_real w_coh U_coh E_target
  suffices hzb : zeroBlock U_coh = E_target by
    refine ⟨coherentIndexedEffectWord_length_le addrEmb yEmb w_idx (padAccTable M hqM acc) flipOnReject,
      by rw [effExtraWidth_formula]; omega,
      ⟨reindexMat_mem_unitary _ (evalCliffordTWord_mem_unitary _), by
        rw [hzb, Complex.ofReal_one, one_smul, sub_self, norm_zero]⟩,
      fun ψ a x => by
        rw [hzb]
        exact paddedIndexedBlockDiag_mulVec M hqM _ _ ψ a x⟩
  let acc_pad : Fin (2 ^ q_M) → Fin (2 ^ q_D) → ℕ := padAccTable M hqM acc
  let acc_j : Fin (2 ^ (q_M + q_D)) → ℕ :=
    fun ay => acc_pad ((jointIdxEquiv q_M q_D).symm ay).1 ((jointIdxEquiv q_M q_D).symm ay).2
  have hacc_j : ∀ ay, acc_j ay ≤ 2 ^ b_acc := fun ay => padAccTable_le hqM acc hacc _ _
  obtain ⟨π_flip, hπflip_eval, hπflip_clean⟩ :=
    cohEff_flipList (b_acc := b_acc) (cohJointYEmb yEmb) acc_j hacc_j flipOnReject
      (List.finRange (2 ^ (q_M + q_D))) (List.nodup_finRange _)
  have hcopy_disj : ∀ r s : Fin q_M, cohIdxInEmb N_s q_M r ≠ (addrEmb.trans (cohSampEmb N_s q_M)) s :=
    fun r s h => by
      have hv := congrArg Fin.val h
      simp only [Function.Embedding.trans_apply, offsetEmb_apply] at hv
      have := (addrEmb s).isLt; omega
  let w_copy : List (CliffordTGate (N_s + q_M)) :=
    cnotLayerWord (cohIdxInEmb N_s q_M) (addrEmb.trans (cohSampEmb N_s q_M)) hcopy_disj
  let w_samp_j : List (CliffordTGate (N_s + q_M)) := embedCliffordTWord (cohSampEmb N_s q_M) w_idx ++ w_copy
  let w_F := embedCliffordTWord (effSampEmb (N_s + q_M) (q_M + q_D) b_acc) w_samp_j ++
    hadamardLayerWord (effURegEmb (N_s + q_M) (q_M + q_D) b_acc)
  let F := evalCliffordTWord w_F
  have hF_col0 : ∀ (a : Fin (2 ^ q_M)) (x : d_sys) (v : QubitVec (cohEffTotal N_s q_M q_D b_acc)),
      let sv := (splitAddEquiv (N_s + q_M) (effExtraWidth (q_M + q_D) b_acc)).symm v
      let sj := (splitAddEquiv N_s q_M).symm sv.1
      let a_vec := (qubitVecEquivFin q_M).symm a
      F v (cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s (((0, 0), 0), (a, x))) =
        if v (effFlag (N_s + q_M) (q_M + q_D) b_acc) = 0 ∧ effScratchClean v ∧ sj.2 = a_vec then
          evalCliffordTWord w_idx sj.1 (xorPatternEquiv addrEmb a_vec (e_s ((0, 0), x))) *
            (((Real.sqrt ((2 ^ b_acc : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)
        else 0 :=
    fun a x v => cohEff_F_col0 e_s addrEmb hAddrZero w_idx hcopy_disj a x v
  ext ⟨a₁, x₁⟩ ⟨a₂, x₂⟩
  change (evalCliffordTWord w_coh)
    (cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s (((0, 0), 0), (a₁, x₁)))
    (cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s (((0, 0), 0), (a₂, x₂))) =
    E_target (a₁, x₁) (a₂, x₂)
  have hw_eval : evalCliffordTWord w_coh = Fᴴ * permMat π_flip * F := by
    dsimp only [w_coh, coherentIndexedEffectWord, compiledEffectWord]
    rw [evalCliffordTWord_append, evalCliffordTWord_append, evalCliffordTWord_adjoint, hπflip_eval]
  rw [hw_eval, Matrix.mul_assoc, Matrix.mul_apply]
  refine (Finset.sum_congr rfl fun v _ =>
    cohEff_term e_s addrEmb yEmb w_idx acc_j flipOnReject π_flip hπflip_clean F hF_col0 a₁ a₂ x₁ x₂ v).trans ?_
  by_cases ha12 : a₁ = a₂
  swap
  · rw [Finset.sum_eq_zero fun v _ => cohEffTermVal_of_ne e_s addrEmb yEmb w_idx acc_j flipOnReject ha12 x₁ x₂ v]
    simp [E_target, paddedIndexedBlockDiag, ha12]
  subst ha12
  rw [← Equiv.sum_comp (cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s)]
  simp only [Fintype.sum_prod_type]
  let a1_vec := (qubitVecEquivFin q_M).symm a₁
  refine (Finset.sum_congr rfl fun av _ => Finset.sum_congr rfl fun y _ =>
    cohEff_collapse hqM e_s addrEmb yEmb hyEmb w_idx acc hacc flipOnReject a₁ x₁ x₂ av y).trans ?_
  obtain ⟨σ_a1, hσ_a1⟩ := hAddrPerm a1_vec
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun y _ =>
    cohEff_sumY e_s addrEmb w_idx a1_vec σ_a1 hσ_a1 x₁ x₂ y _).trans ?_
  exact cohEff_step5 hqM e_s addrEmb w_idx acc hacc flipOnReject a₁ x₁ x₂

end CoherentIndexedEffectCore

/-! ## Section 3: Full Lemma H.1 Coherent Indexed Effect & Peeling-Level Sampler -/

section LemmaH1Coherent

/-- `xorPatternEquiv (h1IdxAddrEmb ...)` acts strictly inside the `w_anc = h1IdxAnc + q_M` wires
    of `h1IdxSplitEquiv`, fixing `(y, xs)`. -/
lemma h1IdxSplitEquiv_xorAddr (q_M J q_b m_tay q_D a n : ℕ) (a_vec : QubitVec q_M) :
    ∃ σ_a : QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) ≃ QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M),
      ∀ (av : QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M)) (y : Fin (2 ^ q_D))
          (xs : Fin (J * 2 ^ q_b) → QubitVec n),
        xorPatternEquiv (h1IdxAddrEmb q_M J q_b m_tay q_D a n) a_vec
            (h1IdxSplitEquiv q_M J q_b m_tay q_D a n ((av, y), xs)) =
          h1IdxSplitEquiv q_M J q_b m_tay q_D a n ((σ_a av, y), xs) := by
  let wA := h1IdxAnc q_M m_tay q_b q_D a
  let eW := splitAddEquiv wA q_M
  let flipA : QubitVec q_M ≃ QubitVec q_M :=
    { toFun := fun v r => if a_vec r = 1 then 1 - v r else v r
      invFun := fun v r => if a_vec r = 1 then 1 - v r else v r
      left_inv := fun v => funext fun r => by
        rcases qbit_cases_ice (a_vec r) with ha | ha <;> rcases qbit_cases_ice (v r) with hv | hv <;> simp [ha, hv]
      right_inv := fun v => funext fun r => by
        rcases qbit_cases_ice (a_vec r) with ha | ha <;> rcases qbit_cases_ice (v r) with hv | hv <;> simp [ha, hv] }
  let σ_a : QubitVec (wA + q_M) ≃ QubitVec (wA + q_M) :=
    eW.symm.trans ((Equiv.prodCongr (Equiv.refl _) flipA).trans eW)
  refine ⟨σ_a, fun av y xs => ?_⟩
  have haddr_eval : ∀ (av' : QubitVec (wA + q_M)) (r : Fin q_M),
      h1IdxSplitEquiv q_M J q_b m_tay q_D a n ((av', y), xs) (h1IdxAddrEmb q_M J q_b m_tay q_D a n r) =
        (eW.symm av').2 r := fun av' r => by
    change (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
      ((eW.symm av').1, splitAddEquiv q_M (ccDataWidth J q_b q_D n)
        ((eW.symm av').2, ccDataEquiv J q_b q_D n (y, xs))))
      (h7FullWireEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
        (.inr (idxDataAddrEmb q_M J q_b q_D n r))) = (eW.symm av').2 r
    simp only [h7FullVecEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply, splitAddEquiv]
    have hval_r : (idxDataAddrEmb q_M J q_b q_D n r).val = r.val := by rw [offsetEmb_apply]; simp
    have hlt : (idxDataAddrEmb q_M J q_b q_D n r).val < q_M := by rw [hval_r]; exact r.isLt
    simp only [hlt, ↓reduceDIte]
    exact congrArg (eW.symm av').2 (Fin.ext hval_r)
  funext u
  by_cases hu : u ∈ Set.range (h1IdxAddrEmb q_M J q_b m_tay q_D a n)
  · obtain ⟨r, rfl⟩ := hu
    rw [xorPatternEquiv_apply_reg _ (h1IdxAddrEmb q_M J q_b m_tay q_D a n).injective,
      haddr_eval av r, haddr_eval (σ_a av) r]
    simp [σ_a, flipA]
  · rw [xorPatternEquiv_apply_out _ _ _ hu]
    let su := (h7FullWireEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)).symm u
    have hu_eq : u = h7FullWireEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n) su :=
      ((h7FullWireEquiv _ _ _).apply_symm_apply u).symm
    rw [hu_eq]
    cases hsu : su with
    | inl r =>
        dsimp only [h1IdxSplitEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, h7FullVecEquiv]
        rw [Equiv.symm_apply_apply]
        simp [σ_a, eW, wA]
    | inr d =>
        have hd_ge : ¬ d.val < q_M := by
          intro hlt
          apply hu
          refine ⟨⟨d.val, hlt⟩, ?_⟩
          rw [hu_eq, hsu]
          change h7FullWireEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
            (.inr (idxDataAddrEmb q_M J q_b q_D n ⟨d.val, hlt⟩)) = _
          apply congrArg (h7FullWireEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
          apply congrArg Sum.inr
          exact Fin.ext (by
            have h := offsetEmb_apply (idxDataWidth q_M J q_b q_D n) 0 q_M (by unfold idxDataWidth; omega) ⟨d.val, hlt⟩
            exact h.trans (Nat.zero_add _))
        dsimp only [h1IdxSplitEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, h7FullVecEquiv]
        rw [Equiv.symm_apply_apply]
        change (if h : d.val < q_M then _ else ccDataEquiv J q_b q_D n (y, xs) ⟨d.val - q_M, _⟩) =
          (if h : d.val < q_M then _ else ccDataEquiv J q_b q_D n (y, xs) ⟨d.val - q_M, _⟩)
        rw [dite_neg_ice hd_ge, dite_neg_ice hd_ge]

lemma h1IdxSplitEquiv_addrZero (q_M J q_b m_tay q_D a n : ℕ)
    (xs : Fin (J * 2 ^ q_b) → QubitVec n) (r : Fin q_M) :
    h1IdxSplitEquiv q_M J q_b m_tay q_D a n ((0, 0), xs) (h1IdxAddrEmb q_M J q_b m_tay q_D a n r) = 0 := by
  change (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
    (((splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).symm 0).1,
      splitAddEquiv q_M (ccDataWidth J q_b q_D n)
        (((splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).symm 0).2, ccDataEquiv J q_b q_D n (0, xs))))
    (h7FullWireEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
      (.inr (idxDataAddrEmb q_M J q_b q_D n r))) = 0
  simp only [h7FullVecEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply, splitAddEquiv]
  have hlt : (idxDataAddrEmb q_M J q_b q_D n r).val < q_M := by rw [offsetEmb_apply]; omega
  simp only [hlt, ↓reduceDIte]; rfl

/-- **Full Finite-Parameter Coherent Lemma H.1 (`lem_h1_coherent_indexed_effect`):**
    Combines the SINGLE shared compiled sampler `w_idx` (TV `≤ 1/(2X)` & spectral coupling `≤ 1/X`)
    with ONE coherent address-indexed Clifford+T effect circuit `w_coh` for ANY joint dyadic table
    `acc : Fin M → Fin D → ℕ` (`≤ 2 ^ b_acc`) and `flipOnReject ∈ {true, false}`, retaining `|i⟩`
    coherently on all `2 ^ q_M` addresses (valid `i < M` and unused padded `i ≥ M`) with exact
    `scale = 1, error = 0` `IsBlockEncoding` directly against the ACTUAL compiled effects `E_i`! -/
theorem lem_h1_coherent_indexed_effect {M a n S : ℕ} (fsk : FiniteSynthSpec)
    (kExp xExp b_acc : ℕ) (hxExp : 1 ≤ xExp)
    (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO_norm : ∀ i, ‖(O i).mat‖ ≤ 1)
    (hO_zb : ∀ i, zeroBlock (evalLocalCircuit (C i)) = (O i).mat) :
    let q_M : ℕ := Nat.clog 2 M
    let hqM : M ≤ 2 ^ q_M := Nat.le_pow_clog (by norm_num) M
    let q_J : ℕ := kExp / 2
    let q_b : ℕ := kExp - kExp / 2
    let J : ℕ := 2 ^ q_J
    let K : ℕ := J * 2 ^ q_b
    let X : ℕ := 2 ^ xExp
    let c_win : ℕ := 1 + xExp
    let m_win : ℕ := 2 ^ Nat.clog 2 ⌈64 * Real.sqrt (K : ℝ)⌉₊
    let q_D : ℕ := Nat.clog 2 (c_win * m_win)
    let D : ℕ := 2 ^ q_D
    let s_dyad : ℕ := Nat.clog 2 ⌈4 * Real.sqrt (K : ℝ)⌉₊
    let r_g : ℕ := max 1 ⌈2 * ((D : ℝ) / (J : ℝ))⌉₊
    let m_tay : ℕ := ⌈2 * Real.logb 2 (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ))⌉₊
    let p_g : ℕ := max 1 ⌈Real.logb 2 (4 * (X : ℝ) *
      (((q_D ^ 2 + D : ℕ) : ℝ) +
        3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2))))⌉₊
    let w_idx := compiledIndexedPhaseSamplerWord (J := J) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
      fsk p_g q_M hqM m_win c_win r_g C
    let w_at := fun i : Fin M => compiledIndexedPhaseSamplerAtWord (J := J) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
      fsk p_g q_M hqM m_win c_win r_g C i
    let eS := h1IdxSplitEquiv q_M J q_b m_tay q_D a n
    let V_real := fun i : Fin M => reindexMat eS (evalCliffordTWord (w_at i))
    have hV_real : ∀ i, V_real i ∈ Matrix.unitaryGroup _ ℂ :=
      fun i => reindexMat_mem_unitary eS (evalCliffordTWord_mem_unitary (w_at i))
    let V_id := fun i : Fin M =>
      idealPhaseUnitary (K := K) (O i) m_win c_win (2 ^ q_D) (Nat.pow_pos Nat.zero_lt_two)
    K = 2 ^ kExp ∧
    (∀ (i : Fin M) (ρ : MState (QubitVec n)),
      tvDist ((samplerPOVM (V_real i) (hV_real i)).measure (ρ ⊗ᴹ^ K))
        ((samplerPOVM (V_id i) (idealPhaseUnitary_unitary (O i) (Nat.pow_pos Nat.zero_lt_two) (by omega)
          (Nat.le_pow_clog (by norm_num) _))).measure (ρ ⊗ᴹ^ K)) ≤ 1 / (2 * (X : ℝ)) ∧
      ∃ ν : ProbDistribution (Fin (2 ^ q_D) × (Fin K → QubitVec n)),
        probMap Prod.fst ν = (samplerPOVM (V_real i) (hV_real i)).measure (ρ ⊗ᴹ^ K) ∧
        probMap Prod.snd ν = probProdPi (fun _ => spectralLaw (O i) ρ) ∧
        probEvent ν (fun p => 1 / (2 * Real.sqrt (K : ℝ)) <
            |dyadicPhase s_dyad (2 ^ q_D) p.1 - copyAvgEig K (O i) p.2|) ≤ 1 / (X : ℝ)) ∧
    (∀ (acc : Fin M → Fin (2 ^ q_D) → ℕ), (∀ i y, acc i y ≤ 2 ^ b_acc) → ∀ (flipOnReject : Bool),
      let w_coh := coherentIndexedEffectWord (b_acc := b_acc)
        (h1IdxAddrEmb q_M J q_b m_tay q_D a n) (h1IdxJRegEmb q_M J q_b m_tay q_D a n)
        w_idx (padAccTable M hqM acc) flipOnReject
      let U_coh := reindexMat (cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) eS) (evalCliffordTWord w_coh)
      let E_target := paddedIndexedBlockDiag M hqM
        (fun i => if flipOnReject then (compiledEffect (b := b_acc) V_real hV_real acc i).mat
          else 1 - (compiledEffect (b := b_acc) V_real hV_real acc i).mat)
        (if flipOnReject then 0 else 1)
      w_coh.length ≤ 2 * w_idx.length + 2 * q_M + 2 * b_acc +
          2 ^ q_M * 2 ^ q_D * (108 * (q_M + q_D) + 120 * b_acc + 51) ∧
      effExtraWidth (q_M + q_D) b_acc = 3 * b_acc + q_M + q_D + 6 ∧
      IsBlockEncoding U_coh E_target 1 0 ∧
      (∀ (ψ : Fin (2 ^ q_M) × (Fin K → QubitVec n) → ℂ) (a_idx : Fin (2 ^ q_M)) (xs : Fin K → QubitVec n),
        (zeroBlock U_coh *ᵥ ψ) (a_idx, xs) =
          if h : a_idx.val < M then
            ((if flipOnReject then (compiledEffect (b := b_acc) V_real hV_real acc ⟨a_idx.val, h⟩).mat
              else 1 - (compiledEffect (b := b_acc) V_real hV_real acc ⟨a_idx.val, h⟩).mat) *ᵥ
              (fun ys => ψ (a_idx, ys))) xs
          else
            ((if flipOnReject then (0 : Matrix (Fin K → QubitVec n) (Fin K → QubitVec n) ℂ) else 1) *ᵥ
              (fun ys => ψ (a_idx, ys))) xs)) := by
  intro q_M hqM q_J q_b J K X c_win m_win q_D D s_dyad r_g m_tay p_g w_idx w_at eS V_real hV_real V_id
  have hmain := lem_compiled_indexed_projective_phase fsk kExp xExp hxExp C O hO_norm hO_zb
  refine ⟨hmain.1, hmain.2.2.2.2.2, fun acc hacc flipOnReject => ?_⟩
  exact evalCliffordTWord_coherentIndexedEffectWord hqM eS
    (h1IdxAddrEmb q_M J q_b m_tay q_D a n)
    (h1IdxJRegEmb q_M J q_b m_tay q_D a n)
    (h1IdxSplitEquiv_jReg q_M J q_b m_tay q_D a n)
    (h1IdxSplitEquiv_xorAddr q_M J q_b m_tay q_D a n)
    (h1IdxSplitEquiv_addrZero q_M J q_b m_tay q_D a n)
    w_idx acc hacc flipOnReject

/-- **Asymptotic Coherent Lemma H.1 (`lem_h1_coherent_indexed_effect_asymptotic`):**
    Under the polynomial-parameter regime of Lemma H.1 (`K, X ≤ (M/ε)^29`, `b_acc ≤ c_acc * xExp`),
    proves for the SINGLE coherent indexed effect circuit `w_coh` (for ANY joint table `acc` and
    `flipOnReject ∈ {true, false}`):
    - Total Clifford+T gate length:
      `(w_coh.length : ℝ) ≤ 2^44 * max 1 fsk.constC * (c_acc + 1) * 1520^d * (K n + √K M S) * L_gate^(d+3)`
      (`= Õ(K n + √K M S)` — absorbing the `O(M D (q_M + q_D + b_acc))` table lookup directly!),
    - Total clean ancilla qubits (sampler ancillas + `q_D` phase register + extra effect ancillas):
      `≤ 75 * (S + (452 + 2 * c_acc) * paperLog (M / ε))` (`= O(S + log(M / ε))`)! -/
theorem lem_h1_coherent_indexed_effect_asymptotic {M a n S : ℕ} {ε : ℝ}
    (fsk : FiniteSynthSpec) (kExp xExp b_acc c_acc : ℕ)
    (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hk1 : 1 ≤ kExp) (hx1 : 1 ≤ xExp) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hK_poly : ((2 ^ kExp : ℕ) : ℝ) ≤ ((M : ℝ) / ε) ^ (29 : ℕ))
    (hX_poly : ((2 ^ xExp : ℕ) : ℝ) ≤ ((M : ℝ) / ε) ^ (29 : ℕ))
    (hb_acc : b_acc ≤ c_acc * xExp)
    (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO_norm : ∀ i, ‖(O i).mat‖ ≤ 1)
    (hO_zb : ∀ i, zeroBlock (evalLocalCircuit (C i)) = (O i).mat) :
    let q_M : ℕ := Nat.clog 2 M
    let hqM : M ≤ 2 ^ q_M := Nat.le_pow_clog (by norm_num) M
    let q_J : ℕ := kExp / 2
    let q_b : ℕ := kExp - kExp / 2
    let J : ℕ := 2 ^ q_J
    let K : ℕ := J * 2 ^ q_b
    let X : ℕ := 2 ^ xExp
    let c_win : ℕ := 1 + xExp
    let m_win : ℕ := 2 ^ Nat.clog 2 ⌈64 * Real.sqrt (K : ℝ)⌉₊
    let q_D : ℕ := Nat.clog 2 (c_win * m_win)
    let D : ℕ := 2 ^ q_D
    let r_g : ℕ := max 1 ⌈2 * ((D : ℝ) / (J : ℝ))⌉₊
    let m_tay : ℕ := ⌈2 * Real.logb 2 (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ))⌉₊
    let p_g : ℕ := max 1 ⌈Real.logb 2 (4 * (X : ℝ) *
      (((q_D ^ 2 + D : ℕ) : ℝ) +
        3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2))))⌉₊
    let w_idx := compiledIndexedPhaseSamplerWord (J := J) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
      fsk p_g q_M hqM m_win c_win r_g C
    let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
    ∀ (acc : Fin M → Fin (2 ^ q_D) → ℕ) (flipOnReject : Bool),
      let w_coh := coherentIndexedEffectWord (b_acc := b_acc)
        (h1IdxAddrEmb q_M J q_b m_tay q_D a n) (h1IdxJRegEmb q_M J q_b m_tay q_D a n)
        w_idx (padAccTable M hqM acc) flipOnReject
      (w_coh.length : ℝ) ≤
        (2 : ℝ) ^ (44 : ℕ) * max 1 fsk.constC * ((c_acc + 1 : ℕ) : ℝ) * (1520 : ℝ) ^ fsk.polyDeg *
          ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) *
          L_gate ^ (fsk.polyDeg + 3) ∧
      ((h1IdxAnc q_M m_tay q_b q_D a + q_M + q_D + effExtraWidth (q_M + q_D) b_acc : ℕ) : ℝ) ≤
        75 * ((S : ℝ) + (452 + 2 * (c_acc : ℝ)) * paperLog ((M : ℝ) / ε)) := by
  intro q_M hqM q_J q_b J K X c_win m_win q_D D r_g m_tay p_g w_idx L_gate acc flipOnReject w_coh
  have hasymp := lem_compiled_indexed_projective_phase_asymptotic fsk kExp xExp hM haS hS hk1 hx1
    hε0 hε1 hMeps2 hK_poly hX_poly C O hO_norm hO_zb
  have hw_idx_le : (w_idx.length : ℝ) ≤
      (2 : ℝ) ^ (42 : ℕ) * max 1 fsk.constC * (1520 : ℝ) ^ fsk.polyDeg *
        ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) *
        L_gate ^ (fsk.polyDeg + 3) := hasymp.1
  have hanc_base : ((h1IdxAnc q_M m_tay q_b q_D a + q_M : ℕ) : ℝ) ≤
      75 * ((S : ℝ) + 450 * paperLog ((M : ℝ) / ε)) := hasymp.2
  have hK_eq : K = 2 ^ kExp := by
    dsimp only [K, J, q_J, q_b]
    rw [← pow_add, Nat.add_sub_cancel' (Nat.div_le_self kExp 2)]
  have hK_ge1 : 1 ≤ K := by rw [hK_eq]; exact Nat.one_le_pow _ _ (by norm_num)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 1 by omega)
  have hsqrtK1 : (1 : ℝ) ≤ Real.sqrt (K : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hK_ge1)
  have hPL_ge1 : (1 : ℝ) ≤ paperLog ((M : ℝ) / ε) := paperLog_ge_one _
  have hPL_le_L : paperLog ((M : ℝ) / ε) ≤ L_gate := by
    apply paperLog_mono (by positivity)
    have h1 : (M : ℝ) / ε ≤ (M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε := by
      have hmul : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (S : ℝ) := one_le_mul_of_one_le_of_one_le hn1 hS1
      calc (M : ℝ) / ε = (M : ℝ) * 1 / ε := by ring
        _ ≤ (M : ℝ) * (((n + 1 : ℕ) : ℝ) * (S : ℝ)) / ε := by gcongr
        _ = (M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε := by ring
    exact le_max_of_le_right h1
  have hL1 : (1 : ℝ) ≤ L_gate := hPL_ge1.trans hPL_le_L
  -- Elementary bounds on `kExp, xExp, q_M, D, q_D, b_acc` in terms of `paperLog (M / ε)`!
  have hlog2_le : Real.logb 2 ((M : ℝ) / ε) ≤ paperLog ((M : ℝ) / ε) := le_max_right _ _
  have hkExp_le : (kExp : ℝ) ≤ 29 * paperLog ((M : ℝ) / ε) := by
    have h1 : (2 : ℝ) ^ (kExp : ℝ) ≤ ((M : ℝ) / ε) ^ (29 : ℕ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hK_poly
    have h2 : (kExp : ℝ) ≤ Real.logb 2 (((M : ℝ) / ε) ^ (29 : ℕ)) :=
      (Real.le_logb_iff_rpow_le one_lt_two (by positivity)).mpr h1
    rw [Real.logb_pow] at h2
    linarith only [h2, hlog2_le]
  have hxExp_le : (xExp : ℝ) ≤ 29 * paperLog ((M : ℝ) / ε) := by
    have h1 : (2 : ℝ) ^ (xExp : ℝ) ≤ ((M : ℝ) / ε) ^ (29 : ℕ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hX_poly
    have h2 : (xExp : ℝ) ≤ Real.logb 2 (((M : ℝ) / ε) ^ (29 : ℕ)) :=
      (Real.le_logb_iff_rpow_le one_lt_two (by positivity)).mpr h1
    rw [Real.logb_pow] at h2
    linarith only [h2, hlog2_le]
  have hqM_le : (q_M : ℝ) ≤ 2 * paperLog ((M : ℝ) / ε) := by
    by_cases hM1' : M ≤ 1
    · have hMeq : M = 1 := by omega
      have hc1 : Nat.clog 2 1 = 0 := by decide
      have hqM0 : q_M = 0 := by dsimp only [q_M]; rw [hMeq, hc1]
      rw [hqM0, Nat.cast_zero]; linarith only [hPL_ge1]
    · have hpos : 1 ≤ q_M := by
        by_contra h0
        have hc0 : q_M = 0 := by omega
        have hle := hqM; rw [hc0, pow_zero] at hle; omega
      have hlt : ((q_M - 1 : ℕ) : ℝ) < Real.logb 2 (M : ℝ) := by
        have hpow : (2 : ℝ) ^ ((q_M - 1 : ℕ) : ℝ) < (M : ℝ) := by
          rw [Real.rpow_natCast]
          exact_mod_cast Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) (by omega : 1 < M)
        exact (Real.lt_logb_iff_rpow_lt one_lt_two (by positivity)).mpr hpow
      rw [Nat.cast_sub hpos, Nat.cast_one] at hlt
      have hM_le_Meps : (M : ℝ) ≤ (M : ℝ) / ε := by
        rw [le_div_iff₀ hε0]; nlinarith only [hM1, hε1]
      have hlogM : Real.logb 2 (M : ℝ) ≤ Real.logb 2 ((M : ℝ) / ε) :=
        Real.logb_le_logb_of_le one_lt_two (by positivity) hM_le_Meps
      linarith only [hlt, hlogM, hlog2_le, hPL_ge1]
  have hD_le : (D : ℝ) ≤ 7800 * Real.sqrt (K : ℝ) * paperLog ((M : ℝ) / ε) := by
    have hm_ceil : (⌈64 * Real.sqrt (K : ℝ)⌉₊ : ℝ) ≤ 65 * Real.sqrt (K : ℝ) := by
      have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 64 * Real.sqrt (K : ℝ))).le
      linarith only [h1, hsqrtK1]
    have hm_pos : 1 ≤ ⌈64 * Real.sqrt (K : ℝ)⌉₊ :=
      Nat.one_le_iff_ne_zero.mpr (by intro h0; have := (Nat.ceil_eq_zero.mp h0); linarith only [this, hsqrtK1])
    have hm_le : (m_win : ℝ) ≤ 130 * Real.sqrt (K : ℝ) := by
      have h1 : (m_win : ℝ) ≤ 2 * (⌈64 * Real.sqrt (K : ℝ)⌉₊ : ℝ) := by
        exact_mod_cast pow_clog_le_two_mul hm_pos
      linarith only [h1, hm_ceil]
    have hc_le : (c_win : ℝ) ≤ 30 * paperLog ((M : ℝ) / ε) := by
      dsimp only [c_win]; push_cast; linarith only [hxExp_le, hPL_ge1]
    have hcm_pos : 1 ≤ c_win * m_win :=
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by dsimp only [c_win]; omega) (Nat.pow_pos Nat.zero_lt_two).ne')
    have hD_2 : (D : ℝ) ≤ 2 * ((c_win : ℝ) * (m_win : ℝ)) := by
      have := pow_clog_le_two_mul hcm_pos
      have hR : (D : ℝ) ≤ 2 * ((c_win * m_win : ℕ) : ℝ) := by exact_mod_cast this
      simpa only [Nat.cast_mul] using hR
    calc (D : ℝ) ≤ 2 * ((c_win : ℝ) * (m_win : ℝ)) := hD_2
      _ ≤ 2 * ((30 * paperLog ((M : ℝ) / ε)) * (130 * Real.sqrt (K : ℝ))) := by
            gcongr
      _ = 7800 * Real.sqrt (K : ℝ) * paperLog ((M : ℝ) / ε) := by ring
  have hqD_le : (q_D : ℝ) ≤ 40 * paperLog ((M : ℝ) / ε) := by
    by_cases hqD0 : q_D = 0
    · rw [hqD0, Nat.cast_zero]; linarith only [hPL_ge1]
    · have hpos : 1 ≤ q_D := by omega
      have hlt : ((q_D - 1 : ℕ) : ℝ) < Real.logb 2 (D : ℝ) := by
        have hpow : (2 : ℝ) ^ ((q_D - 1 : ℕ) : ℝ) < (D : ℝ) := by
          rw [Real.rpow_natCast]
          have h1 : 2 ^ (q_D - 1) < 2 ^ q_D := Nat.pow_lt_pow_right (by norm_num) (by omega)
          exact_mod_cast h1
        exact (Real.lt_logb_iff_rpow_lt one_lt_two (by positivity)).mpr hpow
      rw [Nat.cast_sub hpos, Nat.cast_one] at hlt
      have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
      have hlogD : Real.logb 2 (D : ℝ) ≤ Real.logb 2 (7800 * Real.sqrt (K : ℝ) * paperLog ((M : ℝ) / ε)) :=
        Real.logb_le_logb_of_le one_lt_two hD_pos hD_le
      have h7800 : (7800 : ℝ) ≤ (2 : ℝ) ^ (13 : ℕ) := by norm_num
      have hPL_pow : paperLog ((M : ℝ) / ε) ≤ (2 : ℝ) ^ (paperLog ((M : ℝ) / ε)) := by
        have hln2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hrpow : (2 : ℝ) ^ (paperLog ((M : ℝ) / ε)) = Real.exp (Real.log 2 * paperLog ((M : ℝ) / ε)) := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
        rw [hrpow]
        have h2 : (1 / 2 : ℝ) * (Real.log 2 * paperLog ((M : ℝ) / ε)) ^ 2 +
            (Real.log 2 * paperLog ((M : ℝ) / ε)) + 1 ≤ Real.exp (Real.log 2 * paperLog ((M : ℝ) / ε)) := by
          have := Real.sum_le_exp_of_nonneg (x := Real.log 2 * paperLog ((M : ℝ) / ε))
            (by positivity) 3
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
            pow_zero, div_one, pow_one, zero_add] at this
          push_cast at this
          linarith only [this]
        have hmul1 : (1 / 2 : ℝ) * paperLog ((M : ℝ) / ε) ≤ Real.log 2 * paperLog ((M : ℝ) / ε) := by
          nlinarith only [hln2, hPL_ge1]
        have hsq1 : ((1 / 2 : ℝ) * paperLog ((M : ℝ) / ε)) ^ 2 ≤ (Real.log 2 * paperLog ((M : ℝ) / ε)) ^ 2 := by
          nlinarith only [hmul1, hPL_ge1]
        nlinarith only [h2, hmul1, hsq1, sq_nonneg (paperLog ((M : ℝ) / ε) - 2)]
      have hsqrt_half : Real.sqrt (K : ℝ) ≤ (2 : ℝ) ^ ((kExp : ℝ) / 2) := by
        rw [hK_eq]
        have h1 : ((2 ^ kExp : ℕ) : ℝ) = ((2 : ℝ) ^ ((kExp : ℝ) / 2)) ^ 2 := by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) kExp,
            ← Real.rpow_natCast ((2 : ℝ) ^ ((kExp : ℝ) / 2)) 2, ← Real.rpow_mul (by norm_num)]
          congr 1; push_cast; ring
        rw [h1, Real.sqrt_sq (by positivity)]
      have h2_bound' : 7800 * Real.sqrt (K : ℝ) * paperLog ((M : ℝ) / ε) ≤
          (2 : ℝ) ^ ((13 : ℝ) + (kExp : ℝ) / 2 + paperLog ((M : ℝ) / ε)) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num),
          show (2 : ℝ) ^ (13 : ℝ) = (2 : ℝ) ^ (13 : ℕ) from Real.rpow_natCast 2 13]
        gcongr
      have hlog_rhs' : Real.logb 2 (7800 * Real.sqrt (K : ℝ) * paperLog ((M : ℝ) / ε)) ≤
          13 + (kExp : ℝ) / 2 + paperLog ((M : ℝ) / ε) := by
        calc Real.logb 2 (7800 * Real.sqrt (K : ℝ) * paperLog ((M : ℝ) / ε))
            ≤ Real.logb 2 ((2 : ℝ) ^ ((13 : ℝ) + (kExp : ℝ) / 2 + paperLog ((M : ℝ) / ε))) :=
              Real.logb_le_logb_of_le one_lt_two (by positivity) h2_bound'
          _ = 13 + (kExp : ℝ) / 2 + paperLog ((M : ℝ) / ε) :=
              Real.logb_rpow (by norm_num) (by norm_num)
      linarith only [hlt, hlogD, hlog_rhs', hkExp_le, hPL_ge1]
  have hb_le : (b_acc : ℝ) ≤ 29 * (c_acc : ℝ) * paperLog ((M : ℝ) / ε) := by
    have h1 : (b_acc : ℝ) ≤ (c_acc : ℝ) * (xExp : ℝ) := by exact_mod_cast hb_acc
    have h2 : (c_acc : ℝ) * (xExp : ℝ) ≤ (c_acc : ℝ) * (29 * paperLog ((M : ℝ) / ε)) :=
      mul_le_mul_of_nonneg_left hxExp_le (Nat.cast_nonneg c_acc)
    linarith only [h1, h2]
  constructor
  · -- Part 1: Total Clifford+T gate bound `≤ 2^44 * max 1 fsk.constC * (c_acc + 1) * 1520^d * (Kn + √K MS) * L_gate^(d+3)`
    have hlen_nat := coherentIndexedEffectWord_length_le (b_acc := b_acc)
      (h1IdxAddrEmb q_M J q_b m_tay q_D a n) (h1IdxJRegEmb q_M J q_b m_tay q_D a n)
      w_idx (padAccTable M hqM acc) flipOnReject
    have h2qM : ((2 ^ q_M : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast pow_clog_le_two_mul hM
    have hlen_R : (w_coh.length : ℝ) ≤
        2 * (w_idx.length : ℝ) + 2 * (q_M : ℝ) + 2 * (b_acc : ℝ) +
          ((2 ^ q_M : ℕ) : ℝ) * (D : ℝ) * (108 * ((q_M : ℝ) + (q_D : ℝ)) + 120 * (b_acc : ℝ) + 51) := by
      have hcast : (w_coh.length : ℝ) ≤
          ((2 * w_idx.length + 2 * q_M + 2 * b_acc +
            2 ^ q_M * 2 ^ q_D * (108 * (q_M + q_D) + 120 * b_acc + 51) : ℕ) : ℝ) := by
        exact_mod_cast hlen_nat
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, D] using hcast
    have hc1 : (1 : ℝ) ≤ ((c_acc + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ c_acc + 1 by omega)
    have hC1 : (1 : ℝ) ≤ max 1 fsk.constC := le_max_left _ _
    have h1520 : (1 : ℝ) ≤ (1520 : ℝ) ^ fsk.polyDeg := one_le_pow₀ (by norm_num)
    have hL2_le : L_gate ^ 2 ≤ L_gate ^ (fsk.polyDeg + 3) :=
      pow_le_pow_right₀ hL1 (by omega)
    have hL1_le : L_gate ≤ L_gate ^ (fsk.polyDeg + 3) := by
      calc L_gate = L_gate ^ 1 := (pow_one L_gate).symm
        _ ≤ L_gate ^ (fsk.polyDeg + 3) := pow_le_pow_right₀ hL1 (by omega)
    have hbase_ge_MS : Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ) ≤
        (K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ) :=
      le_add_of_nonneg_left (by positivity)
    have hbase_ge_1 : (1 : ℝ) ≤ Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hsqrtK1 hM1) hS1
    have htable_factor : 108 * ((q_M : ℝ) + (q_D : ℝ)) + 120 * (b_acc : ℝ) + 51 ≤
        4600 * ((c_acc + 1 : ℕ) : ℝ) * paperLog ((M : ℝ) / ε) := by
      have hc_cast : ((c_acc + 1 : ℕ) : ℝ) = (c_acc : ℝ) + 1 := by push_cast; ring
      rw [hc_cast]
      nlinarith only [hqM_le, hqD_le, hb_le, hPL_ge1, show (0 : ℝ) ≤ (c_acc : ℝ) from Nat.cast_nonneg c_acc]
    have htable_le : ((2 ^ q_M : ℕ) : ℝ) * (D : ℝ) *
          (108 * ((q_M : ℝ) + (q_D : ℝ)) + 120 * (b_acc : ℝ) + 51) ≤
        71760000 * ((c_acc + 1 : ℕ) : ℝ) * (Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) * L_gate ^ 2 := by
      have hMD : ((2 ^ q_M : ℕ) : ℝ) * (D : ℝ) ≤
          15600 * (Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) * paperLog ((M : ℝ) / ε) := by
        calc ((2 ^ q_M : ℕ) : ℝ) * (D : ℝ)
            ≤ (2 * (M : ℝ)) * (7800 * Real.sqrt (K : ℝ) * paperLog ((M : ℝ) / ε)) := by gcongr
          _ = 15600 * (Real.sqrt (K : ℝ) * (M : ℝ) * 1) * paperLog ((M : ℝ) / ε) := by ring
          _ ≤ 15600 * (Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) * paperLog ((M : ℝ) / ε) := by gcongr
      calc ((2 ^ q_M : ℕ) : ℝ) * (D : ℝ) *
              (108 * ((q_M : ℝ) + (q_D : ℝ)) + 120 * (b_acc : ℝ) + 51)
          ≤ (15600 * (Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) * paperLog ((M : ℝ) / ε)) *
              (4600 * ((c_acc + 1 : ℕ) : ℝ) * paperLog ((M : ℝ) / ε)) := by gcongr
        _ = 71760000 * ((c_acc + 1 : ℕ) : ℝ) * (Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) *
              (paperLog ((M : ℝ) / ε)) ^ 2 := by ring
        _ ≤ 71760000 * ((c_acc + 1 : ℕ) : ℝ) * (Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) * L_gate ^ 2 := by
              gcongr
    have hlin_le : 2 * (q_M : ℝ) + 2 * (b_acc : ℝ) ≤
        62 * ((c_acc + 1 : ℕ) : ℝ) * (Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) * L_gate ^ 2 := by
      have h1 : 2 * (q_M : ℝ) + 2 * (b_acc : ℝ) ≤ 62 * ((c_acc + 1 : ℕ) : ℝ) * paperLog ((M : ℝ) / ε) := by
        have hc_cast : ((c_acc + 1 : ℕ) : ℝ) = (c_acc : ℝ) + 1 := by push_cast; ring
        rw [hc_cast]
        nlinarith only [hqM_le, hb_le, hPL_ge1, show (0 : ℝ) ≤ (c_acc : ℝ) from Nat.cast_nonneg c_acc]
      have hPL_L2 : paperLog ((M : ℝ) / ε) ≤ L_gate ^ 2 := by
        calc paperLog ((M : ℝ) / ε) ≤ L_gate := hPL_le_L
          _ = L_gate ^ 1 := (pow_one L_gate).symm
          _ ≤ L_gate ^ 2 := pow_le_pow_right₀ hL1 (by omega)
      calc 2 * (q_M : ℝ) + 2 * (b_acc : ℝ)
          ≤ 62 * ((c_acc + 1 : ℕ) : ℝ) * 1 * paperLog ((M : ℝ) / ε) := by linarith only [h1]
        _ ≤ 62 * ((c_acc + 1 : ℕ) : ℝ) * (Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) * L_gate ^ 2 := by
              gcongr
    have hextra_le : 2 * (q_M : ℝ) + 2 * (b_acc : ℝ) +
          ((2 ^ q_M : ℕ) : ℝ) * (D : ℝ) * (108 * ((q_M : ℝ) + (q_D : ℝ)) + 120 * (b_acc : ℝ) + 51) ≤
        (2 : ℝ) ^ (43 : ℕ) * max 1 fsk.constC * ((c_acc + 1 : ℕ) : ℝ) * (1520 : ℝ) ^ fsk.polyDeg *
          ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) * L_gate ^ (fsk.polyDeg + 3) := by
      have h72M : (71760062 : ℝ) ≤ (2 : ℝ) ^ (43 : ℕ) := by norm_num
      have hsum : 2 * (q_M : ℝ) + 2 * (b_acc : ℝ) +
            ((2 ^ q_M : ℕ) : ℝ) * (D : ℝ) * (108 * ((q_M : ℝ) + (q_D : ℝ)) + 120 * (b_acc : ℝ) + 51) ≤
          71760062 * ((c_acc + 1 : ℕ) : ℝ) * (Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) * L_gate ^ 2 := by
        linarith only [hlin_le, htable_le]
      calc _ ≤ 71760062 * 1 * ((c_acc + 1 : ℕ) : ℝ) * 1 *
                (Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) * L_gate ^ 2 := by linarith only [hsum]
        _ ≤ (2 : ℝ) ^ (43 : ℕ) * max 1 fsk.constC * ((c_acc + 1 : ℕ) : ℝ) * (1520 : ℝ) ^ fsk.polyDeg *
              ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) * L_gate ^ (fsk.polyDeg + 3) := by
              gcongr
    have h2w_le : 2 * (w_idx.length : ℝ) ≤
        (2 : ℝ) ^ (43 : ℕ) * max 1 fsk.constC * ((c_acc + 1 : ℕ) : ℝ) * (1520 : ℝ) ^ fsk.polyDeg *
          ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) * L_gate ^ (fsk.polyDeg + 3) := by
      have h43 : 2 * (2 : ℝ) ^ (42 : ℕ) = (2 : ℝ) ^ (43 : ℕ) := by norm_num
      calc 2 * (w_idx.length : ℝ)
          ≤ 2 * ((2 : ℝ) ^ (42 : ℕ) * max 1 fsk.constC * (1520 : ℝ) ^ fsk.polyDeg *
              ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) * L_gate ^ (fsk.polyDeg + 3)) := by
                gcongr
        _ = (2 * (2 : ℝ) ^ (42 : ℕ)) * max 1 fsk.constC * 1 * (1520 : ℝ) ^ fsk.polyDeg *
              ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) * L_gate ^ (fsk.polyDeg + 3) := by ring
        _ = (2 : ℝ) ^ (43 : ℕ) * max 1 fsk.constC * 1 * (1520 : ℝ) ^ fsk.polyDeg *
              ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) * L_gate ^ (fsk.polyDeg + 3) := by
                rw [h43]
        _ ≤ _ := by gcongr
    have h44 : (2 : ℝ) ^ (43 : ℕ) + (2 : ℝ) ^ (43 : ℕ) = (2 : ℝ) ^ (44 : ℕ) := by norm_num
    calc (w_coh.length : ℝ)
        ≤ 2 * (w_idx.length : ℝ) + (2 * (q_M : ℝ) + 2 * (b_acc : ℝ) +
            ((2 ^ q_M : ℕ) : ℝ) * (D : ℝ) * (108 * ((q_M : ℝ) + (q_D : ℝ)) + 120 * (b_acc : ℝ) + 51)) := by
              linarith only [hlen_R]
      _ ≤ (2 : ℝ) ^ (43 : ℕ) * max 1 fsk.constC * ((c_acc + 1 : ℕ) : ℝ) * (1520 : ℝ) ^ fsk.polyDeg *
            ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) * L_gate ^ (fsk.polyDeg + 3) +
          (2 : ℝ) ^ (43 : ℕ) * max 1 fsk.constC * ((c_acc + 1 : ℕ) : ℝ) * (1520 : ℝ) ^ fsk.polyDeg *
            ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) * L_gate ^ (fsk.polyDeg + 3) :=
            add_le_add h2w_le hextra_le
      _ = _ := by
            have : ∀ t : ℝ, (2 : ℝ) ^ (43 : ℕ) * t + (2 : ℝ) ^ (43 : ℕ) * t = (2 : ℝ) ^ (44 : ℕ) * t :=
              fun t => by rw [← add_mul, h44]
            simpa only [mul_assoc] using this _
  · -- Part 2: Total clean ancillas `≤ 75 * (S + (452 + 2 * c_acc) * paperLog (M / ε))`
    have hex_f : effExtraWidth (q_M + q_D) b_acc = 3 * b_acc + (q_M + q_D) + 6 :=
      effExtraWidth_formula (q_M + q_D) b_acc
    have hsplit : ((h1IdxAnc q_M m_tay q_b q_D a + q_M + q_D + effExtraWidth (q_M + q_D) b_acc : ℕ) : ℝ) =
        ((h1IdxAnc q_M m_tay q_b q_D a + q_M : ℕ) : ℝ) + (q_M : ℝ) + 2 * (q_D : ℝ) + 3 * (b_acc : ℝ) + 6 := by
      rw [hex_f]; push_cast; ring
    rw [hsplit]
    have htail : (q_M : ℝ) + 2 * (q_D : ℝ) + 3 * (b_acc : ℝ) + 6 ≤
        75 * ((2 + 2 * (c_acc : ℝ)) * paperLog ((M : ℝ) / ε)) := by
      nlinarith only [hqM_le, hqD_le, hb_le, hPL_ge1, show (0 : ℝ) ≤ (c_acc : ℝ) from Nat.cast_nonneg c_acc]
    linarith only [hanc_base, htail]

/-- Peeling-level coherent sampler package extending `RealizedLevelSampler` with the coherent
    address-indexed effect word (retaining `|i⟩` in superposition for arbitrary joint tables). -/
structure CoherentRealizedLevelSampler {n M a S : ℕ} {ε : ℝ}
    (fsk : FiniteSynthSpec) (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ) (k_q j l : ℕ) where
  base : RealizedLevelSampler (ε := ε) fsk C O k_q j l
  addrEmb : Fin base.q_M ↪ Fin base.N_idx
  hqM_le : M ≤ 2 ^ base.q_M
  hcoh_effect : ∀ (b_acc c_acc : ℕ) (_hb : b_acc ≤ c_acc * peelingAExp M l)
      (acc : Fin M → Fin (2 ^ base.q_D) → ℕ) (_hacc : ∀ i y, acc i y ≤ 2 ^ b_acc)
      (flipOnReject : Bool),
    let w_coh := coherentIndexedEffectWord (b_acc := b_acc) addrEmb base.yEmb base.w_idx
      (padAccTable M hqM_le acc) flipOnReject
    let U_coh := reindexMat (cohEffSplitEquiv (q_M := base.q_M) (b_acc := b_acc) base.e_s)
      (evalCliffordTWord w_coh)
    let E_target := paddedIndexedBlockDiag M hqM_le
      (fun i => if flipOnReject then (compiledEffect (b := b_acc) base.V_real base.hV_u acc i).mat
        else 1 - (compiledEffect (b := b_acc) base.V_real base.hV_u acc i).mat)
      (if flipOnReject then 0 else 1)
    (w_coh.length : ℝ) ≤
      (2 : ℝ) ^ (44 : ℕ) * max 1 fsk.constC * ((c_acc + 1 : ℕ) : ℝ) * (1520 : ℝ) ^ fsk.polyDeg *
        ((peelingK M k_q j l : ℝ) * (n : ℝ) + Real.sqrt (peelingK M k_q j l : ℝ) * (M : ℝ) * (S : ℝ)) *
        (paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))) ^ (fsk.polyDeg + 3) ∧
    ((base.w_anc + base.q_D + effExtraWidth (base.q_M + base.q_D) b_acc : ℕ) : ℝ) ≤
      75 * ((S : ℝ) + (452 + 2 * (c_acc : ℝ)) * paperLog ((M : ℝ) / ε)) ∧
    IsBlockEncoding U_coh E_target 1 0

private def transportCoherentLevelSampler {n M a S k_q j l N_idx w_anc q_D q_M K₁ : ℕ} {ε : ℝ}
    (fsk : FiniteSynthSpec) (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hK : K₁ = peelingK M k_q j l)
    (hqM_eq : q_M = Nat.clog 2 M)
    (hqM_le : M ≤ 2 ^ q_M)
    (w_idx : List (CliffordTGate N_idx))
    (w_at : Fin M → List (CliffordTGate N_idx))
    (hw_at_len : ∀ i, (w_at i).length ≤ w_idx.length + 12 * q_M)
    (e_s : (QubitVec w_anc × Fin (2 ^ q_D)) × (Fin K₁ → QubitVec n) ≃ QubitVec N_idx)
    (addrEmb : Fin q_M ↪ Fin N_idx)
    (yEmb : Fin q_D ↪ Fin N_idx)
    (hyEmb : ∀ av y xs r, e_s ((av, y), xs) (yEmb r) = (qubitVecEquivFin q_D).symm y r)
    (z : Fin (2 ^ q_D) → ℝ)
    (hD_ge : (1 + peelingAExp M l) * (2 ^ Nat.clog 2 ⌈64 * Real.sqrt (K₁ : ℝ)⌉₊) ≤ 2 ^ q_D)
    (htv : ∀ (ρ : MState (QubitVec n)) (i : Fin M),
      tvDist ((samplerPOVM (reindexMat e_s (evalCliffordTWord (w_at i)))
          (reindexMat_mem_unitary e_s (evalCliffordTWord_mem_unitary (w_at i)))).measure (ρ ⊗ᴹ^ K₁))
        ((samplerPOVM (idealPhaseUnitary (K := K₁) (O i)
            (2 ^ Nat.clog 2 ⌈64 * Real.sqrt (K₁ : ℝ)⌉₊) (1 + peelingAExp M l) (2 ^ q_D)
            (Nat.pow_pos Nat.zero_lt_two))
          (idealPhaseUnitary_unitary (O i) (Nat.pow_pos Nat.zero_lt_two) (by omega) hD_ge)).measure
          (ρ ⊗ᴹ^ K₁)) ≤ 1 / (2 * (peelingX M l : ℝ)))
    (hcpl : ∀ (ρ : MState (QubitVec n)) (i : Fin M),
      ∃ π : ProbDistribution (Fin (2 ^ q_D) × (Fin K₁ → QubitVec n)),
        probMap Prod.fst π = (samplerPOVM (reindexMat e_s (evalCliffordTWord (w_at i)))
          (reindexMat_mem_unitary e_s (evalCliffordTWord_mem_unitary (w_at i)))).measure (ρ ⊗ᴹ^ K₁) ∧
        probMap Prod.snd π = probProdPi (fun _ => spectralLaw (O i) ρ) ∧
        probEvent π (fun p => 1 / (2 * Real.sqrt (K₁ : ℝ)) <
          |z p.1 - copyAvgEig K₁ (O i) p.2|) ≤ 1 / (peelingX M l : ℝ))
    (heff : ∀ (i : Fin M) (b_acc : ℕ) (acc : Fin (2 ^ q_D) → ℕ) (_hacc : ∀ y, acc y ≤ 2 ^ b_acc)
        (flipOnReject : Bool),
      let w_eff := compiledEffectWord (b_acc := b_acc) yEmb (w_at i) acc flipOnReject
      let U_eff := reindexMat (effSplitEquiv (b_acc := b_acc) e_s) (evalCliffordTWord w_eff)
      let E_mat := (compiledEffect (M := 1) (b := b_acc)
        (fun _ => reindexMat e_s (evalCliffordTWord (w_at i)))
        (fun _ => reindexMat_mem_unitary e_s (evalCliffordTWord_mem_unitary (w_at i)))
        (fun _ => acc) 0).mat
      w_eff.length ≤ 2 * (w_at i).length + 2 * b_acc + 2 ^ q_D * (108 * q_D + 120 * b_acc + 51) ∧
      effExtraWidth q_D b_acc = 3 * b_acc + q_D + 6 ∧
      IsBlockEncoding U_eff (if flipOnReject then E_mat else 1 - E_mat) 1 0)
    (hgate : (w_idx.length : ℝ) ≤
      (2 : ℝ) ^ (42 : ℕ) * max 1 fsk.constC * (1520 : ℝ) ^ fsk.polyDeg *
        ((K₁ : ℝ) * (n : ℝ) + Real.sqrt (K₁ : ℝ) * (M : ℝ) * (S : ℝ)) *
        (paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))) ^ (fsk.polyDeg + 3))
    (haux : (w_anc : ℝ) ≤ 75 * ((S : ℝ) + 450 * paperLog ((M : ℝ) / ε)))
    (hcoh : ∀ (b_acc c_acc : ℕ) (_hb : b_acc ≤ c_acc * peelingAExp M l)
        (acc : Fin M → Fin (2 ^ q_D) → ℕ) (_hacc : ∀ i y, acc i y ≤ 2 ^ b_acc)
        (flipOnReject : Bool),
      let w_coh := coherentIndexedEffectWord (b_acc := b_acc) addrEmb yEmb w_idx
        (padAccTable M hqM_le acc) flipOnReject
      let U_coh := reindexMat (cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s)
        (evalCliffordTWord w_coh)
      let E_target := paddedIndexedBlockDiag M hqM_le
        (fun i => if flipOnReject then
            (compiledEffect (b := b_acc) (fun k => reindexMat e_s (evalCliffordTWord (w_at k)))
              (fun k => reindexMat_mem_unitary e_s (evalCliffordTWord_mem_unitary (w_at k))) acc i).mat
          else 1 - (compiledEffect (b := b_acc) (fun k => reindexMat e_s (evalCliffordTWord (w_at k)))
              (fun k => reindexMat_mem_unitary e_s (evalCliffordTWord_mem_unitary (w_at k))) acc i).mat)
        (if flipOnReject then 0 else 1)
      (w_coh.length : ℝ) ≤
        (2 : ℝ) ^ (44 : ℕ) * max 1 fsk.constC * ((c_acc + 1 : ℕ) : ℝ) * (1520 : ℝ) ^ fsk.polyDeg *
          ((K₁ : ℝ) * (n : ℝ) + Real.sqrt (K₁ : ℝ) * (M : ℝ) * (S : ℝ)) *
          (paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))) ^ (fsk.polyDeg + 3) ∧
      ((w_anc + q_D + effExtraWidth (q_M + q_D) b_acc : ℕ) : ℝ) ≤
        75 * ((S : ℝ) + (452 + 2 * (c_acc : ℝ)) * paperLog ((M : ℝ) / ε)) ∧
      IsBlockEncoding U_coh E_target 1 0) :
    CoherentRealizedLevelSampler (ε := ε) fsk C O k_q j l := by
  subst hK
  exact
    { base :=
        { N_idx := N_idx
          w_anc := w_anc
          q_D := q_D
          q_M := q_M
          hqM_eq := hqM_eq
          w_idx := w_idx
          w_at := w_at
          hw_at_len := hw_at_len
          e_s := e_s
          yEmb := yEmb
          hyEmb := hyEmb
          V_real := fun i => reindexMat e_s (evalCliffordTWord (w_at i))
          hV_eq := fun _ => rfl
          hV_u := fun i => reindexMat_mem_unitary e_s (evalCliffordTWord_mem_unitary (w_at i))
          z := z
          htv_ideal := fun ρ i => ⟨hD_ge, htv ρ i⟩
          hcouple := hcpl
          heffect := heff
          hgate_actual := hgate
          haux_actual := haux }
      addrEmb := addrEmb
      hqM_le := hqM_le
      hcoh_effect := hcoh }

/-- Instantiates `CoherentRealizedLevelSampler` at every peeling level `j : Fin (peelingLevels ε)`
    directly from explicit `LocalGateCircuitDesc` input circuits. -/
theorem compiled_peeling_level_sampler_coherent {n M a S k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (fsk : FiniteSynthSpec)
    (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO_norm : ∀ i, ‖(O i).mat‖ ≤ 1)
    (hO_zb : ∀ i, zeroBlock (evalLocalCircuit (C i)) = (O i).mat)
    (j : Fin (peelingLevels ε)) :
    Nonempty (CoherentRealizedLevelSampler (ε := ε) fsk C O k_q j.val (peelingLevels ε - 1 - j.val)) := by
  set l : ℕ := peelingLevels ε - 1 - j.val
  set kExp : ℕ := peelingKExp M k_q j.val l
  set xExp : ℕ := peelingAExp M l
  have hk1 : 1 ≤ kExp := le_max_left _ _
  have hx1 : 1 ≤ xExp := by dsimp only [xExp, peelingAExp]; omega
  have hpoly := peeling_polyK_bounds hM hε0 hε1 hMeps2 j.isLt hkq (kq_le_peelingAExp hkq_le l)
  have hmain := lem_compiled_indexed_projective_phase fsk kExp xExp hx1 C O hO_norm hO_zb
  have hasymp := lem_compiled_indexed_projective_phase_asymptotic fsk kExp xExp hM haS hS hk1 hx1
    hε0 hε1 hMeps2 hpoly.1 hpoly.2 C O hO_norm hO_zb
  set q_M : ℕ := Nat.clog 2 M
  have hqM : M ≤ 2 ^ q_M := Nat.le_pow_clog (by norm_num) M
  set q_J : ℕ := kExp / 2
  set q_b : ℕ := kExp - kExp / 2
  set J_g : ℕ := 2 ^ q_J
  set K_raw : ℕ := J_g * 2 ^ q_b
  set c_win : ℕ := 1 + xExp
  set m_win : ℕ := 2 ^ Nat.clog 2 ⌈64 * Real.sqrt (K_raw : ℝ)⌉₊
  set q_D : ℕ := Nat.clog 2 (c_win * m_win)
  set D_val : ℕ := 2 ^ q_D
  set s_dyad : ℕ := Nat.clog 2 ⌈4 * Real.sqrt (K_raw : ℝ)⌉₊
  set r_g : ℕ := max 1 ⌈2 * ((D_val : ℝ) / (J_g : ℝ))⌉₊
  set m_tay : ℕ := ⌈2 * Real.logb 2 (16 * (J_g : ℝ) * (r_g : ℝ) * ((2 ^ xExp : ℕ) : ℝ))⌉₊
  set p_g : ℕ := max 1 ⌈Real.logb 2 (4 * ((2 ^ xExp : ℕ) : ℝ) *
    (((q_D ^ 2 + D_val : ℕ) : ℝ) +
      3 * (J_g : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2))))⌉₊
  have hK_eq : K_raw = peelingK M k_q j.val l := by
    change K_raw = 2 ^ kExp; exact hmain.1
  have hD_ge_raw : (1 + peelingAExp M l) * (2 ^ Nat.clog 2 ⌈64 * Real.sqrt (K_raw : ℝ)⌉₊) ≤ 2 ^ q_D :=
    Nat.le_pow_clog (by norm_num) _
  exact ⟨transportCoherentLevelSampler fsk C O hK_eq rfl hqM
    (compiledIndexedPhaseSamplerWord (J := J_g) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
      fsk p_g q_M hqM m_win c_win r_g C)
    (fun i => compiledIndexedPhaseSamplerAtWord (J := J_g) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
      fsk p_g q_M hqM m_win c_win r_g C i)
    hmain.2.2.1
    (h1IdxSplitEquiv q_M J_g q_b m_tay q_D a n)
    (h1IdxAddrEmb q_M J_g q_b m_tay q_D a n)
    (h1IdxJRegEmb q_M J_g q_b m_tay q_D a n)
    (fun av y xs r => h1IdxSplitEquiv_jReg q_M J_g q_b m_tay q_D a n av y xs r)
    (dyadicPhase s_dyad (2 ^ q_D))
    hD_ge_raw
    (fun ρ i => (hmain.2.2.2.2.2 i ρ).1)
    (fun ρ i => (hmain.2.2.2.2.2 i ρ).2)
    (fun i b_acc acc hacc flipOnReject =>
      evalCliffordTWord_compiledIndexedEffectWord (J := J_g) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
        fsk p_g q_M hqM m_win c_win r_g C i b_acc acc hacc flipOnReject)
    hasymp.1
    hasymp.2
    (fun b_acc c_acc hb acc hacc flipOnReject => by
      have hcoh_exact := (lem_h1_coherent_indexed_effect fsk kExp xExp b_acc hx1 C O hO_norm hO_zb).2.2
        acc hacc flipOnReject
      have hcoh_asymp := lem_h1_coherent_indexed_effect_asymptotic fsk kExp xExp b_acc c_acc
        hM haS hS hk1 hx1 hε0 hε1 hMeps2 hpoly.1 hpoly.2 hb C O hO_norm hO_zb acc flipOnReject
      exact ⟨hcoh_asymp.1, hcoh_asymp.2, hcoh_exact.2.2.1⟩)⟩

end LemmaH1Coherent

/-! ## Section 4: Concrete `M = 3` Superposition & Padded-Address Regression (`INDEX` Check) -/

section CoherentIndexedRegression

private def icePauliZ1Mat : Matrix (QubitVec 1) (QubitVec 1) ℂ :=
  Matrix.of fun x y => if x = y then (if x 0 = 0 then 1 else -1) else 0

private lemma icePauliZ1Mat_herm : icePauliZ1Mat.IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, icePauliZ1Mat, Matrix.of_apply]
  by_cases h : y = x
  · subst h; simp only [↓reduceIte]; rcases qbit_cases_ice (y 0) with h0 | h0 <;> simp [h0]
  · simp [h, Ne.symm h]

private lemma icePauliZ1Mat_unitary : icePauliZ1Mat ∈ Matrix.unitaryGroup (QubitVec 1) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext x y
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    icePauliZ1Mat, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single x]
  · by_cases h : x = y
    · subst h; simp only [↓reduceIte]; rcases qbit_cases_ice (x 0) with h0 | h0 <;> simp [h0]
    · simp [h]
  · intro z _ hz; simp [hz]
  · simp

private def icePauliZ1Obs : HermitianMat (QubitVec 1) ℂ := ⟨icePauliZ1Mat, icePauliZ1Mat_herm⟩

private lemma icePauliZ1CircuitDesc_zb :
    zeroBlock (evalLocalCircuit pauliZ1CircuitDesc) = icePauliZ1Obs.mat := by
  ext x y
  change evalLocalCircuitFlat pauliZ1CircuitDesc (splitAddEquiv 0 1 (0, x)) (splitAddEquiv 0 1 (0, y)) =
    icePauliZ1Mat x y
  have hflat : evalLocalCircuitFlat pauliZ1CircuitDesc = liftSubsetMat (singleEmb (0 : Fin 1)) icePauliZ1Mat := by
    simp only [evalLocalCircuitFlat, pauliZ1CircuitDesc, evalLocalGate, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    rfl
  rw [hflat, liftSubsetMat]
  have hout : ∀ j : Fin 1, j ∉ Set.range (singleEmb (0 : Fin 1)) →
      splitAddEquiv 0 1 (0, x) j = splitAddEquiv 0 1 (0, y) j := fun j hj =>
    (hj ⟨0, Fin.ext (by fin_cases j; rfl)⟩).elim
  rw [ite_pos_ice hout]
  have hsp : ∀ z : QubitVec 1, (fun r : Fin 1 => splitAddEquiv 0 1 (0, z) (singleEmb (0 : Fin 1) r)) = z := by
    intro z; funext r; fin_cases r; rfl
  rw [hsp x, hsp y]

private lemma icePauliI1CircuitDesc_zb :
    zeroBlock (evalLocalCircuit pauliI1CircuitDesc) = (1 : HermitianMat (QubitVec 1) ℂ).mat := by
  ext x y
  change (1 : Matrix (QubitVec 1) (QubitVec 1) ℂ) (splitAddEquiv 0 1 (0, x)) (splitAddEquiv 0 1 (0, y)) =
    (1 : Matrix (QubitVec 1) (QubitVec 1) ℂ) x y
  simp only [Matrix.one_apply]
  by_cases h : x = y
  · rw [ite_pos_ice h, ite_pos_ice (by rw [h])]
  · rw [ite_neg_ice h, ite_neg_ice (fun heq => h (congrArg Prod.snd ((splitAddEquiv 0 1).injective heq)))]

/-- Opaque algebraic core for `indexed_coherent_effect_M3_superposition_regression`
    (keeps `w_idx`, `V_real`, `U_E`, `U_C` opaque during tactic elaboration). -/
private lemma m3_reg_algebra {w_anc q_M q_D K : ℕ} {W_coh : Type}
    [Fintype W_coh] [DecidableEq W_coh] [Zero W_coh]
    (hqM : 3 ≤ 2 ^ q_M) (hqM2_lt : 3 < 2 ^ q_M)
    (V_real : Fin 3 → Matrix ((QubitVec w_anc × Fin (2 ^ q_D)) × (Fin K → QubitVec 1))
      ((QubitVec w_anc × Fin (2 ^ q_D)) × (Fin K → QubitVec 1)) ℂ)
    (hV_real : ∀ i, V_real i ∈ Matrix.unitaryGroup _ ℂ)
    (U_E U_C : Matrix (W_coh × (Fin (2 ^ q_M) × (Fin K → QubitVec 1)))
      (W_coh × (Fin (2 ^ q_M) × (Fin K → QubitVec 1))) ℂ)
    (acc : Fin 3 → Fin (2 ^ q_D) → ℕ)
    (hacc0 : ∀ y, acc 0 y = 2) (hacc1 : ∀ y, acc 1 y = 0) (hacc2 : ∀ y, acc 2 y = 1)
    (hBE_E : IsBlockEncoding U_E
      (paddedIndexedBlockDiag 3 hqM (fun i => (compiledEffect (b := 1) V_real hV_real acc i).mat) 0) 1 0)
    (hBE_C : IsBlockEncoding U_C
      (paddedIndexedBlockDiag 3 hqM (fun i => 1 - (compiledEffect (b := 1) V_real hV_real acc i).mat) 1) 1 0) :
    let E_i := fun i : Fin 3 => (compiledEffect (b := 1) V_real hV_real acc i).mat
    let a0 : Fin (2 ^ q_M) := ⟨0, by omega⟩
    let a1 : Fin (2 ^ q_M) := ⟨1, by omega⟩
    let a2 : Fin (2 ^ q_M) := ⟨2, by omega⟩
    let a3 : Fin (2 ^ q_M) := ⟨3, hqM2_lt⟩
    E_i 0 = 1 ∧ E_i 1 = 0 ∧
    E_i 2 = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin K → QubitVec 1) (Fin K → QubitVec 1) ℂ) ∧
    E_i 0 ≠ E_i 1 ∧
    (∀ (ψ_b : Fin (2 ^ q_M) → (Fin K → QubitVec 1) → ℂ) (xs : Fin K → QubitVec 1),
      let ψ : Fin (2 ^ q_M) × (Fin K → QubitVec 1) → ℂ := fun p => ((1 / 2 : ℝ) : ℂ) * ψ_b p.1 p.2
      (zeroBlock U_E *ᵥ ψ) (a0, xs) = ((1 / 2 : ℝ) : ℂ) * ψ_b a0 xs ∧
      (zeroBlock U_E *ᵥ ψ) (a1, xs) = 0 ∧
      (zeroBlock U_E *ᵥ ψ) (a2, xs) = ((1 / 4 : ℝ) : ℂ) * ψ_b a2 xs ∧
      (zeroBlock U_E *ᵥ ψ) (a3, xs) = 0 ∧
      (zeroBlock U_C *ᵥ ψ) (a0, xs) = 0 ∧
      (zeroBlock U_C *ᵥ ψ) (a1, xs) = ((1 / 2 : ℝ) : ℂ) * ψ_b a1 xs ∧
      (zeroBlock U_C *ᵥ ψ) (a2, xs) = ((1 / 4 : ℝ) : ℂ) * ψ_b a2 xs ∧
      (zeroBlock U_C *ᵥ ψ) (a3, xs) = ((1 / 2 : ℝ) : ℂ) * ψ_b a3 xs) := by
  intro E_i a0 a1 a2 a3
  have hsum_povm : ∀ i : Fin 3,
      (∑ y : Fin (2 ^ q_D), ((samplerPOVM (V_real i) (hV_real i)).mats y).mat) = 1 := fun i => by
    have h1 := congrArg HermitianMat.mat (samplerPOVM (V_real i) (hV_real i)).normalized
    simpa [HermitianMat.mat_finset_sum] using h1
  have hE0 : E_i 0 = 1 := by
    have h0 : E_i 0 = ∑ y : Fin (2 ^ q_D), (((2 : ℝ) / ((2 ^ 1 : ℕ) : ℝ)) •
        ((samplerPOVM (V_real 0) (hV_real 0)).mats y).mat) := by
      dsimp only [E_i, compiledEffect]
      rw [HermitianMat.mat_finset_sum]
      refine Finset.sum_congr rfl fun y _ => by rw [hacc0 y]; simp
    rw [h0]
    simp only [show ((2 : ℝ) / ((2 ^ 1 : ℕ) : ℝ)) = 1 by norm_num, one_smul]
    exact hsum_povm 0
  have hE1 : E_i 1 = 0 := by
    have h1 : E_i 1 = ∑ y : Fin (2 ^ q_D), (((0 : ℝ) / ((2 ^ 1 : ℕ) : ℝ)) •
        ((samplerPOVM (V_real 1) (hV_real 1)).mats y).mat) := by
      dsimp only [E_i, compiledEffect]
      rw [HermitianMat.mat_finset_sum]
      refine Finset.sum_congr rfl fun y _ => by rw [hacc1 y]; simp
    rw [h1]; simp
  have hE2 : E_i 2 = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin K → QubitVec 1) (Fin K → QubitVec 1) ℂ) := by
    have h2 : E_i 2 = ∑ y : Fin (2 ^ q_D), (((1 : ℝ) / ((2 ^ 1 : ℕ) : ℝ)) •
        ((samplerPOVM (V_real 2) (hV_real 2)).mats y).mat) := by
      dsimp only [E_i, compiledEffect]
      rw [HermitianMat.mat_finset_sum]
      refine Finset.sum_congr rfl fun y _ => by rw [hacc2 y]; simp
    rw [h2, ← Finset.smul_sum, hsum_povm 2]
    ext u v; simp [Complex.real_smul]
  have hE01 : E_i 0 ≠ E_i 1 := by
    intro heq
    have h00 := congrFun (congrFun (hE0.symm.trans (heq.trans hE1)) 0) 0
    simp at h00
  have hzb_E : zeroBlock U_E = paddedIndexedBlockDiag 3 hqM E_i 0 := by
    have h1 := hBE_E.2
    rw [Complex.ofReal_one, one_smul, norm_le_zero_iff, sub_eq_zero] at h1
    exact h1.symm
  have hzb_C : zeroBlock U_C = paddedIndexedBlockDiag 3 hqM (fun i => 1 - E_i i) 1 := by
    have h1 := hBE_C.2
    rw [Complex.ofReal_one, one_smul, norm_le_zero_iff, sub_eq_zero] at h1
    exact h1.symm
  refine ⟨hE0, hE1, hE2, hE01, ?_⟩
  intro ψ_b xs ψ
  have h1mul : ∀ (v : (Fin K → QubitVec 1) → ℂ), ((1 : Matrix _ _ ℂ) *ᵥ v) xs = v xs :=
    fun v => by simp
  have h0mul : ∀ (v : (Fin K → QubitVec 1) → ℂ), ((0 : Matrix _ _ ℂ) *ᵥ v) xs = 0 :=
    fun v => by simp
  have hsmul_mul : ∀ (c : ℂ) (v : (Fin K → QubitVec 1) → ℂ),
      ((c • (1 : Matrix _ _ ℂ)) *ᵥ v) xs = c * v xs := fun c v => by
    simp [Matrix.smul_mulVec]
  have h1subE2 : (1 : Matrix _ _ ℂ) - E_i 2 = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) := by
    rw [hE2]; ext u v; by_cases h : u = v <;> simp [h]; norm_num
  rw [hzb_E, hzb_C]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [paddedIndexedBlockDiag_mulVec, dite_pos_ice (show a0.val < 3 by show 0 < 3; omega),
      show (⟨a0.val, _⟩ : Fin 3) = 0 from rfl, hE0, h1mul]
  · rw [paddedIndexedBlockDiag_mulVec, dite_pos_ice (show a1.val < 3 by show 1 < 3; omega),
      show (⟨a1.val, _⟩ : Fin 3) = 1 from rfl, hE1, h0mul]
  · rw [paddedIndexedBlockDiag_mulVec, dite_pos_ice (show a2.val < 3 by show 2 < 3; omega),
      show (⟨a2.val, _⟩ : Fin 3) = 2 from rfl, hE2, hsmul_mul]
    dsimp only [ψ]; norm_num [← mul_assoc]
  · rw [paddedIndexedBlockDiag_mulVec, dite_neg_ice (show ¬ a3.val < 3 by show ¬ 3 < 3; omega), h0mul]
  · rw [paddedIndexedBlockDiag_mulVec, dite_pos_ice (show a0.val < 3 by show 0 < 3; omega),
      show (⟨a0.val, _⟩ : Fin 3) = 0 from rfl, hE0, sub_self, h0mul]
  · rw [paddedIndexedBlockDiag_mulVec, dite_pos_ice (show a1.val < 3 by show 1 < 3; omega),
      show (⟨a1.val, _⟩ : Fin 3) = 1 from rfl, hE1, sub_zero, h1mul]
  · rw [paddedIndexedBlockDiag_mulVec, dite_pos_ice (show a2.val < 3 by show 2 < 3; omega),
      show (⟨a2.val, _⟩ : Fin 3) = 2 from rfl, h1subE2, hsmul_mul]
    dsimp only [ψ]; norm_num [← mul_assoc]
  · rw [paddedIndexedBlockDiag_mulVec, dite_neg_ice (show ¬ a3.val < 3 by show ¬ 3 < 3; omega), h1mul]

/-- **Concrete `M = 3` Coherent Indexed-Effect Regression (`INDEX` Check):**
    Tests non-power-of-two `M = 3` (`q_M = 2`, `2 ^ q_M = 4`, unused padded address `3`),
    `n = 1`, `a = 0`, `S = 1`, `kExp = 1` (`K = 2`), `xExp = 1` (`X = 2`), `b_acc = 1` (`2^b_acc = 2`),
    with `C = ![pauliZ1CircuitDesc, pauliZ1CircuitDesc, pauliI1CircuitDesc]` (so valid labels
    `0` and `1` share the EXACT same observable `Z` and identical readings `y`!) and joint table
    `acc 0 y = 2` (accept `1`), `acc 1 y = 0` (reject `0`), `acc 2 y = 1` (accept `1/2`):
    1. **Single-sampler sharing:** `w_coh` invokes the shared `w_idx` ONCE forward + ONCE backward,
       with length `≤ 2 * w_idx.length + 6 + 4 * 2 ^ q_D * (108 * (2 + q_D) + 171)`.
    2. **Exact `scale = 1, error = 0` `IsBlockEncoding`** of BOTH `E` (`flipOnReject = true`) AND
       `I - E` (`flipOnReject = false`) across all 4 addresses `Fin 4`.
    3. **Opposite table decisions on shared observable & reading:** `E 0 = 1`, `E 1 = 0`,
       `E 2 = (1 / 2) • 1`, and `E 0 ≠ E 1`.
    4. **Coherent 4-branch superposition & unused padded address `i = 3`:** on ANY superposition
       `ψ(a, xs) = (1/2) * ψ_branch a xs` over `a ∈ {0, 1, 2, 3}`:
       - `zeroBlock U_E *ᵥ ψ` gives `(1/2) ψ_branch 0` on `a = 0`, `0` on `a = 1`,
         `(1/4) ψ_branch 2` on `a = 2`, and `0` on unused padded address `a = 3`;
       - `zeroBlock U_compl *ᵥ ψ` gives `0` on `a = 0`, `(1/2) ψ_branch 1` on `a = 1`,
         `(1/4) ψ_branch 2` on `a = 2`, and `(1/2) ψ_branch 3` on unused padded address `a = 3`!
    5. **Genuine sampler TV `≤ 1/4` and coupling `≤ 1/2`** for every `i : Fin 3` and every `ρ`. -/
theorem indexed_coherent_effect_M3_superposition_regression :
    let fsk := unconditionalFiniteSynthSpec
    let C : Fin 3 → LocalGateCircuitDesc 0 1 1 :=
      ![pauliZ1CircuitDesc, pauliZ1CircuitDesc, pauliI1CircuitDesc]
    let O : Fin 3 → HermitianMat (QubitVec 1) ℂ :=
      ![icePauliZ1Obs, icePauliZ1Obs, (1 : HermitianMat (QubitVec 1) ℂ)]
    let q_M : ℕ := Nat.clog 2 3
    have hqM : 3 ≤ 2 ^ q_M := Nat.le_pow_clog (by norm_num) 3
    let q_J : ℕ := 1 / 2
    let q_b : ℕ := 1 - 1 / 2
    let J : ℕ := 2 ^ q_J
    let K : ℕ := J * 2 ^ q_b
    let X : ℕ := 2 ^ 1
    let c_win : ℕ := 1 + 1
    let m_win : ℕ := 2 ^ Nat.clog 2 ⌈64 * Real.sqrt (K : ℝ)⌉₊
    let q_D : ℕ := Nat.clog 2 (c_win * m_win)
    let D : ℕ := 2 ^ q_D
    let s_dyad : ℕ := Nat.clog 2 ⌈4 * Real.sqrt (K : ℝ)⌉₊
    let r_g : ℕ := max 1 ⌈2 * ((D : ℝ) / (J : ℝ))⌉₊
    let m_tay : ℕ := ⌈2 * Real.logb 2 (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ))⌉₊
    let p_g : ℕ := max 1 ⌈Real.logb 2 (4 * (X : ℝ) *
      (((q_D ^ 2 + D : ℕ) : ℝ) +
        3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * (((3 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) + 4 * ((m_tay : ℝ) + 2))))⌉₊
    let w_idx := compiledIndexedPhaseSamplerWord (J := J) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
      fsk p_g q_M hqM m_win c_win r_g C
    let w_at := fun i : Fin 3 => compiledIndexedPhaseSamplerAtWord (J := J) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
      fsk p_g q_M hqM m_win c_win r_g C i
    let eS := h1IdxSplitEquiv q_M J q_b m_tay q_D 0 1
    let V_real := fun i : Fin 3 => reindexMat eS (evalCliffordTWord (w_at i))
    have hV_real : ∀ i, V_real i ∈ Matrix.unitaryGroup _ ℂ :=
      fun i => reindexMat_mem_unitary eS (evalCliffordTWord_mem_unitary (w_at i))
    let acc : Fin 3 → Fin (2 ^ q_D) → ℕ := fun i _ =>
      match i.val with
      | 0 => 2
      | 1 => 0
      | _ => 1
    let w_E := coherentIndexedEffectWord (b_acc := 1)
      (h1IdxAddrEmb q_M J q_b m_tay q_D 0 1) (h1IdxJRegEmb q_M J q_b m_tay q_D 0 1)
      w_idx (padAccTable 3 hqM acc) true
    let w_C := coherentIndexedEffectWord (b_acc := 1)
      (h1IdxAddrEmb q_M J q_b m_tay q_D 0 1) (h1IdxJRegEmb q_M J q_b m_tay q_D 0 1)
      w_idx (padAccTable 3 hqM acc) false
    let U_E := reindexMat (cohEffSplitEquiv (q_M := q_M) (b_acc := 1) eS) (evalCliffordTWord w_E)
    let U_C := reindexMat (cohEffSplitEquiv (q_M := q_M) (b_acc := 1) eS) (evalCliffordTWord w_C)
    let E_i := fun i : Fin 3 => (compiledEffect (b := 1) V_real hV_real acc i).mat
    have hqM2_lt : 3 < 2 ^ q_M := by rw [show q_M = 2 by decide]; decide
    let a0 : Fin (2 ^ q_M) := ⟨0, by omega⟩
    let a1 : Fin (2 ^ q_M) := ⟨1, by omega⟩
    let a2 : Fin (2 ^ q_M) := ⟨2, by omega⟩
    let a3 : Fin (2 ^ q_M) := ⟨3, hqM2_lt⟩
    q_M = 2 ∧ K = 2 ∧
    w_E.length ≤ 2 * w_idx.length + 6 + 4 * 2 ^ q_D * (108 * (2 + q_D) + 171) ∧
    w_C.length ≤ 2 * w_idx.length + 6 + 4 * 2 ^ q_D * (108 * (2 + q_D) + 171) ∧
    IsBlockEncoding U_E (paddedIndexedBlockDiag 3 hqM E_i 0) 1 0 ∧
    IsBlockEncoding U_C (paddedIndexedBlockDiag 3 hqM (fun i => 1 - E_i i) 1) 1 0 ∧
    E_i 0 = 1 ∧ E_i 1 = 0 ∧ E_i 2 = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin K → QubitVec 1) (Fin K → QubitVec 1) ℂ) ∧
    E_i 0 ≠ E_i 1 ∧
    (∀ (ψ_b : Fin (2 ^ q_M) → (Fin K → QubitVec 1) → ℂ) (xs : Fin K → QubitVec 1),
      let ψ : Fin (2 ^ q_M) × (Fin K → QubitVec 1) → ℂ := fun p => ((1 / 2 : ℝ) : ℂ) * ψ_b p.1 p.2
      (zeroBlock U_E *ᵥ ψ) (a0, xs) = ((1 / 2 : ℝ) : ℂ) * ψ_b a0 xs ∧
      (zeroBlock U_E *ᵥ ψ) (a1, xs) = 0 ∧
      (zeroBlock U_E *ᵥ ψ) (a2, xs) = ((1 / 4 : ℝ) : ℂ) * ψ_b a2 xs ∧
      (zeroBlock U_E *ᵥ ψ) (a3, xs) = 0 ∧
      (zeroBlock U_C *ᵥ ψ) (a0, xs) = 0 ∧
      (zeroBlock U_C *ᵥ ψ) (a1, xs) = ((1 / 2 : ℝ) : ℂ) * ψ_b a1 xs ∧
      (zeroBlock U_C *ᵥ ψ) (a2, xs) = ((1 / 4 : ℝ) : ℂ) * ψ_b a2 xs ∧
      (zeroBlock U_C *ᵥ ψ) (a3, xs) = ((1 / 2 : ℝ) : ℂ) * ψ_b a3 xs) ∧
    (∀ (i : Fin 3) (ρ : MState (QubitVec 1)),
      tvDist ((samplerPOVM (V_real i) (hV_real i)).measure (ρ ⊗ᴹ^ K))
        ((samplerPOVM (idealPhaseUnitary (K := K) (O i) m_win c_win (2 ^ q_D) (Nat.pow_pos Nat.zero_lt_two))
          (idealPhaseUnitary_unitary (O i) (Nat.pow_pos Nat.zero_lt_two) (by omega)
            (Nat.le_pow_clog (by norm_num) _))).measure (ρ ⊗ᴹ^ K)) ≤ 1 / 4 ∧
      ∃ ν : ProbDistribution (Fin (2 ^ q_D) × (Fin K → QubitVec 1)),
        probMap Prod.fst ν = (samplerPOVM (V_real i) (hV_real i)).measure (ρ ⊗ᴹ^ K) ∧
        probMap Prod.snd ν = probProdPi (fun _ => spectralLaw (O i) ρ) ∧
        probEvent ν (fun p => 1 / (2 * Real.sqrt (K : ℝ)) <
            |dyadicPhase s_dyad (2 ^ q_D) p.1 - copyAvgEig K (O i) p.2|) ≤ 1 / 2) := by
  intro fsk C O q_M hqM q_J q_b J K X c_win m_win q_D D s_dyad r_g m_tay p_g w_idx w_at eS V_real hV_real acc w_E w_C U_E U_C E_i hqM2_lt a0 a1 a2 a3
  have hqM2 : q_M = 2 := by decide
  have hO_norm : ∀ i : Fin 3, ‖(O i).mat‖ ≤ 1 := by
    intro i; fin_cases i
    · exact unitary_l2_opNorm_le_one icePauliZ1Mat_unitary
    · exact unitary_l2_opNorm_le_one icePauliZ1Mat_unitary
    · exact unitary_l2_opNorm_le_one (Matrix.mem_unitaryGroup_iff.mpr (by
        change (1 : Matrix (QubitVec 1) (QubitVec 1) ℂ) * star 1 = 1; simp))
  have hO_zb : ∀ i : Fin 3, zeroBlock (evalLocalCircuit (C i)) = (O i).mat := by
    intro i; fin_cases i
    · exact icePauliZ1CircuitDesc_zb
    · exact icePauliZ1CircuitDesc_zb
    · exact icePauliI1CircuitDesc_zb
  have hacc : ∀ i y, acc i y ≤ 2 ^ 1 := fun i _ => by fin_cases i <;> decide
  have hcoh := lem_h1_coherent_indexed_effect fsk 1 1 1 le_rfl C O hO_norm hO_zb
  have hE_res := hcoh.2.2 acc hacc true
  have hC_res := hcoh.2.2 acc hacc false
  have hlen_E : w_E.length ≤ 2 * w_idx.length + 6 + 4 * 2 ^ q_D * (108 * (2 + q_D) + 171) := by
    refine (coherentIndexedEffectWord_length_le (b_acc := 1)
      (h1IdxAddrEmb q_M J q_b m_tay q_D 0 1) (h1IdxJRegEmb q_M J q_b m_tay q_D 0 1)
      w_idx (padAccTable 3 hqM acc) true).trans (le_of_eq ?_)
    generalize w_idx.length = L_idx; rw [hqM2]; ring
  have hlen_C : w_C.length ≤ 2 * w_idx.length + 6 + 4 * 2 ^ q_D * (108 * (2 + q_D) + 171) := by
    refine (coherentIndexedEffectWord_length_le (b_acc := 1)
      (h1IdxAddrEmb q_M J q_b m_tay q_D 0 1) (h1IdxJRegEmb q_M J q_b m_tay q_D 0 1)
      w_idx (padAccTable 3 hqM acc) false).trans (le_of_eq ?_)
    generalize w_idx.length = L_idx; rw [hqM2]; ring
  have hBE_E : IsBlockEncoding U_E (paddedIndexedBlockDiag 3 hqM E_i 0) 1 0 := hE_res.2.2.1
  have hBE_C : IsBlockEncoding U_C (paddedIndexedBlockDiag 3 hqM (fun i => 1 - E_i i) 1) 1 0 := hC_res.2.2.1
  obtain ⟨hE0, hE1, hE2, hE01, hsup⟩ := m3_reg_algebra hqM hqM2_lt V_real hV_real U_E U_C acc
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hBE_E hBE_C
  refine ⟨hqM2, hcoh.1, hlen_E, hlen_C, hBE_E, hBE_C, hE0, hE1, hE2, hE01, hsup, ?_⟩
  intro i ρ
  have htv := hcoh.2.1 i ρ
  refine ⟨htv.1.trans (by norm_num), ?_⟩
  obtain ⟨ν, h1, h2, h3⟩ := htv.2
  exact ⟨ν, h1, h2, h3.trans (by norm_num)⟩

end CoherentIndexedRegression

end WUP.GeneralTomography

end
