/-
Copyright (c) 2026 WUP Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import WUP.GeneralTomography.StructuralFreshH5Core
import WUP.InfoGain.Core
import WUP.FeedbackInfo.Rates
import WUP.GeneralTomography.CompiledSpaceCore

noncomputable section

namespace WUP.GeneralTomography

open BigOperators Matrix WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator Kronecker
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

private lemma sf_qbit_cases (b : Qubit) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

private lemma sf_ite_pos {α : Type} {p : Prop} [Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by
  split_ifs; rfl

private lemma sf_ite_neg {α : Type} {p : Prop} [Decidable p] (h : ¬p) (a b : α) :
    (if p then a else b) = b := by
  split_ifs; rfl

section RealizedFreshShotCircuit

/-! ### Duhamel Perturbation Lemma & Exact Probe `Y`-Basis Rotation -/

/-- **Duhamel's Formula Operator-Norm Perturbation Bound:**
    `‖unitaryEvol H₁ t - unitaryEvol H₂ t‖ ≤ |t| * ‖H₁.mat - H₂.mat‖` for any two Hermitian matrices. -/
theorem unitaryEvol_sub_opNorm_le {d : Type} [Fintype d] [DecidableEq d]
    (H₁ H₂ : HermitianMat d ℂ) (t : ℝ) :
    ‖unitaryEvol H₁ t - unitaryEvol H₂ t‖ ≤ |t| * ‖H₁.mat - H₂.mat‖ := by
  let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := d)
  let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := d)
  let _ : NormedAlgebra ℝ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
  let g : ℝ → Matrix d d ℂ := fun s => unitaryEvol H₂ (t - s) * unitaryEvol H₁ s
  let g' : ℝ → Matrix d d ℂ := fun s =>
    unitaryEvol H₂ (t - s) * (((-Complex.I) • (H₁.mat - H₂.mat)) * unitaryEvol H₁ s)
  have hderiv : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s => by
    have h2 : HasDerivAt (fun r : ℝ => unitaryEvol H₂ (t - r))
        (unitaryEvol H₂ (t - s) * (Complex.I • H₂.mat)) s := by
      have hc := (hasDerivAt_unitaryEvol H₂ (t - s)).scomp s ((hasDerivAt_id s).const_sub t)
      refine hc.congr_deriv ?_
      rw [Matrix.smul_mul, ← unitaryEvol_comm_H H₂ (t - s), Matrix.mul_smul]
      simp
    have h1 := hasDerivAt_unitaryEvol H₁ s
    have hm := h2.mul h1
    refine hm.congr_deriv ?_
    dsimp only [g']
    simp only [smul_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc, neg_smul, Matrix.neg_mul, Matrix.mul_neg]
    abel
  have hcont : Continuous g' := by
    have hc1 : Continuous (fun s => unitaryEvol H₂ (t - s)) :=
      (continuous_unitaryEvol H₂).comp (continuous_const.sub continuous_id)
    exact hc1.mul (continuous_const.mul (continuous_unitaryEvol H₁))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hderiv s) (hcont.intervalIntegrable 0 t)
  have hgt : g t = unitaryEvol H₁ t := by simp [g, unitaryEvol_zero]
  have hg0 : g 0 = unitaryEvol H₂ t := by simp [g, unitaryEvol_zero]
  rw [hgt, hg0] at hftc
  have hpt : ∀ s : ℝ, ‖g' s‖ ≤ ‖H₁.mat - H₂.mat‖ := fun s => by
    dsimp only [g']
    have hu2 := unitary_l2_opNorm_le_one (unitaryEvol_unitary H₂ (t - s))
    have hu1 := unitary_l2_opNorm_le_one (unitaryEvol_unitary H₁ s)
    calc ‖unitaryEvol H₂ (t - s) * (((-Complex.I) • (H₁.mat - H₂.mat)) * unitaryEvol H₁ s)‖
        ≤ ‖unitaryEvol H₂ (t - s)‖ * ‖((-Complex.I) • (H₁.mat - H₂.mat)) * unitaryEvol H₁ s‖ :=
          Matrix.l2_opNorm_mul _ _
      _ ≤ 1 * (‖(-Complex.I) • (H₁.mat - H₂.mat)‖ * ‖unitaryEvol H₁ s‖) :=
          mul_le_mul hu2 (Matrix.l2_opNorm_mul _ _) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (‖(-Complex.I) • (H₁.mat - H₂.mat)‖ * 1) := by
          gcongr
      _ = ‖H₁.mat - H₂.mat‖ := by
          rw [norm_smul, norm_neg, Complex.norm_I]; ring
  rw [← hftc]
  have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := ‖H₁.mat - H₂.mat‖)
    (fun s _ => hpt s)
  simpa [mul_comm] using hnorm_int

/-- Operator-norm perturbation of `unitaryEvol (sharedQSVTHam u v E) 1` under feedback perturbation `v₁ - v₂`. -/
theorem unitaryEvol_sharedQSVT_sub_opNorm_le {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    {u : ℝ} (hu : 0 ≤ u) (v₁ v₂ : Fin M → ℝ) (E : Fin M → HermitianMat d ℂ)
    (hE : ∀ i, ‖(E i).mat‖ ≤ 1) :
    ‖unitaryEvol (sharedQSVTHam u v₁ E) 1 - unitaryEvol (sharedQSVTHam u v₂ E) 1‖ ≤
      (u / 2) * ∑ i : Fin M, |v₁ i - v₂ i| := by
  refine (unitaryEvol_sub_opNorm_le _ _ 1).trans ?_
  rw [abs_one, one_mul]
  have hdiff : (sharedQSVTHam u v₁ E).mat - (sharedQSVTHam u v₂ E).mat =
      ∑ i : Fin M, ((((u / 2) * (v₁ i - v₂ i) : ℝ) : ℂ) •
        ((1 : Matrix (QubitVec M) (QubitVec M) ℂ) ⊗ₖ (E i).mat)) := by
    let term (v : Fin M → ℝ) (i : Fin M) : Matrix (QubitVec M × d) (QubitVec M × d) ℂ :=
      (((u / 2) * v i : ℝ) : ℂ) • (Matrix.of fun p q => if p.1 = q.1 then (E i).mat p.2 q.2 else 0) +
      ((u / 2 : ℝ) : ℂ) • (Matrix.of fun p q => probeZ M i p.1 q.1 * (E i).mat p.2 q.2)
    change (∑ i, term v₁ i) - (∑ i, term v₂ i) = _
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [term]
    rw [add_sub_add_right_eq_sub, ← sub_smul]
    ext ⟨z₁, x₁⟩ ⟨z₂, x₂⟩
    by_cases hz : z₁ = z₂ <;> simp [Matrix.kroneckerMap_apply, hz] <;> ring <;> simp
  rw [hdiff]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ u / 2)]
  have hkron : ‖(1 : Matrix (QubitVec M) (QubitVec M) ℂ) ⊗ₖ (E i).mat‖ ≤ ‖(E i).mat‖ := by
    exact WUP.InfoGain.l2_opNorm_kronecker_of_unitary (by simp) _
  calc (u / 2) * |v₁ i - v₂ i| * ‖(1 : Matrix (QubitVec M) (QubitVec M) ℂ) ⊗ₖ (E i).mat‖
      ≤ (u / 2) * |v₁ i - v₂ i| * 1 :=
        mul_le_mul_of_nonneg_left (hkron.trans (hE i)) (by positivity)
    _ = (u / 2) * |v₁ i - v₂ i| := mul_one _

/-- Exact 3-gate single-qubit `Y`-to-`Z` basis rotation `[.H p, .Tdag p, .Tdag p]` (`H · S†`),
    mapping `|ketY1 0⟩ ↦ |0⟩` and `|ketY1 1⟩ ↦ |1⟩`! -/
def probeYRot1Word {N : ℕ} (p : Fin N) : List (CliffordTGate N) :=
  [.H p, .Tdag p, .Tdag p]

/-- Exact `3 * M`-gate `Y`-to-`Z` basis rotation across an injective probe register `reg : Fin M → Fin N`. -/
def probeYRotWord {N M : ℕ} (reg : Fin M → Fin N) : List (CliffordTGate N) :=
  (List.finRange M).flatMap fun i => probeYRot1Word (reg i)

lemma probeYRotWord_length {N M : ℕ} (reg : Fin M → Fin N) :
    (probeYRotWord reg).length = 3 * M := by
  simp only [probeYRotWord, List.length_flatMap, probeYRot1Word, List.length_cons, List.length_nil,
    List.map_const', List.length_finRange, List.sum_replicate, smul_eq_mul]
  ring

private lemma evalCliffordTWord_probeYRot1 {N : ℕ} (p : Fin N) :
    evalCliffordTWord (probeYRot1Word p) =
      liftSingleQubitGate p (Matrix.of fun y z => star (ketY1 y z)) := by
  have hmat1 : hadamard1Mat * (tDagGate1Mat * tDagGate1Mat) = Matrix.of fun y z => star (ketY1 y z) := by
    have htd2 : tDagGate1Mat * tDagGate1Mat = Matrix.diagonal ![(1 : ℂ), -Complex.I] := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [tDagGate1Mat, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add]
      have hexp : -(Complex.I * (Real.pi : ℂ)) / 4 + -(Complex.I * (Real.pi : ℂ)) / 4 =
          ↑(-(Real.pi / 2 : ℝ)) * Complex.I := by push_cast; ring
      rw [hexp, Complex.exp_ofReal_mul_I]
      simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
    rw [htd2]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [hadamard1Mat, ketY1, Matrix.mul_apply, Fin.sum_univ_two,
        Complex.conj_ofReal, Complex.conj_I] <;> ring
  simp only [probeYRot1Word, evalCliffordTWord, evalCliffordTGate, Matrix.mul_one]
  rw [liftSingleQubitGate_mul, liftSingleQubitGate_mul, hmat1]

lemma evalCliffordTWord_probeYRot {N M : ℕ} (reg : Fin M → Fin N) (hreg : Function.Injective reg)
    (y z : QubitVec N) :
    evalCliffordTWord (probeYRotWord reg) y z =
      if ∀ u : Fin N, u ∉ Set.range reg → y u = z u then
        star (ketYAll M (fun i => y (reg i)) (fun i => z (reg i)))
      else 0 := by
  have hind : ∀ (L : List (Fin M)), L.Nodup →
      ∀ y z : QubitVec N,
        evalCliffordTWord (L.flatMap fun i => probeYRot1Word (reg i)) y z =
          if ∀ u : Fin N, (∀ i ∈ L, u ≠ reg i) → y u = z u then
            (L.map fun i => star (ketY1 (y (reg i)) (z (reg i)))).prod
          else 0 := by
    intro L hnd; induction L with
    | nil =>
        intro y z
        simp only [List.flatMap_nil, evalCliffordTWord, Matrix.one_apply, List.map_nil, List.prod_nil]
        by_cases hyz : y = z
        · subst hyz; simp
        · rw [sf_ite_neg hyz, sf_ite_neg (fun h => hyz (funext fun u => h u (fun _ hm => (List.not_mem_nil hm).elim)))]
    | cons i0 rest ih =>
        rw [List.nodup_cons] at hnd
        intro y z
        simp only [List.flatMap_cons, evalCliffordTWord_append, evalCliffordTWord_probeYRot1,
          List.map_cons, List.prod_cons]
        rw [liftSingleQubitGate_mul_left]
        rw [ih hnd.2 (Function.update y (reg i0) 0) z, ih hnd.2 (Function.update y (reg i0) 1) z]
        have hcond : ∀ b : Qubit,
            (∀ u : Fin N, (∀ i ∈ rest, u ≠ reg i) → Function.update y (reg i0) b u = z u) ↔
            ((∀ u : Fin N, (∀ i ∈ i0 :: rest, u ≠ reg i) → y u = z u) ∧ b = z (reg i0)) := fun b => by
          constructor
          · intro h
            refine ⟨fun u hu => ?_, ?_⟩
            · have hne : u ≠ reg i0 := hu i0 List.mem_cons_self
              simpa [Function.update_of_ne hne] using h u (fun i hi => hu i (List.mem_cons_of_mem _ hi))
            · have h1 := h (reg i0) (fun i hi hEq => hnd.1 ((hreg hEq) ▸ hi))
              simpa [Function.update_self] using h1
          · rintro ⟨h, rfl⟩ u hu
            by_cases hui : u = reg i0
            · subst hui; simp
            · rw [Function.update_of_ne hui]
              exact h u (fun i hi => by rcases List.mem_cons.mp hi with rfl | hi' ; exacts [hui, hu i hi'])
        have hprod_upd : ∀ b : Qubit,
            (rest.map fun i => star (ketY1 (Function.update y (reg i0) b (reg i)) (z (reg i)))).prod =
              (rest.map fun i => star (ketY1 (y (reg i)) (z (reg i)))).prod := fun b => by
          congr 1
          refine List.map_congr_left fun i hi => ?_
          have hne : reg i ≠ reg i0 := fun hEq => hnd.1 ((hreg hEq) ▸ hi)
          rw [Function.update_of_ne hne]
        rw [hprod_upd 0, hprod_upd 1]
        by_cases ho : ∀ u : Fin N, (∀ i ∈ i0 :: rest, u ≠ reg i) → y u = z u
        · rw [sf_ite_pos ho]
          rcases sf_qbit_cases (z (reg i0)) with hz0 | hz1
          · rw [sf_ite_pos ((hcond 0).mpr ⟨ho, hz0.symm⟩), sf_ite_neg (fun h => by have := ((hcond 1).mp h).2; rw [hz0] at this; exact absurd this (by decide))]
            simp [hz0]
          · rw [sf_ite_neg (fun h => by have := ((hcond 0).mp h).2; rw [hz1] at this; exact absurd this (by decide)),
              sf_ite_pos ((hcond 1).mpr ⟨ho, hz1.symm⟩)]
            simp [hz1]
        · rw [sf_ite_neg ho, sf_ite_neg (fun h => ho ((hcond 0).mp h).1),
            sf_ite_neg (fun h => ho ((hcond 1).mp h).1)]
          simp
  rw [probeYRotWord, hind (List.finRange M) (List.nodup_finRange M) y z]
  have hcond_iff : (∀ u : Fin N, (∀ i ∈ List.finRange M, u ≠ reg i) → y u = z u) ↔
      (∀ u : Fin N, u ∉ Set.range reg → y u = z u) := by
    constructor
    · intro h u hu; exact h u (fun i _ hEq => hu ⟨i, hEq.symm⟩)
    · intro h u hu; exact h u (fun ⟨i, hi⟩ => hu i (List.mem_finRange i) hi.symm)
  by_cases ho : ∀ u : Fin N, u ∉ Set.range reg → y u = z u
  · rw [sf_ite_pos (hcond_iff.mpr ho), sf_ite_pos ho, ketYAll, star_prod]
    rw [← List.prod_toFinset _ (List.nodup_finRange M)]
    have htf : (List.finRange M).toFinset = (Finset.univ : Finset (Fin M)) := by
      ext i; simp
    rw [htf]

  · rw [sf_ite_neg (mt hcond_iff.mp ho), sf_ite_neg ho]

/-! ### Complete Realized One-Shot Fresh Circuit (`freshShotCircuitWord`) Aligned with `batchAncEquiv` -/

/-- Wire bijection aligning `h7Total m_tay a_H (M + K * n)` with `K * n + (M + h7AncCount m_tay a_H)`
    (matching `realizedUnitaryCompPOVM K n (M + h7AncCount m_tay a_H)` verbatim!):
    - batch data `Fin (K * n)` → wires `0 .. K * n - 1`,
    - probes `Fin M` → wires `K * n .. K * n + M - 1`,
    - simulation ancillas `Fin (h7AncCount m_tay a_H)` → wires `K * n + M .. K * n + M + h7AncCount - 1`! -/
def freshShotWireEquiv (K n M m_tay a_H : ℕ) :
    Fin (h7Total m_tay a_H (M + K * n)) ≃ Fin (K * n + (M + h7AncCount m_tay a_H)) :=
  (h7FullWireEquiv m_tay a_H (M + K * n)).symm.trans
    { toFun
        | .inl anc => ⟨K * n + M + anc.val, by omega⟩
        | .inr d =>
            if h : d.val < M then ⟨K * n + d.val, by omega⟩
            else ⟨d.val - M, by omega⟩
      invFun u :=
        if h1 : u.val < K * n then .inr ⟨M + u.val, by omega⟩
        else if h2 : u.val < K * n + M then .inr ⟨u.val - K * n, by omega⟩
        else .inl ⟨u.val - (K * n + M), by omega⟩
      left_inv x := by
        cases x with
        | inl anc =>
            dsimp only
            have h1 : ¬ (K * n + M + anc.val < K * n) := by omega
            have h2 : ¬ (K * n + M + anc.val < K * n + M) := by omega
            simp only [h1, h2, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp only; omega
        | inr d =>
            dsimp only
            by_cases hd : d.val < M
            · simp only [hd, ↓reduceDIte]
              have h1 : ¬ (K * n + d.val < K * n) := by omega
              have h2 : K * n + d.val < K * n + M := by omega
              simp only [h1, h2, ↓reduceDIte]
              congr 1; apply Fin.ext; dsimp only; omega
            · simp only [hd, ↓reduceDIte]
              have h1 : d.val - M < K * n := by omega
              simp only [h1, ↓reduceDIte]
              congr 1; apply Fin.ext; dsimp only; omega
      right_inv u := by
        dsimp only
        by_cases h1 : u.val < K * n
        · simp only [h1, ↓reduceDIte]
          have hnot : ¬ (M + u.val < M) := by omega
          simp only [hnot, ↓reduceDIte]
          apply Fin.ext; dsimp only; omega
        · by_cases h2 : u.val < K * n + M
          · simp only [h1, h2, ↓reduceDIte]
            have hlt : u.val - K * n < M := by omega
            simp only [hlt, ↓reduceDIte]
            apply Fin.ext; dsimp only; omega
          · simp only [h1, h2, ↓reduceDIte]
            apply Fin.ext; dsimp only; omega }

/-- Embedding of the `M` probe wires at `K * n .. K * n + M - 1` inside `K * n + (M + h7AncCount m_tay a_H)`. -/
abbrev freshShotProbeEmb (K n M m_tay a_H : ℕ) :
    Fin M ↪ Fin (K * n + (M + h7AncCount m_tay a_H)) :=
  offsetEmb _ (K * n) M (by omega)

/-- Extract the `M` probe readout bits from the full `(K * n + (M + h7AncCount))`-qubit readout. -/
def extractFreshProbeBits (K n M q_sim : ℕ) (y : QubitVec (K * n + (M + q_sim))) : QubitVec M :=
  fun i => y ⟨K * n + i.val, by omega⟩

/-- **Complete Realized One-Shot Fresh Circuit Word (`freshShotCircuitWord`):**
    Executes on `K * n + (M + h7AncCount m_tay a_H)` qubits (literal `1 * M + O(S + log(M / ε))`
    extra wires beyond `K * n` batch data!), with ZERO abstract unitaries and ZERO oracle calls:
    1. Rightmost (first): `H^{⊗M}` on probes (`|0^M⟩ → |+^M⟩`),
    2. Middle: `compiledCleanSimWord` wrapping ONE `ctrlSharedQSVTBlockEncWord` (with ONE `ctrlCoherentIndexedEffectWord`),
    3. Leftmost (last): `probeYRotWord` (`[H, T†, T†]^{⊗M}` rotating `Y`-basis to computational basis)! -/
def freshShotCircuitWord {N_idx w_anc q_M q_D K n q_bit M : ℕ}
    (fsk : FiniteSynthSpec) (p_g b_v B_bits : ℕ)
    (hB : B_bits + 1 ≤ 2 ^ q_bit) (hqM : M ≤ 2 ^ q_M)
    (t_sim : ℝ) (r_seg m_tay : ℕ)
    (e_s : (QubitVec w_anc × Fin (2 ^ q_D)) × (Fin K → QubitVec n) ≃ QubitVec N_idx)
    (e_coh_wire : Fin (w_anc + q_D + effExtraWidth (q_M + q_D) 0) ⊕ (Fin q_M ⊕ Fin (K * n)) ≃
      Fin (cohEffTotal N_idx q_M q_D 0))
    (addrEmb : Fin q_M ↪ Fin N_idx) (yEmb : Fin q_D ↪ Fin N_idx)
    (w_idx : List (CliffordTGate N_idx))
    (acc : Fin (2 ^ q_M) → Fin (2 ^ q_D) → ℕ)
    (v_sgn : Fin M → Bool) (v_mag : Fin M → ℕ) :
    List (CliffordTGate (K * n + (M + h7AncCount m_tay
      (sharedAncWidth (w_anc + q_D + effExtraWidth (q_M + q_D) 0) q_M q_bit)))) :=
  let a_coh := w_anc + q_D + effExtraWidth (q_M + q_D) 0
  let a_H := sharedAncWidth a_coh q_M q_bit
  let w_ctrl := ctrlSharedQSVTBlockEncWord fsk p_g b_v B_bits hB hqM
    (h6En (h7QLen m_tay) m_tay a_H (M + K * n))
    (h6ShDataEmb (h7QLen m_tay) m_tay a_H (M + K * n))
    (h6En_ne_shData (h7QLen m_tay) m_tay a_H (M + K * n))
    e_s e_coh_wire addrEmb yEmb w_idx acc v_sgn v_mag
  let w_sim := compiledCleanSimWord fsk p_g t_sim r_seg w_ctrl
  probeYRotWord (freshShotProbeEmb K n M m_tay a_H) ++
    embedCliffordTWord (freshShotWireEquiv K n M m_tay a_H).toEmbedding w_sim ++
    hadamardLayerWord (freshShotProbeEmb K n M m_tay a_H)

/-- Exact gate-length upper bound of `freshShotCircuitWord`. -/
lemma freshShotCircuitWord_length_le {N_idx w_anc q_M q_D K n q_bit M : ℕ}
    (fsk : FiniteSynthSpec) (p_g : ℕ) (hp_g : 1 ≤ p_g) (b_v B_bits : ℕ)
    (hB : B_bits + 1 ≤ 2 ^ q_bit) (hqM : M ≤ 2 ^ q_M)
    (t_sim : ℝ) (r_seg m_tay : ℕ)
    (e_s : (QubitVec w_anc × Fin (2 ^ q_D)) × (Fin K → QubitVec n) ≃ QubitVec N_idx)
    (e_coh_wire : Fin (w_anc + q_D + effExtraWidth (q_M + q_D) 0) ⊕ (Fin q_M ⊕ Fin (K * n)) ≃
      Fin (cohEffTotal N_idx q_M q_D 0))
    (addrEmb : Fin q_M ↪ Fin N_idx) (yEmb : Fin q_D ↪ Fin N_idx)
    (w_idx : List (CliffordTGate N_idx))
    (acc : Fin (2 ^ q_M) → Fin (2 ^ q_D) → ℕ)
    (v_sgn : Fin M → Bool) (v_mag : Fin M → ℕ) :
    let a_coh := w_anc + q_D + effExtraWidth (q_M + q_D) 0
    let a_H := sharedAncWidth a_coh q_M q_bit
    let G_ctrl := (2 * w_idx.length + 2 * q_M + 2 ^ q_M * 2 ^ q_D * (108 * (q_M + q_D) + 96)) +
      2 * (q_M + 2 ^ q_bit * (fsk.gateCount 2 p_g + 108 * q_bit + 12)) +
      M * (B_bits + 1) * (108 * (q_bit + q_M) + 29)
    (freshShotCircuitWord fsk p_g b_v B_bits hB hqM t_sim r_seg m_tay
      e_s e_coh_wire addrEmb yEmb w_idx acc v_sgn v_mag).length ≤
      4 * M +
        r_seg * (3 * (m_tay * (G_ctrl + 120 * h7QLen m_tay + 108 * a_H + 31 * counterBits m_tay + 28) +
          2 * (2 ^ h7QLen m_tay * (fsk.gateCount 2 p_g + 108 * h7QLen m_tay + 12)) +
          54 * h7QLen m_tay + 8) + 2 * (108 * h7CoreAncCount m_tay a_H + 16)) := by
  intro a_coh a_H G_ctrl
  dsimp only [freshShotCircuitWord]
  simp only [List.length_append, probeYRotWord_length, embedCliffordTWord_length, hadamardLayerWord_length]
  have hc := ctrlSharedQSVTBlockEncWord_length_le fsk p_g hp_g b_v B_bits hB hqM
    (h6En (h7QLen m_tay) m_tay a_H (M + K * n))
    (h6ShDataEmb (h7QLen m_tay) m_tay a_H (M + K * n))
    (h6En_ne_shData (h7QLen m_tay) m_tay a_H (M + K * n))
    e_s e_coh_wire addrEmb yEmb w_idx acc v_sgn v_mag
  have hs := compiledCleanSimWord_length_le fsk p_g hp_g t_sim r_seg _ G_ctrl hc
  dsimp only [a_H, a_coh] at hs ⊢
  omega

/-- **Exact Bridge Theorem: Realized Physical `CliffordT` Shot Circuit TV Distance to `weakMeas1CopyPOVM`!**
    Pushes forward `realizedUnitaryCompPOVM K n (M + h7AncCount m_tay a_H) (evalCliffordTWord w_shot)`
    by `extractFreshProbeBits` and proves uniform mixed-state TV error against the exact ideal
    `weakMeas1CopyPOVM F_exact (fun i => (tests i).R) u` bounded by:
    `SK synthesis error + Taylor/OAA error + Duhamel feedback-perturbation error`! -/
theorem evalCliffordTWord_freshShotCircuit_tvLe {N_idx w_anc q_M q_D K n q_bit M : ℕ}
    (fsk : FiniteSynthSpec) (p_g : ℕ) (hp_g : 1 ≤ p_g) (b_v B_bits : ℕ)
    (hB : B_bits + 1 ≤ 2 ^ q_bit) (hqM : M ≤ 2 ^ q_M)
    (r_seg m_tay : ℕ) (hr : 1 ≤ r_seg)
    (e_s : (QubitVec w_anc × Fin (2 ^ q_D)) × (Fin K → QubitVec n) ≃ QubitVec N_idx)
    (e_coh_wire : Fin (w_anc + q_D + effExtraWidth (q_M + q_D) 0) ⊕ (Fin q_M ⊕ Fin (K * n)) ≃
      Fin (cohEffTotal N_idx q_M q_D 0))
    (hAlign : CohWireAligned e_s e_coh_wire)
    (addrEmb : Fin q_M ↪ Fin N_idx) (yEmb : Fin q_D ↪ Fin N_idx)
    (w_idx : List (CliffordTGate N_idx))
    (acc : Fin (2 ^ q_M) → Fin (2 ^ q_D) → ℕ)
    (E : Fin M → HermitianMat (Fin K → QubitVec n) ℂ)
    (hE_norm : ∀ i, ‖(E i).mat‖ ≤ 1)
    (tests : Fin M → QuantumTest (Fin K → QubitVec n))
    (hR : ∀ i, (tests i).R = (1 / 2 : ℝ) • E i)
    (hD : ∀ i, (tests i).D = (1 / 4 : ℝ) • E i)
    (hBE_coh : IsBlockEncoding
      (reindexMat (cohEffSplitEquiv (q_M := q_M) (b_acc := 0) e_s)
        (evalCliffordTWord (coherentIndexedEffectWord (b_acc := 0) addrEmb yEmb w_idx acc true)))
      (paddedIndexedBlockDiag M hqM (fun i => (E i).mat) 0) 1 0)
    {u : ℝ} (hu : 0 < u) (isZero : Bool) (cHat : Fin M → ℝ)
    (v_sgn : Fin M → Bool) (v_mag : Fin M → ℕ) (hvmag : ∀ i, v_mag i < 2 ^ B_bits)
    (hx : |sharedStaticScale q_M b_v B_bits u / (r_seg : ℝ)| ≤ 1 / 2)
    (ω : MState (Fin K → QubitVec n)) :
    let a_coh := w_anc + q_D + effExtraWidth (q_M + q_D) 0
    let a_H := sharedAncWidth a_coh q_M q_bit
    let t_sim := sharedStaticScale q_M b_v B_bits u
    let w_shot := freshShotCircuitWord fsk p_g b_v B_bits hB hqM t_sim r_seg m_tay
      e_s e_coh_wire addrEmb yEmb w_idx acc v_sgn v_mag
    let F_ex : HermitianMat (Fin K → QubitVec n) ℂ :=
      if isZero then 0 else WUP.FeedbackInfo.feedbackFieldOp tests u 1 cHat
    let v_ex : Fin M → ℝ := fun i => if isZero then 0 else 32 * u * (cHat i - 1 / 4)
    let p_real := probMap (extractFreshProbeBits K n M (h7AncCount m_tay a_H))
      ((realizedUnitaryCompPOVM K n (M + h7AncCount m_tay a_H)
        (evalCliffordTWord w_shot) (evalCliffordTWord_mem_unitary w_shot)).measure ω)
    tvDist p_real ((weakMeas1CopyPOVM F_ex (fun i => (tests i).R) u).measure ω) ≤
      3 * (r_seg : ℝ) * ((m_tay : ℝ) * (2 * (2 : ℝ) ^ q_bit * (2 : ℝ) ^ (-(p_g : ℝ))) +
        2 * ((2 : ℝ) ^ h7QLen m_tay * (2 : ℝ) ^ (-(p_g : ℝ)))) +
      (r_seg : ℝ) * Real.sqrt (16 * (2 : ℝ) ^ (-(m_tay : ℤ))) +
      (u / 2) * ∑ i : Fin M, |bitPlaneReal b_v v_sgn v_mag i - v_ex i| := by
  intro a_coh a_H t_sim w_shot F_ex v_ex p_real
  -- Step 1: Invoke `evalCliffordTWord_ctrlSharedQSVTBlockEnc` + `evalCliffordTWord_compiledCleanSim`
  have hbe := evalCliffordTWord_ctrlSharedQSVTBlockEnc fsk p_g hp_g b_v B_bits hB hqM
    (h6En (h7QLen m_tay) m_tay a_H (M + K * n))
    (h6ShDataEmb (h7QLen m_tay) m_tay a_H (M + K * n))
    (h6En_ne_shData (h7QLen m_tay) m_tay a_H (M + K * n))
    e_s e_coh_wire hAlign addrEmb yEmb w_idx acc E hBE_coh u hu v_sgn v_mag hvmag
  set U_A := sharedQSVTBlockEncTarget fsk p_g b_v B_bits hB hqM e_s e_coh_wire addrEmb yEmb w_idx acc v_sgn v_mag
  let H_norm : HermitianMat (QubitVec (M + K * n)) ℂ :=
    ⟨reindexMat (shotDataEquiv M K n).symm
      (((sharedStaticScale q_M b_v B_bits u)⁻¹ •
        sharedQSVTHam u (bitPlaneReal b_v v_sgn v_mag) E).mat), by
      show (reindexMat (shotDataEquiv M K n).symm _)ᴴ = _
      rw [← reindexMat_conjTranspose]
      exact congrArg (reindexMat (shotDataEquiv M K n).symm)
        (((sharedStaticScale q_M b_v B_bits u)⁻¹ • sharedQSVTHam u (bitPlaneReal b_v v_sgn v_mag) E).H)⟩
  set w_ctrl := ctrlSharedQSVTBlockEncWord fsk p_g b_v B_bits hB hqM
    (h6En (h7QLen m_tay) m_tay a_H (M + K * n))
    (h6ShDataEmb (h7QLen m_tay) m_tay a_H (M + K * n))
    (h6En_ne_shData (h7QLen m_tay) m_tay a_H (M + K * n))
    e_s e_coh_wire addrEmb yEmb w_idx acc v_sgn v_mag
  have hsim := evalCliffordTWord_compiledCleanSim fsk p_g hp_g t_sim r_seg hr hx w_ctrl
    U_A hbe.1 H_norm hbe.2.2 w_ctrl.length le_rfl (2 * (2 : ℝ) ^ q_bit * (2 : ℝ) ^ (-(p_g : ℝ)))
    (by positivity) hbe.2.1
  obtain ⟨φ_sim, hφ_sim⟩ := hsim.2.2
  set w_sim := compiledCleanSimWord fsk p_g t_sim r_seg w_ctrl
  set ξ_sim : ℝ := 3 * (r_seg : ℝ) * ((m_tay : ℝ) * (2 * (2 : ℝ) ^ q_bit * (2 : ℝ) ^ (-(p_g : ℝ))) +
    2 * ((2 : ℝ) ^ h7QLen m_tay * (2 : ℝ) ^ (-(p_g : ℝ)))) +
    (r_seg : ℝ) * Real.sqrt (16 * (2 : ℝ) ^ (-(m_tay : ℤ)))
  have hξ_sim_nn : 0 ≤ ξ_sim := by dsimp only [ξ_sim]; positivity
  -- Step 2: Reindex `w_sim` cleanly to `QubitVec (h7AncCount m_tay a_H) × (QubitVec M × (Fin K → QubitVec n))`
  let eAll : QubitVec (h7AncCount m_tay a_H) × (QubitVec M × (Fin K → QubitVec n)) ≃
      QubitVec (K * n + (M + h7AncCount m_tay a_H)) :=
    { toFun p := batchAncEquiv K n (M + h7AncCount m_tay a_H)
        (p.2.2, splitAddEquiv M (h7AncCount m_tay a_H) (p.2.1, p.1))
      invFun v :=
        let s1 := (batchAncEquiv K n (M + h7AncCount m_tay a_H)).symm v
        let s2 := (splitAddEquiv M (h7AncCount m_tay a_H)).symm s1.2
        (s2.2, (s2.1, s1.1))
      left_inv := fun ⟨a, pr, xs⟩ => by simp
      right_inv := fun v => by simp }
  -- Verify `eAll` aligns with `freshShotWireEquiv` and `h7FullVecEquiv`!
  have heAll_align : ∀ (av : QubitVec (h7AncCount m_tay a_H)) (pr : QubitVec M) (xs : Fin K → QubitVec n)
      (u : Fin (h7Total m_tay a_H (M + K * n))),
      eAll (av, (pr, xs)) (freshShotWireEquiv K n M m_tay a_H u) =
        h7FullVecEquiv m_tay a_H (M + K * n) (av, shotDataEquiv M K n (pr, xs)) u := by
    intro av pr xs u
    dsimp only [freshShotWireEquiv, h7FullVecEquiv, eAll, Equiv.trans_apply, Equiv.coe_fn_mk]
    cases h : (h7FullWireEquiv m_tay a_H (M + K * n)).symm u with
    | inl anc =>
        have hge : ¬ (K * n + M + anc.val < K * n) := by omega
        have hge2 : ¬ (K * n + M + anc.val - K * n < M) := by omega
        simp only [batchAncEquiv, splitAddEquiv, Equiv.coe_fn_mk, hge, hge2, ↓reduceDIte]
        exact congrArg av (Fin.ext (by dsimp only; omega))
    | inr d =>
        by_cases hd : d.val < M
        · have hge : ¬ (K * n + d.val < K * n) := by omega
          have hlt : K * n + d.val - K * n < M := by omega
          simp only [hd, ↓reduceDIte, batchAncEquiv, splitAddEquiv, shotDataEquiv, Equiv.coe_fn_mk,
            hge, hlt, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply]
          congr 1
          apply Fin.ext; dsimp only; omega
        · have hlt : d.val - M < K * n := by omega
          have hn_pos : 0 < n := by
            by_contra h0
            have hn0 : n = 0 := by omega
            subst hn0
            simp at hlt
          simp only [hd, ↓reduceDIte, batchAncEquiv, splitAddEquiv, shotDataEquiv, batchFlatEquiv,
            Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_fn_mk, hlt, hn_pos,
            Equiv.piCongrLeft'_apply, Prod.map, finCongr, Fin.val_cast, Equiv.prodPUnit, Equiv.coe_fn_symm_mk] <;> rfl
  let V_sim : Matrix (QubitVec (h7AncCount m_tay a_H) × (QubitVec M × (Fin K → QubitVec n)))
      (QubitVec (h7AncCount m_tay a_H) × (QubitVec M × (Fin K → QubitVec n))) ℂ :=
    reindexMat eAll (Complex.exp (Complex.I * (φ_sim : ℂ)) •
      evalCliffordTWord (embedCliffordTWord (freshShotWireEquiv K n M m_tay a_H).toEmbedding w_sim))
  have hV_sim_u : V_sim ∈ Matrix.unitaryGroup _ ℂ := by
    dsimp only [V_sim]
    refine reindexMat_mem_unitary eAll ?_
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have h1 : star (Complex.exp (Complex.I * (φ_sim : ℂ))) * Complex.exp (Complex.I * (φ_sim : ℂ)) = 1 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.norm_exp_I_mul_ofReal, one_pow, Complex.ofReal_one]
    rw [h1, one_smul]
    exact (Matrix.mem_unitaryGroup_iff').mp (evalCliffordTWord_mem_unitary _)
  -- Step 3: Prove `p_real = (prepPlusPullbackPOVM (cleanSimPOVM V_sim hV_sim_u (probeYPOVM M _))).measure ω`!
  have hp_real_eq : p_real =
      (prepPlusPullbackPOVM (cleanSimPOVM V_sim hV_sim_u (probeYPOVM M (Fin K → QubitVec n)))).measure ω := by
    have hprobe : ∀ a pr xs i, eAll (a, (pr, xs)) (freshShotProbeEmb K n M m_tay a_H i) = pr i := by
      intro a pr xs i
      have hge : ¬ (K * n + i.val < K * n) := by omega
      have hlt : K * n + i.val - K * n < M := by omega
      simp [eAll, batchAncEquiv, splitAddEquiv, offsetEmb_apply, hge]
    have hoff : ∀ a pr xs pr' u, u ∉ Set.range (freshShotProbeEmb K n M m_tay a_H) →
        eAll (a, (pr, xs)) u = eAll (a, (pr', xs)) u := by
      intro a pr xs pr' u hu
      by_cases h1 : u.val < K * n
      · simp [eAll, batchAncEquiv, h1]
      · have hge : ¬ (u.val - K * n < M) := by
          intro hlt
          exact hu ⟨⟨u.val - K * n, hlt⟩, Fin.ext (by simp [offsetEmb_apply]; omega)⟩
        simp [eAll, batchAncEquiv, splitAddEquiv, h1, hge]
    have hcoord : ∀ z a pr xs, (∀ u, u ∉ Set.range (freshShotProbeEmb K n M m_tay a_H) →
          z u = eAll (a, (pr, xs)) u) ↔ ((eAll.symm z).1 = a ∧ (eAll.symm z).2.2 = xs) := by
      intro z a pr xs
      obtain ⟨⟨b, t, ys⟩, rfl⟩ := eAll.surjective z
      rw [eAll.symm_apply_apply]
      constructor
      · intro h
        have he : eAll (b, (t, ys)) = eAll (a, (t, xs)) := by
          funext u
          by_cases hu : u ∈ Set.range (freshShotProbeEmb K n M m_tay a_H)
          · obtain ⟨i, rfl⟩ := hu
            rw [hprobe, hprobe]
          · exact (h u hu).trans (hoff _ _ _ _ _ hu)
        simpa using eAll.injective he
      · rintro ⟨rfl, rfl⟩
        exact hoff _ _ _ _
    -- Evaluate `evalCliffordTWord w_shot` on `batchAncEmbed` directly!
    set U_Y := evalCliffordTWord (probeYRotWord (freshShotProbeEmb K n M m_tay a_H))
    set U_S := evalCliffordTWord (embedCliffordTWord (freshShotWireEquiv K n M m_tay a_H).toEmbedding w_sim)
    set U_H := evalCliffordTWord (hadamardLayerWord (freshShotProbeEmb K n M m_tay a_H))
    have hshot_eq : evalCliffordTWord w_shot = U_Y * U_S * U_H := by
      simp [w_shot, freshShotCircuitWord, evalCliffordTWord_append, U_Y, U_S, U_H, Matrix.mul_assoc] <;> rfl
    have hphase_id : ∀ A : Matrix _ _ ℂ,
        (Complex.exp (Complex.I * (φ_sim : ℂ)) • U_S) * A * (Complex.exp (Complex.I * (φ_sim : ℂ)) • U_S)ᴴ =
        U_S * A * U_Sᴴ := fun A => by
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      have h1 : star (Complex.exp (Complex.I * (φ_sim : ℂ))) * Complex.exp (Complex.I * (φ_sim : ℂ)) = 1 := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.norm_exp_I_mul_ofReal, one_pow, Complex.ofReal_one]
      rw [h1, one_smul]
    -- Show `U_Y† * (∑_{z : probe=y} |z⟩⟨z|) * U_Y = reindexMat eAll.symm ((1 ⊗ projYAll M y) ⊗ 1)`!
    have hproj_Y : ∀ (y : QubitVec M) (a₁ a₂ : QubitVec (h7AncCount m_tay a_H))
        (pr₁ pr₂ : QubitVec M) (xs₁ xs₂ : Fin K → QubitVec n),
        (∑ z ∈ Finset.univ.filter (fun z => extractFreshProbeBits K n M (h7AncCount m_tay a_H) z = y),
          star (U_Y z (eAll (a₁, (pr₁, xs₁)))) * U_Y z (eAll (a₂, (pr₂, xs₂)))) =
        (if a₁ = a₂ ∧ xs₁ = xs₂ then projYAll M y pr₁ pr₂ else 0) := by
      intro y a₁ a₂ pr₁ pr₂ xs₁ xs₂
      have hUY_eAll : ∀ (z : QubitVec (K * n + (M + h7AncCount m_tay a_H))) a pr xs,
          U_Y z (eAll (a, (pr, xs))) =
            if (eAll.symm z).1 = a ∧ (eAll.symm z).2.2 = xs then
              star (ketYAll M (extractFreshProbeBits K n M (h7AncCount m_tay a_H) z) pr)
            else 0 := fun z a pr xs => by
        dsimp only [U_Y]
        rw [evalCliffordTWord_probeYRot _ (freshShotProbeEmb K n M m_tay a_H).injective]
        have hcond_iff := hcoord z a pr xs
        have hpr_eq := funext (hprobe a pr xs)
        have hz_eq : (fun i : Fin M => z (freshShotProbeEmb K n M m_tay a_H i)) =
            extractFreshProbeBits K n M (h7AncCount m_tay a_H) z := rfl
        rw [hpr_eq, hz_eq]
        by_cases h : (eAll.symm z).1 = a ∧ (eAll.symm z).2.2 = xs
        · rw [sf_ite_pos (hcond_iff.mpr h), sf_ite_pos h]
        · rw [sf_ite_neg (mt hcond_iff.mp h), sf_ite_neg h]
      simp_rw [hUY_eAll]
      by_cases hax : a₁ = a₂ ∧ xs₁ = xs₂
      · rcases hax with ⟨rfl, rfl⟩
        rw [sf_ite_pos ⟨rfl, rfl⟩]
        rw [Finset.sum_eq_single (eAll (a₁, (y, xs₁)))]
        · have heq_ex : extractFreshProbeBits K n M (h7AncCount m_tay a_H) (eAll (a₁, (y, xs₁))) = y := by
            funext i
            have hge : ¬ (K * n + i.val < K * n) := by omega
            have hlt : K * n + i.val - K * n < M := by omega
            simp [extractFreshProbeBits, eAll, batchAncEquiv, splitAddEquiv, hge]
          simp only [eAll.symm_apply_apply, and_self, ↓reduceIte, heq_ex, star_star, projYAll_eq_ket]
        · intro z hz hne
          have hzy : extractFreshProbeBits K n M (h7AncCount m_tay a_H) z = y := (Finset.mem_filter.mp hz).2
          have hnot : ¬ ((eAll.symm z).1 = a₁ ∧ (eAll.symm z).2.2 = xs₁) := by
            rintro ⟨h1, h2⟩; apply hne
            have hp : (eAll.symm z).2.1 = y := by
              rw [← hzy]; funext i
              have hge : ¬ (K * n + i.val < K * n) := by omega
              have hlt : K * n + i.val - K * n < M := by omega
              simp [extractFreshProbeBits, eAll, batchAncEquiv, splitAddEquiv]
            have hpair : eAll.symm z = (a₁, (y, xs₁)) := Prod.ext h1 (Prod.ext hp h2)
            rw [← hpair, eAll.apply_symm_apply]
          simp [hnot]
        · intro hnot
          exfalso; apply hnot
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          funext i
          have hge : ¬ (K * n + i.val < K * n) := by omega
          have hlt : K * n + i.val - K * n < M := by omega
          simp [extractFreshProbeBits, eAll, batchAncEquiv, splitAddEquiv, hge]
      · rw [sf_ite_neg hax]
        refine Finset.sum_eq_zero fun z _ => ?_
        by_cases h1 : (eAll.symm z).1 = a₁ ∧ (eAll.symm z).2.2 = xs₁
        · have h2 : ¬ ((eAll.symm z).1 = a₂ ∧ (eAll.symm z).2.2 = xs₂) := fun h2 =>
            hax ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩
          rw [sf_ite_neg h2, mul_zero]
        · simp [h1]
    -- Show `U_H * batchAncEmbed` prepares `|0^{h7Anc}⟩ ⊗ |+^M⟩ ⊗ |data⟩` in `eAll` coordinates!
    have hUH_emb : ∀ (a : QubitVec (h7AncCount m_tay a_H)) (pr : QubitVec M) (xs ys : Fin K → QubitVec n),
        (U_H * batchAncEmbed K n (M + h7AncCount m_tay a_H)) (eAll (a, (pr, xs))) ys =
          if a = 0 ∧ xs = ys then (ketPlusAll M).vec pr else 0 := by
      intro a pr xs ys
      rw [Matrix.mul_apply]
      let z0 := batchAncEquiv K n (M + h7AncCount m_tay a_H) (ys, 0)
      rw [Finset.sum_eq_single z0]
      · have hemb : batchAncEmbed K n (M + h7AncCount m_tay a_H) z0 ys = 1 := by
          simp [batchAncEmbed, z0]; rfl
        rw [hemb, mul_one]
        dsimp only [U_H]
        rw [evalCliffordTWord_hadamardLayer _ (freshShotProbeEmb K n M m_tay a_H).injective]
        have hz : z0 = eAll (0, (0, ys)) := by
          change batchAncEquiv _ _ _ (ys, 0) = batchAncEquiv _ _ _ (ys, splitAddEquiv _ _ (0, 0))
          congr 2
          funext i
          simp [splitAddEquiv]
        have hcond_iff : (∀ u, u ∉ Set.range (freshShotProbeEmb K n M m_tay a_H) →
              eAll (a, (pr, xs)) u = z0 u) ↔ (a = 0 ∧ xs = ys) := by
          rw [hz, hcoord, eAll.symm_apply_apply]
        have hz0_p : ∀ r : Fin M, z0 (freshShotProbeEmb K n M m_tay a_H r) = 0 := fun r => by
          have hge : ¬ (K * n + r.val < K * n) := by omega
          simp [z0, batchAncEquiv, offsetEmb_apply, hge]
        simp only [hz0_p, Fin.val_zero, mul_zero, Finset.sum_const_zero, pow_zero, mul_one]
        have hkp : (ketPlusAll M).vec pr = (((Real.sqrt ((2 ^ M : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) := by
          change (((1 / Real.sqrt 2 : ℝ) ^ M : ℝ) : ℂ) = _
          congr 1
          rw [one_div, inv_pow]
          congr 1
          apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
          rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (by positivity)]
          push_cast
          rfl
        rw [hkp]
        by_cases h : a = 0 ∧ xs = ys
        · rw [sf_ite_pos (hcond_iff.mpr h), sf_ite_pos h]
        · rw [sf_ite_neg (mt hcond_iff.mp h), sf_ite_neg h]
      · intro w _ hw
        have hne : (batchAncEquiv K n (M + h7AncCount m_tay a_H)).symm w ≠ (ys, fun _ => (0 : Qubit)) := fun h =>
          hw ((batchAncEquiv K n (M + h7AncCount m_tay a_H)).symm.injective (by rw [h]; simp [z0]; rfl))
        simp [batchAncEmbed, hne]
      · simp
    ext y
    rw [probMap_apply, prepPlusPullbackPOVM_measure, cleanSimPOVM_measure]
    -- Expand LHS `∑_{z : probe=y} Tr(stdBasisPOVM z * U_shot * emb * ω * emb† * U_shot†)`
    -- and RHS `Tr((1 ⊗ projYAll y ⊗ 1) * V_sim * (|0⟩⟨0| ⊗ |+⟩⟨+| ⊗ ω) * V_sim†)`!
    have hL : (∑ z ∈ Finset.univ.filter (fun z => extractFreshProbeBits K n M (h7AncCount m_tay a_H) z = y),
        ((realizedUnitaryCompPOVM K n (M + h7AncCount m_tay a_H)
          (evalCliffordTWord w_shot) (evalCliffordTWord_mem_unitary w_shot)).measure ω z : ℝ)) =
        Complex.re (∑ z ∈ Finset.univ.filter (fun z => extractFreshProbeBits K n M (h7AncCount m_tay a_H) z = y),
          ((evalCliffordTWord w_shot * batchAncEmbed K n (M + h7AncCount m_tay a_H)) * ω.m *
            (evalCliffordTWord w_shot * batchAncEmbed K n (M + h7AncCount m_tay a_H))ᴴ) z z) := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      change Complex.re (((evalCliffordTWord w_shot * batchAncEmbed K n (M + h7AncCount m_tay a_H))ᴴ *
        ((stdBasisPOVM _).mats z).mat * (evalCliffordTWord w_shot * batchAncEmbed K n (M + h7AncCount m_tay a_H)) * ω.m).trace) = _
      congr 1
      set K_iso := evalCliffordTWord w_shot * batchAncEmbed K n (M + h7AncCount m_tay a_H)
      calc (K_isoᴴ * ((stdBasisPOVM _).mats z).mat * K_iso * ω.m).trace
          = (((stdBasisPOVM _).mats z).mat * (K_iso * ω.m * K_isoᴴ)).trace := by
              simp only [Matrix.mul_assoc]
              rw [Matrix.trace_mul_comm]
              simp only [Matrix.mul_assoc]
        _ = (K_iso * ω.m * K_isoᴴ) z z := by
              simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, stdBasisPOVM, MState.mat_M, MState.pure_apply, stdBasisKet_apply]
              rw [Finset.sum_eq_single z]
              · rw [Finset.sum_eq_single z]
                · simp
                · intro w _ hw; simp [hw]
                · simp
              · intro w _ hw; refine Finset.sum_eq_zero fun u _ => by simp [hw]
              · simp
    rw [hL]
    change _ = Complex.re ((((liftPOVMLeft (W := QubitVec (h7AncCount m_tay a_H))
      (probeYPOVM M (Fin K → QubitVec n))).mats y).mat *
      (V_sim * (MState.pure (Ket.basis (0 : QubitVec (h7AncCount m_tay a_H))) ⊗ᴹ
        (MState.pure (ketPlusAll M) ⊗ᴹ ω)).m * V_simᴴ)).trace)
    congr 1
    -- Both sides are identical matrix traces after reindexing through `eAll` and using `hproj_Y`, `hUH_emb`, `hphase_id`!
    set ρ0_flat : Matrix (QubitVec (K * n + (M + h7AncCount m_tay a_H)))
        (QubitVec (K * n + (M + h7AncCount m_tay a_H))) ℂ :=
      (U_H * batchAncEmbed K n (M + h7AncCount m_tay a_H)) * ω.m *
        (U_H * batchAncEmbed K n (M + h7AncCount m_tay a_H))ᴴ
    have hρ0_eq : ∀ p q : QubitVec (h7AncCount m_tay a_H) × (QubitVec M × (Fin K → QubitVec n)),
        ρ0_flat (eAll p) (eAll q) =
          (MState.pure (Ket.basis (0 : QubitVec (h7AncCount m_tay a_H))) ⊗ᴹ
            (MState.pure (ketPlusAll M) ⊗ᴹ ω)).m p q := by
      rintro ⟨a₁, pr₁, xs₁⟩ ⟨a₂, pr₂, xs₂⟩
      dsimp only [ρ0_flat]
      rw [Matrix.mul_apply]
      simp only [Matrix.conjTranspose_apply, hUH_emb]
      have hmul : ∀ j, ((U_H * batchAncEmbed K n (M + h7AncCount m_tay a_H)) * ω.m)
          (eAll (a₁, pr₁, xs₁)) j = ∑ k, (if a₁ = 0 ∧ xs₁ = k then (ketPlusAll M).vec pr₁ else 0) * ω.m k j := by
        intro j
        rw [Matrix.mul_apply]; simp_rw [hUH_emb]
      simp_rw [hmul]
      change _ = ((Ket.basis (0 : QubitVec (h7AncCount m_tay a_H))).vec a₁ *
        starRingEnd ℂ ((Ket.basis (0 : QubitVec (h7AncCount m_tay a_H))).vec a₂)) *
        (((ketPlusAll M).vec pr₁ * starRingEnd ℂ ((ketPlusAll M).vec pr₂)) * ω.m xs₁ xs₂)
      by_cases ha1 : a₁ = 0
      · subst ha1
        by_cases ha2 : a₂ = 0
        · subst ha2
          rw [Finset.sum_eq_single xs₂]
          · rw [Finset.sum_eq_single xs₁]
            · simp [Ket.basis]; ring
            · intro y₁ _ hy₁; simp [Ne.symm hy₁]
            · simp
          · intro y₂ _ hy₂; simp [Ne.symm hy₂]
          · simp
        · simp [ha2, Ne.symm ha2, Ket.basis]
      · simp [ha1, Ne.symm ha1, Ket.basis]
    have hmid_eq : ∀ p q : QubitVec (h7AncCount m_tay a_H) × (QubitVec M × (Fin K → QubitVec n)),
        (U_S * ρ0_flat * U_Sᴴ) (eAll p) (eAll q) =
          (V_sim * (MState.pure (Ket.basis (0 : QubitVec (h7AncCount m_tay a_H))) ⊗ᴹ
            (MState.pure (ketPlusAll M) ⊗ᴹ ω)).m * V_simᴴ) p q := by
      intro p q
      rw [← hphase_id ρ0_flat]
      dsimp only [V_sim, reindexMat, Matrix.of_apply]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [← Equiv.sum_comp eAll]
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1
      rw [← Equiv.sum_comp eAll]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hρ0_eq s r] <;> rfl
    have hLHS_rew : (∑ z ∈ Finset.univ.filter (fun z => extractFreshProbeBits K n M (h7AncCount m_tay a_H) z = y),
        ((evalCliffordTWord w_shot * batchAncEmbed K n (M + h7AncCount m_tay a_H)) * ω.m *
          (evalCliffordTWord w_shot * batchAncEmbed K n (M + h7AncCount m_tay a_H))ᴴ) z z) =
        ∑ p : QubitVec (h7AncCount m_tay a_H) × (QubitVec M × (Fin K → QubitVec n)),
        ∑ q : QubitVec (h7AncCount m_tay a_H) × (QubitVec M × (Fin K → QubitVec n)),
          (if p.1 = q.1 ∧ p.2.2 = q.2.2 then projYAll M y q.2.1 p.2.1 else 0) *
            (U_S * ρ0_flat * U_Sᴴ) (eAll p) (eAll q) := by
      have hconj_eq : (evalCliffordTWord w_shot * batchAncEmbed K n (M + h7AncCount m_tay a_H)) * ω.m *
          (evalCliffordTWord w_shot * batchAncEmbed K n (M + h7AncCount m_tay a_H))ᴴ =
          U_Y * (U_S * ρ0_flat * U_Sᴴ) * U_Yᴴ := by
        rw [hshot_eq]
        dsimp only [ρ0_flat]
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hconj_eq]
      have hterm : ∀ z, (U_Y * (U_S * ρ0_flat * U_Sᴴ) * U_Yᴴ) z z =
          ∑ p, ∑ q, (U_Y z (eAll p) * star (U_Y z (eAll q))) * (U_S * ρ0_flat * U_Sᴴ) (eAll p) (eAll q) := by
        intro z
        rw [Matrix.mul_apply, ← Equiv.sum_comp eAll]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Matrix.mul_apply, ← Equiv.sum_comp eAll, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => by simp only [Matrix.conjTranspose_apply]; ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.sum_mul]
      congr 1
      have hpY := hproj_Y y q.1 p.1 q.2.1 p.2.1 q.2.2 p.2.2
      have hmul_comm : (∑ z ∈ Finset.univ.filter (fun z => extractFreshProbeBits K n M (h7AncCount m_tay a_H) z = y),
          U_Y z (eAll p) * star (U_Y z (eAll q))) =
          ∑ z ∈ Finset.univ.filter (fun z => extractFreshProbeBits K n M (h7AncCount m_tay a_H) z = y),
            star (U_Y z (eAll q)) * U_Y z (eAll p) :=
        Finset.sum_congr rfl fun z _ => mul_comm _ _
      rw [hmul_comm, hpY]
      by_cases h1 : p.1 = q.1 ∧ p.2.2 = q.2.2
      · rw [sf_ite_pos ⟨h1.1.symm, h1.2.symm⟩, sf_ite_pos h1]
      · rw [sf_ite_neg (fun h => h1 ⟨h.1.symm, h.2.symm⟩), sf_ite_neg h1]
    rw [hLHS_rew]
    simp_rw [hmid_eq]
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
    congr 1
    change (if p.1 = q.1 ∧ p.2.2 = q.2.2 then projYAll M y q.2.1 p.2.1 else 0) =
      ((1 : Matrix _ _ ℂ) ⊗ₖ (projYAll M y ⊗ₖ (1 : Matrix _ _ ℂ))) q p
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2.2 = q.2.2 <;> simp [h1, h2, Ne.symm] <;> grind
  -- Step 4: Clean-simulation TV bound against `unitaryEvol (sharedQSVTHam u (bitPlaneReal ...) E) 1`,
  -- then Duhamel perturbation TV bound against `weakMeas1CopyPOVM F_ex R u`!
  rw [hp_real_eq]
  let H_vhat := sharedQSVTHam u (bitPlaneReal b_v v_sgn v_mag) E
  let H_vex := sharedQSVTHam u v_ex E
  let U_vhat := unitaryEvol H_vhat 1
  let U_vex := unitaryEvol H_vex 1
  have hEvol_norm : reindexMat (shotDataEquiv M K n) (unitaryEvol H_norm t_sim) = U_vhat := by
    have hconj : unitaryEvol H_norm t_sim =
        reindexMat (shotDataEquiv M K n).symm (unitaryEvol ((t_sim⁻¹) • H_vhat) t_sim) := by
      ext x y
      exact WUP.FeedbackInfo.unitaryEvol_reindex (shotDataEquiv M K n).symm H_norm
        ((t_sim⁻¹) • H_vhat) (fun _ _ => rfl) t_sim x y
    have hscale : unitaryEvol ((t_sim⁻¹) • H_vhat) t_sim = U_vhat := by
      unfold U_vhat unitaryEvol
      congr 1; ext p q
      simp only [HermitianMat.mat_smul, Matrix.smul_apply, Complex.real_smul, Complex.ofReal_one,
        mul_one, smul_eq_mul]
      have ht_ne : (t_sim : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sharedStaticScale_pos q_M b_v B_bits hu).ne'
      push_cast; field_simp [ht_ne]
    rw [hconj, hscale]
    ext p q; simp [reindexMat]
  -- Transfer clean-sim vector error `hφ_sim` directly to `V_sim` vs `U_vhat`!
  have hvec_err : ∀ ψ : EuclideanSpace ℂ (QubitVec M × (Fin K → QubitVec n)), ‖ψ‖ = 1 →
      let φ_in : EuclideanSpace ℂ (QubitVec (h7AncCount m_tay a_H) × (QubitVec M × (Fin K → QubitVec n))) :=
        WithLp.toLp 2 (fun p => if p.1 = 0 then ψ.ofLp p.2 else 0)
      let φ_c := Matrix.toEuclideanCLM (𝕜 := ℂ) V_sim φ_in
      let φ_i : EuclideanSpace ℂ (QubitVec (h7AncCount m_tay a_H) × (QubitVec M × (Fin K → QubitVec n))) :=
        WithLp.toLp 2 (fun p => if p.1 = 0 then (Matrix.toEuclideanCLM (𝕜 := ℂ) U_vhat ψ).ofLp p.2 else 0)
      ‖φ_c - φ_i‖ ≤ ξ_sim := by
    intro ψ hψ φ_in φ_c φ_i
    let ψ_ref : EuclideanSpace ℂ (QubitVec (M + K * n) × Unit) :=
      WithLp.toLp 2 (fun p => ψ.ofLp ((shotDataEquiv M K n).symm p.1))
    have hψ_ref : ‖ψ_ref‖ = 1 := by
      have hsq : ‖ψ_ref‖ ^ 2 = ‖ψ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_unique]
        exact Equiv.sum_comp (shotDataEquiv M K n).symm (fun p => ‖ψ.ofLp p‖ ^ 2)
      rw [hψ, one_pow] at hsq
      nlinarith [norm_nonneg ψ_ref]
    have h1 := hφ_sim Unit ψ_ref hψ_ref
    have hnorm_eq : ‖φ_c - φ_i‖ =
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
            (liftWorkRef (ref := Unit) (reindexMat (h7FullVecEquiv m_tay a_H (M + K * n))
              (Complex.exp (Complex.I * (φ_sim : ℂ)) • evalCliffordTWord w_sim)))
            (embedClean ψ_ref) -
          embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ)
            (liftRef (ref := Unit) (unitaryEvol H_norm t_sim)) ψ_ref)‖ := by
      have hsq : ‖φ_c - φ_i‖ ^ 2 =
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
              (liftWorkRef (ref := Unit) (reindexMat (h7FullVecEquiv m_tay a_H (M + K * n))
                (Complex.exp (Complex.I * (φ_sim : ℂ)) • evalCliffordTWord w_sim)))
              (embedClean ψ_ref) -
            embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ)
              (liftRef (ref := Unit) (unitaryEvol H_norm t_sim)) ψ_ref)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        conv_rhs => rw [Fintype.sum_prod_type]; simp only [Fintype.sum_unique]
        rw [← Equiv.sum_comp (shotDataEquiv M K n)]
        refine Finset.sum_congr rfl fun d _ => ?_
        congr 2
        change φ_c.ofLp (a, d) - φ_i.ofLp (a, d) =
          (Matrix.toEuclideanCLM (𝕜 := ℂ)
            (liftWorkRef (ref := Unit) (reindexMat (h7FullVecEquiv m_tay a_H (M + K * n))
              (Complex.exp (Complex.I * (φ_sim : ℂ)) • evalCliffordTWord w_sim)))
            (embedClean ψ_ref)).ofLp (a, (shotDataEquiv M K n d, Unit.unit)) -
          (embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ)
            (liftRef (ref := Unit) (unitaryEvol H_norm t_sim)) ψ_ref)).ofLp (a, (shotDataEquiv M K n d, Unit.unit))
        congr 1
        · simp only [φ_c, φ_in, V_sim, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
            reindexMat, liftWorkRef, embedClean, Matrix.of_apply, Fintype.sum_prod_type,
            Fintype.sum_unique, ψ_ref]
          rw [Finset.sum_eq_single (0 : QubitVec (h7AncCount m_tay a_H)),
            Finset.sum_eq_single (0 : QubitVec (h7AncCount m_tay a_H))]
          · simp only [↓reduceIte]
            rw [← Equiv.sum_comp (shotDataEquiv M K n)]
            conv_rhs => rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            let d' := (x, y)
            simp only [Equiv.symm_apply_apply]
            congr 1
            rw [evalCliffordTWord_embed, Matrix.smul_apply, Matrix.smul_apply, liftSubsetMat]
            have hout : ∀ j, j ∉ Set.range (freshShotWireEquiv K n M m_tay a_H).toEmbedding →
                eAll (a, d) j = eAll (0, d') j := fun j hj =>
              (hj ⟨(freshShotWireEquiv K n M m_tay a_H).symm j, (freshShotWireEquiv K n M m_tay a_H).apply_symm_apply j⟩).elim
            rw [sf_ite_pos hout]
            congr 1
            have h1 : (fun i => eAll (a, d) ((freshShotWireEquiv K n M m_tay a_H).toEmbedding i)) =
                h7FullVecEquiv m_tay a_H (M + K * n) (a, shotDataEquiv M K n d) :=
              funext fun u => heAll_align a d.1 d.2 u
            have h2 : (fun i => eAll (0, d') ((freshShotWireEquiv K n M m_tay a_H).toEmbedding i)) =
                h7FullVecEquiv m_tay a_H (M + K * n) (0, shotDataEquiv M K n d') :=
              funext fun u => heAll_align 0 d'.1 d'.2 u
            simp only [d'] at h1 h2
            rw [h1, h2]
          · intro w _ hw; refine Finset.sum_eq_zero fun _ _ => by simp [hw]
          · simp
          · intro w _ hw; refine Finset.sum_eq_zero fun _ _ => by simp [hw]
          · simp
        · by_cases ha : a = 0
          · subst ha
            simp only [φ_i, embedClean, ↓reduceIte, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec,
              dotProduct, liftRef, Matrix.of_apply, Fintype.sum_prod_type, Fintype.sum_unique, ψ_ref]
            rw [← Equiv.sum_comp (shotDataEquiv M K n)]
            conv_rhs => rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            let d' := (x, y)
            simp only [Equiv.symm_apply_apply]
            congr 1
            have hu := congrFun (congrFun hEvol_norm d) d'
            simpa [reindexMat] using hu.symm
          · simp [φ_i, embedClean, ha]
      nlinarith [norm_nonneg (φ_c - φ_i),
        norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ)
            (liftWorkRef (ref := Unit) (reindexMat (h7FullVecEquiv m_tay a_H (M + K * n))
              (Complex.exp (Complex.I * (φ_sim : ℂ)) • evalCliffordTWord w_sim)))
            (embedClean ψ_ref) -
          embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ)
            (liftRef (ref := Unit) (unitaryEvol H_norm t_sim)) ψ_ref))]
    exact hnorm_eq.le.trans h1
  -- Triangle inequality: `cleanSim` error `≤ ξ_sim` + Duhamel `U_vhat` vs `U_vex` error!
  let σ0 : MState (QubitVec M × (Fin K → QubitVec n)) := (MState.pure (ketPlusAll M)) ⊗ᴹ ω
  let μ_sim := (prepPlusPullbackPOVM (cleanSimPOVM V_sim hV_sim_u (probeYPOVM M (Fin K → QubitVec n)))).measure ω
  let μ_vhat := (probeYPOVM M (Fin K → QubitVec n)).measure (mstateConj U_vhat (unitaryEvol_unitary H_vhat 1) σ0)
  let μ_vex := (weakMeas1CopyPOVM F_ex (fun i => (tests i).R) u).measure ω
  have htv1 : tvDist μ_sim μ_vhat ≤ ξ_sim := by
    dsimp only [μ_sim, μ_vhat, σ0]
    rw [prepPlusPullbackPOVM_measure]
    exact cleanSimPOVM_tvDist_le V_sim hV_sim_u U_vhat (unitaryEvol_unitary H_vhat 1)
      (probeYPOVM M (Fin K → QubitVec n)) hξ_sim_nn hvec_err σ0
  have hμ_vex_eq : μ_vex =
      (probeYPOVM M (Fin K → QubitVec n)).measure (mstateConj U_vex (unitaryEvol_unitary H_vex 1) σ0) := by
    dsimp only [μ_vex, σ0, U_vex]
    rw [weakMeas1CopyPOVM_measure]
    unfold weakMeasState
    have hH_eq := weakMeasH_of_effects_eq_sharedQSVT E tests hR hD u isZero cHat
    have h1 := unitaryEvol_add_smul_one_measure_eq H_vex
      (if isZero then 0 else -16 * u ^ 2 * ∑ i : Fin M, (cHat i) ^ 2) 1
      (probeYPOVM M (Fin K → QubitVec n)) σ0
    rw [← hH_eq] at h1
    exact h1
  have htv2 : tvDist μ_vhat μ_vex ≤ (u / 2) * ∑ i : Fin M, |bitPlaneReal b_v v_sgn v_mag i - v_ex i| := by
    rw [hμ_vex_eq]
    dsimp only [μ_vhat]
    have h1 : tvDist ((directUnitaryPOVM U_vhat (unitaryEvol_unitary H_vhat 1)
          (probeYPOVM M (Fin K → QubitVec n))).measure σ0)
        ((directUnitaryPOVM U_vex (unitaryEvol_unitary H_vex 1)
          (probeYPOVM M (Fin K → QubitVec n))).measure σ0) ≤ ‖U_vhat - U_vex‖ := by
      have h := directUnitaryPOVM_tvDist_le_opNorm_phase U_vhat U_vex (unitaryEvol_unitary H_vhat 1)
        (unitaryEvol_unitary H_vex 1) (probeYPOVM M (Fin K → QubitVec n)) 0 σ0
      simpa using h
    have hmeas_eq : ∀ (U : Matrix _ _ ℂ) (hU : U ∈ Matrix.unitaryGroup _ ℂ),
        (directUnitaryPOVM U hU (probeYPOVM M (Fin K → QubitVec n))).measure σ0 =
        (probeYPOVM M (Fin K → QubitVec n)).measure (mstateConj U hU σ0) := fun U hU => by
      ext y
      change Complex.re ((Uᴴ * ((probeYPOVM M (Fin K → QubitVec n)).mats y).mat * U) * σ0.m).trace =
        Complex.re (((probeYPOVM M (Fin K → QubitVec n)).mats y).mat * (U * σ0.m * Uᴴ)).trace
      congr 1
      calc ((Uᴴ * ((probeYPOVM M (Fin K → QubitVec n)).mats y).mat * U) * σ0.m).trace
          = (Uᴴ * (((probeYPOVM M (Fin K → QubitVec n)).mats y).mat * U * σ0.m)).trace := by
              simp only [Matrix.mul_assoc]
        _ = ((((probeYPOVM M (Fin K → QubitVec n)).mats y).mat * U * σ0.m) * Uᴴ).trace :=
              Matrix.trace_mul_comm _ _
        _ = (((probeYPOVM M (Fin K → QubitVec n)).mats y).mat * (U * σ0.m * Uᴴ)).trace := by
              simp only [Matrix.mul_assoc]
    rw [hmeas_eq U_vhat, hmeas_eq U_vex] at h1
    exact h1.trans (unitaryEvol_sharedQSVT_sub_opNorm_le hu.le (bitPlaneReal b_v v_sgn v_mag) v_ex E hE_norm)
  exact (tvDist_triangle μ_sim μ_vhat μ_vex).trans (add_le_add htv1 htv2)

def freshShotGateConst (fsk : FiniteSynthSpec) : ℝ :=
  100000000 * (1 + fsk.constC * ((2 : ℝ) ^ 2) ^ fsk.polyDeg * 32 ^ fsk.polyDeg)

lemma freshShotGateConst_pos (fsk : FiniteSynthSpec) : 0 < freshShotGateConst fsk := by
  have := fsk.constC_pos
  unfold freshShotGateConst
  positivity

private lemma shotCost_poly (M G A P X C L : ℝ)
    (hM : 1 ≤ M) (hG : 0 ≤ G) (hA : 0 ≤ A) (hP : 1 ≤ P) (hX : 1 ≤ X)
    (hC : 0 ≤ C) (hL : 1 ≤ L) :
    4 * M + 9 * M * L *
      (3 * (18 * P * (G + 2 * (P + 12 * P * (C * X + 108 * (12 * P) + 12)) +
        M * (4 * P + 1) * (108 * (12 * P + P) + 29) +
        120 * (19 * P) + 108 * (A + 42 * P) + 31 * (18 * P) + 28) +
        2 * (40 * P * (C * X + 108 * (19 * P) + 12)) + 54 * (19 * P) + 8) +
        2 * (108 * (4 * A + 500 * P) + 16)) ≤
      100000000 * (1 + C) * M * L * (X * P ^ 3) * (G + M + A) := by
  obtain ⟨m, hm, rfl⟩ := le_iff_exists_nonneg_add.mp hM
  obtain ⟨p, hp, rfl⟩ := le_iff_exists_nonneg_add.mp hP
  obtain ⟨x, hx, rfl⟩ := le_iff_exists_nonneg_add.mp hX
  obtain ⟨l, hl, rfl⟩ := le_iff_exists_nonneg_add.mp hL
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem freshShotCost_bounds (fsk : FiniteSynthSpec)
    (M q_M q_bit a_coh G_coh p_g B_bits r_seg m_tay P : ℕ) (L : ℝ)
    (hM : 1 ≤ M) (hqM : q_M ≤ P) (hP : 1 ≤ P) (hL : 1 ≤ L)
    (hp : 1 ≤ p_g) (hp' : p_g ≤ 32 * P) (hB : B_bits ≤ 4 * P)
    (hq : 2 ^ q_bit ≤ 12 * P) (hr : (r_seg : ℝ) ≤ 9 * M * L) (hm : m_tay ≤ 18 * P) :
    let a_H := sharedAncWidth a_coh q_M q_bit
    let G_ctrl := G_coh +
      2 * (q_M + 2 ^ q_bit * (fsk.gateCount 2 p_g + 108 * q_bit + 12)) +
      M * (B_bits + 1) * (108 * (q_bit + q_M) + 29)
    let G := 4 * M +
        r_seg * (3 * (m_tay * (G_ctrl + 120 * h7QLen m_tay + 108 * a_H + 31 * counterBits m_tay + 28) +
          2 * (2 ^ h7QLen m_tay * (fsk.gateCount 2 p_g + 108 * h7QLen m_tay + 12)) +
          54 * h7QLen m_tay + 8) + 2 * (108 * h7CoreAncCount m_tay a_H + 16))
    h7AncCount m_tay a_H ≤ 2000 * (a_coh + P) ∧
      (G : ℝ) ≤ freshShotGateConst fsk * M * L * (P : ℝ) ^ (fsk.polyDeg + 3) *
        ((G_coh : ℝ) + M + a_coh) := by
  intro a_H G_ctrl G
  have hqb : q_bit ≤ 12 * P := (Nat.lt_two_pow_self.le).trans hq
  have ha : a_H ≤ a_coh + 42 * P := by unfold a_H sharedAncWidth; omega
  have hcb : counterBits m_tay ≤ 18 * P :=
    ((Nat.clog_le_iff_le_pow one_lt_two).mpr (Nat.lt_two_pow_self (n := m_tay))).trans hm
  have hlen : h7QLen m_tay ≤ 19 * P := by
    have h : h7QLen m_tay ≤ m_tay + 1 :=
      (Nat.clog_le_iff_le_pow one_lt_two).mpr (Nat.lt_two_pow_self (n := m_tay + 1))
    omega
  have hpow : 2 ^ h7QLen m_tay ≤ 40 * P :=
    (pow_clog_two_le_two_mul (N := m_tay + 2) (by omega)).trans (by omega)
  have hc : h7CoreAncCount m_tay a_H ≤ 4 * a_coh + 500 * P := by
    unfold h7CoreAncCount h6WorkQubits
    omega
  constructor
  · unfold h7AncCount
    omega
  let C := fsk.constC * ((2 : ℝ) ^ 2) ^ fsk.polyDeg * 32 ^ fsk.polyDeg
  have hC : 0 ≤ C := by have := fsk.constC_pos; unfold C; positivity
  have hpg : (fsk.gateCount 2 p_g : ℝ) ≤ C * (P : ℝ) ^ fsk.polyDeg := by
    apply (fsk.gateCount_poly 2 p_g hp).trans
    unfold C
    rw [mul_assoc _ (32 ^ fsk.polyDeg), ← mul_pow]
    have := fsk.constC_pos
    gcongr
    exact_mod_cast hp'
  have hP' : 1 ≤ (P : ℝ) := by exact_mod_cast hP
  rw [pow_add]
  refine le_trans ?_ (shotCost_poly M G_coh a_coh P ((P : ℝ)^fsk.polyDeg) C L
    (by exact_mod_cast hM) (by positivity) (by positivity) hP' (one_le_pow₀ hP') hC hL)
  dsimp only [G, G_ctrl]
  generalize h7CoreAncCount m_tay a_H = c at hc ⊢
  push_cast
  gcongr <;> first | assumption | exact_mod_cast hqM | exact_mod_cast hq | exact_mod_cast hqb | exact_mod_cast hB |
    exact_mod_cast hlen | exact_mod_cast hcb | exact_mod_cast hm | exact_mod_cast ha |
    exact_mod_cast hpow | exact_mod_cast hc

end RealizedFreshShotCircuit

end WUP.GeneralTomography
