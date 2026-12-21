import WUP.PauliTomography.CompiledCore

/-!
# Pauli Shadow Tomography — Compiled One-Transition, Retry Tree & Voting Loop
  (WUP.PauliTomography.CompiledTree)

Sections 5B.4–5B.5a (app_pauli_gates.tex:39–78):
Compiled one-transition, retry tree, and voting loop protocols with deterministic copy
bounds and TV coupling (compiledPauliVotingLoopProto_copies_and_tv).
-/

noncomputable section

namespace WUP.PauliTomography

open BigOperators Matrix MeasureTheory Set WUP.Foundations WUP.InfoGain WUP.WeakMeasurement
  WUP.FeedbackInfo WUP.GeneralTomography
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator

section MainTheorem1CompiledTree

/-! ### 5B.4 Compiled One-Transition, Retry Tree, Voting Loop, Single Run & `thm_main_pauli_compiled` -/

/-- Deterministic `L^1` coefficient bound on `pauliFeedbackField` via `rotp_coeff_l1_bound`
    (`app_pauli_gates.tex:46–50`): holds along EVERY transcript (even on pilot failure) as long as
    `|d0 i| ≤ 2` (`|p_i / z_i| ≤ 2`). -/
lemma pauliFeedbackField_coeff_l1_le {n m G : ℕ} (a u : ℝ) (hu : 0 < u)
    (bun : SavedGroupBundle n m G) (p_pos z_prev : Fin m → ℝ)
    (hd0 : ∀ i : Fin m, |p_pos i / z_prev i| ≤ 2)
    (hR1 : 1 ≤ pauliR a)
    {t_min : ℝ} (ht_min_pos : 0 < t_min) (ht_bun : t_min ≤ bun.t) (ht_u : t_min ≤ u)
    {L_max : ℕ} (hL_bun : ∀ g : Fin G, (bun.circ g).L ≤ L_max) (hL_u : pauliSlotCount m bun.k u ≤ L_max)
    (h : DepPrefix (oneTransitionStepV a u bun) (1 * rotStep (pauliR a) 1 + 1))
    (j : Fin (1 * rotStep (pauliR a) 1 + 1)) (hj : 0 < j.val) :
    let r := pauliR a
    let s := 1 * rotStep r 1
    let B := pauliB a
    let L_u := pauliSlotCount m bun.k u
    let d0 : Fin m → ℝ := fun i => p_pos i / z_prev i
    let N_fn : ℕ → Fin m → ℕ := fun k' i => if k' = 0 then (bun.circ (bun.grp i)).L else L_u
    let M_fn : ℕ → Fin m → ℕ := fun k' i =>
      let u_k := if k' = 0 then bun.t else u
      max 1 (Nat.ceil (Real.sqrt (N_fn k' i : ℝ) / u_k))
    let S_fn : ℕ → ℕ := fun k' => ∑ i : Fin m, N_fn k' i
    let eShot : ∀ k' : ℕ, (Σ i : Fin m, Fin (N_fn k' i)) ≃ Fin (S_fn k') := fun k' =>
      Fintype.equivFinOfCardEq (by simp [S_fn, Fintype.card_sigma, Fintype.card_fin])
    let M_shot : ∀ k' : ℕ, Fin (S_fn k') → ℕ := fun k' q => M_fn k' ((eShot k').symm q).1
    let B_fn : ℕ → ℕ := fun k' => if k' = 0 then rotStep r 1 * B else B
    let readoutStep : ∀ k' : ℕ, k' < s + 1 → oneTransitionStepV a u bun k' → Fin m → ℝ := fun k' _ out i =>
      let d_ki := if k' = 0 then d0 i else 1
      let u_k := if k' = 0 then bun.t else u
      (d_ki / (2 * u_k * (B_fn k' : ℝ))) *
        ∑ l : Fin (B_fn k'), (1 / Real.sqrt (N_fn k' i : ℝ)) *
          ∑ q ∈ Finset.univ.filter (fun q : Fin (S_fn k') => ((eShot k').symm q).1 = i),
            (signVal (out l q).1 + cellMidpoint (M_shot k' q) (out l q).2)
    let y_ext : Fin (1 * rotStep r 1 + 1) → Fin m → ℝ := fun k' i =>
      if hk' : k'.val < j.val then
        readoutStep k'.val (by have := j.isLt; omega) (depGet k'.val (by have := j.isLt; omega) h) i
      else 0
    ∑ i : Fin m, |16 * u ^ 2 * pathPred (rotp r 1 1) y_ext j i| ≤
      64 * (m : ℝ) * u ^ 2 * (pauliS a : ℝ) * Real.sqrt (L_max : ℝ) / t_min := by
  intro r s B L_u d0 N_fn M_fn S_fn eShot M_shot B_fn readoutStep y_ext
  -- Step 1: Bound `|y_ext k' i| ≤ 2 * √L_max / t_min` for every `k'` and `i`!
  have hy_le : ∀ (k' : Fin (1 * rotStep r 1 + 1)) (i : Fin m),
      |y_ext k' i| ≤ 2 * Real.sqrt (L_max : ℝ) / t_min := by
    intro k' i
    dsimp only [y_ext]
    split_ifs with hk'
    · dsimp only [readoutStep]
      have hN_pos : 0 < N_fn k'.val i := by
        dsimp only [N_fn]; split_ifs
        · exact (bun.circ (bun.grp i)).hL
        · exact (pauliSlotCount_spec bun.hk u).1
      have hN_le : N_fn k'.val i ≤ L_max := by
        dsimp only [N_fn]; split_ifs
        · exact hL_bun (bun.grp i)
        · exact hL_u
      have hB_pos : 0 < B_fn k'.val := by
        dsimp only [B_fn]; split_ifs
        · exact Nat.mul_pos (rotStep_bounds hR1 zero_lt_one le_rfl).1 (le_max_left 1 _)
        · exact le_max_left 1 _
      have hu_ge : t_min ≤ (if k'.val = 0 then bun.t else u) := by split_ifs; exact ht_bun; exact ht_u
      have hu_pos : 0 < (if k'.val = 0 then bun.t else u) := lt_of_lt_of_le ht_min_pos hu_ge
      have hd_le : |if k'.val = 0 then d0 i else (1 : ℝ)| ≤ 2 := by
        split_ifs
        · exact hd0 i
        · norm_num
      have hcard_fil : (Finset.univ.filter (fun q : Fin (S_fn k'.val) => ((eShot k'.val).symm q).1 = i)).card = N_fn k'.val i := by
        symm
        calc N_fn k'.val i = (Finset.univ : Finset (Fin (N_fn k'.val i))).card := by simp
          _ = (Finset.univ.filter (fun q : Fin (S_fn k'.val) => ((eShot k'.val).symm q).1 = i)).card := by
              refine Finset.card_bij (fun t' _ => eShot k'.val ⟨i, t'⟩)
                (fun t' _ => by simp)
                (fun t₁ _ t₂ _ h => by
                  have h' := (eShot k'.val).injective h
                  exact eq_of_heq (Sigma.mk.inj_iff.mp h').2)
                (fun q hq => by
                  have h1 : ((eShot k'.val).symm q).1 = i := (Finset.mem_filter.mp hq).2
                  rcases hsq : (eShot k'.val).symm q with ⟨i', t'⟩
                  rw [hsq] at h1; dsimp only at h1; subst h1
                  refine ⟨t', Finset.mem_univ _, ?_⟩
                  rw [← hsq, Equiv.apply_symm_apply])
      have hterm_le : ∀ (l : Fin (B_fn k'.val)) (q : Fin (S_fn k'.val)),
          |signVal ((depGet k'.val (by have := j.isLt; omega) h) l q).1 +
           cellMidpoint (M_shot k'.val q) ((depGet k'.val (by have := j.isLt; omega) h) l q).2| ≤ 2 := fun l q => by
        have hs1 : |signVal ((depGet k'.val (by have := j.isLt; omega) h) l q).1| = 1 := by
          unfold signVal; split_ifs <;> norm_num
        have hM_pos : 0 < M_shot k'.val q := le_max_left 1 _
        have hc1 : |cellMidpoint (M_shot k'.val q) ((depGet k'.val (by have := j.isLt; omega) h) l q).2| ≤ 1 := by
          unfold cellMidpoint
          have hM_r : (0 : ℝ) < (M_shot k'.val q : ℝ) := Nat.cast_pos.mpr hM_pos
          have hc_lt : ((depGet k'.val (by have := j.isLt; omega) h l q).2.val : ℝ) < (M_shot k'.val q : ℝ) := by
            exact_mod_cast (depGet k'.val (by have := j.isLt; omega) h l q).2.isLt
          have hc_nn : (0 : ℝ) ≤ ((depGet k'.val (by have := j.isLt; omega) h l q).2.val : ℝ) := Nat.cast_nonneg _
          rw [abs_le]; constructor
          · linarith [div_nonneg (by linarith : (0 : ℝ) ≤ 2 * ((depGet k'.val (by have := j.isLt; omega) h l q).2.val : ℝ) + 1) hM_r.le]
          · have hle : (2 * ((depGet k'.val (by have := j.isLt; omega) h l q).2.val : ℝ) + 1) / (M_shot k'.val q : ℝ) ≤ 2 := by
              rw [div_le_iff₀ hM_r]
              have hnat : 2 * (depGet k'.val (by have := j.isLt; omega) h l q).2.val + 1 ≤ 2 * M_shot k'.val q := by
                have hlt : (depGet k'.val (by have := j.isLt; omega) h l q).2.val < M_shot k'.val q :=
                  (depGet k'.val (by have := j.isLt; omega) h l q).2.isLt
                omega
              exact_mod_cast hnat
            linarith
        exact (abs_add_le _ _).trans (by linarith)
      have hinner_le : ∀ l : Fin (B_fn k'.val),
          |(1 / Real.sqrt (N_fn k'.val i : ℝ)) *
            ∑ q ∈ Finset.univ.filter (fun q : Fin (S_fn k'.val) => ((eShot k'.val).symm q).1 = i),
              (signVal ((depGet k'.val (by have := j.isLt; omega) h) l q).1 +
               cellMidpoint (M_shot k'.val q) ((depGet k'.val (by have := j.isLt; omega) h) l q).2)| ≤
            2 * Real.sqrt (N_fn k'.val i : ℝ) := fun l => by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        let Sfil := Finset.univ.filter (fun q : Fin (S_fn k'.val) => ((eShot k'.val).symm q).1 = i)
        have hsum : |∑ q ∈ Sfil, (signVal ((depGet k'.val (by have := j.isLt; omega) h) l q).1 +
            cellMidpoint (M_shot k'.val q) ((depGet k'.val (by have := j.isLt; omega) h) l q).2)| ≤
            (N_fn k'.val i : ℝ) * 2 := by
          calc _ ≤ ∑ q ∈ Sfil, |signVal ((depGet k'.val (by have := j.isLt; omega) h) l q).1 +
                cellMidpoint (M_shot k'.val q) ((depGet k'.val (by have := j.isLt; omega) h) l q).2| :=
              Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _q ∈ Sfil, (2 : ℝ) := Finset.sum_le_sum fun q _ => hterm_le l q
            _ = (N_fn k'.val i : ℝ) * 2 := by rw [Finset.sum_const, hcard_fil, nsmul_eq_mul]
        have hN_rpos : (0 : ℝ) < (N_fn k'.val i : ℝ) := Nat.cast_pos.mpr hN_pos
        calc (1 / Real.sqrt (N_fn k'.val i : ℝ)) *
              |∑ q ∈ Finset.univ.filter (fun q : Fin (S_fn k'.val) => ((eShot k'.val).symm q).1 = i),
                (signVal ((depGet k'.val (by have := j.isLt; omega) h) l q).1 +
                 cellMidpoint (M_shot k'.val q) ((depGet k'.val (by have := j.isLt; omega) h) l q).2)|
            ≤ (1 / Real.sqrt (N_fn k'.val i : ℝ)) * ((N_fn k'.val i : ℝ) * 2) :=
              mul_le_mul_of_nonneg_left hsum (by positivity)
          _ = 2 * Real.sqrt (N_fn k'.val i : ℝ) := by
              have hsq : Real.sqrt (N_fn k'.val i : ℝ) * Real.sqrt (N_fn k'.val i : ℝ) = (N_fn k'.val i : ℝ) :=
                Real.mul_self_sqrt hN_rpos.le
              have hne : Real.sqrt (N_fn k'.val i : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_rpos).ne'
              field_simp [hne]; nlinarith [hsq]
      rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * (if k'.val = 0 then bun.t else u) * (B_fn k'.val : ℝ))]
      have hB_rpos : (0 : ℝ) < (B_fn k'.val : ℝ) := Nat.cast_pos.mpr hB_pos
      let fB : Fin (B_fn k'.val) → ℝ := fun l =>
        (1 / Real.sqrt (N_fn k'.val i : ℝ)) *
          ∑ q ∈ Finset.univ.filter (fun q : Fin (S_fn k'.val) => ((eShot k'.val).symm q).1 = i),
            (signVal ((depGet k'.val (by have := j.isLt; omega) h) l q).1 +
             cellMidpoint (M_shot k'.val q) ((depGet k'.val (by have := j.isLt; omega) h) l q).2)
      have hsumB : |∑ l : Fin (B_fn k'.val), fB l| ≤ (B_fn k'.val : ℝ) * (2 * Real.sqrt (N_fn k'.val i : ℝ)) := by
        calc |∑ l : Fin (B_fn k'.val), fB l| ≤ ∑ l : Fin (B_fn k'.val), |fB l| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _l : Fin (B_fn k'.val), (2 * Real.sqrt (N_fn k'.val i : ℝ)) := Finset.sum_le_sum fun l _ => hinner_le l
          _ = (B_fn k'.val : ℝ) * (2 * Real.sqrt (N_fn k'.val i : ℝ)) := by simp
      have hsqrt_le : Real.sqrt (N_fn k'.val i : ℝ) ≤ Real.sqrt (L_max : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast hN_le)
      calc (|if k'.val = 0 then d0 i else (1 : ℝ)| / (2 * (if k'.val = 0 then bun.t else u) * (B_fn k'.val : ℝ))) * |∑ l : Fin (B_fn k'.val), fB l|
          ≤ (2 / (2 * (if k'.val = 0 then bun.t else u) * (B_fn k'.val : ℝ))) * ((B_fn k'.val : ℝ) * (2 * Real.sqrt (N_fn k'.val i : ℝ))) :=
            mul_le_mul (div_le_div_of_nonneg_right hd_le (by positivity)) hsumB (abs_nonneg _) (by positivity)
        _ = 2 * Real.sqrt (N_fn k'.val i : ℝ) / (if k'.val = 0 then bun.t else u) := by
            field_simp [hu_pos.ne', hB_rpos.ne']
        _ ≤ 2 * Real.sqrt (L_max : ℝ) / t_min :=
            div_le_div₀ (by positivity) (by linarith) ht_min_pos hu_ge
    · rw [abs_zero]; positivity
  -- Step 2: Apply `rotp_coeff_l1_bound` to `pathPred (rotp r 1 1) y_ext j i`!
  have hl1 := rotp_coeff_l1_bound (r := r) (g := 1) (γ := 1) le_rfl hR1 zero_lt_one le_rfl j hj
  have hpred_le : ∀ i : Fin m, |pathPred (rotp r 1 1) y_ext j i| ≤
      4 * (pauliS a : ℝ) * Real.sqrt (L_max : ℝ) / t_min := fun i => by
    unfold pathPred
    calc |∑ k' ∈ Finset.univ.filter (· < j), pathCoeff (rotp r 1 1) j k' * y_ext k' i|
        ≤ ∑ k' ∈ Finset.univ.filter (· < j), |pathCoeff (rotp r 1 1) j k' * y_ext k' i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k' ∈ Finset.univ.filter (· < j), |pathCoeff (rotp r 1 1) j k'| * (2 * Real.sqrt (L_max : ℝ) / t_min) := by
          refine Finset.sum_le_sum fun k' _ => ?_
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hy_le k' i) (abs_nonneg _)
      _ = (∑ k' ∈ Finset.univ.filter (· < j), |pathCoeff (rotp r 1 1) j k'|) * (2 * Real.sqrt (L_max : ℝ) / t_min) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (2 * (rotStep r 1 : ℝ)) * (2 * Real.sqrt (L_max : ℝ) / t_min) :=
          mul_le_mul_of_nonneg_right hl1 (by positivity)
      _ = 4 * (pauliS a : ℝ) * Real.sqrt (L_max : ℝ) / t_min := by
          dsimp only [pauliS, r]; ring
  calc ∑ i : Fin m, |16 * u ^ 2 * pathPred (rotp r 1 1) y_ext j i|
      ≤ ∑ _i : Fin m, (16 * u ^ 2 * (4 * (pauliS a : ℝ) * Real.sqrt (L_max : ℝ) / t_min)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hpred_le i) (by positivity)
    _ = 64 * (m : ℝ) * u ^ 2 * (pauliS a : ℝ) * Real.sqrt (L_max : ℝ) / t_min := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Bundle of `G` compiled saved input groups at strength `t` supplying `m` active positions. -/
structure CompiledSavedGroupBundle (n m G : ℕ) where
  P_pos : Fin m → PauliString n
  t : ℝ
  ht : 0 < t
  k : ℕ
  hk : 1 ≤ k
  mGrp : Fin G → ℕ
  hmGrp : ∀ g : Fin G, 1 ≤ mGrp g
  circ : ∀ g : Fin G, CompiledPauliSavedCircuit n (mGrp g)
  hcirc_u : ∀ g : Fin G, (circ g).u = t
  hcirc_k : ∀ g : Fin G, (circ g).k = k
  grp : Fin m → Fin G
  posInGrp : ∀ i : Fin m, Fin (mGrp (grp i))
  hpos_P : ∀ i : Fin m, (circ (grp i)).P_pos (posInGrp i) = P_pos i
  hpos_inj : ∀ {i₁ i₂ : Fin m} (hg : grp i₁ = grp i₂), hg ▸ posInGrp i₁ = posInGrp i₂ → i₁ = i₂

def CompiledSavedGroupBundle.toIdeal {n m G : ℕ} (cbun : CompiledSavedGroupBundle n m G) :
    SavedGroupBundle n m G where
  P_pos := cbun.P_pos
  t := cbun.t
  ht := cbun.ht
  k := cbun.k
  hk := cbun.hk
  mGrp := cbun.mGrp
  circ := fun g => (cbun.circ g).toIdeal
  hcirc_u := cbun.hcirc_u
  hcirc_k := cbun.hcirc_k
  grp := cbun.grp
  posInGrp := cbun.posInGrp
  hpos_P := cbun.hpos_P
  hpos_inj := cbun.hpos_inj

/-- Output of one compiled CountSketch transition attempt. -/
structure CompiledTransitionAttemptOut (n m : ℕ) where
  outCircuit : CompiledPauliSavedCircuit n m
  zNew : Fin m → ℝ
  passed : Fin m → Bool

def CompiledTransitionAttemptOut.toIdeal {n m : ℕ} (o : CompiledTransitionAttemptOut n m) :
    TransitionAttemptOut n m where
  outCircuit := o.outCircuit.toIdeal
  zNew := o.zNew
  passed := o.passed

lemma pauliFeedbackField_eq_pauliSum {n m : ℕ} (P_pos : Fin m → PauliString n) (u : ℝ) (cHat : Fin m → ℝ) :
    pauliFeedbackField P_pos u cHat = ∑ i : Fin m, (16 * u ^ 2 * cHat i) • pauliHerm (P_pos i) := by
  unfold pauliFeedbackField singleTestOp
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, smul_smul]
  congr 1; ring

/-- Compiled single-step training protocol mirroring `oneTransitionStepProto` (`≤ 2 n` live qubits, 0 ancillas). -/
noncomputable def compiledOneTransitionStepProto (sk : SolovayKitaevSpec) {n m G : ℕ} (hm : 1 ≤ m)
    (a u : ℝ) (_hu : 0 < u) (cbun : CompiledSavedGroupBundle n m G) (p_pos z_prev : Fin m → ℝ)
    {α_slot : ℝ} (hαs : 0 < α_slot) (p_bits : ℕ) :
    ∀ k' : ℕ, DepPrefix (oneTransitionStepV a u cbun.toIdeal) k' →
      AdaptiveBatchProtocol (QubitVec n) (oneTransitionStepV a u cbun.toIdeal k') 2 :=
  let : Nonempty (Fin (4 * cbun.k)) := ⟨⟨0, by have := cbun.hk; omega⟩⟩
  let r := pauliR a
  let s := 1 * rotStep r 1
  let B := pauliB a
  let L_u := pauliSlotCount m cbun.k u
  have hL_u : 1 ≤ L_u := (pauliSlotCount_spec cbun.hk u).1
  let lam_u := 2 * u / Real.sqrt (L_u : ℝ)
  let d0 : Fin m → ℝ := fun i => p_pos i / z_prev i
  let N_fn : ℕ → Fin m → ℕ := fun k' i => if k' = 0 then (cbun.circ (cbun.grp i)).L else L_u
  let M_fn : ℕ → Fin m → ℕ := fun k' i =>
    let u_k := if k' = 0 then cbun.t else u
    max 1 (Nat.ceil (Real.sqrt (N_fn k' i : ℝ) / u_k))
  let S_fn : ℕ → ℕ := fun k' => ∑ i : Fin m, N_fn k' i
  let eShot : ∀ k' : ℕ, (Σ i : Fin m, Fin (N_fn k' i)) ≃ Fin (S_fn k') := fun k' =>
    Fintype.equivFinOfCardEq (by simp [S_fn, Fintype.card_sigma, Fintype.card_fin])
  let M_shot : ∀ k' : ℕ, Fin (S_fn k') → ℕ := fun k' q => M_fn k' ((eShot k').symm q).1
  have hM_shot : ∀ k' q, 0 < M_shot k' q := fun _ _ => le_max_left 1 _
  let ShotV : ℕ → Type := fun k' => ∀ q : Fin (S_fn k'), Bool × Fin (M_shot k' q)
  let B_fn : ℕ → ℕ := fun k' => if k' = 0 then rotStep r 1 * B else B
  let readoutStep : ∀ k' : ℕ, k' < s + 1 → oneTransitionStepV a u cbun.toIdeal k' → Fin m → ℝ := fun k' _ out i =>
    let d_ki := if k' = 0 then d0 i else 1
    let u_k := if k' = 0 then cbun.t else u
    (d_ki / (2 * u_k * (B_fn k' : ℝ))) *
      ∑ l : Fin (B_fn k'), (1 / Real.sqrt (N_fn k' i : ℝ)) *
        ∑ q ∈ Finset.univ.filter (fun q : Fin (S_fn k') => ((eShot k').symm q).1 = i),
          (signVal (out l q).1 + cellMidpoint (M_shot k' q) (out l q).2)
  fun k' pref =>
    if hk0 : k' = 0 then
      let oneShot : AdaptiveBatchProtocol (QubitVec n) (ShotV k') 2 :=
        protoBind (protoDepSeq G fun g => (cbun.circ g).compiledReadoutProto sk (cbun.hmGrp g) hαs p_bits) fun trajs =>
          protoMap (fun cells q =>
            let it := (eShot k').symm q
            let slotIdx : Fin (cbun.circ (cbun.grp it.1)).L := ⟨it.2.val, by
              have hlt := it.2.isLt; simp only [N_fn, hk0, ↓reduceIte] at hlt; exact hlt⟩
            (boolToQubit.symm (slotSignBit (trajs (cbun.grp it.1) slotIdx) (cbun.posInGrp it.1)), cells q))
            (compiledOffsetCellsProto (S_fn k') (M_shot k') (hM_shot k') p_bits)
      protoRepeat (B_fn k') oneShot
    else if hk_lt : k' < s + 1 then
      let y_ext : Fin (1 * rotStep r 1 + 1) → Fin m → ℝ := fun j i =>
        if hj : j.val < k' then readoutStep j.val (by omega) (depGet j.val hj pref) i else 0
      let cHat := pathPred (rotp r 1 1) y_ext ⟨k', by simpa [s] using hk_lt⟩
      let oneShot : AdaptiveBatchProtocol (QubitVec n) (ShotV k') 2 :=
        protoBind (singleCopyStep (compiledMultiSlotPOVM sk hm cbun.hk cbun.P_pos
            (fun i => 16 * u ^ 2 * cHat i) cbun.P_pos lam_u hαs p_bits L_u)) fun traj =>
          protoMap (fun cells q =>
            let it := (eShot k').symm q
            let slotIdx : Fin L_u := ⟨it.2.val, by
              have hlt := it.2.isLt; simp only [N_fn, hk0, ↓reduceIte] at hlt; exact hlt⟩
            (boolToQubit.symm (slotSignBit (traj slotIdx) it.1), cells q))
            (compiledOffsetCellsProto (S_fn k') (M_shot k') (hM_shot k') p_bits)
      protoRepeat (B_fn k') oneShot
    else
      protoRepeat (B_fn k') (protoMap (fun cells q => (false, cells q))
        (compiledOffsetCellsProto (S_fn k') (M_shot k') (hM_shot k') p_bits))

private lemma compiledOneTransitionStepProto_zero (sk : SolovayKitaevSpec) {n m G : ℕ} (hm : 1 ≤ m)
    (a u : ℝ) (hu : 0 < u) (cbun : CompiledSavedGroupBundle n m G) (p_pos z_prev : Fin m → ℝ)
    {α_slot : ℝ} (hαs : 0 < α_slot) (p_bits : ℕ)
    (pref : DepPrefix (oneTransitionStepV a u cbun.toIdeal) 0) :
    let : Nonempty (Fin (4 * cbun.k)) := ⟨⟨0, by have := cbun.hk; omega⟩⟩
    let r := pauliR a
    let B := pauliB a
    let L_u := pauliSlotCount m cbun.k u
    let N_fn : ℕ → Fin m → ℕ := fun k' i => if k' = 0 then (cbun.circ (cbun.grp i)).L else L_u
    let M_fn : ℕ → Fin m → ℕ := fun k' i =>
      let u_k := if k' = 0 then cbun.t else u
      max 1 (Nat.ceil (Real.sqrt (N_fn k' i : ℝ) / u_k))
    let S_fn : ℕ → ℕ := fun k' => ∑ i : Fin m, N_fn k' i
    let eShot : ∀ k' : ℕ, (Σ i : Fin m, Fin (N_fn k' i)) ≃ Fin (S_fn k') := fun k' =>
      Fintype.equivFinOfCardEq (by simp [S_fn, Fintype.card_sigma, Fintype.card_fin])
    let M_shot : ∀ k' : ℕ, Fin (S_fn k') → ℕ := fun k' q => M_fn k' ((eShot k').symm q).1
    compiledOneTransitionStepProto sk hm a u hu cbun p_pos z_prev hαs p_bits 0 pref =
      protoRepeat (rotStep r 1 * B)
        (protoBind (protoDepSeq G fun g => (cbun.circ g).compiledReadoutProto sk (cbun.hmGrp g) hαs p_bits) fun trajs =>
          protoMap (fun cells q =>
            let it := (eShot 0).symm q
            let slotIdx : Fin (cbun.circ (cbun.grp it.1)).L := ⟨it.2.val, by
              have hlt := it.2.isLt; simp only [N_fn, ↓reduceIte] at hlt; exact hlt⟩
            (boolToQubit.symm (slotSignBit (trajs (cbun.grp it.1) slotIdx) (cbun.posInGrp it.1)), cells q))
            (compiledOffsetCellsProto (S_fn 0) (M_shot 0) (fun _ => le_max_left 1 _) p_bits)) := by
  dsimp only [compiledOneTransitionStepProto]
  exact dite_eq_left (rfl : (0 : ℕ) = 0)

private lemma oneTransitionStepProto_zero {n m G : ℕ}
    (a u : ℝ) (hu : 0 < u) (bun : SavedGroupBundle n m G) (p_pos z_prev : Fin m → ℝ)
    (pref : DepPrefix (oneTransitionStepV a u bun) 0) :
    let : Nonempty (Fin (4 * bun.k)) := ⟨⟨0, by have := bun.hk; omega⟩⟩
    let r := pauliR a
    let B := pauliB a
    let L_u := pauliSlotCount m bun.k u
    let N_fn : ℕ → Fin m → ℕ := fun k' i => if k' = 0 then (bun.circ (bun.grp i)).L else L_u
    let M_fn : ℕ → Fin m → ℕ := fun k' i =>
      let u_k := if k' = 0 then bun.t else u
      max 1 (Nat.ceil (Real.sqrt (N_fn k' i : ℝ) / u_k))
    let S_fn : ℕ → ℕ := fun k' => ∑ i : Fin m, N_fn k' i
    let eShot : ∀ k' : ℕ, (Σ i : Fin m, Fin (N_fn k' i)) ≃ Fin (S_fn k') := fun k' =>
      Fintype.equivFinOfCardEq (by simp [S_fn, Fintype.card_sigma, Fintype.card_fin])
    let M_shot : ∀ k' : ℕ, Fin (S_fn k') → ℕ := fun k' q => M_fn k' ((eShot k').symm q).1
    oneTransitionStepProto a u hu bun p_pos z_prev 0 pref =
      protoRepeat (rotStep r 1 * B)
        (protoBind (protoDepSeq G fun g => (bun.circ g).readoutProto) fun trajs =>
          protoMap (fun cells q =>
            let it := (eShot 0).symm q
            let slotIdx : Fin (bun.circ (bun.grp it.1)).L := ⟨it.2.val, by
              have hlt := it.2.isLt; simp only [N_fn, ↓reduceIte] at hlt; exact hlt⟩
            (boolToQubit.symm (slotSignBit (trajs (bun.grp it.1) slotIdx) (bun.posInGrp it.1)), cells q))
            (offsetCellsProto (S_fn 0) (M_shot 0) (fun _ => le_max_left 1 _))) := by
  dsimp only [oneTransitionStepProto]
  exact dite_eq_left (rfl : (0 : ℕ) = 0)

private lemma compiledOneTransitionStepProto_pos (sk : SolovayKitaevSpec) {n m G : ℕ} (hm : 1 ≤ m)
    (a u : ℝ) (hu : 0 < u) (cbun : CompiledSavedGroupBundle n m G) (p_pos z_prev : Fin m → ℝ)
    {α_slot : ℝ} (hαs : 0 < α_slot) (p_bits : ℕ)
    {k' : ℕ} (hk0 : k' ≠ 0) (hk_lt : k' < 1 * rotStep (pauliR a) 1 + 1)
    (pref : DepPrefix (oneTransitionStepV a u cbun.toIdeal) k') :
    let : Nonempty (Fin (4 * cbun.k)) := ⟨⟨0, by have := cbun.hk; omega⟩⟩
    let r := pauliR a
    let s := 1 * rotStep r 1
    let B := pauliB a
    let L_u := pauliSlotCount m cbun.k u
    let lam_u := 2 * u / Real.sqrt (L_u : ℝ)
    let d0 : Fin m → ℝ := fun i => p_pos i / z_prev i
    let N_fn : ℕ → Fin m → ℕ := fun k' i => if k' = 0 then (cbun.circ (cbun.grp i)).L else L_u
    let M_fn : ℕ → Fin m → ℕ := fun k' i =>
      let u_k := if k' = 0 then cbun.t else u
      max 1 (Nat.ceil (Real.sqrt (N_fn k' i : ℝ) / u_k))
    let S_fn : ℕ → ℕ := fun k' => ∑ i : Fin m, N_fn k' i
    let eShot : ∀ k' : ℕ, (Σ i : Fin m, Fin (N_fn k' i)) ≃ Fin (S_fn k') := fun k' =>
      Fintype.equivFinOfCardEq (by simp [S_fn, Fintype.card_sigma, Fintype.card_fin])
    let M_shot : ∀ k' : ℕ, Fin (S_fn k') → ℕ := fun k' q => M_fn k' ((eShot k').symm q).1
    let B_fn : ℕ → ℕ := fun k' => if k' = 0 then rotStep r 1 * B else B
    let readoutStep : ∀ k' : ℕ, k' < s + 1 → oneTransitionStepV a u cbun.toIdeal k' → Fin m → ℝ := fun k' _ out i =>
      let d_ki := if k' = 0 then d0 i else 1
      let u_k := if k' = 0 then cbun.t else u
      (d_ki / (2 * u_k * (B_fn k' : ℝ))) *
        ∑ l : Fin (B_fn k'), (1 / Real.sqrt (N_fn k' i : ℝ)) *
          ∑ q ∈ Finset.univ.filter (fun q : Fin (S_fn k') => ((eShot k').symm q).1 = i),
            (signVal (out l q).1 + cellMidpoint (M_shot k' q) (out l q).2)
    let y_ext : Fin (1 * rotStep r 1 + 1) → Fin m → ℝ := fun j i =>
      if hj : j.val < k' then readoutStep j.val (by omega) (depGet j.val hj pref) i else 0
    let cHat := pathPred (rotp r 1 1) y_ext ⟨k', by simpa [s] using hk_lt⟩
    compiledOneTransitionStepProto sk hm a u hu cbun p_pos z_prev hαs p_bits k' pref =
      protoRepeat (B_fn k')
        (protoBind (singleCopyStep (compiledMultiSlotPOVM sk hm cbun.hk cbun.P_pos
            (fun i => 16 * u ^ 2 * cHat i) cbun.P_pos lam_u hαs p_bits L_u)) fun traj =>
          protoMap (fun cells q =>
            let it := (eShot k').symm q
            let slotIdx : Fin L_u := ⟨it.2.val, by
              have hlt := it.2.isLt; simp only [N_fn, hk0, ↓reduceIte] at hlt; exact hlt⟩
            (boolToQubit.symm (slotSignBit (traj slotIdx) it.1), cells q))
            (compiledOffsetCellsProto (S_fn k') (M_shot k') (fun _ => le_max_left 1 _) p_bits)) := by
  dsimp only [compiledOneTransitionStepProto]
  exact (dite_eq_right hk0).trans (dite_eq_left hk_lt)

private lemma oneTransitionStepProto_pos {n m G : ℕ}
    (a u : ℝ) (hu : 0 < u) (bun : SavedGroupBundle n m G) (p_pos z_prev : Fin m → ℝ)
    {k' : ℕ} (hk0 : k' ≠ 0) (hk_lt : k' < 1 * rotStep (pauliR a) 1 + 1)
    (pref : DepPrefix (oneTransitionStepV a u bun) k') :
    let : Nonempty (Fin (4 * bun.k)) := ⟨⟨0, by have := bun.hk; omega⟩⟩
    let r := pauliR a
    let s := 1 * rotStep r 1
    let B := pauliB a
    let L_u := pauliSlotCount m bun.k u
    let lam_u := 2 * u / Real.sqrt (L_u : ℝ)
    let d0 : Fin m → ℝ := fun i => p_pos i / z_prev i
    let N_fn : ℕ → Fin m → ℕ := fun k' i => if k' = 0 then (bun.circ (bun.grp i)).L else L_u
    let M_fn : ℕ → Fin m → ℕ := fun k' i =>
      let u_k := if k' = 0 then bun.t else u
      max 1 (Nat.ceil (Real.sqrt (N_fn k' i : ℝ) / u_k))
    let S_fn : ℕ → ℕ := fun k' => ∑ i : Fin m, N_fn k' i
    let eShot : ∀ k' : ℕ, (Σ i : Fin m, Fin (N_fn k' i)) ≃ Fin (S_fn k') := fun k' =>
      Fintype.equivFinOfCardEq (by simp [S_fn, Fintype.card_sigma, Fintype.card_fin])
    let M_shot : ∀ k' : ℕ, Fin (S_fn k') → ℕ := fun k' q => M_fn k' ((eShot k').symm q).1
    let B_fn : ℕ → ℕ := fun k' => if k' = 0 then rotStep r 1 * B else B
    let readoutStep : ∀ k' : ℕ, k' < s + 1 → oneTransitionStepV a u bun k' → Fin m → ℝ := fun k' _ out i =>
      let d_ki := if k' = 0 then d0 i else 1
      let u_k := if k' = 0 then bun.t else u
      (d_ki / (2 * u_k * (B_fn k' : ℝ))) *
        ∑ l : Fin (B_fn k'), (1 / Real.sqrt (N_fn k' i : ℝ)) *
          ∑ q ∈ Finset.univ.filter (fun q : Fin (S_fn k') => ((eShot k').symm q).1 = i),
            (signVal (out l q).1 + cellMidpoint (M_shot k' q) (out l q).2)
    let y_ext : Fin (1 * rotStep r 1 + 1) → Fin m → ℝ := fun j i =>
      if hj : j.val < k' then readoutStep j.val (by omega) (depGet j.val hj pref) i else 0
    let cHat := pathPred (rotp r 1 1) y_ext ⟨k', by simpa [s] using hk_lt⟩
    oneTransitionStepProto a u hu bun p_pos z_prev k' pref =
      protoRepeat (B_fn k')
        (protoBind (singleCopyStep (multiSlotPOVM (pauliFeedbackField bun.P_pos u cHat)
            (fun i => singleTestOp (bun.P_pos i)) lam_u bun.hk L_u)) fun traj =>
          protoMap (fun cells q =>
            let it := (eShot k').symm q
            let slotIdx : Fin L_u := ⟨it.2.val, by
              have hlt := it.2.isLt; simp only [N_fn, hk0, ↓reduceIte] at hlt; exact hlt⟩
            (boolToQubit.symm (slotSignBit (traj slotIdx) it.1), cells q))
            (offsetCellsProto (S_fn k') (M_shot k') (fun _ => le_max_left 1 _))) := by
  dsimp only [oneTransitionStepProto]
  rw [dite_eq_right hk0, dite_eq_left hk_lt]

private lemma compiledOneTransitionStepProto_ge (sk : SolovayKitaevSpec) {n m G : ℕ} (hm : 1 ≤ m)
    (a u : ℝ) (hu : 0 < u) (cbun : CompiledSavedGroupBundle n m G) (p_pos z_prev : Fin m → ℝ)
    {α_slot : ℝ} (hαs : 0 < α_slot) (p_bits : ℕ)
    {k' : ℕ} (hk0 : k' ≠ 0) (hk_lt : ¬ k' < 1 * rotStep (pauliR a) 1 + 1)
    (pref : DepPrefix (oneTransitionStepV a u cbun.toIdeal) k') :
    let r := pauliR a
    let B := pauliB a
    let L_u := pauliSlotCount m cbun.k u
    let N_fn : ℕ → Fin m → ℕ := fun k' i => if k' = 0 then (cbun.circ (cbun.grp i)).L else L_u
    let M_fn : ℕ → Fin m → ℕ := fun k' i =>
      let u_k := if k' = 0 then cbun.t else u
      max 1 (Nat.ceil (Real.sqrt (N_fn k' i : ℝ) / u_k))
    let S_fn : ℕ → ℕ := fun k' => ∑ i : Fin m, N_fn k' i
    let eShot : ∀ k' : ℕ, (Σ i : Fin m, Fin (N_fn k' i)) ≃ Fin (S_fn k') := fun k' =>
      Fintype.equivFinOfCardEq (by simp [S_fn, Fintype.card_sigma, Fintype.card_fin])
    let M_shot : ∀ k' : ℕ, Fin (S_fn k') → ℕ := fun k' q => M_fn k' ((eShot k').symm q).1
    let B_fn : ℕ → ℕ := fun k' => if k' = 0 then rotStep r 1 * B else B
    compiledOneTransitionStepProto sk hm a u hu cbun p_pos z_prev hαs p_bits k' pref =
      protoRepeat (B_fn k') (protoMap (fun cells q => (false, cells q))
        (compiledOffsetCellsProto (S_fn k') (M_shot k') (fun _ => le_max_left 1 _) p_bits)) := by
  dsimp only [compiledOneTransitionStepProto]
  exact (dite_eq_right hk0).trans (dite_eq_right hk_lt)

private lemma oneTransitionStepProto_ge {n m G : ℕ}
    (a u : ℝ) (hu : 0 < u) (bun : SavedGroupBundle n m G) (p_pos z_prev : Fin m → ℝ)
    {k' : ℕ} (hk0 : k' ≠ 0) (hk_lt : ¬ k' < 1 * rotStep (pauliR a) 1 + 1)
    (pref : DepPrefix (oneTransitionStepV a u bun) k') :
    let r := pauliR a
    let B := pauliB a
    let L_u := pauliSlotCount m bun.k u
    let N_fn : ℕ → Fin m → ℕ := fun k' i => if k' = 0 then (bun.circ (bun.grp i)).L else L_u
    let M_fn : ℕ → Fin m → ℕ := fun k' i =>
      let u_k := if k' = 0 then bun.t else u
      max 1 (Nat.ceil (Real.sqrt (N_fn k' i : ℝ) / u_k))
    let S_fn : ℕ → ℕ := fun k' => ∑ i : Fin m, N_fn k' i
    let eShot : ∀ k' : ℕ, (Σ i : Fin m, Fin (N_fn k' i)) ≃ Fin (S_fn k') := fun k' =>
      Fintype.equivFinOfCardEq (by simp [S_fn, Fintype.card_sigma, Fintype.card_fin])
    let M_shot : ∀ k' : ℕ, Fin (S_fn k') → ℕ := fun k' q => M_fn k' ((eShot k').symm q).1
    let B_fn : ℕ → ℕ := fun k' => if k' = 0 then rotStep r 1 * B else B
    oneTransitionStepProto a u hu bun p_pos z_prev k' pref =
      protoRepeat (B_fn k') (protoMap (fun cells q => (false, cells q))
        (offsetCellsProto (S_fn k') (M_shot k') (fun _ => le_max_left 1 _))) := by
  dsimp only [oneTransitionStepProto]
  rw [dite_eq_right hk0, dite_eq_right hk_lt]

/-- Build a `CompiledPauliSavedCircuit` from a training prefix (whose `.toIdeal` equals `oneTransitionBuildCircuit`). -/
def compiledOneTransitionBuildCircuit {n m G : ℕ} (a u : ℝ) (hu : 0 < u)
    (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (cbun : CompiledSavedGroupBundle n m G) (p_pos z_prev : Fin m → ℝ)
    (h : DepPrefix (oneTransitionStepV a u cbun.toIdeal) (1 * rotStep (pauliR a) 1 + 1)) :
    CompiledPauliSavedCircuit n m :=
  let r := pauliR a
  let s := 1 * rotStep r 1
  let B := pauliB a
  let L_u := pauliSlotCount m cbun.k u
  have hL_u : 1 ≤ L_u := (pauliSlotCount_spec cbun.hk u).1
  let d0 : Fin m → ℝ := fun i => p_pos i / z_prev i
  let N_fn : ℕ → Fin m → ℕ := fun k' i => if k' = 0 then (cbun.circ (cbun.grp i)).L else L_u
  let M_fn : ℕ → Fin m → ℕ := fun k' i =>
    let u_k := if k' = 0 then cbun.t else u
    max 1 (Nat.ceil (Real.sqrt (N_fn k' i : ℝ) / u_k))
  let S_fn : ℕ → ℕ := fun k' => ∑ i : Fin m, N_fn k' i
  let eShot : ∀ k' : ℕ, (Σ i : Fin m, Fin (N_fn k' i)) ≃ Fin (S_fn k') := fun k' =>
    Fintype.equivFinOfCardEq (by simp [S_fn, Fintype.card_sigma, Fintype.card_fin])
  let M_shot : ∀ k' : ℕ, Fin (S_fn k') → ℕ := fun k' q => M_fn k' ((eShot k').symm q).1
  let B_fn : ℕ → ℕ := fun k' => if k' = 0 then rotStep r 1 * B else B
  let readoutStep : ∀ k' : ℕ, k' < s + 1 → oneTransitionStepV a u cbun.toIdeal k' → Fin m → ℝ := fun k' _ out i =>
    let d_ki := if k' = 0 then d0 i else 1
    let u_k := if k' = 0 then cbun.t else u
    (d_ki / (2 * u_k * (B_fn k' : ℝ))) *
      ∑ l : Fin (B_fn k'), (1 / Real.sqrt (N_fn k' i : ℝ)) *
        ∑ q ∈ Finset.univ.filter (fun q : Fin (S_fn k') => ((eShot k').symm q).1 = i),
          (signVal (out l q).1 + cellMidpoint (M_shot k' q) (out l q).2)
  have hR1 : 1 ≤ r := (pauliParams_bounds ha_pos ha_le ha_pow).1
  have hs_pos : 0 < s := by
    have := (rotStep_bounds hR1 zero_lt_one le_rfl).1; dsimp only [s]; omega
  have hpi := piWeight_nonneg_and_sum (r := r) (g := 1) (γ := 1) le_rfl hR1 zero_lt_one le_rfl
  let wPi : ProbDistribution (Fin s) :=
    ProbDistribution.mk'
      (fun j : Fin s =>
        rotp r 1 1 ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ ⟨1, by omega⟩ /
        rotP r 1 1 ⟨1 * rotStep r 1, Nat.lt_succ_self _⟩ ⟨1, by omega⟩)
      (fun j => hpi.2.1 j)
      hpi.2.2
  { P_pos := cbun.P_pos
    u := u
    hu := hu
    k := cbun.k
    hk := cbun.hk
    L := L_u
    hL := hL_u
    nMix := s
    hnMix := hs_pos
    weights := wPi
    fieldCoeffs := fun j i =>
      let y_ext : Fin (1 * rotStep r 1 + 1) → Fin m → ℝ := fun k' i' =>
        if hk' : k'.val < j.val + 1 then
          readoutStep k'.val (by have hj : j.val < s := j.isLt; dsimp only [s] at hj; omega)
            (depGet k'.val (by have hj : j.val < s := j.isLt; dsimp only [s, r] at hj; omega) h) i'
        else 0
      16 * u ^ 2 * pathPred (rotp r 1 1) y_ext ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ i }

lemma compiledOneTransitionBuildCircuit_toIdeal {n m G : ℕ} (a u : ℝ) (hu : 0 < u)
    (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (cbun : CompiledSavedGroupBundle n m G) (p_pos z_prev : Fin m → ℝ)
    (h : DepPrefix (oneTransitionStepV a u cbun.toIdeal) (1 * rotStep (pauliR a) 1 + 1)) :
    (compiledOneTransitionBuildCircuit a u hu ha_pos ha_le ha_pow cbun p_pos z_prev h).toIdeal =
      oneTransitionBuildCircuit a u hu ha_pos ha_le ha_pow cbun.toIdeal p_pos z_prev h := by
  dsimp only [CompiledPauliSavedCircuit.toIdeal, compiledOneTransitionBuildCircuit, oneTransitionBuildCircuit]
  congr 1; funext j
  exact (pauliFeedbackField_eq_pauliSum cbun.P_pos u _).symm

/-- Compiled one-transition protocol (Clifford+T with 0 extra ancillas, `≤ 2 n` live qubits). -/
noncomputable def compiledOneTransitionProto (sk : SolovayKitaevSpec) {n m G : ℕ} (hm : 1 ≤ m)
    (a u : ℝ) (hu : 0 < u) (E : ℕ)
    (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (cbun : CompiledSavedGroupBundle n m G) (p_pos z_prev : Fin m → ℝ)
    {α_slot α_pulse : ℝ} (hαs : 0 < α_slot) (hαp : 0 < α_pulse) (p_bits : ℕ) :
    AdaptiveBatchProtocol (QubitVec n) (CompiledTransitionAttemptOut n m) 2 :=
  let s := 1 * rotStep (pauliR a) 1
  protoBind (depPathBatchProto (oneTransitionStepV a u cbun.toIdeal)
      (compiledOneTransitionStepProto sk hm a u hu cbun p_pos z_prev hαs p_bits) (s + 1)) fun h =>
    let C_out := compiledOneTransitionBuildCircuit a u hu ha_pos ha_le ha_pow cbun p_pos z_prev h
    let V_E := pauliV a E
    protoMap (fun bellOuts : Fin V_E → (Fin n → Qubit × Qubit) =>
      let zNew : Fin m → ℝ := fun i =>
        (V_E : ℝ)⁻¹ * ∑ r' : Fin V_E, bellPauliSign (cbun.P_pos i) (bellOuts r') / 4
      { outCircuit := C_out
        zNew := zNew
        passed := fun i => decide (p_pos i / 2 ≤ |zNew i|) })
      (protoRepeat V_E (C_out.compiledBellCompareProto sk hm hαp p_bits))

lemma compiledOneTransitionProto_copies_le (sk : SolovayKitaevSpec) {n m G : ℕ} (hm : 1 ≤ m)
    (a u : ℝ) (hu : 0 < u) (E : ℕ)
    (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (cbun : CompiledSavedGroupBundle n m G) (p_pos z_prev : Fin m → ℝ)
    {α_slot α_pulse : ℝ} (hαs : 0 < α_slot) (hαp : 0 < α_pulse) (p_bits : ℕ)
    (τ : AdaptiveBatchProtocol.Transcript
      (compiledOneTransitionProto sk hm a u hu E ha_pos ha_le ha_pow cbun p_pos z_prev hαs hαp p_bits)) :
    AdaptiveBatchProtocol.transcriptCopies τ ≤ G * pauliN a + pauliN a + 2 * pauliV a E := by
  let : Nonempty (Fin (4 * cbun.k)) := ⟨⟨0, by have := cbun.hk; omega⟩⟩
  unfold compiledOneTransitionProto at τ ⊢
  refine protoBind_transcriptCopies_le (C₁ := G * pauliN a + pauliN a) (C₂ := 2 * pauliV a E) _ _ ?_ ?_ τ
  · intro τ₁
    have hsum := depPathBatchProto_copies_le (oneTransitionStepV a u cbun.toIdeal)
      (compiledOneTransitionStepProto sk hm a u hu cbun p_pos z_prev hαs p_bits)
      (fun k' => if k' = 0 then rotStep (pauliR a) 1 * pauliB a * G else pauliB a)
      (fun k' pref => by
        by_cases hk0 : k' = 0
        · subst hk0
          have hc_eq := compiledOneTransitionStepProto_zero sk hm a u hu cbun p_pos z_prev hαs p_bits pref
          refine transcriptCopies_le_nat_of_proto_eq hc_eq _ (fun τ => ?_)
          simp only [↓reduceIte]
          refine protoRepeat_copies_le (rotStep (pauliR a) 1 * pauliB a) _ (C := G) (fun τs' => ?_) τ
          refine (protoBind_transcriptCopies_le (C₁ := G) (C₂ := 0) _ _ (fun τg => ?_) (fun _ τc => ?_) τs').trans_eq (by omega)
          · have h := protoDepSeq_copies_le G (fun g => (cbun.circ g).compiledReadoutProto sk (cbun.hmGrp g) hαs p_bits)
              (fun _ => 1) (fun g τ0 => (cbun.circ g).compiledReadoutProto_copies sk (cbun.hmGrp g) hαs p_bits τ0) τg
            simpa using h
          · rw [protoMap_transcriptCopies]; exact (compiledOffsetCellsProto_copies _ _ _ _ _).le
        · by_cases hk_lt : k' < 1 * rotStep (pauliR a) 1 + 1
          · have hc_eq := compiledOneTransitionStepProto_pos sk hm a u hu cbun p_pos z_prev hαs p_bits hk0 hk_lt pref
            refine transcriptCopies_le_nat_of_proto_eq hc_eq _ (fun τ => ?_)
            have hrep := protoRepeat_copies_le _ _ (C := 1) (fun τs' =>
              (protoBind_transcriptCopies_le (C₁ := 1) (C₂ := 0) _ _ (fun τg => (singleCopyStep_copies _ τg).le)
                (fun _ τc => by rw [protoMap_transcriptCopies]; exact (compiledOffsetCellsProto_copies _ _ _ _ _).le) τs').trans_eq (by omega)) τ
            simp only [ite_eq_right hk0, mul_one] at hrep ⊢
            exact hrep
          · have hc_eq := compiledOneTransitionStepProto_ge sk hm a u hu cbun p_pos z_prev hαs p_bits hk0 hk_lt pref
            refine transcriptCopies_le_nat_of_proto_eq hc_eq _ (fun τ => ?_)
            have hrep := protoRepeat_copies_le _ _ (C := 0) (fun τs' => by
              rw [protoMap_transcriptCopies]; exact (compiledOffsetCellsProto_copies _ _ _ _ _).le) τ
            simp only [ite_eq_right hk0, mul_zero] at hrep ⊢
            exact hrep.trans (Nat.zero_le _)) (1 * rotStep (pauliR a) 1 + 1) τ₁
    have hsum_eq : ∑ k' ∈ Finset.range (1 * rotStep (pauliR a) 1 + 1),
        (if k' = 0 then rotStep (pauliR a) 1 * pauliB a * G else pauliB a) =
        G * pauliN a + pauliN a := by
      rw [Finset.sum_range_succ']
      simp only [Nat.succ_ne_zero, ↓reduceIte, Finset.sum_const, Finset.card_range, smul_eq_mul,
        Nat.one_mul, pauliN, pauliS]; ring
    rwa [hsum_eq] at hsum
  · intro h τ₂
    rw [protoMap_transcriptCopies]
    exact (protoRepeat_copies_le (pauliV a E) _ (C := 2)
      (fun τb => CompiledPauliSavedCircuit.compiledBellCompareProto_copies sk hm _ hαp p_bits τb) _).trans_eq (by ring)

/-- Universal per-copy TV error rate `ε_copy` for `compiledOneTransitionProto`. -/
def pauliCopyTVErr (s m_max L_max M_max : ℕ) (t_min α_slot α_pulse : ℝ) (p_bits : ℕ) : ℝ :=
  let D_max : ℝ := 64 * (m_max : ℝ) * (s : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ)
  ((s : ℝ) + (L_max : ℝ) + D_max + (m_max : ℝ) * (L_max : ℝ) * (M_max : ℝ) + 2 * (L_max : ℝ) * (m_max : ℝ)) *
    (2 : ℝ) ^ (-(p_bits : ℝ)) + (L_max : ℝ) * (α_slot + α_pulse)

set_option maxHeartbeats 800000 in
lemma compiledOneTransitionProto_tv (sk : SolovayKitaevSpec) {n m G : ℕ} (hm : 1 ≤ m) (hG : 1 ≤ G)
    (a u : ℝ) (hu : 0 < u) (E : ℕ)
    (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (cbun : CompiledSavedGroupBundle n m G) (p_pos z_prev : Fin m → ℝ)
    {α_slot α_pulse : ℝ} (hαs : 0 < α_slot) (hαp : 0 < α_pulse) (p_bits : ℕ)
    {m_max L_max M_max : ℕ} {t_min : ℝ} (ht_min_pos : 0 < t_min)
    (hm_le : m ≤ m_max) (hmG_le : ∀ g, cbun.mGrp g ≤ m_max)
    (hL_bun : ∀ g, (cbun.circ g).L ≤ L_max) (hL_u : pauliSlotCount m cbun.k u ≤ L_max)
    (hnMix_bun : ∀ g, (cbun.circ g).nMix ≤ pauliS a)
    (ht_bun : t_min ≤ cbun.t) (ht_u : t_min ≤ u) (hu_le1 : u ≤ 1)
    (hM_le : ∀ k' (q : Fin (oneTransitionS u cbun.toIdeal k')), oneTransitionM u cbun.toIdeal k' q ≤ M_max)
    (hd0 : ∀ i : Fin m, |p_pos i / z_prev i| ≤ 2)
    (ρ : MState (QubitVec n)) :
    ProtoOutTVLe CompiledTransitionAttemptOut.toIdeal
      (compiledOneTransitionProto sk hm a u hu E ha_pos ha_le ha_pow cbun p_pos z_prev hαs hαp p_bits)
      (oneTransitionProto a u hu E ha_pos ha_le ha_pow cbun.toIdeal p_pos z_prev)
      (AdaptiveBatchProtocol.iidSupply ρ)
      (((G * pauliN a + pauliN a + 2 * pauliV a E : ℕ) : ℝ) *
        pauliCopyTVErr (pauliS a) m_max L_max M_max t_min α_slot α_pulse p_bits) := by
  let : Nonempty (Fin (4 * cbun.k)) := ⟨⟨0, by have := cbun.hk; omega⟩⟩
  have hR1 : 1 ≤ pauliR a := (pauliParams_bounds ha_pos ha_le ha_pow).1
  set ε_c := pauliCopyTVErr (pauliS a) m_max L_max M_max t_min α_slot α_pulse p_bits
  have h2p_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (-(p_bits : ℝ)) := by positivity
  have hεc_nn : 0 ≤ ε_c := by dsimp only [ε_c, pauliCopyTVErr]; positivity
  -- Bound offset cell TV `≤ m_max * L_max * M_max * 2^{-p_bits}`
  have hoff_bd : ∀ k' : ℕ,
      (∑ q : Fin (oneTransitionS u cbun.toIdeal k'), (oneTransitionM u cbun.toIdeal k' q : ℝ)) *
        (2 : ℝ) ^ (-(p_bits : ℝ)) ≤
      (m_max : ℝ) * (L_max : ℝ) * (M_max : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)) := fun k' => by
    refine mul_le_mul_of_nonneg_right ?_ h2p_nn
    have hS_le : oneTransitionS u cbun.toIdeal k' ≤ m_max * L_max := by
      unfold oneTransitionS oneTransitionN
      calc ∑ i : Fin m, (if k' = 0 then (cbun.circ (cbun.grp i)).L else pauliSlotCount m cbun.k u)
          ≤ ∑ _i : Fin m, L_max := Finset.sum_le_sum fun i _ => by split_ifs; exact hL_bun _; exact hL_u
        _ = m * L_max := by simp
        _ ≤ m_max * L_max := Nat.mul_le_mul_right L_max hm_le
    calc ∑ q : Fin (oneTransitionS u cbun.toIdeal k'), (oneTransitionM u cbun.toIdeal k' q : ℝ)
        ≤ ∑ _q : Fin (oneTransitionS u cbun.toIdeal k'), (M_max : ℝ) :=
          Finset.sum_le_sum fun q _ => by exact_mod_cast hM_le k' q
      _ = (oneTransitionS u cbun.toIdeal k' : ℝ) * (M_max : ℝ) := by simp
      _ ≤ ((m_max * L_max : ℕ) : ℝ) * (M_max : ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hS_le) (Nat.cast_nonneg _)
      _ = (m_max : ℝ) * (L_max : ℝ) * (M_max : ℝ) := by push_cast; ring
  unfold compiledOneTransitionProto oneTransitionProto
  have hdep_tv : ProtoOutTVLe id
      (depPathBatchProto (oneTransitionStepV a u cbun.toIdeal)
        (compiledOneTransitionStepProto sk hm a u hu cbun p_pos z_prev hαs p_bits) (1 * rotStep (pauliR a) 1 + 1))
      (depPathBatchProto (oneTransitionStepV a u cbun.toIdeal)
        (oneTransitionStepProto a u hu cbun.toIdeal p_pos z_prev) (1 * rotStep (pauliR a) 1 + 1))
      (AdaptiveBatchProtocol.iidSupply ρ)
      (((G * pauliN a + pauliN a : ℕ) : ℝ) * ε_c) := by
    have hsteps := ProtoOutTVLe.depPathBatchProto (oneTransitionStepV a u cbun.toIdeal)
      (compiledOneTransitionStepProto sk hm a u hu cbun p_pos z_prev hαs p_bits)
      (oneTransitionStepProto a u hu cbun.toIdeal p_pos z_prev)
      (AdaptiveBatchProtocol.iidSupply ρ)
      (fun k' => ((if k' = 0 then rotStep (pauliR a) 1 * pauliB a * G else pauliB a : ℕ) : ℝ) * ε_c)
      (fun k' pref => by
        by_cases hk0 : k' = 0
        · subst hk0
          have hc_eq := compiledOneTransitionStepProto_zero sk hm a u hu cbun p_pos z_prev hαs p_bits pref
          have hi_eq := oneTransitionStepProto_zero a u hu cbun.toIdeal p_pos z_prev pref
          refine ProtoOutTVLe.of_proto_eq hc_eq hi_eq ?_
          apply ProtoOutTVLe.mono
          · apply ProtoOutTVLe.protoRepeat (π := id)
            apply ProtoOutTVLe.protoBindVal (πα := id) (πβ := id)
            · exact ProtoOutTVLe.protoDepSeq G (fun _ => id)
                (fun g => (cbun.circ g).compiledReadoutProto sk (cbun.hmGrp g) hαs p_bits)
                (fun g => (cbun.circ g).toIdeal.readoutProto) (AdaptiveBatchProtocol.iidSupply ρ)
                (fun g => ((cbun.circ g).nMix : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)) +
                  ((cbun.circ g).L : ℝ) * (α_slot + 2 * (cbun.mGrp g : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ))))
                (fun g => (cbun.circ g).compiledReadoutProto_tv sk (cbun.hmGrp g) hαs p_bits ρ)
            · intro trajs
              exact ProtoOutTVLe.protoMap (π' := id)
                (compiledOffsetCellsProto_tv _ _ _ p_bits (AdaptiveBatchProtocol.iidSupply ρ)) (fun _ => rfl)
          · have hG_r : (1 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG
            have hread_sum : ∑ g : Fin G,
                (((cbun.circ g).nMix : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)) +
                  ((cbun.circ g).L : ℝ) * (α_slot + 2 * (cbun.mGrp g : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)))) ≤
                (G : ℝ) * (((pauliS a : ℝ) + 2 * (L_max : ℝ) * (m_max : ℝ)) * (2 : ℝ) ^ (-(p_bits : ℝ)) +
                  (L_max : ℝ) * α_slot) := by
              calc ∑ g : Fin G, _ ≤ ∑ _g : Fin G, (((pauliS a : ℝ) + 2 * (L_max : ℝ) * (m_max : ℝ)) * (2 : ℝ) ^ (-(p_bits : ℝ)) +
                    (L_max : ℝ) * α_slot) := by
                    refine Finset.sum_le_sum fun g _ => ?_
                    have h1 : ((cbun.circ g).nMix : ℝ) ≤ (pauliS a : ℝ) := by exact_mod_cast hnMix_bun g
                    have h2 : ((cbun.circ g).L : ℝ) ≤ (L_max : ℝ) := by exact_mod_cast hL_bun g
                    have h3 : (cbun.mGrp g : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast hmG_le g
                    have hLm : ((cbun.circ g).L : ℝ) * (cbun.mGrp g : ℝ) ≤ (L_max : ℝ) * (m_max : ℝ) :=
                      mul_le_mul h2 h3 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
                    nlinarith [h1, h2, hLm, h2p_nn, hαs]
                _ = (G : ℝ) * _ := by simp; ring
            have hshot : ∑ g : Fin G, (((cbun.circ g).nMix : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)) +
                  ((cbun.circ g).L : ℝ) * (α_slot + 2 * (cbun.mGrp g : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)))) +
                (∑ q : Fin (oneTransitionS u cbun.toIdeal 0), (oneTransitionM u cbun.toIdeal 0 q : ℝ)) *
                  (2 : ℝ) ^ (-(p_bits : ℝ)) ≤ (G : ℝ) * ε_c := by
              have hoff := hoff_bd 0
              have hoff_G : (m_max : ℝ) * (L_max : ℝ) * (M_max : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)) ≤
                  (G : ℝ) * ((m_max : ℝ) * (L_max : ℝ) * (M_max : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ))) :=
                le_mul_of_one_le_left (by positivity) hG_r
              have hrem : (G : ℝ) * (((pauliS a : ℝ) + 2 * (L_max : ℝ) * (m_max : ℝ) +
                    (m_max : ℝ) * (L_max : ℝ) * (M_max : ℝ)) * (2 : ℝ) ^ (-(p_bits : ℝ)) +
                    (L_max : ℝ) * α_slot) ≤ (G : ℝ) * ε_c := by
                refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
                dsimp only [ε_c, pauliCopyTVErr]
                nlinarith [h2p_nn, hαp,
                  show (0 : ℝ) ≤ ((L_max : ℝ) + (64 * (m_max : ℝ) * (pauliS a : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ))) * (2 : ℝ) ^ (-(p_bits : ℝ)) by positivity,
                  show (0 : ℝ) ≤ (L_max : ℝ) * α_pulse by positivity]
              linarith
            rw [ite_eq_left rfl]
            exact (mul_le_mul_of_nonneg_left hshot (Nat.cast_nonneg _)).trans_eq (by push_cast; ring)
        · by_cases hk_lt : k' < 1 * rotStep (pauliR a) 1 + 1
          · have hc_eq := compiledOneTransitionStepProto_pos sk hm a u hu cbun p_pos z_prev hαs p_bits hk0 hk_lt pref
            have hi_eq := oneTransitionStepProto_pos a u hu cbun.toIdeal p_pos z_prev hk0 hk_lt pref
            refine ProtoOutTVLe.of_proto_eq hc_eq hi_eq ?_
            apply ProtoOutTVLe.mono
            · apply ProtoOutTVLe.protoRepeat (π := id)
              apply ProtoOutTVLe.protoBindVal (πα := id) (πβ := id)
              · let : DecidableEq (Fin (pauliSlotCount m cbun.k u) → SlotOutcome m cbun.k) := Classical.decEq _
                apply ProtoOutTVLe.of_tvDist (ε := (pauliSlotCount m cbun.k u : ℝ) * (α_slot + 2 * (m : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ))))
                refine (le_of_eq (congrArg₂ tvDist (singleCopyStep_outputLaw _ ρ) (singleCopyStep_outputLaw _ ρ))).trans ?_
                dsimp only [CompiledSavedGroupBundle.toIdeal, CompiledPauliSavedCircuit.toIdeal]
                rw [pauliFeedbackField_eq_pauliSum]
                exact compiledMultiSlotPOVM_tvDist_le sk hm cbun.hk cbun.P_pos _ cbun.P_pos _ hαs p_bits _ ρ
              · intro traj
                exact ProtoOutTVLe.protoMap (π' := id)
                  (compiledOffsetCellsProto_tv _ _ _ p_bits (AdaptiveBatchProtocol.iidSupply ρ)) (fun _ => rfl)
            · have hB1 : (if k' = 0 then rotStep (pauliR a) 1 * pauliB a else pauliB a) = pauliB a := ite_eq_right hk0
              have hB2 : (if k' = 0 then rotStep (pauliR a) 1 * pauliB a * G else pauliB a) = pauliB a := ite_eq_right hk0
              rw [hB1, hB2]
              refine mul_le_mul_of_nonneg_left ((add_le_add le_rfl (hoff_bd k')).trans ?_) (Nat.cast_nonneg _)
              have h1 : (pauliSlotCount m cbun.k u : ℝ) ≤ (L_max : ℝ) := by exact_mod_cast hL_u
              have h2 : (m : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast hm_le
              have hLm : (pauliSlotCount m cbun.k u : ℝ) * (m : ℝ) ≤ (L_max : ℝ) * (m_max : ℝ) :=
                mul_le_mul h1 h2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
              dsimp only [ε_c, pauliCopyTVErr]
              nlinarith [h1, hLm, h2p_nn, hαs, hαp,
                show (0 : ℝ) ≤ ((pauliS a : ℝ) + (L_max : ℝ) + (64 * (m_max : ℝ) * (pauliS a : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ))) * (2 : ℝ) ^ (-(p_bits : ℝ)) by positivity,
                show (0 : ℝ) ≤ (L_max : ℝ) * α_pulse by positivity]
          · have hc_eq := compiledOneTransitionStepProto_ge sk hm a u hu cbun p_pos z_prev hαs p_bits hk0 hk_lt pref
            have hi_eq := oneTransitionStepProto_ge a u hu cbun.toIdeal p_pos z_prev hk0 hk_lt pref
            refine ProtoOutTVLe.of_proto_eq hc_eq hi_eq ?_
            apply ProtoOutTVLe.mono
            · apply ProtoOutTVLe.protoRepeat (π := id)
              exact ProtoOutTVLe.protoMap (π' := id)
                (compiledOffsetCellsProto_tv _ _ _ p_bits (AdaptiveBatchProtocol.iidSupply ρ)) (fun _ => rfl)
            · have hB1 : (if k' = 0 then rotStep (pauliR a) 1 * pauliB a else pauliB a) = pauliB a := ite_eq_right hk0
              have hB2 : (if k' = 0 then rotStep (pauliR a) 1 * pauliB a * G else pauliB a) = pauliB a := ite_eq_right hk0
              rw [hB1, hB2]
              refine mul_le_mul_of_nonneg_left ((hoff_bd k').trans ?_) (Nat.cast_nonneg _)
              dsimp only [ε_c, pauliCopyTVErr]
              nlinarith [show (0 : ℝ) ≤ ((pauliS a : ℝ) + (L_max : ℝ) + (64 * (m_max : ℝ) * (pauliS a : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ)) + 2 * (L_max : ℝ) * (m_max : ℝ)) * (2 : ℝ) ^ (-(p_bits : ℝ)) + (L_max : ℝ) * (α_slot + α_pulse) by positivity])
      (1 * rotStep (pauliR a) 1 + 1)
    refine hsteps.mono ?_
    rw [← Finset.sum_mul]
    have hsum_eq : ∑ k' ∈ Finset.range (1 * rotStep (pauliR a) 1 + 1),
        ((if k' = 0 then rotStep (pauliR a) 1 * pauliB a * G else pauliB a : ℕ) : ℝ) =
        ((G * pauliN a + pauliN a : ℕ) : ℝ) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.succ_ne_zero, ↓reduceIte, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Nat.one_mul, pauliN, pauliS]; push_cast; ring
    rw [hsum_eq]
  -- Combine `depPathBatchProto` + Bell comparison!
  refine (ProtoOutTVLe.protoBindVal (ε₂ := (pauliV a E : ℝ) * (2 * ε_c)) hdep_tv (fun h => ?_)).mono ?_
  · let C_out := compiledOneTransitionBuildCircuit a u hu ha_pos ha_le ha_pow cbun p_pos z_prev h
    have hDF : ∀ j : Fin C_out.nMix, ∑ i : Fin m, |C_out.fieldCoeffs j i| ≤
        64 * (m_max : ℝ) * (pauliS a : ℝ) * Real.sqrt (L_max : ℝ) / t_min := fun j => by
      have h1 := pauliFeedbackField_coeff_l1_le a u hu cbun.toIdeal p_pos z_prev hd0 hR1 ht_min_pos ht_bun ht_u
        hL_bun hL_u h ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (Nat.succ_pos j.val)
      have hu2 : u ^ 2 ≤ 1 := by nlinarith
      have hm_r : (m : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast hm_le
      calc ∑ i : Fin m, |C_out.fieldCoeffs j i|
          ≤ 64 * (m : ℝ) * u ^ 2 * (pauliS a : ℝ) * Real.sqrt (L_max : ℝ) / t_min := h1
        _ ≤ 64 * (m_max : ℝ) * 1 * (pauliS a : ℝ) * Real.sqrt (L_max : ℝ) / t_min := by
            refine div_le_div_of_nonneg_right ?_ ht_min_pos.le
            have hmu : (m : ℝ) * u ^ 2 ≤ (m_max : ℝ) * 1 := mul_le_mul hm_r hu2 (sq_nonneg u) (Nat.cast_nonneg _)
            have hrest : 0 ≤ (pauliS a : ℝ) * Real.sqrt (L_max : ℝ) := by positivity
            nlinarith
        _ = 64 * (m_max : ℝ) * (pauliS a : ℝ) * Real.sqrt (L_max : ℝ) / t_min := by ring
    have hbell_one := C_out.compiledBellCompareProto_tv sk hm hαp p_bits hDF ρ
    have hlam_bd : |C_out.lam| * (m : ℝ) / 2 ≤ 2 * (m_max : ℝ) := by
      have hL1 : (1 : ℝ) ≤ Real.sqrt (C_out.L : ℝ) := by
        have : (1 : ℝ) ≤ (C_out.L : ℝ) := by exact_mod_cast C_out.hL
        simpa using Real.sqrt_le_sqrt this
      have hlam_nn : 0 ≤ C_out.lam := by unfold CompiledPauliSavedCircuit.lam; have := C_out.hu; positivity
      have hlam_le2 : C_out.lam ≤ 2 := by
        unfold CompiledPauliSavedCircuit.lam
        rw [div_le_iff₀ (by linarith)]
        have : C_out.u = u := rfl; linarith
      rw [abs_of_nonneg hlam_nn]
      have hm_r : (m : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast hm_le
      nlinarith
    have hbell_le2 : (((C_out.nMix : ℝ) + (C_out.L : ℝ) + (64 * (m_max : ℝ) * (pauliS a : ℝ) * Real.sqrt (L_max : ℝ) / t_min) +
        |C_out.lam| * (m : ℝ) / 2) * (2 : ℝ) ^ (-(p_bits : ℝ)) + (C_out.L : ℝ) * α_pulse) ≤ 2 * ε_c := by
      have hnM : (C_out.nMix : ℝ) = (pauliS a : ℝ) := by simp [C_out, compiledOneTransitionBuildCircuit, pauliS]
      have hL_le' : (C_out.L : ℝ) ≤ (L_max : ℝ) := by exact_mod_cast hL_u
      have hle1 : (((C_out.nMix : ℝ) + (C_out.L : ℝ) + (64 * (m_max : ℝ) * (pauliS a : ℝ) * Real.sqrt (L_max : ℝ) / t_min) +
          |C_out.lam| * (m : ℝ) / 2) * (2 : ℝ) ^ (-(p_bits : ℝ)) + (C_out.L : ℝ) * α_pulse) ≤ ε_c := by
        dsimp only [ε_c, pauliCopyTVErr]
        rw [hnM]
        nlinarith [hlam_bd, hL_le', h2p_nn, hαs, hαp,
          show (0 : ℝ) ≤ (m_max : ℝ) * (L_max : ℝ) * (M_max : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)) by positivity,
          show (0 : ℝ) ≤ 2 * (L_max : ℝ) * (m_max : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)) by positivity,
          show (0 : ℝ) ≤ (L_max : ℝ) * α_slot by positivity,
          show (0 : ℝ) ≤ (L_max : ℝ) * α_pulse by positivity]
      linarith [hle1, hεc_nn]
    have hrep := ProtoOutTVLe.protoRepeat (hbell_one.mono hbell_le2) (pauliV a E)
    have hid_eq : C_out.toIdeal = oneTransitionBuildCircuit a u hu ha_pos ha_le ha_pow cbun.toIdeal p_pos z_prev h :=
      compiledOneTransitionBuildCircuit_toIdeal a u hu ha_pos ha_le ha_pow cbun p_pos z_prev h
    rw [hid_eq] at hrep
    exact ProtoOutTVLe.protoMap (π' := CompiledTransitionAttemptOut.toIdeal) hrep (fun bellOuts => by
      dsimp only [CompiledTransitionAttemptOut.toIdeal]; congr 1)
  · push_cast; ring_nf; exact le_rfl

/-! ### 5B.5 Compiled Retry Tree, Voting Loop, Single Run & `thm_main_pauli_compiled` -/

lemma RetryTreeState.ext_eq {n m₀ : ℕ} {st₁ st₂ : RetryTreeState n m₀}
    (hact : st₁.active = st₂.active) (hgrp : st₁.groups = st₂.groups)
    (hassign : ∀ i (h1 : i ∈ st₁.active) (h2 : i ∈ st₂.active),
      (st₁.assign i h1).1.val = (st₂.assign i h2).1.val ∧
      (st₁.assign i h1).2.val = (st₂.assign i h2).2.val)
    (hz : st₁.zPrev = st₂.zPrev) : st₁ = st₂ := by
  cases st₁ with | mk a₁ g₁ as₁ z₁ =>
  cases st₂ with | mk a₂ g₂ as₂ z₂ =>
  dsimp only at hact hgrp hassign hz
  subst hact; subst hgrp; subst hz
  congr 1; funext i hi
  obtain ⟨hg, hp⟩ := hassign i hi hi
  have hg' : (as₁ i hi).1 = (as₂ i hi).1 := Fin.ext hg
  exact Sigma.ext hg' (by
    rcases h1 : as₁ i hi with ⟨g1, p1⟩
    rcases h2 : as₂ i hi with ⟨g2, p2⟩
    rw [h1, h2] at hg' hp
    dsimp only at hg' hp
    subst hg'
    exact heq_of_eq (Fin.ext hp))

lemma pauliSlotCount_mono {m₁ m₂ k : ℕ} (hk : 1 ≤ k) {u₁ u₂ : ℝ}
    (hm : m₁ ≤ m₂) (hu0 : 0 ≤ u₁) (hu : u₁ ≤ u₂) :
    pauliSlotCount m₁ k u₁ ≤ pauliSlotCount m₂ k u₂ := by
  have h1 := pauliSlotCount_spec (m := m₁) hk u₁
  have h2 := pauliSlotCount_spec (m := m₂) hk u₂
  obtain ⟨e₁, he₁_eq, he₁_le, he₁_min⟩ := h1.2
  obtain ⟨e₂, he₂_eq, he₂_le, _⟩ := h2.2
  rw [he₁_eq, he₂_eq]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  by_contra hlt; push Not at hlt
  have hbad := he₁_min e₂ hlt
  have hle : (m₁ : ℝ) * u₁ ^ 2 / ((4 ^ e₂ : ℕ) : ℝ) ≤ (m₂ : ℝ) * u₂ ^ 2 / ((4 ^ e₂ : ℕ) : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul (by exact_mod_cast hm) (pow_le_pow_left₀ hu0 hu 2) (sq_nonneg u₁) (Nat.cast_nonneg _)
  rw [he₂_eq] at he₂_le
  push_cast at hbad he₂_le hle
  linarith

/-- Compiled retry-tree state storing `CompiledPauliSavedCircuit`s (each with explicit Pauli-sum field coefficients). -/
structure CompiledRetryTreeState (n m₀ : ℕ) where
  active : Finset (Fin m₀)
  groups : List (Σ m : ℕ, CompiledPauliSavedCircuit n m)
  hgrp_pos : ∀ g : Fin groups.length, 1 ≤ (groups.get g).1
  assign : ∀ i ∈ active, (g : Fin groups.length) × Fin (groups.get g).1
  zPrev : Fin m₀ → ℝ

def CompiledRetryTreeState.toIdeal {n m₀ : ℕ} (cst : CompiledRetryTreeState n m₀) :
    RetryTreeState n m₀ where
  active := cst.active
  groups := cst.groups.map fun p => (⟨p.1, p.2.toIdeal⟩ : Σ m : ℕ, PauliSavedCircuit n m)
  assign := fun i hi =>
    let a := cst.assign i hi
    ⟨⟨a.1.val, by rw [List.length_map]; exact a.1.isLt⟩, by
      have hget : ((cst.groups.map fun p => (⟨p.1, p.2.toIdeal⟩ : Σ m : ℕ, PauliSavedCircuit n m)).get
          ⟨a.1.val, by rw [List.length_map]; exact a.1.isLt⟩).1 = (cst.groups.get a.1).1 := by
        simp [List.getElem_map]
      exact hget.symm ▸ a.2⟩
  zPrev := cst.zPrev

lemma CompiledRetryTreeState.toIdeal_assign_val {n m₀ : ℕ} (cst : CompiledRetryTreeState n m₀)
    (i : Fin m₀) (hi : i ∈ cst.active) :
    (cst.toIdeal.assign i hi).1.val = (cst.assign i hi).1.val ∧
    (cst.toIdeal.assign i hi).2.val = (cst.assign i hi).2.val := by
  refine ⟨rfl, ?_⟩
  have hcast : ∀ {a b : ℕ} (h : a = b) (v : Fin a), (h ▸ v).val = v.val := fun h v => by cases h; rfl
  exact hcast _ (cst.assign i hi).2

def CompiledRetryTreeState.restrict {n m₀ : ℕ} (cst : CompiledRetryTreeState n m₀)
    (S : Finset (Fin m₀)) (hS : S ⊆ cst.active) : CompiledRetryTreeState n m₀ where
  active := S
  groups := cst.groups
  hgrp_pos := cst.hgrp_pos
  assign := fun i hi => cst.assign i (hS hi)
  zPrev := cst.zPrev

lemma CompiledRetryTreeState.toIdeal_restrict {n m₀ : ℕ} (cst : CompiledRetryTreeState n m₀)
    (S : Finset (Fin m₀)) (hS : S ⊆ cst.active) :
    (cst.restrict S hS).toIdeal = cst.toIdeal.restrict S hS := by
  refine RetryTreeState.ext_eq rfl rfl (fun i h1 h2 => ?_) rfl
  have hL := (cst.restrict S hS).toIdeal_assign_val i h1
  have hR := cst.toIdeal_assign_val i (hS h2)
  exact ⟨hL.1.trans hR.1.symm, hL.2.trans hR.2.symm⟩

def CompiledRetryTreeState.merge {n m₀ : ℕ} (cst₁ cst₂ : CompiledRetryTreeState n m₀) :
    CompiledRetryTreeState n m₀ where
  active := cst₁.active ∪ cst₂.active
  groups := cst₁.groups ++ cst₂.groups
  hgrp_pos := fun g => by
    by_cases hg : g.val < cst₁.groups.length
    · have hget : (cst₁.groups ++ cst₂.groups).get g = cst₁.groups.get ⟨g.val, hg⟩ :=
        List.getElem_append_left hg
      rw [hget]; exact cst₁.hgrp_pos ⟨g.val, hg⟩
    · have hg2 : g.val - cst₁.groups.length < cst₂.groups.length := by
        have hlen : (cst₁.groups ++ cst₂.groups).length = cst₁.groups.length + cst₂.groups.length := List.length_append
        have hlt := g.isLt; omega
      have hget : (cst₁.groups ++ cst₂.groups).get g = cst₂.groups.get ⟨g.val - cst₁.groups.length, hg2⟩ := by
        simp [List.getElem_append_right (Nat.le_of_not_lt hg)]
      rw [hget]; exact cst₂.hgrp_pos ⟨g.val - cst₁.groups.length, hg2⟩
  assign := fun i hi =>
    if h1 : i ∈ cst₁.active then
      let a₁ := cst₁.assign i h1
      ⟨⟨a₁.1.val, by rw [List.length_append]; omega⟩, by
        have hget : (cst₁.groups ++ cst₂.groups).get ⟨a₁.1.val, by rw [List.length_append]; omega⟩ =
            cst₁.groups.get a₁.1 := List.getElem_append_left a₁.1.isLt
        exact hget ▸ a₁.2⟩
    else
      have h2 : i ∈ cst₂.active := (Finset.mem_union.mp hi).resolve_left h1
      let a₂ := cst₂.assign i h2
      ⟨⟨cst₁.groups.length + a₂.1.val, by rw [List.length_append]; omega⟩, by
        have hget : (cst₁.groups ++ cst₂.groups).get ⟨cst₁.groups.length + a₂.1.val, by rw [List.length_append]; omega⟩ =
            cst₂.groups.get a₂.1 := by simp [List.getElem_append_right]
        exact hget ▸ a₂.2⟩
  zPrev := fun i => if i ∈ cst₁.active then cst₁.zPrev i else cst₂.zPrev i

lemma CompiledRetryTreeState.toIdeal_merge {n m₀ : ℕ} (cst₁ cst₂ : CompiledRetryTreeState n m₀) :
    (cst₁.merge cst₂).toIdeal = cst₁.toIdeal.merge cst₂.toIdeal := by
  have hcast : ∀ {α : Type} {f : α → ℕ} {x y : α} (h : x = y) (v : Fin (f y)),
      (h ▸ v).val = v.val := fun h v => by cases h; rfl
  refine RetryTreeState.ext_eq rfl (List.map_append) (fun i h1 h2 => ?_) rfl
  have hL := (cst₁.merge cst₂).toIdeal_assign_val i h1
  by_cases hi1 : i ∈ cst₁.active
  · have hR_g : ((cst₁.toIdeal.merge cst₂.toIdeal).assign i h2).1.val = (cst₁.toIdeal.assign i hi1).1.val := by
      dsimp only [RetryTreeState.merge]; rw [dite_eq_left (show i ∈ cst₁.toIdeal.active from hi1)]
    have hR_p := RetryTreeState.merge_assign_left_val cst₁.toIdeal cst₂.toIdeal i hi1 h2
    have h1v := cst₁.toIdeal_assign_val i hi1
    have hL_g : ((cst₁.merge cst₂).assign i h1).1.val = (cst₁.assign i hi1).1.val := by
      dsimp only [CompiledRetryTreeState.merge]; rw [dite_eq_left hi1]
    have hL_p : ((cst₁.merge cst₂).assign i h1).2.val = (cst₁.assign i hi1).2.val := by
      dsimp only [CompiledRetryTreeState.merge]; rw [dite_eq_left hi1]
      exact hcast (f := Sigma.fst) (List.getElem_append_left (cst₁.assign i hi1).1.isLt) (cst₁.assign i hi1).2
    exact ⟨by omega, by omega⟩
  · have hi2 : i ∈ cst₂.active := (Finset.mem_union.mp h1).resolve_left hi1
    have hR_g : ((cst₁.toIdeal.merge cst₂.toIdeal).assign i h2).1.val =
        cst₁.toIdeal.groups.length + (cst₂.toIdeal.assign i hi2).1.val := by
      dsimp only [RetryTreeState.merge]; rw [dite_eq_right (show i ∉ cst₁.toIdeal.active from hi1)]
    have hR_p := RetryTreeState.merge_assign_right_val cst₁.toIdeal cst₂.toIdeal i hi1 hi2 h2
    have h2v := cst₂.toIdeal_assign_val i hi2
    have hL_g : ((cst₁.merge cst₂).assign i h1).1.val = cst₁.groups.length + (cst₂.assign i hi2).1.val := by
      dsimp only [CompiledRetryTreeState.merge]; rw [dite_eq_right hi1]
    have hL_p : ((cst₁.merge cst₂).assign i h1).2.val = (cst₂.assign i hi2).2.val := by
      dsimp only [CompiledRetryTreeState.merge]; rw [dite_eq_right hi1]
      exact hcast (f := Sigma.fst)
        (show (cst₁.groups ++ cst₂.groups).get ⟨cst₁.groups.length + (cst₂.assign i hi2).1.val, by rw [List.length_append]; omega⟩ =
          cst₂.groups.get (cst₂.assign i hi2).1 by simp [List.getElem_append_right])
        (cst₂.assign i hi2).2
    have hlen : cst₁.toIdeal.groups.length = cst₁.groups.length := List.length_map _
    exact ⟨by omega, by omega⟩

structure CompiledRetryTreeOut (n m₀ : ℕ) where
  passedState : CompiledRetryTreeState n m₀
  missed : Finset (Fin m₀)
  voteSign : Fin m₀ → Option Bool

def CompiledRetryTreeOut.toIdeal {n m₀ : ℕ} (o : CompiledRetryTreeOut n m₀) : RetryTreeOut n m₀ where
  passedState := o.passedState.toIdeal
  missed := o.missed
  voteSign := o.voteSign

def compiledColdStartCircuit {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n)
    (H : ℕ) (a : ℝ) (hH : 1 ≤ H) (hm₀ : 1 ≤ m₀) (ha : 0 < a) (k : ℕ) (hk : 1 ≤ k) :
    CompiledPauliSavedCircuit n m₀ :=
  let t₀ := pauliStartStrength H m₀ a
  have ht₀ : 0 < t₀ := (pauliStartStrength_spec hH hm₀ ha).1
  let L₀ := pauliSlotCount m₀ k t₀
  { P_pos := P_pos
    u := t₀
    hu := ht₀
    k := k
    hk := hk
    L := L₀
    hL := (pauliSlotCount_spec hk t₀).1
    nMix := 1
    hnMix := zero_lt_one
    weights := ProbDistribution.constant (0 : Fin 1)
    fieldCoeffs := fun _ _ => 0 }

lemma compiledColdStartCircuit_toIdeal {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n)
    (H : ℕ) (a : ℝ) (hH : 1 ≤ H) (hm₀ : 1 ≤ m₀) (ha : 0 < a) (k : ℕ) (hk : 1 ≤ k) :
    (compiledColdStartCircuit P_pos H a hH hm₀ ha k hk).toIdeal =
      coldStartCircuit P_pos H a hH hm₀ ha k hk := by
  dsimp only [CompiledPauliSavedCircuit.toIdeal, compiledColdStartCircuit, coldStartCircuit]
  congr 1; funext _; simp

def CompiledRetryTreeState.toBundle {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n)
    (cst : CompiledRetryTreeState n m₀) (t : ℝ) (ht : 0 < t) (k : ℕ) (hk : 1 ≤ k)
    (hu : ∀ g : Fin cst.groups.length, (cst.groups.get g).2.u = t)
    (hk_eq : ∀ g : Fin cst.groups.length, (cst.groups.get g).2.k = k)
    (hP : ∀ i (hi : i ∈ cst.active), (cst.groups.get (cst.assign i hi).1).2.P_pos (cst.assign i hi).2 = P_pos i)
    (hinj : ∀ i₁ (h₁ : i₁ ∈ cst.active) i₂ (h₂ : i₂ ∈ cst.active)
      (hg : (cst.assign i₁ h₁).1 = (cst.assign i₂ h₂).1),
      hg ▸ (cst.assign i₁ h₁).2 = (cst.assign i₂ h₂).2 → i₁ = i₂) :
    CompiledSavedGroupBundle n cst.active.card cst.groups.length :=
  let eA := cst.active.pauliActiveOrder
  { P_pos := fun q => P_pos (eA.symm q).1
    t := t
    ht := ht
    k := k
    hk := hk
    mGrp := fun g => (cst.groups.get g).1
    hmGrp := cst.hgrp_pos
    circ := fun g => (cst.groups.get g).2
    hcirc_u := hu
    hcirc_k := hk_eq
    grp := fun q => (cst.assign (eA.symm q).1 (eA.symm q).2).1
    posInGrp := fun q => (cst.assign (eA.symm q).1 (eA.symm q).2).2
    hpos_P := fun q => hP (eA.symm q).1 (eA.symm q).2
    hpos_inj := fun {q₁ q₂} hg hpos => by
      have hi := hinj (eA.symm q₁).1 (eA.symm q₁).2 (eA.symm q₂).1 (eA.symm q₂).2 hg hpos
      exact eA.symm.injective (Subtype.ext hi) }

lemma CompiledRetryTreeState.toBundle_toIdeal {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n)
    (cst : CompiledRetryTreeState n m₀) (t : ℝ) (ht : 0 < t) (k : ℕ) (hk : 1 ≤ k)
    (hu : ∀ g : Fin cst.groups.length, (cst.groups.get g).2.u = t)
    (hk_eq : ∀ g : Fin cst.groups.length, (cst.groups.get g).2.k = k)
    (hP : ∀ i (hi : i ∈ cst.active), (cst.groups.get (cst.assign i hi).1).2.P_pos (cst.assign i hi).2 = P_pos i)
    (hinj : ∀ i₁ (h₁ : i₁ ∈ cst.active) i₂ (h₂ : i₂ ∈ cst.active)
      (hg : (cst.assign i₁ h₁).1 = (cst.assign i₂ h₂).1),
      hg ▸ (cst.assign i₁ h₁).2 = (cst.assign i₂ h₂).2 → i₁ = i₂)
    (hu' : ∀ g : Fin cst.toIdeal.groups.length, (cst.toIdeal.groups.get g).2.u = t)
    (hk_eq' : ∀ g : Fin cst.toIdeal.groups.length, (cst.toIdeal.groups.get g).2.k = k)
    (hP' : ∀ i (hi : i ∈ cst.toIdeal.active), (cst.toIdeal.groups.get (cst.toIdeal.assign i hi).1).2.P_pos (cst.toIdeal.assign i hi).2 = P_pos i)
    (hinj' : ∀ i₁ (h₁ : i₁ ∈ cst.toIdeal.active) i₂ (h₂ : i₂ ∈ cst.toIdeal.active)
      (hg : (cst.toIdeal.assign i₁ h₁).1 = (cst.toIdeal.assign i₂ h₂).1),
      hg ▸ (cst.toIdeal.assign i₁ h₁).2 = (cst.toIdeal.assign i₂ h₂).2 → i₁ = i₂) :
    HEq (cst.toBundle P_pos t ht k hk hu hk_eq hP hinj).toIdeal
      (cst.toIdeal.toBundle P_pos t ht k hk hu' hk_eq' hP' hinj') := by
  have hlen : cst.groups.length = cst.toIdeal.groups.length := (List.length_map _).symm
  -- Generalize `cst.toIdeal.groups.length` via `hlen`
  have haux : ∀ (G' : ℕ) (hG : cst.groups.length = G')
      (bun₁ : SavedGroupBundle n cst.active.card cst.groups.length)
      (bun₂ : SavedGroupBundle n cst.active.card G'),
      bun₁.P_pos = bun₂.P_pos → bun₁.t = bun₂.t → bun₁.k = bun₂.k →
      (∀ g : Fin cst.groups.length, bun₁.mGrp g = bun₂.mGrp (hG ▸ g)) →
      (∀ g : Fin cst.groups.length, HEq (bun₁.circ g) (bun₂.circ (hG ▸ g))) →
      (∀ q, (bun₁.grp q).val = (bun₂.grp q).val) →
      (∀ q, (bun₁.posInGrp q).val = (bun₂.posInGrp q).val) →
      HEq bun₁ bun₂ := by
    intro G' hG bun₁ bun₂ hPp ht' hk' hmG hc hgr hpo
    subst hG
    cases bun₁ with | mk P₁ t₁ ht₁ k₁ hk₁ mG₁ c₁ hu₁ hk₁' gr₁ po₁ hp₁ hi₁ =>
    cases bun₂ with | mk P₂ t₂ ht₂ k₂ hk₂ mG₂ c₂ hu₂ hk₂' gr₂ po₂ hp₂ hi₂ =>
    dsimp only at hPp ht' hk' hmG hc hgr hpo
    subst hPp; subst ht'; subst hk'
    have hmG_eq : mG₁ = mG₂ := funext hmG
    subst hmG_eq
    have hc_eq : c₁ = c₂ := funext fun g => eq_of_heq (hc g)
    subst hc_eq
    have hgr_eq : gr₁ = gr₂ := funext fun q => Fin.ext (hgr q)
    subst hgr_eq
    have hpo_eq : po₁ = po₂ := funext fun q => Fin.ext (hpo q)
    subst hpo_eq
    rfl
  have hcast_val : ∀ g : Fin cst.groups.length, (hlen ▸ g).val = g.val := fun g => by
    have : ∀ {a b : ℕ} (h : a = b) (v : Fin a), (h ▸ v).val = v.val := fun h _ => by cases h; rfl
    exact this hlen g
  have hsig : ∀ g : Fin cst.groups.length,
      cst.toIdeal.groups.get (hlen ▸ g) = ⟨(cst.groups.get g).1, ((cst.groups.get g).2).toIdeal⟩ := fun g => by
    have hget_eq : ∀ (a b : ℕ) (ha : a < cst.groups.length) (hb : b < cst.groups.length),
        a = b → cst.groups[a]'ha = cst.groups[b]'hb := fun _ _ _ _ h => by subst h; rfl
    change (cst.groups.map fun p => (⟨p.1, p.2.toIdeal⟩ : Σ m, PauliSavedCircuit n m))[(hlen ▸ g).val]'(by
      rw [List.length_map, hcast_val g]; exact g.isLt) = _
    rw [List.getElem_map]
    exact congrArg (fun p : Σ m, CompiledPauliSavedCircuit n m => (⟨p.1, p.2.toIdeal⟩ : Σ m, PauliSavedCircuit n m))
      (hget_eq _ _ _ g.isLt (hcast_val g))
  refine haux cst.toIdeal.groups.length hlen _ _ rfl rfl rfl (fun g => ?_) (fun g => ?_) (fun q => rfl) (fun q => ?_)
  · change (cst.groups.get g).1 = (cst.toIdeal.groups.get (hlen ▸ g)).1
    rw [hsig g]
  · change HEq ((cst.groups.get g).2).toIdeal (cst.toIdeal.groups.get (hlen ▸ g)).2
    rw [hsig g]
  · exact ((cst.toIdeal_assign_val _ _).2).symm

/-- Compiled quarter step mirroring `retryTreeQuarter`. -/
noncomputable def compiledRetryTreeQuarter {n m₀ : ℕ}
    (sub : ℕ → Bool → ℕ → CompiledRetryTreeState n m₀ → AdaptiveBatchProtocol (QubitVec n) (CompiledRetryTreeOut n m₀) 2)
    (qIdx : ℕ) (qFin : Bool) (qE : ℕ) (curSt : CompiledRetryTreeState n m₀) :
    AdaptiveBatchProtocol (QubitVec n) (CompiledRetryTreeOut n m₀) 2 :=
  if curSt.active.Nonempty then
    protoBind (sub qIdx qFin qE curSt) fun o₁ =>
      let missSt : CompiledRetryTreeState n m₀ :=
        if hsub : o₁.missed ⊆ curSt.active then curSt.restrict o₁.missed hsub
        else { active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g, assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrev := curSt.zPrev }
      protoMap (fun o₂ =>
        { passedState := o₁.passedState.merge o₂.passedState
          missed := o₂.missed
          voteSign := fun i => match o₁.voteSign i with | some v => some v | none => o₂.voteSign i })
        (sub qIdx qFin qE missSt)
  else
    .halt { passedState := { active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g, assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrev := curSt.zPrev }
            missed := ∅, voteSign := fun _ => none }

/-- Compiled 4-quarter recursive retry-tree sub-protocol mirroring `retryTreeSubProto`! -/
noncomputable def compiledRetryTreeSubProto (sk : SolovayKitaevSpec) {n m₀ : ℕ}
    (P_pos : Fin m₀ → PauliString n) (R : ℕ) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (hm₀ : 1 ≤ m₀) (k : ℕ) (hk : 1 ≤ k) (p_pos : Fin m₀ → ℝ)
    {α_slot α_pulse : ℝ} (hαs : 0 < α_slot) (hαp : 0 < α_pulse) (p_bits : ℕ) :
    (r idx : ℕ) → (isFinal : Bool) → (E_end : ℕ) → CompiledRetryTreeState n m₀ →
      AdaptiveBatchProtocol (QubitVec n) (CompiledRetryTreeOut n m₀) 2
  | 0, idx, isFinal, E_end, cst =>
      let ν := 2 ^ R
      let H := ν ^ 2
      have hH1 : 1 ≤ H := Nat.one_le_pow 2 ν (Nat.one_le_pow R 2 (by norm_num))
      let t_cur := pauliScheduleStrength H m₀ a idx
      let t_next := pauliScheduleStrength H m₀ a (idx + 1)
      have ht_cur_pos : 0 < t_cur := by
        unfold t_cur pauliScheduleStrength; split_ifs
        · exact mul_pos (by positivity) (pauliStartStrength_spec hH1 hm₀ ha_pos).1
        · exact mul_pos pauliC1_pos ha_pos
      have ht_next_pos : 0 < t_next := by
        unfold t_next pauliScheduleStrength; split_ifs
        · exact mul_pos (by positivity) (pauliStartStrength_spec hH1 hm₀ ha_pos).1
        · exact mul_pos pauliC1_pos ha_pos
      if hne : cst.active.Nonempty then
        if hwf : (∀ g : Fin cst.groups.length, (cst.groups.get g).2.u = t_cur) ∧
            (∀ g : Fin cst.groups.length, (cst.groups.get g).2.k = k) ∧
            (∀ i (hi : i ∈ cst.active), (cst.groups.get (cst.assign i hi).1).2.P_pos (cst.assign i hi).2 = P_pos i) ∧
            (∀ i₁ (h₁ : i₁ ∈ cst.active) i₂ (h₂ : i₂ ∈ cst.active)
              (hg : (cst.assign i₁ h₁).1 = (cst.assign i₂ h₂).1),
              hg ▸ (cst.assign i₁ h₁).2 = (cst.assign i₂ h₂).2 → i₁ = i₂) then
          have hm_act : 1 ≤ cst.active.card := Finset.Nonempty.card_pos hne
          let eA := cst.active.pauliActiveOrder
          let cbun := cst.toBundle P_pos t_cur ht_cur_pos k hk hwf.1 hwf.2.1 hwf.2.2.1 hwf.2.2.2
          let p_act : Fin cst.active.card → ℝ := fun q => p_pos (eA.symm q).1
          let z_act : Fin cst.active.card → ℝ := fun q => cst.zPrev (eA.symm q).1
          protoBind (compiledOneTransitionProto sk hm_act a t_next ht_next_pos E_end ha_pos ha_le ha_pow
              cbun p_act z_act hαs hαp p_bits) fun out =>
            let passedSet : Finset (Fin m₀) :=
              cst.active.filter fun i => if hi : i ∈ cst.active then out.passed (eA ⟨i, hi⟩) = true else false
            let missedSet : Finset (Fin m₀) := cst.active \ passedSet
            let nextSt : CompiledRetryTreeState n m₀ :=
              { active := passedSet
                groups := [⟨cst.active.card, out.outCircuit⟩]
                hgrp_pos := fun g => by fin_cases g; exact hm_act
                assign := fun i hi => ⟨⟨0, by simp⟩, eA ⟨i, (Finset.mem_filter.mp hi).1⟩⟩
                zPrev := fun i => if hi : i ∈ cst.active then out.zNew (eA ⟨i, hi⟩) else cst.zPrev i }
            if isFinal then
              let V_ν := pauliV a ν
              protoMap (fun reads : Fin V_ν → (Fin out.outCircuit.L → SlotOutcome cst.active.card out.outCircuit.k) =>
                let voteFn : Fin m₀ → Option Bool := fun i =>
                  if hi : i ∈ passedSet then
                    let q := eA ⟨i, (Finset.mem_filter.mp hi).1⟩
                    let rawSum : ℝ := ∑ s' : Fin V_ν, hashedYOut out.outCircuit.L (reads s') q
                    some (decide (0 ≤ out.zNew q * rawSum))
                  else none
                { passedState := nextSt, missed := missedSet, voteSign := voteFn })
                (protoRepeat V_ν (out.outCircuit.compiledReadoutProto sk hm_act hαs p_bits))
            else
              .halt { passedState := nextSt, missed := missedSet, voteSign := fun _ => none }
        else
          .halt { passedState := { active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g, assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrev := cst.zPrev }
                  missed := cst.active, voteSign := fun _ => none }
      else
        .halt { passedState := { active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g, assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrev := cst.zPrev }
                missed := ∅, voteSign := fun _ => none }
  | r + 1, idx, isFinal, E_end, cst =>
      let qLen := 4 ^ r
      let kScale := 2 ^ (r + 1)
      let Q := compiledRetryTreeQuarter (compiledRetryTreeSubProto sk P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos hαs hαp p_bits r)
      protoBind (Q idx false kScale cst) fun o0 =>
      protoBind (Q (idx + qLen) false kScale o0.passedState) fun o1 =>
      protoBind (Q (idx + 2 * qLen) false kScale o1.passedState) fun o2 =>
      protoMap (fun o3 =>
        { passedState := o3.passedState
          missed := o0.missed ∪ o1.missed ∪ o2.missed ∪ o3.missed
          voteSign := o3.voteSign })
        (Q (idx + 3 * qLen) isFinal E_end o2.passedState)

private lemma compiledRetryTreeQuarter_pos {n m₀ : ℕ}
    (sub : ℕ → Bool → ℕ → CompiledRetryTreeState n m₀ → AdaptiveBatchProtocol (QubitVec n) (CompiledRetryTreeOut n m₀) 2)
    (qIdx : ℕ) (qFin : Bool) (qE : ℕ) (curSt : CompiledRetryTreeState n m₀) (hne : curSt.active.Nonempty) :
    compiledRetryTreeQuarter sub qIdx qFin qE curSt =
      protoBind (sub qIdx qFin qE curSt) fun o₁ =>
        let missSt : CompiledRetryTreeState n m₀ :=
          if hsub : o₁.missed ⊆ curSt.active then curSt.restrict o₁.missed hsub
          else { active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g, assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrev := curSt.zPrev }
        protoMap (fun o₂ =>
          { passedState := o₁.passedState.merge o₂.passedState
            missed := o₂.missed
            voteSign := fun i => match o₁.voteSign i with | some v => some v | none => o₂.voteSign i })
          (sub qIdx qFin qE missSt) := by
  unfold compiledRetryTreeQuarter; exact ite_eq_left hne

private lemma compiledRetryTreeQuarter_neg {n m₀ : ℕ}
    (sub : ℕ → Bool → ℕ → CompiledRetryTreeState n m₀ → AdaptiveBatchProtocol (QubitVec n) (CompiledRetryTreeOut n m₀) 2)
    (qIdx : ℕ) (qFin : Bool) (qE : ℕ) (curSt : CompiledRetryTreeState n m₀) (hne : ¬ curSt.active.Nonempty) :
    compiledRetryTreeQuarter sub qIdx qFin qE curSt =
      .halt { passedState := { active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g, assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrev := curSt.zPrev }
              missed := ∅, voteSign := fun _ => none } := by
  unfold compiledRetryTreeQuarter; exact ite_eq_right hne

private lemma compiledRetryTreeSubProto_zero_pos_false (sk : SolovayKitaevSpec) {n m₀ : ℕ}
    (P_pos : Fin m₀ → PauliString n) (R : ℕ) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (hm₀ : 1 ≤ m₀) (k : ℕ) (hk : 1 ≤ k) (p_pos : Fin m₀ → ℝ)
    {α_slot α_pulse : ℝ} (hαs : 0 < α_slot) (hαp : 0 < α_pulse) (p_bits : ℕ)
    (idx E_end : ℕ) (cst : CompiledRetryTreeState n m₀)
    (hne : cst.active.Nonempty)
    (hwf : (∀ g : Fin cst.groups.length, (cst.groups.get g).2.u = pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a idx) ∧
      (∀ g : Fin cst.groups.length, (cst.groups.get g).2.k = k) ∧
      (∀ i (hi : i ∈ cst.active), (cst.groups.get (cst.assign i hi).1).2.P_pos (cst.assign i hi).2 = P_pos i) ∧
      (∀ i₁ (h₁ : i₁ ∈ cst.active) i₂ (h₂ : i₂ ∈ cst.active)
        (hg : (cst.assign i₁ h₁).1 = (cst.assign i₂ h₂).1),
        hg ▸ (cst.assign i₁ h₁).2 = (cst.assign i₂ h₂).2 → i₁ = i₂))
    (ht_cur_pos : 0 < pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a idx)
    (ht_nxt_pos : 0 < pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a (idx + 1)) :
    let eA := cst.active.pauliActiveOrder
    let hm_act : 1 ≤ cst.active.card := Finset.Nonempty.card_pos hne
    let cbun := cst.toBundle P_pos (pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a idx) ht_cur_pos k hk hwf.1 hwf.2.1 hwf.2.2.1 hwf.2.2.2
    compiledRetryTreeSubProto sk P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos hαs hαp p_bits 0 idx false E_end cst =
      protoBind (compiledOneTransitionProto sk hm_act a (pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a (idx + 1)) ht_nxt_pos E_end
          ha_pos ha_le ha_pow cbun (fun q => p_pos (eA.symm q).1) (fun q => cst.zPrev (eA.symm q).1) hαs hαp p_bits) fun out =>
        let passedSet : Finset (Fin m₀) := cst.active.filter fun i => if hi : i ∈ cst.active then out.passed (eA ⟨i, hi⟩) = true else false
        .halt
          { passedState :=
              { active := passedSet
                groups := [⟨cst.active.card, out.outCircuit⟩]
                hgrp_pos := fun g => by fin_cases g; exact hm_act
                assign := fun i hi => ⟨⟨0, by simp⟩, eA ⟨i, (Finset.mem_filter.mp hi).1⟩⟩
                zPrev := fun i => if hi : i ∈ cst.active then out.zNew (eA ⟨i, hi⟩) else cst.zPrev i }
            missed := cst.active \ passedSet
            voteSign := fun _ => none } := by
  dsimp only [compiledRetryTreeSubProto]; rw [dite_eq_left hne, dite_eq_left hwf]; simp

private lemma compiledRetryTreeSubProto_zero_pos_true (sk : SolovayKitaevSpec) {n m₀ : ℕ}
    (P_pos : Fin m₀ → PauliString n) (R : ℕ) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (hm₀ : 1 ≤ m₀) (k : ℕ) (hk : 1 ≤ k) (p_pos : Fin m₀ → ℝ)
    {α_slot α_pulse : ℝ} (hαs : 0 < α_slot) (hαp : 0 < α_pulse) (p_bits : ℕ)
    (idx E_end : ℕ) (cst : CompiledRetryTreeState n m₀)
    (hne : cst.active.Nonempty)
    (hwf : (∀ g : Fin cst.groups.length, (cst.groups.get g).2.u = pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a idx) ∧
      (∀ g : Fin cst.groups.length, (cst.groups.get g).2.k = k) ∧
      (∀ i (hi : i ∈ cst.active), (cst.groups.get (cst.assign i hi).1).2.P_pos (cst.assign i hi).2 = P_pos i) ∧
      (∀ i₁ (h₁ : i₁ ∈ cst.active) i₂ (h₂ : i₂ ∈ cst.active)
        (hg : (cst.assign i₁ h₁).1 = (cst.assign i₂ h₂).1),
        hg ▸ (cst.assign i₁ h₁).2 = (cst.assign i₂ h₂).2 → i₁ = i₂))
    (ht_cur_pos : 0 < pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a idx)
    (ht_nxt_pos : 0 < pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a (idx + 1)) :
    let ν := 2 ^ R
    let eA := cst.active.pauliActiveOrder
    let hm_act : 1 ≤ cst.active.card := Finset.Nonempty.card_pos hne
    let cbun := cst.toBundle P_pos (pauliScheduleStrength (ν ^ 2) m₀ a idx) ht_cur_pos k hk hwf.1 hwf.2.1 hwf.2.2.1 hwf.2.2.2
    compiledRetryTreeSubProto sk P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos hαs hαp p_bits 0 idx true E_end cst =
      protoBind (compiledOneTransitionProto sk hm_act a (pauliScheduleStrength (ν ^ 2) m₀ a (idx + 1)) ht_nxt_pos E_end
          ha_pos ha_le ha_pow cbun (fun q => p_pos (eA.symm q).1) (fun q => cst.zPrev (eA.symm q).1) hαs hαp p_bits) fun out =>
        let passedSet : Finset (Fin m₀) := cst.active.filter fun i => if hi : i ∈ cst.active then out.passed (eA ⟨i, hi⟩) = true else false
        protoMap (fun reads : Fin (pauliV a ν) → (Fin out.outCircuit.L → SlotOutcome cst.active.card out.outCircuit.k) =>
          { passedState :=
              { active := passedSet
                groups := [⟨cst.active.card, out.outCircuit⟩]
                hgrp_pos := fun g => by fin_cases g; exact hm_act
                assign := fun i hi => ⟨⟨0, by simp⟩, eA ⟨i, (Finset.mem_filter.mp hi).1⟩⟩
                zPrev := fun i => if hi : i ∈ cst.active then out.zNew (eA ⟨i, hi⟩) else cst.zPrev i }
            missed := cst.active \ passedSet
            voteSign := fun i => if hi : i ∈ passedSet then
              some (decide (0 ≤ out.zNew (eA ⟨i, (Finset.mem_filter.mp hi).1⟩) *
                ∑ s' : Fin (pauliV a ν), hashedYOut out.outCircuit.L (reads s') (eA ⟨i, (Finset.mem_filter.mp hi).1⟩)))
              else none })
          (protoRepeat (pauliV a ν) (out.outCircuit.compiledReadoutProto sk hm_act hαs p_bits)) := by
  dsimp only [compiledRetryTreeSubProto]; rw [dite_eq_left hne, dite_eq_left hwf]; simp

private lemma compiledRetryTreeSubProto_zero_neg_wf (sk : SolovayKitaevSpec) {n m₀ : ℕ}
    (P_pos : Fin m₀ → PauliString n) (R : ℕ) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (hm₀ : 1 ≤ m₀) (k : ℕ) (hk : 1 ≤ k) (p_pos : Fin m₀ → ℝ)
    {α_slot α_pulse : ℝ} (hαs : 0 < α_slot) (hαp : 0 < α_pulse) (p_bits : ℕ)
    (idx : ℕ) (isFinal : Bool) (E_end : ℕ) (cst : CompiledRetryTreeState n m₀)
    (hne : cst.active.Nonempty)
    (hwf : ¬ ((∀ g : Fin cst.groups.length, (cst.groups.get g).2.u = pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a idx) ∧
      (∀ g : Fin cst.groups.length, (cst.groups.get g).2.k = k) ∧
      (∀ i (hi : i ∈ cst.active), (cst.groups.get (cst.assign i hi).1).2.P_pos (cst.assign i hi).2 = P_pos i) ∧
      (∀ i₁ (h₁ : i₁ ∈ cst.active) i₂ (h₂ : i₂ ∈ cst.active)
        (hg : (cst.assign i₁ h₁).1 = (cst.assign i₂ h₂).1),
        hg ▸ (cst.assign i₁ h₁).2 = (cst.assign i₂ h₂).2 → i₁ = i₂))) :
    compiledRetryTreeSubProto sk P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos hαs hαp p_bits 0 idx isFinal E_end cst =
      .halt { passedState := { active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g, assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrev := cst.zPrev }
              missed := cst.active, voteSign := fun _ => none } := by
  dsimp only [compiledRetryTreeSubProto]; rw [dite_eq_left hne, dite_eq_right hwf]

private lemma compiledRetryTreeSubProto_zero_neg_ne (sk : SolovayKitaevSpec) {n m₀ : ℕ}
    (P_pos : Fin m₀ → PauliString n) (R : ℕ) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (hm₀ : 1 ≤ m₀) (k : ℕ) (hk : 1 ≤ k) (p_pos : Fin m₀ → ℝ)
    {α_slot α_pulse : ℝ} (hαs : 0 < α_slot) (hαp : 0 < α_pulse) (p_bits : ℕ)
    (idx : ℕ) (isFinal : Bool) (E_end : ℕ) (cst : CompiledRetryTreeState n m₀)
    (hne : ¬ cst.active.Nonempty) :
    compiledRetryTreeSubProto sk P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos hαs hαp p_bits 0 idx isFinal E_end cst =
      .halt { passedState := { active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g, assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrev := cst.zPrev }
              missed := ∅, voteSign := fun _ => none } := by
  dsimp only [compiledRetryTreeSubProto]; rw [dite_eq_right hne]

/-- Compiled single round protocol mirroring `pauliRoundProto`! -/
noncomputable def compiledPauliRoundProto (sk : SolovayKitaevSpec) {n m₀ : ℕ}
    (P_pos : Fin m₀ → PauliString n) (R : ℕ) (_hR : 2 ≤ R) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (hm₀ : 1 ≤ m₀) (k : ℕ) (hk : 1 ≤ k) (p_pos : Fin m₀ → ℝ)
    {α_slot α_pulse : ℝ} (hαs : 0 < α_slot) (hαp : 0 < α_pulse) (p_bits : ℕ) :
    AdaptiveBatchProtocol (QubitVec n) (CompiledRetryTreeOut n m₀) 2 :=
  let ν := 2 ^ R
  let H := ν ^ 2
  have hH1 : 1 ≤ H := Nat.one_le_pow 2 ν (Nat.one_le_pow R 2 (by norm_num))
  let C₀ := compiledColdStartCircuit P_pos H a hH1 hm₀ ha_pos k hk
  let V_ν := pauliV a ν
  protoBind (protoRepeat V_ν (C₀.compiledBellCompareProto sk hm₀ hαp p_bits)) fun bellOuts =>
    let z₀ : Fin m₀ → ℝ := fun i =>
      (V_ν : ℝ)⁻¹ * ∑ s' : Fin V_ν, bellPauliSign (P_pos i) (bellOuts s') / 4
    let passed₀ : Finset (Fin m₀) := Finset.univ.filter fun i => p_pos i / 2 ≤ |z₀ i|
    let missed₀ : Finset (Fin m₀) := Finset.univ \ passed₀
    let initSt : CompiledRetryTreeState n m₀ :=
      { active := passed₀
        groups := [⟨m₀, C₀⟩]
        hgrp_pos := fun g => by fin_cases g; exact hm₀
        assign := fun i _ => ⟨⟨0, by simp⟩, i⟩
        zPrev := z₀ }
    protoMap (fun o => { o with missed := missed₀ ∪ o.missed })
      (compiledRetryTreeSubProto sk P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos hαs hαp p_bits R 0 true ν initSt)

/-- Compiled weighted-voting loop mirroring `pauliVotingLoopProto`! -/
noncomputable def compiledPauliVotingLoopProto (sk : SolovayKitaevSpec) {n L : ℕ}
    (labels : Fin L → PauliString n) (R : ℕ) (hR : 2 ≤ R) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (k : ℕ) (hk : 1 ≤ k) (p_pilot : Fin L → ℝ) (activeMask : Fin L → Bool)
    {α_slot α_pulse : ℝ} (hαs : 0 < α_slot) (hαp : 0 < α_pulse) (p_bits : ℕ) :
    (tLeft : ℕ) → (voteCounts : Fin (max 2 L) → ℕ) →
      AdaptiveBatchProtocol (QubitVec n) (Fin tLeft → Fin L → Option Bool) 2
  | 0, _ => .halt Fin.elim0
  | tLeft + 1, voteCounts =>
      let M₀ := max 2 L
      let ν := 2 ^ R
      let Q_inv2 : ℝ := (2 : ℝ) ^ (-(2 * (ν : ℤ)))
      let w : Fin M₀ → ℝ := fun i => Q_inv2 ^ (voteCounts i)
      let r_cnt : Fin M₀ → ℕ := fun i =>
        if hi : i.val < L then
          if activeMask ⟨i.val, hi⟩ = true then pauliPositionCount M₀ w i else 0
        else 0
      let m₀ := ∑ i : Fin M₀, r_cnt i
      if hm₀ : 1 ≤ m₀ then
        let ePos : (Σ i : Fin M₀, Fin (r_cnt i)) ≃ Fin m₀ :=
          Fintype.pauliRowsOfCardEq (by simp [m₀, Fintype.card_sigma, Fintype.card_fin])
        let P_pos : Fin m₀ → PauliString n := fun q =>
          let i := (ePos.symm q).1
          if hi : i.val < L then labels ⟨i.val, hi⟩ else pauliId n
        let p_pos : Fin m₀ → ℝ := fun q =>
          let i := (ePos.symm q).1
          if hi : i.val < L then p_pilot ⟨i.val, hi⟩ else 1
        protoBind (compiledPauliRoundProto sk P_pos R hR a ha_pos ha_le ha_pow hm₀ k hk p_pos hαs hαp p_bits) fun roundOut =>
          let roundVote : Fin L → Option Bool := fun l =>
            if hl : l.val < M₀ then
              let i : Fin M₀ := ⟨l.val, hl⟩
              if hr : 0 < r_cnt i then roundOut.voteSign (ePos ⟨i, ⟨0, hr⟩⟩)
              else none
            else none
          let nextCounts : Fin M₀ → ℕ := fun i =>
            voteCounts i +
              if (if hi : i.val < L then
                    if activeMask ⟨i.val, hi⟩ = true then (roundVote ⟨i.val, hi⟩).isSome else true
                  else true) then 1 else 0
          protoMap (fun rest => Fin.cons roundVote rest)
            (compiledPauliVotingLoopProto sk labels R hR a ha_pos ha_le ha_pow k hk p_pilot activeMask hαs hαp p_bits tLeft nextCounts)
      else
        .halt (fun _ _ => none)

private lemma protoBind_transcriptCopies_dep_le {d α β : Type} [Fintype d] [DecidableEq d] {B C₁ C₂ : ℕ}
    (P : AdaptiveBatchProtocol d α B) (f : α → AdaptiveBatchProtocol d β B)
    (h₁ : ∀ τ, AdaptiveBatchProtocol.transcriptCopies (P := P) τ ≤ C₁)
    (h₂ : ∀ (τ₁ : AdaptiveBatchProtocol.Transcript P)
        (τ₂ : AdaptiveBatchProtocol.Transcript (f (AdaptiveBatchProtocol.transcriptOut τ₁))),
        AdaptiveBatchProtocol.transcriptCopies τ₂ ≤ C₂)
    (τ : AdaptiveBatchProtocol.Transcript (protoBind P f)) :
    AdaptiveBatchProtocol.transcriptCopies τ ≤ C₁ + C₂ := by
  rw [protoBind_transcriptCopies]
  exact Nat.add_le_add (h₁ _) (h₂ _ _)

private lemma protoBindMap_transcriptOut_exists {d α β γ : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (P : AdaptiveBatchProtocol d α B)
    (Q : α → AdaptiveBatchProtocol d β B)
    (g : α → β → γ)
    (τ : AdaptiveBatchProtocol.Transcript (protoBind P fun a => protoMap (g a) (Q a))) :
    ∃ (τ₁ : AdaptiveBatchProtocol.Transcript P)
      (τ₂ : AdaptiveBatchProtocol.Transcript (Q (AdaptiveBatchProtocol.transcriptOut τ₁))),
      AdaptiveBatchProtocol.transcriptOut τ =
        g (AdaptiveBatchProtocol.transcriptOut τ₁) (AdaptiveBatchProtocol.transcriptOut τ₂) := by
  let f := fun a => protoMap (g a) (Q a)
  refine ⟨(protoBindTranscriptEquiv P f τ).1,
    (protoBindTranscriptEquiv (Q _) (fun b => .halt (g _ b)) (protoBindTranscriptEquiv P f τ).2).1, ?_⟩
  rw [protoBind_transcriptOut P f τ]
  exact protoMap_transcriptOut (g _) (Q _) (protoBindTranscriptEquiv P f τ).2

private lemma protoBind4_transcript_decomp {d α β γ δ ε : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (P0 : AdaptiveBatchProtocol d α B)
    (P1 : α → AdaptiveBatchProtocol d β B)
    (P2 : α → β → AdaptiveBatchProtocol d γ B)
    (P3 : α → β → γ → AdaptiveBatchProtocol d δ B)
    (g : α → β → γ → δ → ε)
    (τ : AdaptiveBatchProtocol.Transcript
      (protoBind P0 fun a => protoBind (P1 a) fun b => protoBind (P2 a b) fun c => protoMap (g a b c) (P3 a b c))) :
    ∃ (τ₀ : AdaptiveBatchProtocol.Transcript P0)
      (τ₁ : AdaptiveBatchProtocol.Transcript (P1 (AdaptiveBatchProtocol.transcriptOut τ₀)))
      (τ₂ : AdaptiveBatchProtocol.Transcript (P2 (AdaptiveBatchProtocol.transcriptOut τ₀) (AdaptiveBatchProtocol.transcriptOut τ₁)))
      (τ₃ : AdaptiveBatchProtocol.Transcript (P3 (AdaptiveBatchProtocol.transcriptOut τ₀) (AdaptiveBatchProtocol.transcriptOut τ₁) (AdaptiveBatchProtocol.transcriptOut τ₂))),
      AdaptiveBatchProtocol.transcriptCopies τ =
        AdaptiveBatchProtocol.transcriptCopies τ₀ + AdaptiveBatchProtocol.transcriptCopies τ₁ +
        AdaptiveBatchProtocol.transcriptCopies τ₂ + AdaptiveBatchProtocol.transcriptCopies τ₃ ∧
      AdaptiveBatchProtocol.transcriptOut τ =
        g (AdaptiveBatchProtocol.transcriptOut τ₀) (AdaptiveBatchProtocol.transcriptOut τ₁)
          (AdaptiveBatchProtocol.transcriptOut τ₂) (AdaptiveBatchProtocol.transcriptOut τ₃) := by
  let f2 := fun a b c => protoMap (g a b c) (P3 a b c)
  let f1 := fun a b => protoBind (P2 a b) (f2 a b)
  let f0 := fun a => protoBind (P1 a) (f1 a)
  obtain ⟨τ₀, r0, hc0, ho0⟩ : ∃ (τ₀ : AdaptiveBatchProtocol.Transcript P0)
      (r0 : AdaptiveBatchProtocol.Transcript (f0 (AdaptiveBatchProtocol.transcriptOut τ₀))),
      AdaptiveBatchProtocol.transcriptCopies τ = AdaptiveBatchProtocol.transcriptCopies τ₀ + AdaptiveBatchProtocol.transcriptCopies r0 ∧
      AdaptiveBatchProtocol.transcriptOut τ = AdaptiveBatchProtocol.transcriptOut r0 :=
    ⟨(protoBindTranscriptEquiv P0 f0 τ).1, (protoBindTranscriptEquiv P0 f0 τ).2,
     protoBind_transcriptCopies P0 f0 τ, protoBind_transcriptOut P0 f0 τ⟩
  obtain ⟨τ₁, r1, hc1, ho1⟩ : ∃ (τ₁ : AdaptiveBatchProtocol.Transcript (P1 (AdaptiveBatchProtocol.transcriptOut τ₀)))
      (r1 : AdaptiveBatchProtocol.Transcript (f1 (AdaptiveBatchProtocol.transcriptOut τ₀) (AdaptiveBatchProtocol.transcriptOut τ₁))),
      AdaptiveBatchProtocol.transcriptCopies r0 = AdaptiveBatchProtocol.transcriptCopies τ₁ + AdaptiveBatchProtocol.transcriptCopies r1 ∧
      AdaptiveBatchProtocol.transcriptOut r0 = AdaptiveBatchProtocol.transcriptOut r1 :=
    ⟨(protoBindTranscriptEquiv (P1 _) (f1 _) r0).1, (protoBindTranscriptEquiv (P1 _) (f1 _) r0).2,
     protoBind_transcriptCopies (P1 _) (f1 _) r0, protoBind_transcriptOut (P1 _) (f1 _) r0⟩
  obtain ⟨τ₂, r2, hc2, ho2⟩ : ∃ (τ₂ : AdaptiveBatchProtocol.Transcript (P2 (AdaptiveBatchProtocol.transcriptOut τ₀) (AdaptiveBatchProtocol.transcriptOut τ₁)))
      (r2 : AdaptiveBatchProtocol.Transcript (f2 (AdaptiveBatchProtocol.transcriptOut τ₀) (AdaptiveBatchProtocol.transcriptOut τ₁) (AdaptiveBatchProtocol.transcriptOut τ₂))),
      AdaptiveBatchProtocol.transcriptCopies r1 = AdaptiveBatchProtocol.transcriptCopies τ₂ + AdaptiveBatchProtocol.transcriptCopies r2 ∧
      AdaptiveBatchProtocol.transcriptOut r1 = AdaptiveBatchProtocol.transcriptOut r2 :=
    ⟨(protoBindTranscriptEquiv (P2 _ _) (f2 _ _) r1).1, (protoBindTranscriptEquiv (P2 _ _) (f2 _ _) r1).2,
     protoBind_transcriptCopies (P2 _ _) (f2 _ _) r1, protoBind_transcriptOut (P2 _ _) (f2 _ _) r1⟩
  refine ⟨τ₀, τ₁, τ₂, (protoBindTranscriptEquiv (P3 _ _ _) (fun d => .halt (g _ _ _ d)) r2).1, ?_, ?_⟩
  · have hc3 := protoMap_transcriptCopies (g _ _ _) (P3 _ _ _) r2
    omega
  · rw [ho0, ho1, ho2]; exact protoMap_transcriptOut (g _ _ _) (P3 _ _ _) r2

private lemma compiledRetryTree_fourQuarters_spec {n m₀ : ℕ}
    (Q : ℕ → Bool → ℕ → CompiledRetryTreeState n m₀ → AdaptiveBatchProtocol (QubitVec n) (CompiledRetryTreeOut n m₀) 2)
    (P : AdaptiveBatchProtocol (QubitVec n) (CompiledRetryTreeOut n m₀) 2)
    (idx r E_end : ℕ) (isFinal : Bool) (cst : CompiledRetryTreeState n m₀)
    (hP : P = protoBind (Q idx false (2 ^ (r + 1)) cst) fun o0 =>
      protoBind (Q (idx + 4 ^ r) false (2 ^ (r + 1)) o0.passedState) fun o1 =>
      protoBind (Q (idx + 2 * 4 ^ r) false (2 ^ (r + 1)) o1.passedState) fun o2 =>
      protoMap (fun o3 => CompiledRetryTreeOut.mk o3.passedState (o0.missed ∪ o1.missed ∪ o2.missed ∪ o3.missed) o3.voteSign)
        (Q (idx + 3 * 4 ^ r) isFinal E_end o2.passedState))
    (τ : AdaptiveBatchProtocol.Transcript P) :
    ∃ (τ₀ : AdaptiveBatchProtocol.Transcript (Q idx false (2 ^ (r + 1)) cst))
      (τ₁ : AdaptiveBatchProtocol.Transcript (Q (idx + 4 ^ r) false (2 ^ (r + 1)) (AdaptiveBatchProtocol.transcriptOut τ₀).passedState))
      (τ₂ : AdaptiveBatchProtocol.Transcript (Q (idx + 2 * 4 ^ r) false (2 ^ (r + 1)) (AdaptiveBatchProtocol.transcriptOut τ₁).passedState))
      (τ₃ : AdaptiveBatchProtocol.Transcript (Q (idx + 3 * 4 ^ r) isFinal E_end (AdaptiveBatchProtocol.transcriptOut τ₂).passedState)),
      AdaptiveBatchProtocol.transcriptCopies τ =
        AdaptiveBatchProtocol.transcriptCopies τ₀ + AdaptiveBatchProtocol.transcriptCopies τ₁ +
        AdaptiveBatchProtocol.transcriptCopies τ₂ + AdaptiveBatchProtocol.transcriptCopies τ₃ ∧
      AdaptiveBatchProtocol.transcriptOut τ =
        CompiledRetryTreeOut.mk (AdaptiveBatchProtocol.transcriptOut τ₃).passedState
          ((AdaptiveBatchProtocol.transcriptOut τ₀).missed ∪ (AdaptiveBatchProtocol.transcriptOut τ₁).missed ∪
           (AdaptiveBatchProtocol.transcriptOut τ₂).missed ∪ (AdaptiveBatchProtocol.transcriptOut τ₃).missed)
          (AdaptiveBatchProtocol.transcriptOut τ₃).voteSign := by
  subst hP
  exact protoBind4_transcript_decomp
    (Q idx false (2 ^ (r + 1)) cst)
    (fun o0 => Q (idx + 4 ^ r) false (2 ^ (r + 1)) o0.passedState)
    (fun _ o1 => Q (idx + 2 * 4 ^ r) false (2 ^ (r + 1)) o1.passedState)
    (fun _ _ o2 => Q (idx + 3 * 4 ^ r) isFinal E_end o2.passedState)
    (fun o0 o1 o2 o3 => CompiledRetryTreeOut.mk o3.passedState (o0.missed ∪ o1.missed ∪ o2.missed ∪ o3.missed) o3.voteSign)
    τ

private lemma compiledRetryTree_fourQuarters_active_sub {n m₀ : ℕ}
    (Q : ℕ → Bool → ℕ → CompiledRetryTreeState n m₀ → AdaptiveBatchProtocol (QubitVec n) (CompiledRetryTreeOut n m₀) 2)
    (P : AdaptiveBatchProtocol (QubitVec n) (CompiledRetryTreeOut n m₀) 2)
    (idx r E_end : ℕ) (isFinal : Bool) (cst : CompiledRetryTreeState n m₀)
    (hP : P = protoBind (Q idx false (2 ^ (r + 1)) cst) fun o0 =>
      protoBind (Q (idx + 4 ^ r) false (2 ^ (r + 1)) o0.passedState) fun o1 =>
      protoBind (Q (idx + 2 * 4 ^ r) false (2 ^ (r + 1)) o1.passedState) fun o2 =>
      protoMap (fun o3 => CompiledRetryTreeOut.mk o3.passedState (o0.missed ∪ o1.missed ∪ o2.missed ∪ o3.missed) o3.voteSign)
        (Q (idx + 3 * 4 ^ r) isFinal E_end o2.passedState))
    (hq : ∀ qIdx' qFin' qE' curSt' (τQ : AdaptiveBatchProtocol.Transcript (Q qIdx' qFin' qE' curSt')),
      (AdaptiveBatchProtocol.transcriptOut τQ).passedState.active ⊆ curSt'.active)
    (τ : AdaptiveBatchProtocol.Transcript P) :
    (AdaptiveBatchProtocol.transcriptOut τ).passedState.active ⊆ cst.active := by
  obtain ⟨t0, t1, t2, t3, _, ho⟩ := compiledRetryTree_fourQuarters_spec Q P idx r E_end isFinal cst hP τ
  rw [ho]
  exact (hq _ _ _ _ t3).trans ((hq _ _ _ _ t2).trans ((hq _ _ _ _ t1).trans (hq _ _ _ _ t0)))

private lemma compiledRetryTree_fourQuarters_inv {n m₀ : ℕ}
    (Q : ℕ → Bool → ℕ → CompiledRetryTreeState n m₀ → AdaptiveBatchProtocol (QubitVec n) (CompiledRetryTreeOut n m₀) 2)
    (P : AdaptiveBatchProtocol (QubitVec n) (CompiledRetryTreeOut n m₀) 2)
    (idx r E_end G_in : ℕ) (isFinal : Bool) (cst : CompiledRetryTreeState n m₀)
    (wf : ℕ → CompiledRetryTreeState n m₀ → Prop)
    (cap : ℕ → Bool → ℕ → ℕ)
    (hP : P = protoBind (Q idx false (2 ^ (r + 1)) cst) fun o0 =>
      protoBind (Q (idx + 4 ^ r) false (2 ^ (r + 1)) o0.passedState) fun o1 =>
      protoBind (Q (idx + 2 * 4 ^ r) false (2 ^ (r + 1)) o1.passedState) fun o2 =>
      protoMap (fun o3 => CompiledRetryTreeOut.mk o3.passedState (o0.missed ∪ o1.missed ∪ o2.missed ∪ o3.missed) o3.voteSign)
        (Q (idx + 3 * 4 ^ r) isFinal E_end o2.passedState))
    (hq : ∀ qIdx' qFin' qE' Gq' curSt', wf Gq' curSt' →
      ∀ τQ : AdaptiveBatchProtocol.Transcript (Q qIdx' qFin' qE' curSt'),
        AdaptiveBatchProtocol.transcriptCopies τQ ≤ cap Gq' qFin' qE' ∧
        wf (2 ^ (r + 1)) (AdaptiveBatchProtocol.transcriptOut τQ).passedState ∧
        (AdaptiveBatchProtocol.transcriptOut τQ).missed ⊆ curSt'.active)
    (hq_act : ∀ qIdx' qFin' qE' curSt' (τQ : AdaptiveBatchProtocol.Transcript (Q qIdx' qFin' qE' curSt')),
      (AdaptiveBatchProtocol.transcriptOut τQ).passedState.active ⊆ curSt'.active)
    (hwf_st : wf G_in cst)
    (τ : AdaptiveBatchProtocol.Transcript P) :
    AdaptiveBatchProtocol.transcriptCopies τ ≤
      cap G_in false (2 ^ (r + 1)) + cap (2 ^ (r + 1)) false (2 ^ (r + 1)) +
      cap (2 ^ (r + 1)) false (2 ^ (r + 1)) + cap (2 ^ (r + 1)) isFinal E_end ∧
    wf (2 ^ (r + 1)) (AdaptiveBatchProtocol.transcriptOut τ).passedState ∧
    (AdaptiveBatchProtocol.transcriptOut τ).missed ⊆ cst.active := by
  obtain ⟨τ₀, τ₁, τ₂, τ₃, hcop_eq, hout_eq⟩ := compiledRetryTree_fourQuarters_spec Q P idx r E_end isFinal cst hP τ
  have h0 := hq idx false (2 ^ (r + 1)) G_in cst hwf_st τ₀
  have h1 := hq (idx + 4 ^ r) false (2 ^ (r + 1)) (2 ^ (r + 1)) _ h0.2.1 τ₁
  have h2 := hq (idx + 2 * 4 ^ r) false (2 ^ (r + 1)) (2 ^ (r + 1)) _ h1.2.1 τ₂
  have h3 := hq (idx + 3 * 4 ^ r) isFinal E_end (2 ^ (r + 1)) _ h2.2.1 τ₃
  refine ⟨by rw [hcop_eq]; have := h0.1; have := h1.1; have := h2.1; have := h3.1; omega,
          by rw [hout_eq]; exact h3.2.1, ?_⟩
  rw [hout_eq]
  have hs0 := hq_act idx false (2 ^ (r + 1)) cst τ₀
  have hs1 := (hq_act (idx + 4 ^ r) false (2 ^ (r + 1)) _ τ₁).trans hs0
  have hs2 := (hq_act (idx + 2 * 4 ^ r) false (2 ^ (r + 1)) _ τ₂).trans hs1
  exact Finset.union_subset (Finset.union_subset (Finset.union_subset h0.2.2
    (h1.2.2.trans hs0)) (h2.2.2.trans hs1)) (h3.2.2.trans hs2)

private lemma compiledRetryTree_fourQuarters_tv {n m₀ : ℕ}
    (Q : ℕ → Bool → ℕ → CompiledRetryTreeState n m₀ → AdaptiveBatchProtocol (QubitVec n) (CompiledRetryTreeOut n m₀) 2)
    (Qi : ℕ → Bool → ℕ → RetryTreeState n m₀ → AdaptiveBatchProtocol (QubitVec n) (RetryTreeOut n m₀) 2)
    (P : AdaptiveBatchProtocol (QubitVec n) (CompiledRetryTreeOut n m₀) 2)
    (Pi : AdaptiveBatchProtocol (QubitVec n) (RetryTreeOut n m₀) 2)
    (idx r E_end G_in : ℕ) (isFinal : Bool) (cst : CompiledRetryTreeState n m₀)
    (wf : ℕ → CompiledRetryTreeState n m₀ → Prop)
    (ε_fn : ℕ → Bool → ℕ → ℝ)
    (sup : AdaptiveBatchProtocol.BatchSupply (QubitVec n) 2)
    (hP : P = protoBind (Q idx false (2 ^ (r + 1)) cst) fun o0 =>
      protoBind (Q (idx + 4 ^ r) false (2 ^ (r + 1)) o0.passedState) fun o1 =>
      protoBind (Q (idx + 2 * 4 ^ r) false (2 ^ (r + 1)) o1.passedState) fun o2 =>
      protoMap (fun o3 => CompiledRetryTreeOut.mk o3.passedState (o0.missed ∪ o1.missed ∪ o2.missed ∪ o3.missed) o3.voteSign)
        (Q (idx + 3 * 4 ^ r) isFinal E_end o2.passedState))
    (hPi : Pi = protoBind (Qi idx false (2 ^ (r + 1)) cst.toIdeal) fun o0 =>
      protoBind (Qi (idx + 4 ^ r) false (2 ^ (r + 1)) o0.passedState) fun o1 =>
      protoBind (Qi (idx + 2 * 4 ^ r) false (2 ^ (r + 1)) o1.passedState) fun o2 =>
      protoMap (fun o3 => RetryTreeOut.mk o3.passedState (o0.missed ∪ o1.missed ∪ o2.missed ∪ o3.missed) o3.voteSign)
        (Qi (idx + 3 * 4 ^ r) isFinal E_end o2.passedState))
    (hq_wf : ∀ qIdx' qFin' qE' Gq' curSt', wf Gq' curSt' →
      ∀ τQ : AdaptiveBatchProtocol.Transcript (Q qIdx' qFin' qE' curSt'),
        wf (2 ^ (r + 1)) (AdaptiveBatchProtocol.transcriptOut τQ).passedState)
    (hq_tv : ∀ qIdx' qFin' qE' Gq' curSt', wf Gq' curSt' →
      ProtoOutTVLe CompiledRetryTreeOut.toIdeal (Q qIdx' qFin' qE' curSt') (Qi qIdx' qFin' qE' curSt'.toIdeal) sup (ε_fn Gq' qFin' qE'))
    (hwf_st : wf G_in cst) :
    ProtoOutTVLe CompiledRetryTreeOut.toIdeal P Pi sup
      (ε_fn G_in false (2 ^ (r + 1)) +
       (ε_fn (2 ^ (r + 1)) false (2 ^ (r + 1)) +
        (ε_fn (2 ^ (r + 1)) false (2 ^ (r + 1)) +
         ε_fn (2 ^ (r + 1)) isFinal E_end))) := by
  refine ProtoOutTVLe.of_proto_eq hP hPi ?_
  refine ProtoOutTVLe.protoBind (hq_tv idx false (2 ^ (r + 1)) G_in cst hwf_st) (fun τ₀ => ?_)
  have h1 := hq_wf idx false (2 ^ (r + 1)) G_in cst hwf_st τ₀
  refine ProtoOutTVLe.protoBind (hq_tv (idx + 4 ^ r) false (2 ^ (r + 1)) (2 ^ (r + 1)) _ h1) (fun τ₁ => ?_)
  have h2 := hq_wf (idx + 4 ^ r) false (2 ^ (r + 1)) (2 ^ (r + 1)) _ h1 τ₁
  refine ProtoOutTVLe.protoBind (hq_tv (idx + 2 * 4 ^ r) false (2 ^ (r + 1)) (2 ^ (r + 1)) _ h2) (fun τ₂ => ?_)
  have h3 := hq_wf (idx + 2 * 4 ^ r) false (2 ^ (r + 1)) (2 ^ (r + 1)) _ h2 τ₂
  exact ProtoOutTVLe.protoMap (π' := CompiledRetryTreeOut.toIdeal)
    (hq_tv (idx + 3 * 4 ^ r) isFinal E_end (2 ^ (r + 1)) _ h3) (fun _ => rfl)

private lemma compiledRetryTreeQuarter_active_sub {n m₀ : ℕ}
    (sub : ℕ → Bool → ℕ → CompiledRetryTreeState n m₀ → AdaptiveBatchProtocol (QubitVec n) (CompiledRetryTreeOut n m₀) 2)
    (hsub_act : ∀ qIdx qFin qE st (τ : AdaptiveBatchProtocol.Transcript (sub qIdx qFin qE st)),
      (AdaptiveBatchProtocol.transcriptOut τ).passedState.active ⊆ st.active)
    (qIdx : ℕ) (qFin : Bool) (qE : ℕ) (curSt : CompiledRetryTreeState n m₀)
    (τQ : AdaptiveBatchProtocol.Transcript (compiledRetryTreeQuarter sub qIdx qFin qE curSt)) :
    (AdaptiveBatchProtocol.transcriptOut τQ).passedState.active ⊆ curSt.active := by
  by_cases hne' : curSt.active.Nonempty
  · have heq' := compiledRetryTreeQuarter_pos sub qIdx qFin qE curSt hne'
    refine forall_transcriptOut_of_proto_eq heq' (fun o => o.passedState.active ⊆ curSt.active) (fun τa => ?_) τQ
    let missSt : CompiledRetryTreeOut n m₀ → CompiledRetryTreeState n m₀ := fun o₁ =>
      if hsub : o₁.missed ⊆ curSt.active then curSt.restrict o₁.missed hsub
      else { active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g, assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrev := curSt.zPrev }
    let gM : CompiledRetryTreeOut n m₀ → CompiledRetryTreeOut n m₀ → CompiledRetryTreeOut n m₀ := fun o₁ o₂ =>
      { passedState := o₁.passedState.merge o₂.passedState
        missed := o₂.missed
        voteSign := fun i => match o₁.voteSign i with | some v => some v | none => o₂.voteSign i }
    obtain ⟨τ1, τ2, he⟩ := protoBindMap_transcriptOut_exists (sub qIdx qFin qE curSt) (fun o₁ => sub qIdx qFin qE (missSt o₁)) gM τa
    rw [he]
    refine Finset.union_subset (hsub_act _ _ _ _ τ1) ((hsub_act _ _ _ _ τ2).trans ?_)
    dsimp only [missSt]; split_ifs with hs
    · exact hs
    · exact Finset.empty_subset _
  · have heq' := compiledRetryTreeQuarter_neg sub qIdx qFin qE curSt hne'
    refine forall_transcriptOut_of_proto_eq heq' (fun o => o.passedState.active ⊆ curSt.active) (fun _ => Finset.empty_subset _) τQ

private lemma compiledRetryTreeSubProto_active_sub (sk : SolovayKitaevSpec) {n m₀ : ℕ}
    (P_pos : Fin m₀ → PauliString n) (R : ℕ) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (hm₀ : 1 ≤ m₀) (k : ℕ) (hk : 1 ≤ k) (p_pos : Fin m₀ → ℝ)
    {α_slot α_pulse : ℝ} (hαs : 0 < α_slot) (hαp : 0 < α_pulse) (p_bits : ℕ)
    (r idx : ℕ) (fin : Bool) (E' : ℕ) (st : CompiledRetryTreeState n m₀)
    (τq : AdaptiveBatchProtocol.Transcript
      (compiledRetryTreeSubProto sk P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos hαs hαp p_bits r idx fin E' st)) :
    (AdaptiveBatchProtocol.transcriptOut τq).passedState.active ⊆ st.active := by
  induction r generalizing idx fin E' st with
  | zero =>
      have hH1 : 1 ≤ (2 ^ R) ^ 2 := Nat.one_le_pow 2 (2 ^ R) (Nat.one_le_pow R 2 (by norm_num))
      have ht_pos : ∀ j, 0 < pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a j := fun j => by
        unfold pauliScheduleStrength; split_ifs
        · exact mul_pos (by positivity) (pauliStartStrength_spec hH1 hm₀ ha_pos).1
        · exact mul_pos pauliC1_pos ha_pos
      by_cases hne' : st.active.Nonempty
      · by_cases hwf' : (∀ g : Fin st.groups.length, (st.groups.get g).2.u = pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a idx) ∧
            (∀ g : Fin st.groups.length, (st.groups.get g).2.k = k) ∧
            (∀ i (hi : i ∈ st.active), (st.groups.get (st.assign i hi).1).2.P_pos (st.assign i hi).2 = P_pos i) ∧
            (∀ i₁ (h₁ : i₁ ∈ st.active) i₂ (h₂ : i₂ ∈ st.active)
              (hg : (st.assign i₁ h₁).1 = (st.assign i₂ h₂).1),
              hg ▸ (st.assign i₁ h₁).2 = (st.assign i₂ h₂).2 → i₁ = i₂)
        · cases fin
          · have heq' := compiledRetryTreeSubProto_zero_pos_false sk P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos hαs hαp p_bits idx E' st hne' hwf' (ht_pos idx) (ht_pos (idx + 1))
            refine forall_transcriptOut_of_proto_eq heq' (fun o => o.passedState.active ⊆ st.active) (fun τa => ?_) τq
            obtain ⟨_, _, he⟩ := protoBind_transcriptOut_exists _ _ τa; rw [he]; exact Finset.filter_subset _ _
          · have heq' := compiledRetryTreeSubProto_zero_pos_true sk P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos hαs hαp p_bits idx E' st hne' hwf' (ht_pos idx) (ht_pos (idx + 1))
            refine forall_transcriptOut_of_proto_eq heq' (fun o => o.passedState.active ⊆ st.active) (fun τa => ?_) τq
            obtain ⟨_, _, he⟩ := protoBind_transcriptOut_exists _ _ τa; rw [he, protoMap_transcriptOut]; exact Finset.filter_subset _ _
        · have heq' := compiledRetryTreeSubProto_zero_neg_wf sk P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos hαs hαp p_bits idx fin E' st hne' hwf'
          refine forall_transcriptOut_of_proto_eq heq' (fun o => o.passedState.active ⊆ st.active) (fun _ => Finset.empty_subset _) τq
      · have heq' := compiledRetryTreeSubProto_zero_neg_ne sk P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos hαs hαp p_bits idx fin E' st hne'
        refine forall_transcriptOut_of_proto_eq heq' (fun o => o.passedState.active ⊆ st.active) (fun _ => Finset.empty_subset _) τq
  | succ r ihr =>
      let Q := compiledRetryTreeQuarter (compiledRetryTreeSubProto sk P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos hαs hαp p_bits r)
      have hsucc_eq : compiledRetryTreeSubProto sk P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos hαs hαp p_bits (r + 1) idx fin E' st =
          protoBind (Q idx false (2 ^ (r + 1)) st) fun o0 =>
          protoBind (Q (idx + 4 ^ r) false (2 ^ (r + 1)) o0.passedState) fun o1 =>
          protoBind (Q (idx + 2 * 4 ^ r) false (2 ^ (r + 1)) o1.passedState) fun o2 =>
          protoMap (fun o3 => CompiledRetryTreeOut.mk o3.passedState (o0.missed ∪ o1.missed ∪ o2.missed ∪ o3.missed) o3.voteSign)
            (Q (idx + 3 * 4 ^ r) fin E' o2.passedState) := rfl
      exact compiledRetryTree_fourQuarters_active_sub Q _ idx r E' fin st hsucc_eq
        (fun qIdx' qFin' qE' curSt' τQ => compiledRetryTreeQuarter_active_sub _ (fun a' b' c' d' t => ihr a' b' c' d' t) qIdx' qFin' qE' curSt' τQ) τq

set_option maxHeartbeats 1600000 in
/-- Shared deterministic `subCap` bound + TV bound + copy bound for `compiledRetryTreeSubProto` & `compiledPauliRoundProto`! -/
lemma compiledPauliRoundProto_copies_and_tv (sk : SolovayKitaevSpec) {n m₀ : ℕ}
    (P_pos : Fin m₀ → PauliString n) (R : ℕ) (hR : 2 ≤ R) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (hm₀ : 1 ≤ m₀) (k : ℕ) (hk : 1 ≤ k) (p_pos : Fin m₀ → ℝ)
    (hp_pos : ∀ i : Fin m₀, 0 < p_pos i)
    {α_slot α_pulse : ℝ} (hαs : 0 < α_slot) (hαp : 0 < α_pulse) (p_bits : ℕ)
    {m_max L_max M_max : ℕ} {t_min : ℝ} (ht_min_pos : 0 < t_min)
    (hm₀_le : m₀ ≤ m_max)
    (ht_min_le : t_min ≤ pauliStartStrength ((2 ^ R) ^ 2) m₀ a)
    (hL_max : pauliSlotCount m₀ k (pauliC1 * a) ≤ L_max)
    (hM_max : max 1 (Nat.ceil (Real.sqrt (L_max : ℝ) / t_min)) ≤ M_max) :
    let ν := 2 ^ R
    let prot := compiledPauliRoundProto sk P_pos R hR a ha_pos ha_le ha_pow hm₀ k hk p_pos hαs hαp p_bits
    (∀ τ : AdaptiveBatchProtocol.Transcript prot,
      AdaptiveBatchProtocol.transcriptCopies τ ≤ 11 * pauliN a * ν ^ 3) ∧
    ∀ (ρ : MState (QubitVec n)),
      ProtoOutTVLe CompiledRetryTreeOut.toIdeal prot
        (pauliRoundProto P_pos R hR a ha_pos ha_le ha_pow hm₀ k hk p_pos)
        (AdaptiveBatchProtocol.iidSupply ρ)
        (((11 * pauliN a * ν ^ 3 : ℕ) : ℝ) *
          pauliCopyTVErr (pauliS a) m_max L_max M_max t_min α_slot α_pulse p_bits) := by
  intro ν prot
  have hpb := pauliParams_bounds ha_pos ha_le ha_pow
  have h2V1 : 2 * pauliV a 1 ≤ pauliN a := hpb.2.2.2.2.1
  have hν4 : 4 ≤ ν := (show 4 = 2 ^ 2 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) hR
  have hH1 : 1 ≤ ν ^ 2 := Nat.one_le_pow 2 ν (by omega)
  have hV_mul : ∀ E : ℕ, 1 ≤ E → pauliV a E ≤ E * pauliV a 1 := by
    intro E hE
    have hV1_pos : 1 ≤ pauliV a 1 := le_max_left 1 _
    change max 1 (Nat.ceil ((4096 : ℝ) * (E : ℝ) / ((pauliC1 * a) * a) ^ 2)) ≤ E * pauliV a 1
    refine max_le (Nat.mul_pos hE hV1_pos) (Nat.ceil_le.mpr ?_)
    have h1 : (4096 : ℝ) / ((pauliC1 * a) * a) ^ 2 ≤ (pauliV a 1 : ℝ) := by
      have := (hpb.2.2.2.2.2.2 1 le_rfl).1; simpa using this
    have hmul : (4096 : ℝ) * (E : ℝ) / ((pauliC1 * a) * a) ^ 2 ≤ (E : ℝ) * (pauliV a 1 : ℝ) := by
      rw [mul_comm (4096 : ℝ), mul_div_assoc]
      exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg E)
    push_cast; exact hmul
  let subCap : ℕ → ℕ → Bool → ℕ → ℕ := fun r =>
    Nat.rec (motive := fun _ => ℕ → Bool → ℕ → ℕ)
      (fun G_in isFinal E_end => G_in * pauliN a + pauliN a + 2 * pauliV a E_end + if isFinal then pauliV a ν else 0)
      (fun r ih G_in isFinal E_end =>
        (ih G_in false (2 ^ (r + 1)) + ih G_in false (2 ^ (r + 1))) +
        2 * (ih (2 ^ (r + 1)) false (2 ^ (r + 1)) + ih (2 ^ (r + 1)) false (2 ^ (r + 1))) +
        (ih (2 ^ (r + 1)) isFinal E_end + ih (2 ^ (r + 1)) isFinal E_end)) r
  have hsubCap_zero : ∀ G_in isFinal E_end,
      subCap 0 G_in isFinal E_end = G_in * pauliN a + pauliN a + 2 * pauliV a E_end + if isFinal then pauliV a ν else 0 :=
    fun _ _ _ => rfl
  have hsubCap_succ : ∀ r G_in isFinal E_end,
      subCap (r + 1) G_in isFinal E_end =
        (subCap r G_in false (2 ^ (r + 1)) + subCap r G_in false (2 ^ (r + 1))) +
        2 * (subCap r (2 ^ (r + 1)) false (2 ^ (r + 1)) + subCap r (2 ^ (r + 1)) false (2 ^ (r + 1))) +
        (subCap r (2 ^ (r + 1)) isFinal E_end + subCap r (2 ^ (r + 1)) isFinal E_end) :=
    fun _ _ _ _ => rfl
  set ε_c := pauliCopyTVErr (pauliS a) m_max L_max M_max t_min α_slot α_pulse p_bits
  have hεc_nn : 0 ≤ ε_c := by dsimp only [ε_c, pauliCopyTVErr]; positivity
  -- Schedule strength bounds for every `idx`: `t_min ≤ pauliScheduleStrength ≤ pauliC1 * a ≤ 1`
  have ht_bds : ∀ idx : ℕ, t_min ≤ pauliScheduleStrength (ν ^ 2) m₀ a idx ∧
      pauliScheduleStrength (ν ^ 2) m₀ a idx ≤ pauliC1 * a := fun idx => by
    have ht0 := pauliStartStrength_spec hH1 hm₀ ha_pos
    unfold pauliScheduleStrength; split_ifs with hlt
    · refine ⟨?_, ?_⟩
      · have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ idx := one_le_pow₀ (by norm_num)
        nlinarith [ht0.1]
      · have hpow : (2 : ℝ) ^ idx ≤ (2 : ℝ) ^ (ν ^ 2) := pow_le_pow_right₀ (by norm_num) hlt.le
        nlinarith [ht0.2.2.2.2.2, ht0.1]
    · exact ⟨ht_min_le.trans (by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (ν ^ 2) := one_le_pow₀ (by norm_num)
        nlinarith [ht0.1, ht0.2.2.2.2.2]), le_rfl⟩
  have hphi_le1 : pauliC1 * a ≤ 1 := by unfold pauliC1; linarith
  -- Deterministic state invariant preserved by every `compiledRetryTreeSubProto` step
  let cstWf : ℕ → CompiledRetryTreeState n m₀ → Prop := fun G_in cst =>
    cst.groups.length ≤ G_in ∧
    (∀ g : Fin cst.groups.length, (cst.groups.get g).1 ≤ m_max ∧
      (cst.groups.get g).2.L ≤ L_max ∧
      (cst.groups.get g).2.nMix ≤ pauliS a ∧
      t_min ≤ (cst.groups.get g).2.u ∧ (cst.groups.get g).2.u ≤ 1) ∧
    (∀ i ∈ cst.active, |p_pos i / cst.zPrev i| ≤ 2)
  have hcstWf_restrict : ∀ G_in cst S hS, cstWf G_in cst → cstWf G_in (cst.restrict S hS) :=
    fun _ _ _ hS h => ⟨h.1, h.2.1, fun i hi => h.2.2 i (hS hi)⟩
  have hcstWf_merge : ∀ G₁ G₂ cst₁ cst₂, cstWf G₁ cst₁ → cstWf G₂ cst₂ → cstWf (G₁ + G₂) (cst₁.merge cst₂) := by
    intro G₁ G₂ cst₁ cst₂ h₁ h₂
    refine ⟨by simp [CompiledRetryTreeState.merge]; omega, fun g => ?_, fun i hi => ?_⟩
    · by_cases hg : g.val < cst₁.groups.length
      · have hget : ((cst₁.merge cst₂).groups).get g = cst₁.groups.get ⟨g.val, hg⟩ := by
          dsimp only [CompiledRetryTreeState.merge]; exact List.getElem_append_left hg
        rw [hget]; exact h₁.2.1 ⟨g.val, hg⟩
      · have hg2 : g.val - cst₁.groups.length < cst₂.groups.length := by
          have hlen : (cst₁.merge cst₂).groups.length = cst₁.groups.length + cst₂.groups.length := List.length_append
          have hlt := g.isLt; omega
        have hget : ((cst₁.merge cst₂).groups).get g = cst₂.groups.get ⟨g.val - cst₁.groups.length, hg2⟩ := by
          dsimp only [CompiledRetryTreeState.merge]
          exact List.getElem_append_right (Nat.le_of_not_lt hg)
        rw [hget]; exact h₂.2.1 ⟨g.val - cst₁.groups.length, hg2⟩
    · dsimp only [CompiledRetryTreeState.merge] at hi ⊢
      by_cases hi1 : i ∈ cst₁.active
      · rw [ite_eq_left hi1]; exact h₁.2.2 i hi1
      · rw [ite_eq_right hi1]; exact h₂.2.2 i ((Finset.mem_union.mp hi).resolve_left hi1)
  have hcstWf_empty : ∀ G_in zP, cstWf G_in
      { active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g,
        assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrev := zP } :=
    fun _ _ => ⟨Nat.zero_le _, fun g => Fin.elim0 g, fun _ h => (Finset.notMem_empty _ h).elim⟩
  -- Main induction on `r`: copies, `cstWf` preservation, `missed ⊆ active`, AND `ProtoOutTVLe`!
  have hsub_all : ∀ (r idx : ℕ) (isFinal : Bool) (E_end G_in : ℕ) (cst : CompiledRetryTreeState n m₀),
      cstWf G_in cst →
      let cP := compiledRetryTreeSubProto sk P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos hαs hαp p_bits r idx isFinal E_end cst
      let iP := retryTreeSubProto P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos r idx isFinal E_end cst.toIdeal
      (∀ τ : AdaptiveBatchProtocol.Transcript cP,
        AdaptiveBatchProtocol.transcriptCopies τ ≤ subCap r G_in isFinal E_end ∧
        cstWf (2 ^ r) (AdaptiveBatchProtocol.transcriptOut τ).passedState ∧
        (AdaptiveBatchProtocol.transcriptOut τ).missed ⊆ cst.active) ∧
      (∀ ρ : MState (QubitVec n),
        ProtoOutTVLe CompiledRetryTreeOut.toIdeal cP iP (AdaptiveBatchProtocol.iidSupply ρ)
          (Nat.cast (R := ℝ) (subCap r G_in isFinal E_end) * ε_c)) := by
    intro r; induction r with
    | zero =>
        intro idx isFinal E_end G_in cst hwf_st
        have hs1 : 1 ≤ pauliS a := (rotStep_bounds hpb.1 zero_lt_one le_rfl).1
        have hL_nxt : ∀ m' : ℕ, m' ≤ m₀ → pauliSlotCount m' k (pauliScheduleStrength (ν ^ 2) m₀ a (idx + 1)) ≤ L_max :=
          fun m' hm' => (pauliSlotCount_mono hk hm' (lt_of_lt_of_le ht_min_pos (ht_bds (idx + 1)).1).le (ht_bds (idx + 1)).2).trans hL_max
        by_cases hne : cst.active.Nonempty
        · have hwf_iff :
              ((∀ g : Fin cst.groups.length, (cst.groups.get g).2.u = pauliScheduleStrength (ν ^ 2) m₀ a idx) ∧
                (∀ g : Fin cst.groups.length, (cst.groups.get g).2.k = k) ∧
                (∀ i (hi : i ∈ cst.active), (cst.groups.get (cst.assign i hi).1).2.P_pos (cst.assign i hi).2 = P_pos i) ∧
                (∀ i₁ (h₁ : i₁ ∈ cst.active) i₂ (h₂ : i₂ ∈ cst.active)
                  (hg : (cst.assign i₁ h₁).1 = (cst.assign i₂ h₂).1),
                  hg ▸ (cst.assign i₁ h₁).2 = (cst.assign i₂ h₂).2 → i₁ = i₂)) ↔
              ((∀ g : Fin cst.toIdeal.groups.length, (cst.toIdeal.groups.get g).2.u = pauliScheduleStrength (ν ^ 2) m₀ a idx) ∧
                (∀ g : Fin cst.toIdeal.groups.length, (cst.toIdeal.groups.get g).2.k = k) ∧
                (∀ i (hi : i ∈ cst.toIdeal.active), (cst.toIdeal.groups.get (cst.toIdeal.assign i hi).1).2.P_pos (cst.toIdeal.assign i hi).2 = P_pos i) ∧
                (∀ i₁ (h₁ : i₁ ∈ cst.toIdeal.active) i₂ (h₂ : i₂ ∈ cst.toIdeal.active)
                  (hg : (cst.toIdeal.assign i₁ h₁).1 = (cst.toIdeal.assign i₂ h₂).1),
                  hg ▸ (cst.toIdeal.assign i₁ h₁).2 = (cst.toIdeal.assign i₂ h₂).2 → i₁ = i₂)) := by
            have hcast : ∀ {a b : ℕ} (h : a = b) (v : Fin a), (h ▸ v).val = v.val := fun h v => by cases h; rfl
            constructor
            · rintro ⟨hu, hk', hP, hinj⟩
              refine ⟨fun g => ?_, fun g => ?_, fun i hi => ?_, fun i₁ h₁ i₂ h₂ hg hp => ?_⟩
              · have hg' : g.val < cst.groups.length := by have := g.isLt; simp [CompiledRetryTreeState.toIdeal] at this; exact this
                have hget : cst.toIdeal.groups.get g = ⟨(cst.groups.get ⟨g.val, hg'⟩).1, (cst.groups.get ⟨g.val, hg'⟩).2.toIdeal⟩ := by
                  rw [List.get_eq_getElem, List.get_eq_getElem]; simp [CompiledRetryTreeState.toIdeal, List.getElem_map]
                rw [hget]; exact hu ⟨g.val, hg'⟩
              · have hg' : g.val < cst.groups.length := by have := g.isLt; simp [CompiledRetryTreeState.toIdeal] at this; exact this
                have hget : cst.toIdeal.groups.get g = ⟨(cst.groups.get ⟨g.val, hg'⟩).1, (cst.groups.get ⟨g.val, hg'⟩).2.toIdeal⟩ := by
                  rw [List.get_eq_getElem, List.get_eq_getElem]; simp [CompiledRetryTreeState.toIdeal, List.getElem_map]
                rw [hget]; exact hk' ⟨g.val, hg'⟩
              · have := hP i hi
                have hv := cst.toIdeal_assign_val i hi
                have hget_P : (cst.toIdeal.groups.get (cst.toIdeal.assign i hi).1).2.P_pos (cst.toIdeal.assign i hi).2 =
                    (cst.groups.get (cst.assign i hi).1).2.P_pos (cst.assign i hi).2 := by
                  dsimp only [CompiledRetryTreeState.toIdeal, CompiledPauliSavedCircuit.toIdeal]
                  have h1 : (cst.groups.map fun x => (⟨x.1, x.2.toIdeal⟩ : Σ m, PauliSavedCircuit n m)).get
                      ⟨(cst.assign i hi).1.val, by rw [List.length_map]; exact (cst.assign i hi).1.isLt⟩ =
                      ⟨(cst.groups.get (cst.assign i hi).1).1, (cst.groups.get (cst.assign i hi).1).2.toIdeal⟩ := by
                    simp [List.getElem_map]
                  have h2 : ∀ (p : Σ m, PauliSavedCircuit n m) (h : p = ⟨(cst.groups.get (cst.assign i hi).1).1, (cst.groups.get (cst.assign i hi).1).2.toIdeal⟩)
                      (x : Fin p.1) (hx : x.val = (cst.assign i hi).2.val), p.2.P_pos x = (cst.groups.get (cst.assign i hi).1).2.P_pos (cst.assign i hi).2 := by
                    intro p hp x hx; subst hp; exact congrArg _ (Fin.ext hx)
                  exact h2 _ h1 _ hv.2
                rw [hget_P]; exact this
              · have hg' : (cst.assign i₁ h₁).1 = (cst.assign i₂ h₂).1 := Fin.ext (by
                  have := congrArg Fin.val hg; exact this)
                refine hinj i₁ h₁ i₂ h₂ hg' (Fin.ext ?_)
                have h1 := (cst.toIdeal_assign_val i₁ h₁).2
                have h2 := (cst.toIdeal_assign_val i₂ h₂).2
                have hpv : (hg ▸ (cst.toIdeal.assign i₁ h₁).2).val = ((cst.toIdeal.assign i₂ h₂).2).val := congrArg Fin.val hp
                have hcast2 : ∀ {α : Type} {f : α → ℕ} {x y : α} (h : x = y) (v : Fin (f x)), (h ▸ v).val = v.val :=
                  fun h v => by cases h; rfl
                have hc1 := hcast2 (f := fun g => (cst.toIdeal.groups.get g).1) hg (cst.toIdeal.assign i₁ h₁).2
                have hc2 := hcast2 (f := fun g => (cst.groups.get g).1) hg' (cst.assign i₁ h₁).2
                omega
            · rintro ⟨hu, hk', hP, hinj⟩
              refine ⟨fun g => ?_, fun g => ?_, fun i hi => ?_, fun i₁ h₁ i₂ h₂ hg hp => ?_⟩
              · have hg' : g.val < cst.toIdeal.groups.length := by simp [CompiledRetryTreeState.toIdeal]
                have hget : cst.toIdeal.groups.get ⟨g.val, hg'⟩ = ⟨(cst.groups.get g).1, (cst.groups.get g).2.toIdeal⟩ := by
                  rw [List.get_eq_getElem, List.get_eq_getElem]; simp [CompiledRetryTreeState.toIdeal, List.getElem_map]
                have h := hu ⟨g.val, hg'⟩; rw [hget] at h; exact h
              · have hg' : g.val < cst.toIdeal.groups.length := by simp [CompiledRetryTreeState.toIdeal]
                have hget : cst.toIdeal.groups.get ⟨g.val, hg'⟩ = ⟨(cst.groups.get g).1, (cst.groups.get g).2.toIdeal⟩ := by
                  rw [List.get_eq_getElem, List.get_eq_getElem]; simp [CompiledRetryTreeState.toIdeal, List.getElem_map]
                have h := hk' ⟨g.val, hg'⟩; rw [hget] at h; exact h
              · have := hP i hi
                have hv := cst.toIdeal_assign_val i hi
                have hget_P : (cst.toIdeal.groups.get (cst.toIdeal.assign i hi).1).2.P_pos (cst.toIdeal.assign i hi).2 =
                    (cst.groups.get (cst.assign i hi).1).2.P_pos (cst.assign i hi).2 := by
                  dsimp only [CompiledRetryTreeState.toIdeal, CompiledPauliSavedCircuit.toIdeal]
                  have h1 : (cst.groups.map fun x => (⟨x.1, x.2.toIdeal⟩ : Σ m, PauliSavedCircuit n m)).get
                      ⟨(cst.assign i hi).1.val, by rw [List.length_map]; exact (cst.assign i hi).1.isLt⟩ =
                      ⟨(cst.groups.get (cst.assign i hi).1).1, (cst.groups.get (cst.assign i hi).1).2.toIdeal⟩ := by
                    simp [List.getElem_map]
                  have h2 : ∀ (p : Σ m, PauliSavedCircuit n m) (h : p = ⟨(cst.groups.get (cst.assign i hi).1).1, (cst.groups.get (cst.assign i hi).1).2.toIdeal⟩)
                      (x : Fin p.1) (hx : x.val = (cst.assign i hi).2.val), p.2.P_pos x = (cst.groups.get (cst.assign i hi).1).2.P_pos (cst.assign i hi).2 := by
                    intro p hp x hx; subst hp; exact congrArg _ (Fin.ext hx)
                  exact h2 _ h1 _ hv.2
                rwa [hget_P] at this
              · have hg' : (cst.toIdeal.assign i₁ h₁).1 = (cst.toIdeal.assign i₂ h₂).1 := Fin.ext (by
                  have := congrArg Fin.val hg; exact this)
                refine hinj i₁ h₁ i₂ h₂ hg' (Fin.ext ?_)
                have h1 := (cst.toIdeal_assign_val i₁ h₁).2
                have h2 := (cst.toIdeal_assign_val i₂ h₂).2
                have hpv : (hg ▸ (cst.assign i₁ h₁).2).val = ((cst.assign i₂ h₂).2).val := congrArg Fin.val hp
                have hcast2 : ∀ {α : Type} {f : α → ℕ} {x y : α} (h : x = y) (v : Fin (f x)), (h ▸ v).val = v.val :=
                  fun h v => by cases h; rfl
                have hc1 := hcast2 (f := fun g => (cst.groups.get g).1) hg (cst.assign i₁ h₁).2
                have hc2 := hcast2 (f := fun g => (cst.toIdeal.groups.get g).1) hg' (cst.toIdeal.assign i₁ h₁).2
                omega
          by_cases hwf : (∀ g : Fin cst.groups.length, (cst.groups.get g).2.u = pauliScheduleStrength (ν ^ 2) m₀ a idx) ∧
              (∀ g : Fin cst.groups.length, (cst.groups.get g).2.k = k) ∧
              (∀ i (hi : i ∈ cst.active), (cst.groups.get (cst.assign i hi).1).2.P_pos (cst.assign i hi).2 = P_pos i) ∧
              (∀ i₁ (h₁ : i₁ ∈ cst.active) i₂ (h₂ : i₂ ∈ cst.active)
                (hg : (cst.assign i₁ h₁).1 = (cst.assign i₂ h₂).1),
                hg ▸ (cst.assign i₁ h₁).2 = (cst.assign i₂ h₂).2 → i₁ = i₂)
          · have hG_pos : 1 ≤ cst.groups.length := by rcases hne with ⟨i₀, hi₀⟩; have := (cst.assign i₀ hi₀).1.isLt; omega
            have hm_act : 1 ≤ cst.active.card := Finset.Nonempty.card_pos hne
            have hm_act_le : cst.active.card ≤ m₀ := by simpa using Finset.card_le_univ cst.active
            have ht_cur_pos : 0 < pauliScheduleStrength (ν ^ 2) m₀ a idx := lt_of_lt_of_le ht_min_pos (ht_bds idx).1
            have ht_nxt_pos : 0 < pauliScheduleStrength (ν ^ 2) m₀ a (idx + 1) := lt_of_lt_of_le ht_min_pos (ht_bds (idx + 1)).1
            let eA := cst.active.pauliActiveOrder
            let cbun := cst.toBundle P_pos (pauliScheduleStrength (ν ^ 2) m₀ a idx) ht_cur_pos k hk hwf.1 hwf.2.1 hwf.2.2.1 hwf.2.2.2
            have hwf' := hwf_iff.mp hwf
            let bun' := cst.toIdeal.toBundle P_pos (pauliScheduleStrength (ν ^ 2) m₀ a idx) ht_cur_pos k hk hwf'.1 hwf'.2.1 hwf'.2.2.1 hwf'.2.2.2
            have hbun_heq : HEq cbun.toIdeal bun' :=
              cst.toBundle_toIdeal P_pos _ ht_cur_pos k hk hwf.1 hwf.2.1 hwf.2.2.1 hwf.2.2.2 hwf'.1 hwf'.2.1 hwf'.2.2.1 hwf'.2.2.2
            have htr_proto_eq : oneTransitionProto a (pauliScheduleStrength (ν ^ 2) m₀ a (idx + 1)) ht_nxt_pos E_end
                ha_pos ha_le ha_pow cbun.toIdeal (fun q => p_pos (eA.symm q).1) (fun q => cst.zPrev (eA.symm q).1) =
                oneTransitionProto a (pauliScheduleStrength (ν ^ 2) m₀ a (idx + 1)) ht_nxt_pos E_end
                ha_pos ha_le ha_pow bun' (fun q => p_pos (eA.symm q).1) (fun q => cst.toIdeal.zPrev (eA.symm q).1) := by
              have haux : ∀ (G2 : ℕ) (hG : cst.groups.length = G2) (b2 : SavedGroupBundle n cst.active.card G2),
                  HEq cbun.toIdeal b2 →
                  oneTransitionProto a (pauliScheduleStrength (ν ^ 2) m₀ a (idx + 1)) ht_nxt_pos E_end
                    ha_pos ha_le ha_pow cbun.toIdeal (fun q => p_pos (eA.symm q).1) (fun q => cst.zPrev (eA.symm q).1) =
                  oneTransitionProto a (pauliScheduleStrength (ν ^ 2) m₀ a (idx + 1)) ht_nxt_pos E_end
                    ha_pos ha_le ha_pow b2 (fun q => p_pos (eA.symm q).1) (fun q => cst.toIdeal.zPrev (eA.symm q).1) := by
                intro G2 hG b2 hb; subst hG; rw [eq_of_heq hb]; rfl
              exact haux _ (List.length_map _).symm bun' hbun_heq
            have hM_le : ∀ k' (q : Fin (oneTransitionS (pauliScheduleStrength (ν ^ 2) m₀ a (idx + 1)) cbun.toIdeal k')),
                oneTransitionM (pauliScheduleStrength (ν ^ 2) m₀ a (idx + 1)) cbun.toIdeal k' q ≤ M_max := fun k' q => by
              refine le_trans ?_ hM_max
              refine max_le (le_max_left 1 _) (le_trans (Nat.ceil_mono ?_) (le_max_right 1 _))
              refine div_le_div₀ (by positivity) (Real.sqrt_le_sqrt ?_) ht_min_pos ?_
              · unfold oneTransitionN; split_ifs
                · exact_mod_cast (hwf_st.2.1 _).2.1
                · exact_mod_cast hL_nxt cst.active.card hm_act_le
              · split_ifs; exact (ht_bds idx).1; exact (ht_bds (idx + 1)).1
            have hd0 : ∀ q : Fin cst.active.card, |p_pos (eA.symm q).1 / cst.zPrev (eA.symm q).1| ≤ 2 :=
              fun q => hwf_st.2.2 (eA.symm q).1 (eA.symm q).2
            have hnext_wf : ∀ (τ₁ : AdaptiveBatchProtocol.Transcript (compiledOneTransitionProto sk hm_act a
                (pauliScheduleStrength (ν ^ 2) m₀ a (idx + 1)) ht_nxt_pos E_end ha_pos ha_le ha_pow cbun
                (fun q => p_pos (eA.symm q).1) (fun q => cst.zPrev (eA.symm q).1) hαs hαp p_bits)),
                let out := AdaptiveBatchProtocol.transcriptOut τ₁
                let passedSet : Finset (Fin m₀) := cst.active.filter fun i => if hi : i ∈ cst.active then out.passed (eA ⟨i, hi⟩) = true else false
                cstWf (2 ^ 0)
                  { active := passedSet
                    groups := [⟨cst.active.card, out.outCircuit⟩]
                    hgrp_pos := fun g => by fin_cases g; exact hm_act
                    assign := fun i hi => ⟨⟨0, by simp⟩, eA ⟨i, (Finset.mem_filter.mp hi).1⟩⟩
                    zPrev := fun i => if hi : i ∈ cst.active then out.zNew (eA ⟨i, hi⟩) else cst.zPrev i } := by
              intro τ₁ out passedSet
              unfold compiledOneTransitionProto at τ₁
              obtain ⟨τh, τb, heq⟩ := protoBind_transcriptOut_exists _ _ τ₁
              obtain ⟨τb', heqb⟩ := protoMap_transcriptOut_exists _ _ τb
              have hout_eq : out =
                  { outCircuit := compiledOneTransitionBuildCircuit a (pauliScheduleStrength (ν ^ 2) m₀ a (idx + 1)) ht_nxt_pos ha_pos ha_le ha_pow cbun (fun q => p_pos (eA.symm q).1) (fun q => cst.zPrev (eA.symm q).1) (AdaptiveBatchProtocol.transcriptOut τh)
                    zNew := fun q => (pauliV a E_end : ℝ)⁻¹ * ∑ r' : Fin (pauliV a E_end), bellPauliSign (cbun.P_pos q) (AdaptiveBatchProtocol.transcriptOut τb' r') / 4
                    passed := fun q => decide (p_pos (eA.symm q).1 / 2 ≤ |(pauliV a E_end : ℝ)⁻¹ * ∑ r' : Fin (pauliV a E_end), bellPauliSign (cbun.P_pos q) (AdaptiveBatchProtocol.transcriptOut τb' r') / 4|) } := by
                dsimp only [out]; exact heq.trans heqb
              refine ⟨by simp, ?_, ?_⟩
              · intro g; fin_cases g
                refine ⟨hm_act_le.trans hm₀_le, ?_, ?_, ?_, ?_⟩
                · change out.outCircuit.L ≤ L_max; rw [hout_eq]; exact hL_nxt cst.active.card hm_act_le
                · change out.outCircuit.nMix ≤ pauliS a; rw [hout_eq]; simp [compiledOneTransitionBuildCircuit, pauliS]
                · change t_min ≤ out.outCircuit.u; rw [hout_eq]; exact (ht_bds (idx + 1)).1
                · change out.outCircuit.u ≤ 1; rw [hout_eq]; exact (ht_bds (idx + 1)).2.trans hphi_le1
              · intro i hi
                have hiA := (Finset.mem_filter.mp hi).1
                have hpass := (Finset.mem_filter.mp hi).2
                simp only [dite_eq_left hiA] at hpass
                change |p_pos i / (if hi : i ∈ cst.active then out.zNew (eA ⟨i, hi⟩) else cst.zPrev i)| ≤ 2
                rw [dite_eq_left hiA, hout_eq]
                rw [hout_eq] at hpass
                dsimp only at hpass ⊢
                have hz_ge : p_pos i / 2 ≤ |(pauliV a E_end : ℝ)⁻¹ * ∑ r', bellPauliSign (cbun.P_pos (eA ⟨i, hiA⟩)) (AdaptiveBatchProtocol.transcriptOut τb' r') / 4| := by
                  have h1 := of_decide_eq_true hpass
                  simpa [eA, Equiv.symm_apply_apply] using h1
                have hp0 := hp_pos i
                rw [abs_div, abs_of_pos hp0, div_le_iff₀ (by linarith)]
                linarith
            constructor
            · intro τ
              cases isFinal
              · have hc_eq := compiledRetryTreeSubProto_zero_pos_false sk P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos hαs hαp p_bits idx E_end cst hne hwf ht_cur_pos ht_nxt_pos
                have hcop := transcriptCopies_le_nat_of_proto_eq hc_eq (subCap 0 G_in false E_end) (fun τ' => by
                  refine (protoBind_transcriptCopies_le (C₁ := cst.groups.length * pauliN a + pauliN a + 2 * pauliV a E_end) (C₂ := 0) _ _
                    (fun τ₁ => compiledOneTransitionProto_copies_le sk hm_act a _ ht_nxt_pos E_end ha_pos ha_le ha_pow cbun _ _ hαs hαp p_bits τ₁)
                    (fun _ _ => by simp [AdaptiveBatchProtocol.transcriptCopies]) τ').trans ?_
                  rw [hsubCap_zero]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
                  have := Nat.mul_le_mul_right (pauliN a) hwf_st.1; omega) τ
                have hout_p := forall_transcriptOut_of_proto_eq hc_eq
                  (fun o => cstWf (2 ^ 0) o.passedState ∧ o.missed ⊆ cst.active) (fun τ' => by
                    obtain ⟨τ₁, _, heq⟩ := protoBind_transcriptOut_exists _ _ τ'
                    rw [heq]; exact ⟨hnext_wf τ₁, Finset.sdiff_subset⟩) τ
                exact ⟨hcop, hout_p.1, hout_p.2⟩
              · have hc_eq := compiledRetryTreeSubProto_zero_pos_true sk P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos hαs hαp p_bits idx E_end cst hne hwf ht_cur_pos ht_nxt_pos
                have hcop := transcriptCopies_le_nat_of_proto_eq hc_eq (subCap 0 G_in true E_end) (fun τ' => by
                  refine (protoBind_transcriptCopies_le (C₁ := cst.groups.length * pauliN a + pauliN a + 2 * pauliV a E_end)
                    (C₂ := pauliV a ν) _ _
                    (fun τ₁ => compiledOneTransitionProto_copies_le sk hm_act a _ ht_nxt_pos E_end ha_pos ha_le ha_pow cbun _ _ hαs hαp p_bits τ₁)
                    (fun _ τ₂ => by
                      rw [protoMap_transcriptCopies]
                      exact (protoRepeat_copies_le (pauliV a ν) _ (C := 1)
                        (fun τr => CompiledPauliSavedCircuit.compiledReadoutProto_copies sk hm_act _ hαs p_bits τr) _).trans_eq (by ring)) τ').trans ?_
                  rw [hsubCap_zero]; simp only [↓reduceIte]
                  have := Nat.mul_le_mul_right (pauliN a) hwf_st.1; omega) τ
                have hout_p := forall_transcriptOut_of_proto_eq hc_eq
                  (fun o => cstWf (2 ^ 0) o.passedState ∧ o.missed ⊆ cst.active) (fun τ' => by
                    obtain ⟨τ₁, τ₂, heq⟩ := protoBind_transcriptOut_exists _ _ τ'
                    rw [heq, protoMap_transcriptOut]; exact ⟨hnext_wf τ₁, Finset.sdiff_subset⟩) τ
                exact ⟨hcop, hout_p.1, hout_p.2⟩
            · intro ρ
              have htr_tv := compiledOneTransitionProto_tv sk hm_act hG_pos a (pauliScheduleStrength (ν ^ 2) m₀ a (idx + 1))
                ht_nxt_pos E_end ha_pos ha_le ha_pow cbun (fun q => p_pos (eA.symm q).1) (fun q => cst.zPrev (eA.symm q).1)
                hαs hαp p_bits ht_min_pos (hm_act_le.trans hm₀_le) (fun g => (hwf_st.2.1 g).1)
                (fun g => (hwf_st.2.1 g).2.1) (hL_nxt cst.active.card hm_act_le) (fun g => (hwf_st.2.1 g).2.2.1)
                (ht_bds idx).1 (ht_bds (idx + 1)).1 ((ht_bds (idx + 1)).2.trans hphi_le1) hM_le hd0 ρ
              rw [htr_proto_eq] at htr_tv
              have hG_le : ((cst.groups.length * pauliN a + pauliN a + 2 * pauliV a E_end : ℕ) : ℝ) * ε_c ≤
                  ((G_in * pauliN a + pauliN a + 2 * pauliV a E_end : ℕ) : ℝ) * ε_c := by
                refine mul_le_mul_of_nonneg_right ?_ hεc_nn
                exact_mod_cast (show cst.groups.length * pauliN a + pauliN a + 2 * pauliV a E_end ≤
                  G_in * pauliN a + pauliN a + 2 * pauliV a E_end by
                    have := Nat.mul_le_mul_right (pauliN a) hwf_st.1; omega)
              have htr_tv' := htr_tv.mono hG_le
              have hst_toIdeal : ∀ (out : CompiledTransitionAttemptOut n cst.active.card),
                  let passedSet : Finset (Fin m₀) := cst.active.filter fun i => if hi : i ∈ cst.active then out.passed (eA ⟨i, hi⟩) = true else false
                  ({ active := passedSet, groups := [⟨cst.active.card, out.outCircuit⟩],
                     hgrp_pos := fun g => by fin_cases g; exact hm_act
                     assign := fun i hi => ⟨⟨0, by simp⟩, eA ⟨i, (Finset.mem_filter.mp hi).1⟩⟩
                     zPrev := fun i => if hi : i ∈ cst.active then out.zNew (eA ⟨i, hi⟩) else cst.zPrev i } : CompiledRetryTreeState n m₀).toIdeal =
                  { active := passedSet, groups := [⟨cst.active.card, out.outCircuit.toIdeal⟩],
                    assign := fun i hi => ⟨⟨0, by simp⟩, eA ⟨i, (Finset.mem_filter.mp hi).1⟩⟩
                    zPrev := fun i => if hi : i ∈ cst.active then out.zNew (eA ⟨i, hi⟩) else cst.zPrev i } := fun out => by
                refine RetryTreeState.ext_eq rfl (by simp [CompiledRetryTreeState.toIdeal]) (fun i h1 h2 => ?_) rfl
                exact CompiledRetryTreeState.toIdeal_assign_val _ i h1
              cases isFinal
              · have hc_eq := compiledRetryTreeSubProto_zero_pos_false sk P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos hαs hαp p_bits idx E_end cst hne hwf ht_cur_pos ht_nxt_pos
                have hi_eq := retryTreeSubProto_zero_pos_false P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos idx E_end cst.toIdeal hne hwf' ht_cur_pos ht_nxt_pos
                refine ProtoOutTVLe.of_proto_eq hc_eq hi_eq ?_
                refine (ProtoOutTVLe.protoBind (ε₂ := 0) htr_tv' (fun τ₁ => ?_)).mono ?_
                · intro f _ _
                  rw [halt_probExpect (f := fun o : CompiledRetryTreeOut n m₀ => f o.toIdeal), halt_probExpect (f := f)]
                  have h_eq : ∀ {x y : RetryTreeOut n m₀}, x = y → |f x - f y| ≤ 0 := fun h => by rw [h, sub_self, abs_zero]
                  refine h_eq ?_
                  dsimp only [CompiledRetryTreeOut.toIdeal]
                  exact congrArg (fun ps => RetryTreeOut.mk ps _ _) (hst_toIdeal _)
                · rw [hsubCap_zero]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; push_cast; linarith
              · have hc_eq := compiledRetryTreeSubProto_zero_pos_true sk P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos hαs hαp p_bits idx E_end cst hne hwf ht_cur_pos ht_nxt_pos
                have hi_eq := retryTreeSubProto_zero_pos_true P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos idx E_end cst.toIdeal hne hwf' ht_cur_pos ht_nxt_pos
                refine ProtoOutTVLe.of_proto_eq hc_eq hi_eq ?_
                refine (ProtoOutTVLe.protoBind (ε₂ := (pauliV a ν : ℝ) * ε_c) htr_tv' (fun τ₁ => ?_)).mono ?_
                · have hnw := hnext_wf τ₁
                  have hread := (AdaptiveBatchProtocol.transcriptOut τ₁).outCircuit.compiledReadoutProto_tv sk hm_act hαs p_bits ρ
                  have hread_le : ((AdaptiveBatchProtocol.transcriptOut τ₁).outCircuit.nMix : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)) +
                      ((AdaptiveBatchProtocol.transcriptOut τ₁).outCircuit.L : ℝ) * (α_slot + 2 * (cst.active.card : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ))) ≤ ε_c := by
                    have hgp := hnw.2.1 ⟨0, by simp⟩
                    have h1 : ((AdaptiveBatchProtocol.transcriptOut τ₁).outCircuit.nMix : ℝ) ≤ (pauliS a : ℝ) := by exact_mod_cast hgp.2.2.1
                    have h2 : ((AdaptiveBatchProtocol.transcriptOut τ₁).outCircuit.L : ℝ) ≤ (L_max : ℝ) := by exact_mod_cast hgp.2.1
                    have h3 : (cst.active.card : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast hm_act_le.trans hm₀_le
                    have hLm : ((AdaptiveBatchProtocol.transcriptOut τ₁).outCircuit.L : ℝ) * (cst.active.card : ℝ) ≤ (L_max : ℝ) * (m_max : ℝ) :=
                      mul_le_mul h2 h3 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
                    dsimp only [ε_c, pauliCopyTVErr]
                    nlinarith [h1, h2, hLm, hαs, hαp,
                      show (0 : ℝ) ≤ (2 : ℝ) ^ (-(p_bits : ℝ)) by positivity,
                      show (0 : ℝ) ≤ ((L_max : ℝ) + (64 * (m_max : ℝ) * (pauliS a : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ)) + (m_max : ℝ) * (L_max : ℝ) * (M_max : ℝ)) * (2 : ℝ) ^ (-(p_bits : ℝ)) by positivity,
                      show (0 : ℝ) ≤ (L_max : ℝ) * α_pulse by positivity]
                  have hrep := ProtoOutTVLe.protoRepeat (hread.mono hread_le) (pauliV a ν)
                  exact ProtoOutTVLe.protoMap (π' := CompiledRetryTreeOut.toIdeal) hrep (fun reads => by
                    dsimp only [CompiledRetryTreeOut.toIdeal]; congr 1)
                · rw [hsubCap_zero]; simp only [↓reduceIte]; push_cast; ring_nf; exact le_rfl
          · -- `¬ hwf`: both halt with identical empty state and `missed = cst.active`!
            have hwf' := mt hwf_iff.mpr hwf
            have hc_eq := compiledRetryTreeSubProto_zero_neg_wf sk P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos hαs hαp p_bits idx isFinal E_end cst hne hwf
            have hi_eq := retryTreeSubProto_zero_neg_wf P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos idx isFinal E_end cst.toIdeal hne hwf'
            refine ⟨fun τ => ?_, fun ρ => ?_⟩
            · have h1 := transcriptCopies_le_nat_of_proto_eq hc_eq (subCap 0 G_in isFinal E_end) (fun _ => by simp [AdaptiveBatchProtocol.transcriptCopies]) τ
              have h2 := forall_transcriptOut_of_proto_eq hc_eq (fun o => cstWf (2 ^ 0) o.passedState ∧ o.missed ⊆ cst.active)
                (fun _ => ⟨hcstWf_empty _ _, Subset.rfl⟩) τ
              exact ⟨h1, h2.1, h2.2⟩
            · refine ProtoOutTVLe.of_proto_eq hc_eq hi_eq (fun f _ _ => ?_)
              rw [halt_probExpect (f := fun o : CompiledRetryTreeOut n m₀ => f o.toIdeal), halt_probExpect (f := f)]
              have h_eq : ∀ {x y : RetryTreeOut n m₀}, x = y → |f x - f y| ≤ Nat.cast (R := ℝ) (subCap 0 G_in isFinal E_end) * ε_c :=
                fun h => by rw [h, sub_self, abs_zero]; positivity
              refine h_eq ?_
              dsimp only [CompiledRetryTreeOut.toIdeal]
              have hst :
                  ({ active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g
                     assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrev := cst.zPrev } : CompiledRetryTreeState n m₀).toIdeal =
                  { active := ∅, groups := [], assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrev := cst.toIdeal.zPrev } :=
                RetryTreeState.ext_eq rfl rfl (fun _ h => (Finset.notMem_empty _ h).elim) rfl
              exact congrArg (fun ps => RetryTreeOut.mk ps _ _) hst
        · -- `¬ hne`: both halt with identical empty state!
          have hc_eq := compiledRetryTreeSubProto_zero_neg_ne sk P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos hαs hαp p_bits idx isFinal E_end cst hne
          have hi_eq := retryTreeSubProto_zero_neg_ne P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos idx isFinal E_end cst.toIdeal hne
          refine ⟨fun τ => ?_, fun ρ => ?_⟩
          · have h1 := transcriptCopies_le_nat_of_proto_eq hc_eq (subCap 0 G_in isFinal E_end) (fun _ => by simp [AdaptiveBatchProtocol.transcriptCopies]) τ
            have h2 := forall_transcriptOut_of_proto_eq hc_eq (fun o => cstWf (2 ^ 0) o.passedState ∧ o.missed ⊆ cst.active)
              (fun _ => ⟨hcstWf_empty _ _, Finset.empty_subset _⟩) τ
            exact ⟨h1, h2.1, h2.2⟩
          · refine ProtoOutTVLe.of_proto_eq hc_eq hi_eq (fun f _ _ => ?_)
            rw [halt_probExpect (f := fun o : CompiledRetryTreeOut n m₀ => f o.toIdeal), halt_probExpect (f := f)]
            dsimp only [CompiledRetryTreeOut.toIdeal]
            have hst :
                ({ active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g
                   assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrev := cst.zPrev } : CompiledRetryTreeState n m₀).toIdeal =
                { active := ∅, groups := [], assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrev := cst.toIdeal.zPrev } :=
              RetryTreeState.ext_eq rfl rfl (fun _ h => (Finset.notMem_empty _ h).elim) rfl
            rw [hst, sub_self, abs_zero]; positivity
    | succ r ih =>
        intro idx isFinal E_end G_in cst hwf_st
        -- Quarter helper from `ih`
        let cSub := compiledRetryTreeSubProto sk P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos hαs hαp p_bits r
        let iSub := retryTreeSubProto P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos r
        let cQ := compiledRetryTreeQuarter cSub
        let iQ := retryTreeQuarter iSub
        have hQ_all : ∀ (qIdx : ℕ) (qFin : Bool) (qE Gq : ℕ) (qSt : CompiledRetryTreeState n m₀),
            cstWf Gq qSt →
            (∀ τ : AdaptiveBatchProtocol.Transcript (cQ qIdx qFin qE qSt),
              AdaptiveBatchProtocol.transcriptCopies τ ≤ subCap r Gq qFin qE + subCap r Gq qFin qE ∧
              cstWf (2 ^ (r + 1)) (AdaptiveBatchProtocol.transcriptOut τ).passedState ∧
              (AdaptiveBatchProtocol.transcriptOut τ).missed ⊆ qSt.active) ∧
            ∀ ρ : MState (QubitVec n),
              ProtoOutTVLe CompiledRetryTreeOut.toIdeal (cQ qIdx qFin qE qSt) (iQ qIdx qFin qE qSt.toIdeal)
                (AdaptiveBatchProtocol.iidSupply ρ) (((subCap r Gq qFin qE + subCap r Gq qFin qE : ℕ) : ℝ) * ε_c) := by
          intro qIdx qFin qE Gq qSt hqwf
          by_cases hne : qSt.active.Nonempty
          · have hcQ : cQ qIdx qFin qE qSt = protoBind (cSub qIdx qFin qE qSt) fun o₁ =>
                let missSt : CompiledRetryTreeState n m₀ :=
                  if hsub : o₁.missed ⊆ qSt.active then qSt.restrict o₁.missed hsub
                  else { active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g, assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrev := qSt.zPrev }
                protoMap (fun o₂ =>
                  { passedState := o₁.passedState.merge o₂.passedState, missed := o₂.missed,
                    voteSign := fun i => match o₁.voteSign i with | some v => some v | none => o₂.voteSign i })
                  (cSub qIdx qFin qE missSt) := by dsimp only [cQ, compiledRetryTreeQuarter]; exact ite_eq_left hne
            have hiQ := retryTreeQuarter_pos iSub qIdx qFin qE qSt.toIdeal hne
            have hih1 := ih qIdx qFin qE Gq qSt hqwf
            refine ⟨fun τ => ?_, fun ρ => ?_⟩
            · have hcop := transcriptCopies_le_nat_of_proto_eq hcQ (subCap r Gq qFin qE + subCap r Gq qFin qE) (fun τ' =>
                protoBind_transcriptCopies_dep_le _ _ (fun τ₁ => (hih1.1 τ₁).1) (fun τ₁ τ₂ => by
                  rw [protoMap_transcriptCopies]
                  have hsub := (hih1.1 τ₁).2.2
                  have hmwf : cstWf Gq (if h : (AdaptiveBatchProtocol.transcriptOut τ₁).missed ⊆ qSt.active then
                      qSt.restrict (AdaptiveBatchProtocol.transcriptOut τ₁).missed h
                    else { active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g, assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrev := qSt.zPrev }) := by
                    rw [dite_eq_left hsub]; exact hcstWf_restrict _ _ _ hsub hqwf
                  exact ((ih qIdx qFin qE Gq _ hmwf).1 _).1) τ') τ
              have hout := forall_transcriptOut_of_proto_eq hcQ
                (fun o => cstWf (2 ^ (r + 1)) o.passedState ∧ o.missed ⊆ qSt.active) (fun τ' => by
                  obtain ⟨τ₁, τ₂, heq⟩ := protoBind_transcriptOut_exists _ _ τ'
                  obtain ⟨τ₂', heq2⟩ := protoMap_transcriptOut_exists _ _ τ₂
                  rw [heq, heq2]
                  have hsub := (hih1.1 τ₁).2.2
                  have hmwf : cstWf Gq (if h : (AdaptiveBatchProtocol.transcriptOut τ₁).missed ⊆ qSt.active then
                      qSt.restrict (AdaptiveBatchProtocol.transcriptOut τ₁).missed h
                    else { active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g, assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrev := qSt.zPrev }) := by
                    rw [dite_eq_left hsub]; exact hcstWf_restrict _ _ _ hsub hqwf
                  have h2 := (ih qIdx qFin qE Gq _ hmwf).1 τ₂'
                  refine ⟨?_, ?_⟩
                  · have hm := hcstWf_merge _ _ _ _ (hih1.1 τ₁).2.1 h2.2.1
                    rwa [show 2 ^ r + 2 ^ r = 2 ^ (r + 1) by rw [pow_succ']; ring] at hm
                  · have hact_eq : (if h : (AdaptiveBatchProtocol.transcriptOut τ₁).missed ⊆ qSt.active then
                        qSt.restrict (AdaptiveBatchProtocol.transcriptOut τ₁).missed h
                      else { active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g, assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrev := qSt.zPrev }).active =
                        (AdaptiveBatchProtocol.transcriptOut τ₁).missed := by rw [dite_eq_left hsub]; rfl
                    have h2m := h2.2.2
                    rw [hact_eq] at h2m
                    exact h2m.trans hsub) τ
              exact ⟨hcop, hout.1, hout.2⟩
            · refine ProtoOutTVLe.of_proto_eq hcQ hiQ ?_
              refine (ProtoOutTVLe.protoBind (ε₂ := Nat.cast (R := ℝ) (subCap r Gq qFin qE) * ε_c) (hih1.2 ρ) (fun τ₁ => ?_)).mono ?_
              · have hsub := (hih1.1 τ₁).2.2
                have hmwf : cstWf Gq (if h : (AdaptiveBatchProtocol.transcriptOut τ₁).missed ⊆ qSt.active then
                    qSt.restrict (AdaptiveBatchProtocol.transcriptOut τ₁).missed h
                  else { active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g, assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrev := qSt.zPrev }) := by
                  rw [dite_eq_left hsub]; exact hcstWf_restrict _ _ _ hsub hqwf
                have hih2 := (ih qIdx qFin qE Gq _ hmwf).2 ρ
                have hmiss_eq : (if h : (AdaptiveBatchProtocol.transcriptOut τ₁).missed ⊆ qSt.active then
                    qSt.restrict (AdaptiveBatchProtocol.transcriptOut τ₁).missed h
                  else { active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g, assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrev := qSt.zPrev }).toIdeal =
                    (if h : (AdaptiveBatchProtocol.transcriptOut τ₁).toIdeal.missed ⊆ qSt.toIdeal.active then
                      qSt.toIdeal.restrict (AdaptiveBatchProtocol.transcriptOut τ₁).toIdeal.missed h
                    else { active := ∅, groups := [], assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrev := qSt.toIdeal.zPrev }) := by
                  rw [dite_eq_left hsub, dite_eq_left (show (AdaptiveBatchProtocol.transcriptOut τ₁).toIdeal.missed ⊆ qSt.toIdeal.active from hsub)]
                  exact qSt.toIdeal_restrict _ hsub
                rw [hmiss_eq] at hih2
                exact ProtoOutTVLe.protoMap (π' := CompiledRetryTreeOut.toIdeal) hih2 (fun o₂ => by
                  dsimp only [CompiledRetryTreeOut.toIdeal]; congr 1; exact CompiledRetryTreeState.toIdeal_merge _ _)
              · push_cast; ring_nf; exact le_rfl
          · have hcQ : cQ qIdx qFin qE qSt = .halt
                { passedState := { active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g, assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrev := qSt.zPrev }
                  missed := ∅, voteSign := fun _ => none } := by dsimp only [cQ, compiledRetryTreeQuarter]; exact ite_eq_right hne
            have hiQ := retryTreeQuarter_neg iSub qIdx qFin qE qSt.toIdeal hne
            refine ⟨fun τ => ?_, fun ρ => ?_⟩
            · have h1 := transcriptCopies_le_nat_of_proto_eq hcQ (subCap r Gq qFin qE + subCap r Gq qFin qE) (fun _ => by simp [AdaptiveBatchProtocol.transcriptCopies]) τ
              have h2 := forall_transcriptOut_of_proto_eq hcQ (fun o => cstWf (2 ^ (r + 1)) o.passedState ∧ o.missed ⊆ qSt.active)
                (fun _ => ⟨hcstWf_empty _ _, Finset.empty_subset _⟩) τ
              exact ⟨h1, h2.1, h2.2⟩
            · refine ProtoOutTVLe.of_proto_eq hcQ hiQ (fun f _ _ => ?_)
              rw [halt_probExpect (f := fun o : CompiledRetryTreeOut n m₀ => f o.toIdeal), halt_probExpect (f := f)]
              dsimp only [CompiledRetryTreeOut.toIdeal]
              have hst :
                  ({ active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g
                     assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrev := qSt.zPrev } : CompiledRetryTreeState n m₀).toIdeal =
                  { active := ∅, groups := [], assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrev := qSt.toIdeal.zPrev } :=
                RetryTreeState.ext_eq rfl rfl (fun _ h => (Finset.notMem_empty _ h).elim) rfl
              rw [hst, sub_self, abs_zero]; positivity
        -- Chain 4 quarters using `hQ_all`!
        have hc_succ : compiledRetryTreeSubProto sk P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos hαs hαp p_bits (r + 1) idx isFinal E_end cst =
            protoBind (cQ idx false (2 ^ (r + 1)) cst) fun o0 =>
            protoBind (cQ (idx + 4 ^ r) false (2 ^ (r + 1)) o0.passedState) fun o1 =>
            protoBind (cQ (idx + 2 * 4 ^ r) false (2 ^ (r + 1)) o1.passedState) fun o2 =>
            protoMap (fun o3 => CompiledRetryTreeOut.mk o3.passedState (o0.missed ∪ o1.missed ∪ o2.missed ∪ o3.missed) o3.voteSign)
              (cQ (idx + 3 * 4 ^ r) isFinal E_end o2.passedState) := rfl
        have hi_succ := retryTreeSubProto_succ P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos r idx isFinal E_end cst.toIdeal
        refine ⟨fun τ => ?_, fun ρ => ?_⟩
        · have hinv := compiledRetryTree_fourQuarters_inv cQ _ idx r E_end G_in isFinal cst cstWf
            (fun Gq qFin qE => subCap r Gq qFin qE + subCap r Gq qFin qE) hc_succ
            (fun qIdx' qFin' qE' Gq' curSt' hwf' => (hQ_all qIdx' qFin' qE' Gq' curSt' hwf').1)
            (fun qIdx' qFin' qE' curSt' τQ => compiledRetryTreeQuarter_active_sub cSub
              (fun qI qF qE'' qS t => compiledRetryTreeSubProto_active_sub sk P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos hαs hαp p_bits r qI qF qE'' qS t)
              qIdx' qFin' qE' curSt' τQ)
            hwf_st τ
          exact ⟨by rw [hsubCap_succ]; have := hinv.1; omega, hinv.2.1, hinv.2.2⟩
        · refine (compiledRetryTree_fourQuarters_tv cQ iQ _ _ idx r E_end G_in isFinal cst cstWf
            (fun Gq qFin qE => ((subCap r Gq qFin qE + subCap r Gq qFin qE : ℕ) : ℝ) * ε_c)
            (AdaptiveBatchProtocol.iidSupply ρ) hc_succ hi_succ
            (fun qIdx' qFin' qE' Gq' curSt' hwf' τQ => ((hQ_all qIdx' qFin' qE' Gq' curSt' hwf').1 τQ).2.1)
            (fun qIdx' qFin' qE' Gq' curSt' hwf' => (hQ_all qIdx' qFin' qE' Gq' curSt' hwf').2 ρ)
            hwf_st).mono ?_
          rw [hsubCap_succ]; push_cast; ring_nf; exact le_rfl
  -- Exact numeric cap `2 * pauliV a ν + subCap R 1 true ν ≤ 11 * pauliN a * ν ^ 3`!
  have hsubCap_eq : ∀ (r G_in : ℕ) (isFinal : Bool) (E_end : ℕ), 1 ≤ E_end →
      subCap r G_in isFinal E_end ≤
        pauliN a * (2 ^ r) ^ 3 +
        3 * ∑ j ∈ Finset.range r, 8 ^ (r - (j + 1)) * (2 * 2 ^ (j + 1) * (2 ^ (j + 1) * pauliV a 1) + (2 ^ (j + 1)) ^ 2 * pauliN a) +
        (2 ^ r * G_in * pauliN a + 2 * 2 ^ r * (E_end * pauliV a 1) + if isFinal then 2 ^ r * (ν * pauliV a 1) else 0) := by
    intro r; induction r with
    | zero =>
        intro G_in isFinal E_end hE
        rw [hsubCap_zero]
        have h1 := hV_mul E_end hE
        have h2 := hV_mul ν (by omega)
        split_ifs <;> simp <;> omega
    | succ r ih =>
        intro G_in isFinal E_end hE
        have hkpos : 1 ≤ 2 ^ (r + 1) := Nat.one_le_pow _ 2 (by norm_num)
        have h0 := ih G_in false (2 ^ (r + 1)) hkpos
        have h1 := ih (2 ^ (r + 1)) false (2 ^ (r + 1)) hkpos
        have h3 := ih (2 ^ (r + 1)) isFinal E_end hE
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h0 h1
        have hsum_split : ∑ j ∈ Finset.range (r + 1),
            8 ^ (r + 1 - (j + 1)) * (2 * 2 ^ (j + 1) * (2 ^ (j + 1) * pauliV a 1) + (2 ^ (j + 1)) ^ 2 * pauliN a) =
            8 * (∑ j ∈ Finset.range r, 8 ^ (r - (j + 1)) * (2 * 2 ^ (j + 1) * (2 ^ (j + 1) * pauliV a 1) + (2 ^ (j + 1)) ^ 2 * pauliN a)) +
            (2 * 2 ^ (r + 1) * (2 ^ (r + 1) * pauliV a 1) + (2 ^ (r + 1)) ^ 2 * pauliN a) := by
          rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun j hj => ?_
          have hlt := Finset.mem_range.mp hj
          rw [show r + 1 - (j + 1) = (r - (j + 1)) + 1 by omega, pow_succ', mul_assoc]
        have h8p : (2 ^ (r + 1)) ^ 3 = 8 * (2 ^ r) ^ 3 := by rw [pow_succ' 2 r, mul_pow]; ring
        have h2r : 2 ^ (r + 1) = 2 * 2 ^ r := pow_succ' 2 r
        split_ifs at h3 ⊢
        · calc subCap (r + 1) G_in isFinal E_end
              = (subCap r G_in false (2 ^ (r + 1)) + subCap r G_in false (2 ^ (r + 1))) +
                2 * (subCap r (2 ^ (r + 1)) false (2 ^ (r + 1)) + subCap r (2 ^ (r + 1)) false (2 ^ (r + 1))) +
                (subCap r (2 ^ (r + 1)) isFinal E_end + subCap r (2 ^ (r + 1)) isFinal E_end) := hsubCap_succ _ _ _ _
            _ ≤ 2 * (pauliN a * (2 ^ r) ^ 3 +
                  3 * ∑ j ∈ Finset.range r, 8 ^ (r - (j + 1)) * (2 * 2 ^ (j + 1) * (2 ^ (j + 1) * pauliV a 1) + (2 ^ (j + 1)) ^ 2 * pauliN a) +
                  (2 ^ r * G_in * pauliN a + 2 * 2 ^ r * (2 ^ (r + 1) * pauliV a 1))) +
                4 * (pauliN a * (2 ^ r) ^ 3 +
                  3 * ∑ j ∈ Finset.range r, 8 ^ (r - (j + 1)) * (2 * 2 ^ (j + 1) * (2 ^ (j + 1) * pauliV a 1) + (2 ^ (j + 1)) ^ 2 * pauliN a) +
                  (2 ^ r * 2 ^ (r + 1) * pauliN a + 2 * 2 ^ r * (2 ^ (r + 1) * pauliV a 1))) +
                2 * (pauliN a * (2 ^ r) ^ 3 +
                  3 * ∑ j ∈ Finset.range r, 8 ^ (r - (j + 1)) * (2 * 2 ^ (j + 1) * (2 ^ (j + 1) * pauliV a 1) + (2 ^ (j + 1)) ^ 2 * pauliN a) +
                  (2 ^ r * 2 ^ (r + 1) * pauliN a + 2 * 2 ^ r * (E_end * pauliV a 1) + 2 ^ r * (ν * pauliV a 1))) := by linarith [h0, h1, h3]
            _ = _ := by rw [hsum_split, h8p, h2r]; ring
        · calc subCap (r + 1) G_in isFinal E_end
              = (subCap r G_in false (2 ^ (r + 1)) + subCap r G_in false (2 ^ (r + 1))) +
                2 * (subCap r (2 ^ (r + 1)) false (2 ^ (r + 1)) + subCap r (2 ^ (r + 1)) false (2 ^ (r + 1))) +
                (subCap r (2 ^ (r + 1)) isFinal E_end + subCap r (2 ^ (r + 1)) isFinal E_end) := hsubCap_succ _ _ _ _
            _ ≤ 2 * (pauliN a * (2 ^ r) ^ 3 +
                  3 * ∑ j ∈ Finset.range r, 8 ^ (r - (j + 1)) * (2 * 2 ^ (j + 1) * (2 ^ (j + 1) * pauliV a 1) + (2 ^ (j + 1)) ^ 2 * pauliN a) +
                  (2 ^ r * G_in * pauliN a + 2 * 2 ^ r * (2 ^ (r + 1) * pauliV a 1))) +
                4 * (pauliN a * (2 ^ r) ^ 3 +
                  3 * ∑ j ∈ Finset.range r, 8 ^ (r - (j + 1)) * (2 * 2 ^ (j + 1) * (2 ^ (j + 1) * pauliV a 1) + (2 ^ (j + 1)) ^ 2 * pauliN a) +
                  (2 ^ r * 2 ^ (r + 1) * pauliN a + 2 * 2 ^ r * (2 ^ (r + 1) * pauliV a 1))) +
                2 * (pauliN a * (2 ^ r) ^ 3 +
                  3 * ∑ j ∈ Finset.range r, 8 ^ (r - (j + 1)) * (2 * 2 ^ (j + 1) * (2 ^ (j + 1) * pauliV a 1) + (2 ^ (j + 1)) ^ 2 * pauliN a) +
                  (2 ^ r * 2 ^ (r + 1) * pauliN a + 2 * 2 ^ r * (E_end * pauliV a 1) + 0)) := by linarith [h0, h1, h3]
            _ = _ := by rw [hsum_split, h8p, h2r]; ring
  have hcap_11 : 2 * pauliV a ν + subCap R 1 true ν ≤ 11 * pauliN a * ν ^ 3 := by
    have hsc := hsubCap_eq R 1 true ν (by omega)
    simp only [↓reduceIte, mul_one] at hsc
    have hVν := hV_mul ν (by omega)
    have hterm_le : ∀ j ∈ Finset.range R,
        8 ^ (R - (j + 1)) * (2 * 2 ^ (j + 1) * (2 ^ (j + 1) * pauliV a 1) + (2 ^ (j + 1)) ^ 2 * pauliN a) ≤
        2 * (pauliN a * (ν ^ 3 / 2 ^ (j + 1))) := by
      intro j hj
      have hlt := Finset.mem_range.mp hj
      have hmid : 2 * 2 ^ (j + 1) * (2 ^ (j + 1) * pauliV a 1) + (2 ^ (j + 1)) ^ 2 * pauliN a ≤
          2 * ((2 ^ (j + 1)) ^ 2 * pauliN a) := by nlinarith [h2V1]
      have hdiv : 2 ^ (j + 1) ∣ ν ^ 3 := by
        have h1 : 2 ^ (j + 1) ∣ ν := Nat.pow_dvd_pow 2 hlt
        exact dvd_trans h1 (dvd_pow_self ν (by norm_num : 3 ≠ 0))
      have hpow_eq : 8 ^ (R - (j + 1)) * (2 ^ (j + 1)) ^ 2 = ν ^ 3 / 2 ^ (j + 1) := by
        refine (Nat.div_eq_of_eq_mul_left (pow_pos (by norm_num) _) ?_).symm
        calc ν ^ 3 = (2 ^ R) ^ 3 := rfl
          _ = 8 ^ R := by rw [← pow_mul, mul_comm R 3, pow_mul]; norm_num
          _ = 8 ^ (R - (j + 1) + (j + 1)) := by congr 1; omega
          _ = 8 ^ (R - (j + 1)) * 8 ^ (j + 1) := pow_add _ _ _
          _ = 8 ^ (R - (j + 1)) * ((2 ^ (j + 1)) ^ 2 * 2 ^ (j + 1)) := by
              congr 1; rw [← pow_succ, ← pow_mul, mul_comm (j + 1) 3, pow_mul]; norm_num
          _ = (8 ^ (R - (j + 1)) * (2 ^ (j + 1)) ^ 2) * 2 ^ (j + 1) := by ring
      calc 8 ^ (R - (j + 1)) * (2 * 2 ^ (j + 1) * (2 ^ (j + 1) * pauliV a 1) + (2 ^ (j + 1)) ^ 2 * pauliN a)
          ≤ 8 ^ (R - (j + 1)) * (2 * ((2 ^ (j + 1)) ^ 2 * pauliN a)) := Nat.mul_le_mul_left _ hmid
        _ = 2 * (pauliN a * (8 ^ (R - (j + 1)) * (2 ^ (j + 1)) ^ 2)) := by ring
        _ = 2 * (pauliN a * (ν ^ 3 / 2 ^ (j + 1))) := by rw [hpow_eq]
    have hsum_geo : ∑ j ∈ Finset.range R, (ν ^ 3 / 2 ^ (j + 1)) ≤ ν ^ 3 := by
      have hreal : (∑ j ∈ Finset.range R, ((ν ^ 3 / 2 ^ (j + 1) : ℕ) : ℝ)) ≤ (ν ^ 3 : ℝ) := by
        have h1 : ∀ j ∈ Finset.range R, ((ν ^ 3 / 2 ^ (j + 1) : ℕ) : ℝ) ≤ (ν ^ 3 : ℝ) * (1 / (2 : ℝ) ^ (j + 1)) := fun j _ => by
          rw [mul_one_div, le_div_iff₀ (by positivity)]
          exact_mod_cast Nat.div_mul_le_self (ν ^ 3) (2 ^ (j + 1))
        have h2 : ∑ j ∈ Finset.range R, (1 / (2 : ℝ) ^ (j + 1)) ≤ 1 := by
          have hg : ∀ k' : ℕ, ∑ j ∈ Finset.range k', (1 / (2 : ℝ) ^ (j + 1)) = 1 - 1 / (2 : ℝ) ^ k' := by
            intro k'; induction k' with
            | zero => simp
            | succ k' ihk =>
                rw [Finset.sum_range_succ, ihk, pow_succ]
                have h2k : (0 : ℝ) < (2 : ℝ) ^ k' := by positivity
                field_simp [h2k.ne']; ring
          rw [hg R]; linarith [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ R by positivity]
        calc ∑ j ∈ Finset.range R, ((ν ^ 3 / 2 ^ (j + 1) : ℕ) : ℝ)
            ≤ ∑ j ∈ Finset.range R, (ν ^ 3 : ℝ) * (1 / (2 : ℝ) ^ (j + 1)) := Finset.sum_le_sum h1
          _ = (ν ^ 3 : ℝ) * ∑ j ∈ Finset.range R, (1 / (2 : ℝ) ^ (j + 1)) := (Finset.mul_sum _ _ _).symm
          _ ≤ (ν ^ 3 : ℝ) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = (ν ^ 3 : ℝ) := mul_one _
      exact_mod_cast hreal
    have hsum_int : ∑ j ∈ Finset.range R,
        8 ^ (R - (j + 1)) * (2 * 2 ^ (j + 1) * (2 ^ (j + 1) * pauliV a 1) + (2 ^ (j + 1)) ^ 2 * pauliN a) ≤
        2 * pauliN a * ν ^ 3 := by
      calc _ ≤ ∑ j ∈ Finset.range R, 2 * (pauliN a * (ν ^ 3 / 2 ^ (j + 1))) := Finset.sum_le_sum hterm_le
        _ = 2 * pauliN a * ∑ j ∈ Finset.range R, (ν ^ 3 / 2 ^ (j + 1)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ 2 * pauliN a * ν ^ 3 := Nat.mul_le_mul_left _ hsum_geo
    change subCap R 1 true ν ≤ pauliN a * ν ^ 3 +
        3 * ∑ j ∈ Finset.range R, 8 ^ (R - (j + 1)) * (2 * 2 ^ (j + 1) * (2 ^ (j + 1) * pauliV a 1) + (2 ^ (j + 1)) ^ 2 * pauliN a) +
        (ν * pauliN a + 2 * ν * (ν * pauliV a 1) + ν * (ν * pauliV a 1)) at hsc
    have hν2_le : ν ^ 2 ≤ ν ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have hν_le : ν ≤ ν ^ 3 := le_trans (by nlinarith) hν2_le
    have h1 : ν * pauliN a ≤ pauliN a * ν ^ 3 := by nlinarith [hν_le]
    have h2 : 2 * ν * (ν * pauliV a 1) ≤ pauliN a * ν ^ 3 := by
      have : 2 * ν * (ν * pauliV a 1) = (2 * pauliV a 1) * ν ^ 2 := by ring
      nlinarith [h2V1, hν2_le]
    have h3 : 2 * pauliV a ν + ν * (ν * pauliV a 1) ≤ 2 * (pauliN a * ν ^ 3) := by
      have : 2 * (ν * pauliV a 1) ≤ pauliN a * ν ^ 3 := by
        have : 2 * (ν * pauliV a 1) = (2 * pauliV a 1) * ν := by ring
        nlinarith [h2V1, hν_le]
      nlinarith [hVν, h2]
    linarith [hsc, hsum_int, h1, h2, h3]
  -- Assemble `compiledPauliRoundProto`!
  let C₀ := compiledColdStartCircuit P_pos (ν ^ 2) a hH1 hm₀ ha_pos k hk
  have hs1 : 1 ≤ pauliS a := (rotStep_bounds hpb.1 zero_lt_one le_rfl).1
  have hC0_L : C₀.L ≤ L_max := by
    have h0 := (ht_bds 0).2
    have h0' : pauliStartStrength (ν ^ 2) m₀ a ≤ pauliC1 * a := by
      simpa [pauliScheduleStrength, show 0 < ν ^ 2 by omega] using h0
    exact (pauliSlotCount_mono hk le_rfl (pauliStartStrength_spec hH1 hm₀ ha_pos).1.le h0').trans hL_max
  have hinit_wf : ∀ bellOuts : Fin (pauliV a ν) → (Fin n → Qubit × Qubit),
      let z₀ : Fin m₀ → ℝ := fun i => (pauliV a ν : ℝ)⁻¹ * ∑ s' : Fin (pauliV a ν), bellPauliSign (P_pos i) (bellOuts s') / 4
      let passed₀ : Finset (Fin m₀) := Finset.univ.filter fun i => p_pos i / 2 ≤ |z₀ i|
      cstWf 1
        { active := passed₀, groups := [⟨m₀, C₀⟩], hgrp_pos := fun g => by fin_cases g; exact hm₀
          assign := fun i _ => ⟨⟨0, by simp⟩, i⟩, zPrev := z₀ } := fun bellOuts => by
    refine ⟨by simp, ?_, ?_⟩
    · intro g; fin_cases g
      refine ⟨hm₀_le, hC0_L, hs1, ht_min_le, ?_⟩
      have h0 : pauliStartStrength (ν ^ 2) m₀ a ≤ pauliC1 * a := by
        simpa [pauliScheduleStrength, show 0 < ν ^ 2 by omega] using (ht_bds 0).2
      exact h0.trans hphi_le1
    · intro i hi
      have hz := (Finset.mem_filter.mp hi).2
      have hp0 := hp_pos i
      rw [abs_div, abs_of_pos hp0, div_le_iff₀ (by linarith)]
      linarith
  refine ⟨fun τ => ?_, fun ρ => ?_⟩
  · unfold prot compiledPauliRoundProto at τ
    refine (protoBind_transcriptCopies_dep_le (C₁ := 2 * pauliV a ν) (C₂ := subCap R 1 true ν) _ _
      (fun τ₀ => (protoRepeat_copies_le (pauliV a ν) _ (C := 2)
        (fun τb => C₀.compiledBellCompareProto_copies sk hm₀ hαp p_bits τb) τ₀).trans_eq (by ring))
      (fun τ₀ τ₁ => by
        rw [protoMap_transcriptCopies]
        exact ((hsub_all R 0 true ν 1 _ (hinit_wf (AdaptiveBatchProtocol.transcriptOut τ₀))).1 _).1) τ).trans hcap_11
  · unfold prot compiledPauliRoundProto pauliRoundProto
    have hDF0 : ∀ j : Fin C₀.nMix, ∑ i : Fin m₀, |C₀.fieldCoeffs j i| ≤ 0 := fun _ => by simp [C₀, compiledColdStartCircuit]
    have hbell0 := C₀.compiledBellCompareProto_tv sk hm₀ hαp p_bits hDF0 ρ
    have hbell0_le : (((C₀.nMix : ℝ) + (C₀.L : ℝ) + 0 + |C₀.lam| * (m₀ : ℝ) / 2) * (2 : ℝ) ^ (-(p_bits : ℝ)) +
        (C₀.L : ℝ) * α_pulse) ≤ 2 * ε_c := by
      have hlam0 : |C₀.lam| * (m₀ : ℝ) / 2 ≤ 2 * (m_max : ℝ) := by
        have hL1 : (1 : ℝ) ≤ Real.sqrt (C₀.L : ℝ) := by
          have : (1 : ℝ) ≤ (C₀.L : ℝ) := by exact_mod_cast C₀.hL
          simpa using Real.sqrt_le_sqrt this
        have hlam_nn : 0 ≤ C₀.lam := by unfold CompiledPauliSavedCircuit.lam; have := C₀.hu; positivity
        have hu1 : C₀.u ≤ 1 := by
          have h0 : pauliStartStrength (ν ^ 2) m₀ a ≤ pauliC1 * a := by
            simpa [pauliScheduleStrength, show 0 < ν ^ 2 by omega] using (ht_bds 0).2
          exact h0.trans hphi_le1
        have hlam_le2 : C₀.lam ≤ 2 := by unfold CompiledPauliSavedCircuit.lam; rw [div_le_iff₀ (by linarith)]; linarith
        rw [abs_of_nonneg hlam_nn]
        have : (m₀ : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast hm₀_le
        nlinarith
      have h1 : (C₀.nMix : ℝ) ≤ (pauliS a : ℝ) := by exact_mod_cast hs1
      have h2 : (C₀.L : ℝ) ≤ (L_max : ℝ) := by exact_mod_cast hC0_L
      have hle1 : (((C₀.nMix : ℝ) + (C₀.L : ℝ) + 0 + |C₀.lam| * (m₀ : ℝ) / 2) * (2 : ℝ) ^ (-(p_bits : ℝ)) +
          (C₀.L : ℝ) * α_pulse) ≤ ε_c := by
        dsimp only [ε_c, pauliCopyTVErr]
        nlinarith [h1, h2, hlam0, hαs, hαp,
          show (0 : ℝ) ≤ (2 : ℝ) ^ (-(p_bits : ℝ)) by positivity,
          show (0 : ℝ) ≤ (64 * (m_max : ℝ) * (pauliS a : ℝ) * Real.sqrt (L_max : ℝ) / t_min +
            (m_max : ℝ) * (L_max : ℝ) * (M_max : ℝ) + 2 * (L_max : ℝ) * (m_max : ℝ)) * (2 : ℝ) ^ (-(p_bits : ℝ)) by positivity,
          show (0 : ℝ) ≤ (L_max : ℝ) * α_slot by positivity,
          show (0 : ℝ) ≤ (L_max : ℝ) * α_pulse by positivity]
      linarith [hle1, hεc_nn]
    have hrep0 := ProtoOutTVLe.protoRepeat (hbell0.mono hbell0_le) (pauliV a ν)
    rw [compiledColdStartCircuit_toIdeal] at hrep0
    refine (ProtoOutTVLe.protoBind (ε₂ := Nat.cast (R := ℝ) (subCap R 1 true ν) * ε_c) (show ProtoOutTVLe id _ _ _ _ from hrep0) (fun τ₀ => ?_)).mono ?_
    · have hsub_tv := (hsub_all R 0 true ν 1 _ (hinit_wf (AdaptiveBatchProtocol.transcriptOut τ₀))).2 ρ
      have hinit_toIdeal :
          ({ active := Finset.univ.filter fun i => p_pos i / 2 ≤ |(pauliV a ν : ℝ)⁻¹ * ∑ s' : Fin (pauliV a ν), bellPauliSign (P_pos i) (AdaptiveBatchProtocol.transcriptOut τ₀ s') / 4|
             groups := [⟨m₀, C₀⟩], hgrp_pos := fun g => by fin_cases g; exact hm₀
             assign := fun i _ => ⟨⟨0, by simp⟩, i⟩
             zPrev := fun i => (pauliV a ν : ℝ)⁻¹ * ∑ s' : Fin (pauliV a ν), bellPauliSign (P_pos i) (AdaptiveBatchProtocol.transcriptOut τ₀ s') / 4 } : CompiledRetryTreeState n m₀).toIdeal =
          { active := Finset.univ.filter fun i => p_pos i / 2 ≤ |(pauliV a ν : ℝ)⁻¹ * ∑ s' : Fin (pauliV a ν), bellPauliSign (P_pos i) (AdaptiveBatchProtocol.transcriptOut τ₀ s') / 4|
            groups := [⟨m₀, coldStartCircuit P_pos (ν ^ 2) a hH1 hm₀ ha_pos k hk⟩]
            assign := fun i _ => ⟨⟨0, by simp⟩, i⟩
            zPrev := fun i => (pauliV a ν : ℝ)⁻¹ * ∑ s' : Fin (pauliV a ν), bellPauliSign (P_pos i) (AdaptiveBatchProtocol.transcriptOut τ₀ s') / 4 } := by
        refine RetryTreeState.ext_eq rfl (by simp only [CompiledRetryTreeState.toIdeal, List.map_cons, List.map_nil, C₀, compiledColdStartCircuit_toIdeal])
          (fun i h1 h2 => CompiledRetryTreeState.toIdeal_assign_val _ i h1) rfl
      rw [hinit_toIdeal] at hsub_tv
      exact ProtoOutTVLe.protoMap (π' := CompiledRetryTreeOut.toIdeal) hsub_tv (fun _ => rfl)
    · have hcap_r : ((2 * pauliV a ν + subCap R 1 true ν : ℕ) : ℝ) ≤ ((11 * pauliN a * ν ^ 3 : ℕ) : ℝ) := by
        exact_mod_cast hcap_11
      have hmul := mul_le_mul_of_nonneg_right hcap_r hεc_nn
      push_cast at hmul ⊢; linarith

private lemma compiledPauliVotingLoopProto_succ_pos (sk : SolovayKitaevSpec) {n L : ℕ}
    (labels : Fin L → PauliString n) (R : ℕ) (hR : 2 ≤ R) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (k : ℕ) (hk : 1 ≤ k) (p_pilot : Fin L → ℝ) (activeMask : Fin L → Bool)
    {α_slot α_pulse : ℝ} (hαs : 0 < α_slot) (hαp : 0 < α_pulse) (p_bits : ℕ)
    (tLeft : ℕ) (voteCounts : Fin (max 2 L) → ℕ)
    (hm₀ : 1 ≤ ∑ i : Fin (max 2 L),
      if hi : i.val < L then
        if activeMask ⟨i.val, hi⟩ = true then
          pauliPositionCount (max 2 L) (fun j => ((2 : ℝ) ^ (-(2 * (2 ^ R : ℤ)))) ^ (voteCounts j)) i
        else 0
      else 0) :
    let M₀ := max 2 L
    let ν := 2 ^ R
    let Q_inv2 : ℝ := (2 : ℝ) ^ (-(2 * (ν : ℤ)))
    let w : Fin M₀ → ℝ := fun i => Q_inv2 ^ (voteCounts i)
    let r_cnt : Fin M₀ → ℕ := fun i =>
      if hi : i.val < L then
        if activeMask ⟨i.val, hi⟩ = true then pauliPositionCount M₀ w i else 0
      else 0
    let m₀ := ∑ i : Fin M₀, r_cnt i
    let ePos : (Σ i : Fin M₀, Fin (r_cnt i)) ≃ Fin m₀ :=
      Fintype.pauliRowsOfCardEq (by simp [m₀, Fintype.card_sigma, Fintype.card_fin])
    let P_pos : Fin m₀ → PauliString n := fun q =>
      let i := (ePos.symm q).1
      if hi : i.val < L then labels ⟨i.val, hi⟩ else pauliId n
    let p_pos : Fin m₀ → ℝ := fun q =>
      let i := (ePos.symm q).1
      if hi : i.val < L then p_pilot ⟨i.val, hi⟩ else 1
    compiledPauliVotingLoopProto sk labels R hR a ha_pos ha_le ha_pow k hk p_pilot activeMask hαs hαp p_bits (tLeft + 1) voteCounts =
      protoBind (compiledPauliRoundProto sk P_pos R hR a ha_pos ha_le ha_pow hm₀ k hk p_pos hαs hαp p_bits) fun roundOut =>
        let roundVote : Fin L → Option Bool := fun l =>
          if hl : l.val < M₀ then
            let i : Fin M₀ := ⟨l.val, hl⟩
            if hr : 0 < r_cnt i then roundOut.voteSign (ePos ⟨i, ⟨0, hr⟩⟩)
            else none
          else none
        let nextCounts : Fin M₀ → ℕ := fun i =>
          voteCounts i +
            if (if hi : i.val < L then
                  if activeMask ⟨i.val, hi⟩ = true then (roundVote ⟨i.val, hi⟩).isSome else true
                else true) then 1 else 0
        protoMap (fun rest => Fin.cons roundVote rest)
          (compiledPauliVotingLoopProto sk labels R hR a ha_pos ha_le ha_pow k hk p_pilot activeMask hαs hαp p_bits tLeft nextCounts) := by
  dsimp only [compiledPauliVotingLoopProto]
  exact dite_eq_left hm₀

lemma compiledPauliVotingLoopProto_copies_and_tv (sk : SolovayKitaevSpec) {n L : ℕ}
    (labels : Fin L → PauliString n) (R : ℕ) (hR : 2 ≤ R) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (k : ℕ) (hk : 1 ≤ k) (p_pilot : Fin L → ℝ) (activeMask : Fin L → Bool)
    (hact_pos : ∀ l : Fin L, activeMask l = true → 0 < p_pilot l)
    {α_slot α_pulse : ℝ} (hαs : 0 < α_slot) (hαp : 0 < α_pulse) (p_bits : ℕ)
    {L_max M_max : ℕ} {t_min : ℝ} (ht_min_pos : 0 < t_min)
    (ht_min_le : t_min ≤ pauliStartStrength ((2 ^ R) ^ 2) (2 * max 2 L) a)
    (hL_max : pauliSlotCount (2 * max 2 L) k (pauliC1 * a) ≤ L_max)
    (hM_max : max 1 (Nat.ceil (Real.sqrt (L_max : ℝ) / t_min)) ≤ M_max) :
    let ν := 2 ^ R
    ∀ (tLeft : ℕ) (voteCounts : Fin (max 2 L) → ℕ),
      let cLoop := compiledPauliVotingLoopProto sk labels R hR a ha_pos ha_le ha_pow k hk p_pilot activeMask hαs hαp p_bits tLeft voteCounts
      let iLoop := pauliVotingLoopProto labels R hR a ha_pos ha_le ha_pow k hk p_pilot activeMask tLeft voteCounts
      (∀ τ : AdaptiveBatchProtocol.Transcript cLoop,
        AdaptiveBatchProtocol.transcriptCopies τ ≤ tLeft * (11 * pauliN a * ν ^ 3)) ∧
      ∀ (ρ : MState (QubitVec n)),
        ProtoOutTVLe id cLoop iLoop (AdaptiveBatchProtocol.iidSupply ρ)
          ((tLeft : ℝ) * (((11 * pauliN a * ν ^ 3 : ℕ) : ℝ) *
            pauliCopyTVErr (pauliS a) (2 * max 2 L) L_max M_max t_min α_slot α_pulse p_bits)) := by
  intro ν tLeft
  have hH1 : 1 ≤ ν ^ 2 := Nat.one_le_pow 2 ν (Nat.one_le_pow R 2 (by norm_num))
  induction tLeft with
  | zero =>
      intro voteCounts
      refine ⟨fun _ => by simp [compiledPauliVotingLoopProto, AdaptiveBatchProtocol.transcriptCopies],
        fun ρ => by simpa [compiledPauliVotingLoopProto, pauliVotingLoopProto] using ProtoOutTVLe.refl (.halt Fin.elim0) _⟩
  | succ tLeft ih =>
      intro voteCounts
      let M₀ := max 2 L
      let Q_inv2 : ℝ := (2 : ℝ) ^ (-(2 * (ν : ℤ)))
      let w : Fin M₀ → ℝ := fun i => Q_inv2 ^ (voteCounts i)
      let r_cnt : Fin M₀ → ℕ := fun i =>
        if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then pauliPositionCount M₀ w i else 0 else 0
      let m₀ := ∑ i : Fin M₀, r_cnt i
      by_cases hm₀ : 1 ≤ m₀
      · have hm₀_le : m₀ ≤ 2 * M₀ := by
          have hw_nn : ∀ i : Fin M₀, 0 ≤ w i := fun i => by dsimp only [w, Q_inv2]; positivity
          have hW_pos : 0 < ∑ i : Fin M₀, w i := lt_of_lt_of_le (by dsimp only [w, Q_inv2]; positivity)
            (Finset.single_le_sum (fun i _ => hw_nn i) (Finset.mem_univ ⟨0, by omega⟩))
          have hpc := (pauliPositionCount_spec (show 1 ≤ M₀ by omega) w hw_nn hW_pos).2
          exact (Finset.sum_le_sum fun i _ => by dsimp only [r_cnt]; split_ifs <;> omega).trans hpc
        let ePos : (Σ i : Fin M₀, Fin (r_cnt i)) ≃ Fin m₀ :=
          Fintype.pauliRowsOfCardEq (by simp [m₀, Fintype.card_sigma, Fintype.card_fin])
        let P_pos : Fin m₀ → PauliString n := fun q =>
          let i := (ePos.symm q).1; if hi : i.val < L then labels ⟨i.val, hi⟩ else pauliId n
        let p_pos : Fin m₀ → ℝ := fun q =>
          let i := (ePos.symm q).1; if hi : i.val < L then p_pilot ⟨i.val, hi⟩ else 1
        have hp_pos : ∀ q : Fin m₀, 0 < p_pos q := fun q => by
          dsimp only [p_pos]; split_ifs with hi
          · have hrc_pos : 0 < r_cnt (ePos.symm q).1 := lt_of_le_of_lt (Nat.zero_le _) (ePos.symm q).2.isLt
            have hact : activeMask ⟨(ePos.symm q).1.val, hi⟩ = true := by
              by_contra hna; simp [r_cnt, hi, hna] at hrc_pos
            exact hact_pos _ hact
          · norm_num
        have ht_min_m₀ : t_min ≤ pauliStartStrength (ν ^ 2) m₀ a := by
          refine ht_min_le.trans ?_
          have h1 := pauliStartStrength_spec hH1 (show 1 ≤ 2 * M₀ by omega) ha_pos
          have h2 := pauliStartStrength_spec hH1 hm₀ ha_pos
          obtain ⟨e₁, he₁⟩ := h1.2.2.2.1
          obtain ⟨e₂, he₂⟩ := h2.2.2.2.1
          by_contra hlt
          push Not at hlt
          have hsqrt_le : Real.sqrt (m₀ : ℝ) ≤ Real.sqrt ((2 * M₀ : ℕ) : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hm₀_le)
          have hm0_pos : (0 : ℝ) < Real.sqrt (m₀ : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm₀)
          have hmin : pauliC1 * min (a * (2 : ℝ) ^ (-((ν ^ 2 : ℕ) : ℤ))) (1 / Real.sqrt ((2 * M₀ : ℕ) : ℝ)) ≤
              pauliC1 * min (a * (2 : ℝ) ^ (-((ν ^ 2 : ℕ) : ℤ))) (1 / Real.sqrt (m₀ : ℝ)) :=
            mul_le_mul_of_nonneg_left (min_le_min_left _ (one_div_le_one_div_of_le hm0_pos hsqrt_le)) pauliC1_pos.le
          have he_lt : e₁ < e₂ := by
            by_contra hge; push Not at hge
            have : (2 : ℝ) ^ (-(e₁ : ℤ)) ≤ (2 : ℝ) ^ (-(e₂ : ℤ)) :=
              zpow_le_zpow_right₀ (by norm_num) (by omega)
            rw [← he₁, ← he₂] at this; linarith
          have h2mul : 2 * pauliStartStrength (ν ^ 2) m₀ a ≤ pauliStartStrength (ν ^ 2) (2 * M₀) a := by
            rw [he₁, he₂]
            have : (2 : ℝ) * (2 : ℝ) ^ (-(e₂ : ℤ)) = (2 : ℝ) ^ (1 - (e₂ : ℤ)) := by
              rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_natCast, _root_.zpow_neg, zpow_natCast, div_eq_mul_inv]
            rw [this]
            exact zpow_le_zpow_right₀ (by norm_num) (by omega)
          linarith [h1.2.1, h2.2.2.1]
        have hL_m₀ : pauliSlotCount m₀ k (pauliC1 * a) ≤ L_max :=
          (pauliSlotCount_mono hk hm₀_le (mul_nonneg pauliC1_pos.le ha_pos.le) le_rfl).trans hL_max
        have hrnd := compiledPauliRoundProto_copies_and_tv sk P_pos R hR a ha_pos ha_le ha_pow hm₀ k hk p_pos hp_pos
          hαs hαp p_bits ht_min_pos hm₀_le ht_min_m₀ hL_m₀ hM_max
        have hc_eq := compiledPauliVotingLoopProto_succ_pos sk labels R hR a ha_pos ha_le ha_pow k hk p_pilot activeMask hαs hαp p_bits tLeft voteCounts hm₀
        have hi_eq := pauliVotingLoopProto_succ_pos labels R hR a ha_pos ha_le ha_pow k hk p_pilot activeMask tLeft voteCounts hm₀
        refine ⟨fun τ => ?_, fun ρ => ?_⟩
        · refine transcriptCopies_le_nat_of_proto_eq hc_eq ((tLeft + 1) * (11 * pauliN a * ν ^ 3)) (fun τ' => ?_) τ
          refine (protoBind_transcriptCopies_le (C₁ := 11 * pauliN a * ν ^ 3) (C₂ := tLeft * (11 * pauliN a * ν ^ 3)) _ _
            hrnd.1 (fun τr τ₂ => by
              rw [protoMap_transcriptCopies]
              let roundVote : Fin L → Option Bool := fun l =>
                if hl : l.val < M₀ then
                  let i : Fin M₀ := ⟨l.val, hl⟩
                  if hr : 0 < r_cnt i then τr.voteSign (ePos ⟨i, ⟨0, hr⟩⟩)
                  else none
                else none
              let nextCounts : Fin M₀ → ℕ := fun i =>
                voteCounts i +
                  if (if hi : i.val < L then
                        if activeMask ⟨i.val, hi⟩ = true then (roundVote ⟨i.val, hi⟩).isSome else true
                      else true) then 1 else 0
              exact (ih nextCounts).1 _) τ').trans_eq (by ring)
        · refine ProtoOutTVLe.of_proto_eq hc_eq hi_eq ?_
          refine (ProtoOutTVLe.protoBind (hrnd.2 ρ) (fun τr => by
            let roundVote : Fin L → Option Bool := fun l =>
              if hl : l.val < M₀ then
                let i : Fin M₀ := ⟨l.val, hl⟩
                if hr : 0 < r_cnt i then (AdaptiveBatchProtocol.transcriptOut τr).voteSign (ePos ⟨i, ⟨0, hr⟩⟩)
                else none
              else none
            let nextCounts : Fin M₀ → ℕ := fun i =>
              voteCounts i +
                if (if hi : i.val < L then
                      if activeMask ⟨i.val, hi⟩ = true then (roundVote ⟨i.val, hi⟩).isSome else true
                    else true) then 1 else 0
            exact ProtoOutTVLe.protoMap (π' := id) ((ih nextCounts).2 ρ) (fun _ => rfl))).mono ?_
          dsimp only [M₀, ν]; push_cast; ring_nf; exact le_rfl
      · have hc_eq : compiledPauliVotingLoopProto sk labels R hR a ha_pos ha_le ha_pow k hk p_pilot activeMask hαs hαp p_bits (tLeft + 1) voteCounts =
            .halt (fun _ _ => none) := by dsimp only [compiledPauliVotingLoopProto]; exact dite_eq_right hm₀
        have hi_eq := pauliVotingLoopProto_succ_neg labels R hR a ha_pos ha_le ha_pow k hk p_pilot activeMask tLeft voteCounts hm₀
        refine ⟨fun τ => transcriptCopies_le_nat_of_proto_eq hc_eq _ (fun _ => by simp [AdaptiveBatchProtocol.transcriptCopies]) τ,
          fun ρ => ProtoOutTVLe.of_proto_eq hc_eq hi_eq ((ProtoOutTVLe.refl (.halt (fun _ _ => none)) _).mono (by
            have : 0 ≤ pauliCopyTVErr (pauliS a) (2 * max 2 L) L_max M_max t_min α_slot α_pulse p_bits := by
              unfold pauliCopyTVErr; positivity
            positivity))⟩

end MainTheorem1CompiledTree

end WUP.PauliTomography
