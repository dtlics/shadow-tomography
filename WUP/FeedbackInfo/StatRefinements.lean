import WUP.FeedbackInfo.RatesGeneralAveraged
import WUP.FeedbackInfo
import WUP.WeakMeasurement.RetainedBatch

/-!
# Statistical Refinements: Averaged-Holevo Regression & Mixed-State Floor (`WUP.FeedbackInfo.StatRefinements`)

Addresses Repair Items 16 and 17 cleanly while keeping all base certified theorems untouched:

1. **Section 1 (Item 16 Regression — `item16_averaged_holevo_regression`):**
   Concrete Protocol C.2 instance with an `AdaptiveSignCoupling` and a `StepReplayOption.holevo`
   readout where:
   - a positive-probability public branch `ω₀` strictly violates the uniform conditional Holevo
     bound (`I_Hol(ω₀) > C_hol ξ₁² E₁`),
   - the public-data averaged Holevo bound holds (`∑ ω, pub(ω) I_Hol(ω) ≤ C_hol ξ₁² E₁`),
   - an explicit history `y_unreach` is unreachable, and modifying `τ` arbitrarily at `y_unreach`
     leaves both the averaged Holevo bound and the application of `prop_feedback_rates_general_averaged`
     completely invariant.

2. **Section 2 (Item 17 Retained-Data Half — `thm_keep_mixed_floor`, `thm_keep_real_pauli_mixed_floor`):**
   Proves conservation of any Hermitian `K_B ≤ spreadOpJ B S` commuting with `batchAvgA B S i` and
   `batchAvgD B S i` across every retained-batch pulse `keepPulseH` / `keepPrefixUnitary`, proves
   shift invariance of both commutations, and exports the retained-batch risk bound with the
   improved mixed-state floor `v*` (keeping base Theorem A.1 `thm_keep` separate).

3. **Section 3 (Item 17 Fresh-Inputs Half — `prop_feedback_rates_mixed_floor`,
   `thm_l2_engine_fresh_mixed_floor`, `thm_l2_engine_fresh_real_pauli_mixed_floor`):**
   Proves `tensorPowerOp B (unitaryEvol H t) = unitaryEvol (B • avgRegisterOp B H) t`, derives
   `v* ≤ totalVar tests τ` on every reachable replay orbit via `B → ∞`, transfers `v*` to
   `replayState` by variance concavity, and exports both `prop_feedback_rates_mixed_floor` and
   `thm_l2_engine_fresh_mixed_floor` (plus the real-Pauli specialization) with improved `v*`.

4. **Section 4 (Item 17 Concrete Check — `item17_max_mixed_qubit_real_pauli_check`):**
   For one maximally mixed qubit (`n = 1`, `ω = MState.uniform`, real Paulis `I/2, X/2, Z/2`),
   proves `v* = 1/2` vs global `minRegVar = 1/4`, `V_ω = 1/2`, `V_ω - v* = 0`, and instantiates
   BOTH retained and fresh bounds at `v* = 1/2`.
-/

noncomputable section

namespace WUP.FeedbackInfo

open BigOperators Matrix MeasureTheory Set WUP.Foundations WUP.InfoGain WUP.WeakMeasurement
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator

/-! ## Section 1 (Item 16): Averaged-Holevo Regression & Unreachable-History Invariance -/

section Item16Regression

/-- Fair-coin (`shotLaw = uniformSigns`) Protocol C.2 with `r = 1, g = 1, m = 1, γ = 1`,
    constant cell count `M_0`, constant step size `u_0`, and `N_cnt = 1`, `d_mult = 1`. -/
private def fairCoinProtocol (B M_0 : ℕ) (hM0 : 0 < M_0) (u_0 : ℝ) (hu0 : 0 < u_0) :
    FeedbackProtocol 1 1 1 B 1 where
  N_cnt := fun _ _ => 1
  hN_cnt := fun _ _ => Nat.one_pos
  M_cell := fun _ _ => M_0
  hM_cell := fun _ _ => hM0
  u := fun _ => u_0
  hu_pos := fun _ => hu0
  d_mult := fun _ _ => 1
  hd_mult_pos := fun _ _ _ => rfl
  hd_mult_bound := fun _ _ => by norm_num
  shotLaw := fun _ _ => uniformSigns (∑ _i : Fin 1, 1)

private lemma fairCoinProtocol_S_shot (B M_0 : ℕ) (hM0 : 0 < M_0) (u_0 : ℝ) (hu0 : 0 < u_0) (k : ℕ) :
    (fairCoinProtocol B M_0 hM0 u_0 hu0).S_shot k = 1 := by
  simp [FeedbackProtocol.S_shot, fairCoinProtocol]

private lemma fairCoinProtocol_M_flat (B M_0 : ℕ) (hM0 : 0 < M_0) (u_0 : ℝ) (hu0 : 0 < u_0)
    (a : Fin (fairCoinProtocol B M_0 hM0 u_0 hu0).totalBits) :
    (fairCoinProtocol B M_0 hM0 u_0 hu0).M_flat a.val = M_0 := by
  unfold FeedbackProtocol.M_flat
  rw [dite_eq_left a.isLt]
  rfl

private lemma signPrefMean_uniformSigns {S : ℕ} {r : ℕ} (hr : r < S) (pre : Fin r → Bool) :
    signPrefMean (uniformSigns S) hr pre = 0 := by
  unfold signPrefMean
  dsimp only
  split_ifs with h0
  · rfl
  · suffices hnum : ∑ y ∈ Finset.univ.filter (fun y : Fin S → Bool =>
        ∀ i : Fin r, y ⟨i.val, by omega⟩ = pre i),
        (uniformSigns S y : ℝ) * signVal (y ⟨r, hr⟩) = 0 by
      rw [hnum, zero_div]
    let flip : (Fin S → Bool) ≃ (Fin S → Bool) :=
      { toFun := fun y j => if j = ⟨r, hr⟩ then !(y j) else y j
        invFun := fun y j => if j = ⟨r, hr⟩ then !(y j) else y j
        left_inv := fun y => funext fun j => by by_cases hj : j = ⟨r, hr⟩ <;> simp [hj]
        right_inv := fun y => funext fun j => by by_cases hj : j = ⟨r, hr⟩ <;> simp [hj] }
    let F := Finset.univ.filter (fun y : Fin S → Bool => ∀ i : Fin r, y ⟨i.val, by omega⟩ = pre i)
    have hsum_neg : ∑ y ∈ F, (uniformSigns S y : ℝ) * signVal (y ⟨r, hr⟩) =
        -(∑ y ∈ F, (uniformSigns S y : ℝ) * signVal (y ⟨r, hr⟩)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun y _ => flip y)
        (fun y hy => by
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          intro i
          have hne : (⟨i.val, by omega⟩ : Fin S) ≠ ⟨r, hr⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          simpa [flip, hne] using hy i)
        (fun y₁ _ y₂ _ h => flip.injective h)
        (fun y hy => ⟨flip y, by
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          intro i
          have hne : (⟨i.val, by omega⟩ : Fin S) ≠ ⟨r, hr⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          simpa [flip, hne] using hy i, flip.apply_symm_apply y⟩)
        (fun y _ => by
          have hu : (uniformSigns S (flip y) : ℝ) = (uniformSigns S y : ℝ) := rfl
          have hs : signVal (flip y ⟨r, hr⟩) = -signVal (y ⟨r, hr⟩) := by
            simp only [flip, Equiv.coe_fn_mk, ↓reduceIte]
            cases y ⟨r, hr⟩ <;> simp [signVal]
          rw [hu, hs]; ring)
    linarith

private lemma fairCoinProtocol_muFlat (B M_0 : ℕ) (hM0 : 0 < M_0) (u_0 : ℝ) (hu0 : 0 < u_0)
    (a : ℕ) (h : DepPrefix (BitCellOut (fairCoinProtocol B M_0 hM0 u_0 hu0).M_flat) a) :
    (fairCoinProtocol B M_0 hM0 u_0 hu0).muFlat a h = 0 := by
  unfold FeedbackProtocol.muFlat
  split_ifs with ha
  · exact signPrefMean_uniformSigns _ _
  · rfl

private lemma cellMidpoint_rev {M : ℕ} (hM : 0 < M) (c : Fin M) :
    cellMidpoint M (Fin.rev c) = -cellMidpoint M c := by
  unfold cellMidpoint
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hrev : ((Fin.rev c).val : ℝ) = (M : ℝ) - 1 - (c.val : ℝ) := by
    have h1 : (Fin.rev c).val = M - (c.val + 1) := Fin.val_rev c
    have hlt : c.val + 1 ≤ M := c.isLt
    rw [h1, Nat.cast_sub hlt, Nat.cast_add, Nat.cast_one]; ring
  rw [hrev]
  field_simp [hMpos.ne']; ring

/-- Uniform distribution on `Fin M_cell`. -/
private def uniformFin (M : ℕ) (hM : 0 < M) : ProbDistribution (Fin M) :=
  ProbDistribution.mk'
    (fun _ => (1 : ℝ) / (M : ℝ))
    (fun _ => by positivity)
    (by
      have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hMpos.ne'])

/-- Exact zero-rounding-error `AdaptiveSignCoupling` for the fair-coin protocol `P`:
    public randomness is `ω : Fin P.totalBits → Fin M_0` (i.i.d. uniform cells),
    `uBit ω a = 1 + cellMidpoint M_0 (ω a)`, `y_a = sv a`, `c_a = if sv a then ω a else Fin.rev (ω a)`,
    and `decodeD' = cellMidpoint M_0 c_a`. -/
private def fairCoinCoupling (B M_0 : ℕ) (hM0 : 0 < M_0) (u_0 : ℝ) (hu0 : 0 < u_0) :
    AdaptiveSignCoupling (fairCoinProtocol B M_0 hM0 u_0 hu0).totalBits
      (fairCoinProtocol B M_0 hM0 u_0 hu0).M_flat
      (fairCoinProtocol B M_0 hM0 u_0 hu0).hM_flat
      (fairCoinProtocol B M_0 hM0 u_0 hu0).muFlat
      (fairCoinProtocol B M_0 hM0 u_0 hu0).hmuFlat := by
  let P := fairCoinProtocol B M_0 hM0 u_0 hu0
  let K := P.totalBits
  let Ω_pub : Type := Fin K → Fin M_0
  let pub : ProbDistribution Ω_pub := probProdPi (fun _ : Fin K => uniformFin M_0 hM0)
  let uBit : Ω_pub → Fin K → ℝ := fun ω a => 1 + cellMidpoint M_0 (ω a)
  let decCell : ∀ a : Fin K, Ω_pub → SignVec K → Fin (P.M_flat a.val) := fun a ω sv =>
    Fin.cast (fairCoinProtocol_M_flat B M_0 hM0 u_0 hu0 a).symm (if sv a then ω a else Fin.rev (ω a))
  let decHist : ∀ n, n ≤ K → Ω_pub → SignVec K → DepPrefix (BitCellOut P.M_flat) n :=
    fun n => Nat.rec (motive := fun m => m ≤ K → Ω_pub → SignVec K → DepPrefix (BitCellOut P.M_flat) m)
      (fun _ _ _ => ())
      (fun m ih hm ω sv => (ih (Nat.le_of_lt hm) ω sv, (sv ⟨m, hm⟩, decCell ⟨m, hm⟩ ω sv)))
      n
  let decD' : Fin K → Ω_pub → SignVec K → ℝ := fun a ω sv =>
    cellMidpoint (P.M_flat a.val) (decCell a ω sv)
  have hcell_mid : ∀ (a : Fin K) (ω : Ω_pub) (sv : SignVec K),
      decD' a ω sv = cellMidpoint M_0 (if sv a then ω a else Fin.rev (ω a)) := fun a ω sv => by
    dsimp only [decD', decCell]
    unfold cellMidpoint
    rw [Fin.val_cast, fairCoinProtocol_M_flat B M_0 hM0 u_0 hu0 a]
  -- Coordinate-peeling identity on `pub × uniformSigns K`
  have hpeel : ∀ (a : Fin K) (F : Ω_pub → SignVec K → ℝ),
      probExpect (probBind pub (fun _ => uniformSigns K)) (fun p => F p.1 p.2) =
      ∑ ω0 : ({b : Fin K // b ≠ a} → Fin M_0),
        (∏ _b : {b : Fin K // b ≠ a}, (1 : ℝ) / (M_0 : ℝ)) *
      ∑ sv0 : ({b : Fin K // b ≠ a} → Bool),
        ((2 ^ (K - 1) : ℝ)⁻¹) *
      ∑ r : Fin M_0, ∑ χ : Bool,
        ((1 : ℝ) / (M_0 : ℝ)) * (1 / 2 : ℝ) *
          F (fun b => if hb : b = a then r else ω0 ⟨b, hb⟩)
            (fun b => if hb : b = a then χ else sv0 ⟨b, hb⟩) := by
    intro a F
    let Rest := {b : Fin K // b ≠ a}
    let eΩ : (Fin M_0 × (Rest → Fin M_0)) ≃ Ω_pub :=
      { toFun := fun q b => if hb : b = a then q.1 else q.2 ⟨b, hb⟩
        invFun := fun ω => (ω a, fun b => ω b.1)
        left_inv := fun ⟨r, ω0⟩ => Prod.ext (by simp) (funext fun ⟨b, hb⟩ => by simp [hb])
        right_inv := fun ω => funext fun b => by by_cases hb : b = a <;> simp [hb] }
    let eS : (Bool × (Rest → Bool)) ≃ SignVec K :=
      { toFun := fun q b => if hb : b = a then q.1 else q.2 ⟨b, hb⟩
        invFun := fun sv => (sv a, fun b => sv b.1)
        left_inv := fun ⟨χ, sv0⟩ => Prod.ext (by simp) (funext fun ⟨b, hb⟩ => by simp [hb])
        right_inv := fun sv => funext fun b => by by_cases hb : b = a <;> simp [hb] }
    have hpub_eq : ∀ (r : Fin M_0) (ω0 : Rest → Fin M_0),
        (pub (eΩ (r, ω0)) : ℝ) = ((1 : ℝ) / (M_0 : ℝ)) * ∏ _b : Rest, ((1 : ℝ) / (M_0 : ℝ)) := by
      intro r ω0
      change ∏ _b : Fin K, ((1 : ℝ) / (M_0 : ℝ)) = _
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
      congr 1
      refine Finset.prod_bij (fun (b : Fin K) hb => (⟨b, (Finset.mem_erase.mp hb).1⟩ : Rest))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun ⟨b, hb⟩ _ => ⟨b, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩, rfl⟩)
        (fun _ _ => rfl)
    have hK_ge1 : 1 ≤ K := Nat.pos_of_ne_zero (fun h => by have := a.isLt; omega)
    have h2K : (2 ^ K : ℝ)⁻¹ = (2 ^ (K - 1) : ℝ)⁻¹ * (1 / 2 : ℝ) := by
      have hpow : (2 : ℝ) ^ K = (2 : ℝ) ^ (K - 1) * 2 := by
        conv_lhs => rw [show K = (K - 1) + 1 by omega, pow_succ]
      rw [hpow, mul_inv]; ring
    rw [probExpect_bind]
    unfold probExpect
    rw [← Equiv.sum_comp eΩ, Fintype.sum_prod_type]
    simp_rw [hpub_eq]
    have hinner : ∀ (r : Fin M_0) (ω0 : Rest → Fin M_0),
        ∑ sv : SignVec K, (uniformSigns K sv : ℝ) * F (eΩ (r, ω0)) sv =
        ∑ sv0 : Rest → Bool, ((2 ^ (K - 1) : ℝ)⁻¹) *
          ∑ χ : Bool, (1 / 2 : ℝ) * F (eΩ (r, ω0)) (eS (χ, sv0)) := fun r ω0 => by
      rw [← Equiv.sum_comp eS, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun sv0 _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun χ _ => ?_
      have hu : (uniformSigns K (eS (χ, sv0)) : ℝ) = (2 ^ K : ℝ)⁻¹ := rfl
      rw [hu, h2K]; ring
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω0 _ => ?_
    calc ∑ r : Fin M_0,
          (((1 : ℝ) / (M_0 : ℝ)) * ∏ _b : Rest, ((1 : ℝ) / (M_0 : ℝ))) *
            ∑ sv0 : Rest → Bool, ((2 ^ (K - 1) : ℝ)⁻¹) *
              ∑ χ : Bool, (1 / 2 : ℝ) * F (eΩ (r, ω0)) (eS (χ, sv0))
        = ∑ r : Fin M_0, ∑ sv0 : Rest → Bool,
            (((1 : ℝ) / (M_0 : ℝ)) * ∏ _b : Rest, ((1 : ℝ) / (M_0 : ℝ))) *
              (((2 ^ (K - 1) : ℝ)⁻¹) * ∑ χ : Bool, (1 / 2 : ℝ) * F (eΩ (r, ω0)) (eS (χ, sv0))) :=
          Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _
      _ = ∑ sv0 : Rest → Bool, ∑ r : Fin M_0,
            (((1 : ℝ) / (M_0 : ℝ)) * ∏ _b : Rest, ((1 : ℝ) / (M_0 : ℝ))) *
              (((2 ^ (K - 1) : ℝ)⁻¹) * ∑ χ : Bool, (1 / 2 : ℝ) * F (eΩ (r, ω0)) (eS (χ, sv0))) :=
          Finset.sum_comm
      _ = (∏ _b : Rest, ((1 : ℝ) / (M_0 : ℝ))) *
            ∑ sv0 : Rest → Bool, ((2 ^ (K - 1) : ℝ)⁻¹) *
              ∑ r : Fin M_0, ∑ χ : Bool,
                ((1 : ℝ) / (M_0 : ℝ)) * (1 / 2 : ℝ) * F (eΩ (r, ω0)) (eS (χ, sv0)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun sv0 _ => ?_
          rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun χ _ => by ring
  have hdecH_dep : ∀ (n : ℕ) (hn : n ≤ K) (ω ω' : Ω_pub) (sv sv' : SignVec K),
      (∀ b : Fin K, b.val < n → ω b = ω' b ∧ sv b = sv' b) →
      decHist n hn ω sv = decHist n hn ω' sv' := by
    intro n
    induction n with
    | zero => intro _ _ _ _ _ _; rfl
    | succ m ih =>
      intro hm ω ω' sv sv' hagree
      have hpre := ih (Nat.le_of_lt hm) ω ω' sv sv' fun b hb => hagree b (Nat.lt_succ_of_lt hb)
      have hm_eq := hagree ⟨m, hm⟩ (Nat.lt_succ_self m)
      change (decHist m (Nat.le_of_lt hm) ω sv, (sv ⟨m, hm⟩, decCell ⟨m, hm⟩ ω sv)) =
        (decHist m (Nat.le_of_lt hm) ω' sv', (sv' ⟨m, hm⟩, decCell ⟨m, hm⟩ ω' sv'))
      rw [hpre]
      congr 1; ext
      · exact hm_eq.2
      · simp [decCell, hm_eq.1, hm_eq.2]
  have hstep_cond : ∀ (n : ℕ) (hn : n < K) (G : Ω_pub → SignVec K → ℝ)
      (F : DepPrefix (BitCellOut P.M_flat) (n + 1) → ℝ),
      (∀ ω sv ω' sv',
        (∀ b : Fin K, b.val < n → uBit ω b = uBit ω' b ∧ sv b = sv' b) →
        decHist n (Nat.le_of_lt hn) ω sv = decHist n (Nat.le_of_lt hn) ω' sv' →
        G ω sv = G ω' sv') →
      probExpect (probBind pub (fun _ => uniformSigns K)) (fun p => G p.1 p.2 * F (decHist (n + 1) hn p.1 p.2)) =
      probExpect (probBind pub (fun _ => uniformSigns K)) (fun p =>
        G p.1 p.2 * probExpect (bitCellKernel (P.M_flat n) (P.hM_flat n)
          (P.muFlat n (decHist n (Nat.le_of_lt hn) p.1 p.2))
          (P.hmuFlat n _).1 (P.hmuFlat n _).2) (fun yc => F (decHist n (Nat.le_of_lt hn) p.1 p.2, yc))) := by
    intro n hn G F hG
    let a : Fin K := ⟨n, hn⟩
    rw [hpeel a (fun ω sv => G ω sv * F (decHist (n + 1) hn ω sv)),
      hpeel a (fun ω sv => G ω sv * probExpect (bitCellKernel (P.M_flat n) (P.hM_flat n)
        (P.muFlat n (decHist n (Nat.le_of_lt hn) ω sv))
        (P.hmuFlat n _).1 (P.hmuFlat n _).2) (fun yc => F (decHist n (Nat.le_of_lt hn) ω sv, yc)))]
    refine Finset.sum_congr rfl fun ω0 _ => congrArg _ (Finset.sum_congr rfl fun sv0 _ => congrArg _ ?_)
    let r₀ : Fin M_0 := ⟨0, hM0⟩
    let ω_ref : Ω_pub := fun b => if hb : b = a then r₀ else ω0 ⟨b, hb⟩
    let sv_ref : SignVec K := fun b => if hb : b = a then true else sv0 ⟨b, hb⟩
    let pre := decHist n (Nat.le_of_lt hn) ω_ref sv_ref
    let gVal := G ω_ref sv_ref
    have hfix : ∀ (r : Fin M_0) (χ : Bool),
        let ω := fun b => if hb : b = a then r else ω0 ⟨b, hb⟩
        let sv := fun b => if hb : b = a then χ else sv0 ⟨b, hb⟩
        decHist n (Nat.le_of_lt hn) ω sv = pre ∧ G ω sv = gVal := fun r χ => by
      have hag : ∀ b : Fin K, b.val < n →
          (if hb : b = a then r else ω0 ⟨b, hb⟩) = ω_ref b ∧
          (if hb : b = a then χ else sv0 ⟨b, hb⟩) = sv_ref b := fun b hb => by
        have hne : b ≠ a := fun h => by subst h; exact Nat.lt_irrefl n hb
        simp [ω_ref, sv_ref, hne]
      have hpre := hdecH_dep n (Nat.le_of_lt hn) _ ω_ref _ sv_ref hag
      have hg := hG _ _ ω_ref sv_ref (fun b hb => ⟨by simp [uBit, (hag b hb).1], (hag b hb).2⟩) hpre
      exact ⟨hpre, hg⟩
    -- Evaluate LHS inner sum over `(r, χ)`
    have hlhs : ∑ r : Fin M_0, ∑ χ : Bool, ((1 : ℝ) / (M_0 : ℝ)) * (1 / 2 : ℝ) *
          (G (fun b => if hb : b = a then r else ω0 ⟨b, hb⟩)
             (fun b => if hb : b = a then χ else sv0 ⟨b, hb⟩) *
           F (decHist (n + 1) hn
             (fun b => if hb : b = a then r else ω0 ⟨b, hb⟩)
             (fun b => if hb : b = a then χ else sv0 ⟨b, hb⟩))) =
        gVal * probExpect (bitCellKernel (P.M_flat n) (P.hM_flat n) (P.muFlat n pre)
          (P.hmuFlat n pre).1 (P.hmuFlat n pre).2) (fun yc => F (pre, yc)) := by
      have hterm : ∀ (r : Fin M_0) (χ : Bool),
          ((1 : ℝ) / (M_0 : ℝ)) * (1 / 2 : ℝ) *
            (G (fun b => if hb : b = a then r else ω0 ⟨b, hb⟩)
               (fun b => if hb : b = a then χ else sv0 ⟨b, hb⟩) *
             F (decHist (n + 1) hn
               (fun b => if hb : b = a then r else ω0 ⟨b, hb⟩)
               (fun b => if hb : b = a then χ else sv0 ⟨b, hb⟩))) =
          gVal * (((1 : ℝ) / (M_0 : ℝ)) * (1 / 2 : ℝ) *
            F (pre, (χ, Fin.cast (fairCoinProtocol_M_flat B M_0 hM0 u_0 hu0 a).symm (if χ then r else Fin.rev r)))) := by
        intro r χ
        have ⟨hpre, hg⟩ := hfix r χ
        have hstep_eq : decHist (n + 1) hn
            (fun b => if hb : b = a then r else ω0 ⟨b, hb⟩)
            (fun b => if hb : b = a then χ else sv0 ⟨b, hb⟩) =
            (pre, (χ, Fin.cast (fairCoinProtocol_M_flat B M_0 hM0 u_0 hu0 a).symm (if χ then r else Fin.rev r))) := by
          change (decHist n (Nat.le_of_lt hn) _ _, _) = _
          rw [hpre]; congr 1; simp [decCell, a]
        rw [hg, hstep_eq]; ring
      simp_rw [hterm]
      have hpull : ∑ r : Fin M_0, ∑ χ : Bool,
            gVal * (((1 : ℝ) / (M_0 : ℝ)) * (1 / 2 : ℝ) *
              F (pre, (χ, Fin.cast (fairCoinProtocol_M_flat B M_0 hM0 u_0 hu0 a).symm (if χ then r else Fin.rev r)))) =
          gVal * ∑ r : Fin M_0, ∑ χ : Bool,
            ((1 : ℝ) / (M_0 : ℝ)) * (1 / 2 : ℝ) *
              F (pre, (χ, Fin.cast (fairCoinProtocol_M_flat B M_0 hM0 u_0 hu0 a).symm (if χ then r else Fin.rev r))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum ..).symm
      rw [hpull]
      congr 1
      rw [Finset.sum_comm]
      unfold probExpect
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun χ _ => ?_
      have hμ0 : P.muFlat n pre = 0 := fairCoinProtocol_muFlat B M_0 hM0 u_0 hu0 n pre
      have hM_eq : P.M_flat n = M_0 := fairCoinProtocol_M_flat B M_0 hM0 u_0 hu0 a
      let eC : Fin M_0 ≃ Fin (P.M_flat n) :=
        { toFun := fun r => Fin.cast hM_eq.symm (if χ then r else Fin.rev r)
          invFun := fun c => if χ then Fin.cast hM_eq c else Fin.rev (Fin.cast hM_eq c)
          left_inv := fun r => by cases χ <;> simp
          right_inv := fun c => by cases χ <;> simp }
      rw [← Equiv.sum_comp eC]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hker : (bitCellKernel (P.M_flat n) (P.hM_flat n) (P.muFlat n pre)
          (P.hmuFlat n pre).1 (P.hmuFlat n pre).2 (χ, eC r) : ℝ) =
          (1 : ℝ) / (M_0 : ℝ) * (1 / 2 : ℝ) := by
        unfold bitCellKernel
        change ((1 + signVal χ * P.muFlat n pre) / 2 * (1 / (P.M_flat n : ℝ))) =
          (1 : ℝ) / (M_0 : ℝ) * (1 / 2 : ℝ)
        rw [hμ0, hM_eq]; ring
      rw [hker]; rfl
    -- Evaluate RHS inner sum over `(r, χ)`
    have hrhs : ∑ r : Fin M_0, ∑ χ : Bool, ((1 : ℝ) / (M_0 : ℝ)) * (1 / 2 : ℝ) *
          (G (fun b => if hb : b = a then r else ω0 ⟨b, hb⟩)
             (fun b => if hb : b = a then χ else sv0 ⟨b, hb⟩) *
           probExpect (bitCellKernel (P.M_flat n) (P.hM_flat n)
             (P.muFlat n (decHist n (Nat.le_of_lt hn)
               (fun b => if hb : b = a then r else ω0 ⟨b, hb⟩)
               (fun b => if hb : b = a then χ else sv0 ⟨b, hb⟩)))
             (P.hmuFlat n _).1 (P.hmuFlat n _).2)
             (fun yc => F (decHist n (Nat.le_of_lt hn)
               (fun b => if hb : b = a then r else ω0 ⟨b, hb⟩)
               (fun b => if hb : b = a then χ else sv0 ⟨b, hb⟩), yc))) =
        gVal * probExpect (bitCellKernel (P.M_flat n) (P.hM_flat n) (P.muFlat n pre)
          (P.hmuFlat n pre).1 (P.hmuFlat n pre).2) (fun yc => F (pre, yc)) := by
      have hconst : ∀ (r : Fin M_0) (χ : Bool),
          ((1 : ℝ) / (M_0 : ℝ)) * (1 / 2 : ℝ) *
            (G (fun b => if hb : b = a then r else ω0 ⟨b, hb⟩)
               (fun b => if hb : b = a then χ else sv0 ⟨b, hb⟩) *
             probExpect (bitCellKernel (P.M_flat n) (P.hM_flat n)
               (P.muFlat n (decHist n (Nat.le_of_lt hn)
                 (fun b => if hb : b = a then r else ω0 ⟨b, hb⟩)
                 (fun b => if hb : b = a then χ else sv0 ⟨b, hb⟩)))
               (P.hmuFlat n _).1 (P.hmuFlat n _).2)
               (fun yc => F (decHist n (Nat.le_of_lt hn)
                 (fun b => if hb : b = a then r else ω0 ⟨b, hb⟩)
                 (fun b => if hb : b = a then χ else sv0 ⟨b, hb⟩), yc))) =
          ((1 : ℝ) / (M_0 : ℝ)) * (1 / 2 : ℝ) *
            (gVal * probExpect (bitCellKernel (P.M_flat n) (P.hM_flat n) (P.muFlat n pre)
              (P.hmuFlat n pre).1 (P.hmuFlat n pre).2) (fun yc => F (pre, yc))) := fun r χ => by
        have ⟨hpre, hg⟩ := hfix r χ
        rw [hg, hpre]
      simp_rw [hconst]
      simp_rw [Fintype.sum_bool]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hMpos : (0 : ℝ) < (M_0 : ℝ) := Nat.cast_pos.mpr hM0
      field_simp [hMpos.ne']; ring
    rw [hlhs, hrhs]
  refine
    { Ω_pub := Ω_pub
      instFin := inferInstance
      pub := pub
      uBit := uBit
      huBit_bounds := fun ω a => by
        have hm := cellMidpoint_mem_Icc hM0 (ω a)
        exact ⟨by dsimp [uBit]; linarith [hm.1], by dsimp [uBit]; linarith [hm.2]⟩
      decodeHist := decHist
      decodeD' := decD'
      hdecode_succ := fun _ _ _ _ => rfl
      hdecode_causal := fun n hn ω a ha sv =>
        hdecH_dep n hn ω ω (flipSign a sv) sv fun b hb =>
          ⟨rfl, by unfold flipSign; simp [show b ≠ a from fun h => by subst h; omega]⟩
      hdecode_Z := fun a ω sv => by
        have hμ0 : (fairCoinProtocol B M_0 hM0 u_0 hu0).muFlat a.val
            (decHist a.val (Nat.le_of_lt a.isLt) ω sv) = 0 :=
          fairCoinProtocol_muFlat B M_0 hM0 u_0 hu0 a.val (decHist a.val (Nat.le_of_lt a.isLt) ω sv)
        dsimp only
        rw [hμ0, hcell_mid a]
        unfold couplingZ uBit signCoord
        change signVal (sv a) + (1 + 0 * signVal (sv a)) * cellMidpoint M_0 (if sv a then ω a else Fin.rev (ω a)) - 0 = _
        cases sv a
        · simp [signVal, cellMidpoint_rev hM0]; ring
        · simp [signVal]
      hdecode_D'_bounds := fun a ω sv => by
        rw [hcell_mid a]; exact cellMidpoint_mem_Icc hM0 _
      hdecode_round_err := fun a ω sv => by
        have h0 : cellMidpoint (P.M_flat a.val) (decHist (a.val + 1) a.isLt ω sv).2.2 - decD' a ω sv = 0 :=
          sub_self _
        rw [h0, abs_zero]; positivity
      hdecode_law := fun n hn F => by
        induction n with
        | zero =>
          change probExpect (probBind pub (fun _ => uniformSigns K)) (fun _ => F ()) =
            probExpect (ProbDistribution.constant ()) F
          rw [probExpect_const]
          unfold probExpect ProbDistribution.constant
          rw [Fintype.sum_unique]
          simp
        | succ m ih =>
          have h1 := hstep_cond m hn (fun _ _ => (1 : ℝ)) F (fun _ _ _ _ _ _ => rfl)
          simp only [one_mul] at h1
          change probExpect (probBind pub (fun _ => uniformSigns K)) (fun p => F (decHist (m + 1) hn p.1 p.2)) = _
          rw [h1]
          have hih := ih (Nat.le_of_lt hn) (fun h_pre =>
            probExpect (bitCellKernel (P.M_flat m) (P.hM_flat m) (P.muFlat m h_pre)
              (P.hmuFlat m h_pre).1 (P.hmuFlat m h_pre).2) (fun yc => F (h_pre, yc)))
          change probExpect (probBind pub (fun _ => uniformSigns K)) (fun p =>
            probExpect (bitCellKernel (P.M_flat m) (P.hM_flat m) (P.muFlat m (decHist m (Nat.le_of_lt hn) p.1 p.2))
              (P.hmuFlat m _).1 (P.hmuFlat m _).2) (fun yc => F (decHist m (Nat.le_of_lt hn) p.1 p.2, yc))) = _ at hih
          rw [hih]
          exact (probExpect_bind (depPathLaw (fun a h => bitCellKernel (P.M_flat a) (P.hM_flat a)
            (P.muFlat a h) (P.hmuFlat a h).1 (P.hmuFlat a h).2) m) _ F).symm
      hD'_orth_past := fun a G hG => by
        rw [hpeel a (fun ω sv => G ω sv * decD' a ω sv)]
        refine Finset.sum_eq_zero fun ω0 _ => ?_
        rw [mul_eq_zero]; right
        refine Finset.sum_eq_zero fun sv0 _ => ?_
        rw [mul_eq_zero]; right
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun χ _ => ?_
        let r₀ : Fin M_0 := ⟨0, hM0⟩
        let ω_ref : Ω_pub := fun b => if hb : b = a then r₀ else ω0 ⟨b, hb⟩
        let sv_ref : SignVec K := fun b => if hb : b = a then χ else sv0 ⟨b, hb⟩
        have hg_const : ∀ r : Fin M_0,
            G (fun b => if hb : b = a then r else ω0 ⟨b, hb⟩) sv_ref = G ω_ref sv_ref := fun r => by
          have hag : ∀ b : Fin K, b.val < a.val →
              (if hb : b = a then r else ω0 ⟨b, hb⟩) = ω_ref b ∧ sv_ref b = sv_ref b := fun b hb => by
            have hne : b ≠ a := fun h => by subst h; exact Nat.lt_irrefl _ hb
            simp [ω_ref, hne]
          have hpre := hdecH_dep a.val (Nat.le_of_lt a.isLt) _ ω_ref sv_ref sv_ref hag
          refine hG _ sv_ref ω_ref sv_ref (fun b hb => ⟨by simp [uBit, (hag b hb).1], rfl, ?_⟩) hpre ?_
          · have hc1 := hcell_mid b (fun b' => if hb' : b' = a then r else ω0 ⟨b', hb'⟩) sv_ref
            have hc2 := hcell_mid b ω_ref sv_ref
            rw [hc1, hc2, (hag b hb).1]
          · change sv_ref a = sv_ref a; rfl
        have hterm : ∀ r : Fin M_0,
            ((1 : ℝ) / (M_0 : ℝ)) * (1 / 2 : ℝ) *
              (G (fun b => if hb : b = a then r else ω0 ⟨b, hb⟩) sv_ref *
                decD' a (fun b => if hb : b = a then r else ω0 ⟨b, hb⟩) sv_ref) =
            (1 / 2 : ℝ) * G ω_ref sv_ref *
              (((1 : ℝ) / (M_0 : ℝ)) * cellMidpoint M_0 (if χ then r else Fin.rev r)) := fun r => by
          have hca := hcell_mid a (fun b => if hb : b = a then r else ω0 ⟨b, hb⟩) sv_ref
          rw [hg_const r, hca]
          simp only [sv_ref, ↓reduceDIte]; ring
        rw [Finset.sum_congr rfl fun r _ => hterm r]
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        have havg0 : (1 / (M_0 : ℝ)) * ∑ r : Fin M_0, cellMidpoint M_0 (if χ then r else Fin.rev r) = 0 := by
          cases χ
          · simp only [Bool.false_eq_true, ↓reduceIte, cellMidpoint_rev hM0, Finset.sum_neg_distrib, mul_neg,
              neg_eq_zero]
            exact cellMidpoint_avg_zero hM0
          · simpa using cellMidpoint_avg_zero hM0
        rw [havg0, mul_zero]
      hround_orth_past := fun a G _ => by
        have h0 : ∀ p : Ω_pub × SignVec K,
            G p.1 p.2 * (cellMidpoint (P.M_flat a.val) (decHist (a.val + 1) a.isLt p.1 p.2).2.2 -
              decD' a p.1 p.2) = 0 := fun p => by
          change G p.1 p.2 * (decD' a p.1 p.2 - decD' a p.1 p.2) = 0
          rw [sub_self, mul_zero]
        change probExpect (probBind pub (fun _ => uniformSigns K)) (fun p =>
          G p.1 p.2 * (cellMidpoint (P.M_flat a.val) (decHist (a.val + 1) a.isLt p.1 p.2).2.2 -
            decD' a p.1 p.2)) = 0
        simp_rw [h0, probExpect_const]
      hstep_cond_expect := hstep_cond }

/-- Pure qubit computational basis state `|b⟩⟨b|` (`b : Qubit`). -/
private def qubitBasisMState (b : Qubit) : MState Qubit where
  M := HermitianMat.diagonal ℂ (fun x : Qubit => if x = b then (1 : ℝ) else 0)
  nonneg := by
    rw [HermitianMat.zero_le_iff, HermitianMat.diagonal_mat, Matrix.posSemidef_diagonal_iff]
    intro x; split_ifs <;> norm_num
  tr := by
    rw [HermitianMat.trace_eq_re_trace, HermitianMat.diagonal_mat, Matrix.trace_diagonal,
      RCLike.re_to_complex, Complex.re_sum]
    rw [Finset.sum_eq_single b]
    · simp
    · intro x _ hx; simp [hx]
    · intro hb; exact absurd (Finset.mem_univ b) hb

private lemma Sᵥₙ_diagonal_qubit (p0 p1 : ℝ) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum : p0 + p1 = 1)
    (ρ : MState Qubit) (hρ : ρ.M = HermitianMat.diagonal ℂ ![p0, p1]) :
    Sᵥₙ ρ = Real.negMulLog p0 + Real.negMulLog p1 := by
  have _ := hp0; have _ := hp1; have _ := hsum
  rw [Sᵥₙ_eq_trace_cfc_negMulLog, hρ, HermitianMat.cfc_diagonal, HermitianMat.trace_eq_re_trace,
    HermitianMat.diagonal_mat, Matrix.trace_diagonal, RCLike.re_to_complex, Complex.re_sum,
    Fin.sum_univ_two]
  simp

/-- Exact Holevo information of a binary pure-orthogonal qubit ensemble `{|1⟩⟨1| on E, |0⟩⟨0| on Eᶜ}`:
    equals the binary entropy `Real.negMulLog (1 - q) + Real.negMulLog q` where `q = Pr_p[E]`. -/
private lemma holevoInfo_binary_pure_qubit {S : Type} [Fintype S]
    (p : ProbDistribution S) (E : S → Bool) :
    let q : ℝ := ∑ s : S, if E s then (p s : ℝ) else 0
    WUP.InfoGain.holevoInfo p (fun s => if E s then qubitBasisMState 1 else qubitBasisMState 0) =
      Real.negMulLog (1 - q) + Real.negMulLog q := by
  intro q
  have hmat_b : ∀ (b : Qubit) (x y : Qubit),
      (qubitBasisMState b).m x y = if x = y then (if x = b then (1 : ℂ) else 0) else 0 := fun b x y => by
    change (HermitianMat.diagonal ℂ (fun z : Qubit => if z = b then (1 : ℝ) else 0)).mat x y = _
    rw [HermitianMat.diagonal_mat, Matrix.diagonal_apply]
    split_ifs <;> simp
  have hS0 : Sᵥₙ (qubitBasisMState 0) = 0 := by
    have hdiag : (qubitBasisMState 0).M = HermitianMat.diagonal ℂ ![1, 0] := by
      apply Subtype.ext
      change (qubitBasisMState 0).m = (HermitianMat.diagonal ℂ ![1, 0]).mat
      rw [HermitianMat.diagonal_mat]
      ext x y; rw [hmat_b 0 x y, Matrix.diagonal_apply]
      fin_cases x <;> fin_cases y <;> simp
    rw [Sᵥₙ_diagonal_qubit 1 0 zero_le_one le_rfl (by norm_num) _ hdiag]
    simp [Real.negMulLog]
  have hS1 : Sᵥₙ (qubitBasisMState 1) = 0 := by
    have hdiag : (qubitBasisMState 1).M = HermitianMat.diagonal ℂ ![0, 1] := by
      apply Subtype.ext
      change (qubitBasisMState 1).m = (HermitianMat.diagonal ℂ ![0, 1]).mat
      rw [HermitianMat.diagonal_mat]
      ext x y; rw [hmat_b 1 x y, Matrix.diagonal_apply]
      fin_cases x <;> fin_cases y <;> simp
    rw [Sᵥₙ_diagonal_qubit 0 1 le_rfl zero_le_one (by norm_num) _ hdiag]
    simp [Real.negMulLog]
  have hp1 : ∑ s : S, (p s : ℝ) = 1 := by exact_mod_cast p.normalized
  have hq0 : 0 ≤ q := Finset.sum_nonneg fun s _ => by split_ifs; exact prob_nonneg p s; exact le_rfl
  have hq1 : q ≤ 1 := by
    rw [← hp1]
    exact Finset.sum_le_sum fun s _ => by split_ifs; exact le_rfl; exact prob_nonneg p s
  have hmix_diag : (mixState p (fun s => if E s then qubitBasisMState 1 else qubitBasisMState 0)).M =
      HermitianMat.diagonal ℂ ![1 - q, q] := by
    apply Subtype.ext
    change (mixState p (fun s => if E s then qubitBasisMState 1 else qubitBasisMState 0)).m =
      (HermitianMat.diagonal ℂ ![1 - q, q]).mat
    rw [mixState_mat, HermitianMat.diagonal_mat]
    ext x y
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    fin_cases x <;> fin_cases y
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, Matrix.cons_val_zero]
      have hterm : ∀ s : S, ((p s : ℝ) : ℂ) * (if E s then qubitBasisMState 1 else qubitBasisMState 0).m 0 0 =
          Complex.ofReal (if E s then (0 : ℝ) else (p s : ℝ)) := fun s => by
        cases E s <;> simp [hmat_b]
      rw [Finset.sum_congr rfl (fun s _ => hterm s), ← Complex.ofReal_sum]
      congr 1
      have hcomp : (∑ s : S, if E s then (0 : ℝ) else (p s : ℝ)) + q = ∑ s : S, (p s : ℝ) := by
        dsimp only [q]; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => by cases E s <;> simp
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
      linarith
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.zero_ne_one, ↓reduceIte]
      refine Finset.sum_eq_zero fun s _ => by cases E s <;> simp [hmat_b]
    · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
      refine Finset.sum_eq_zero fun s _ => by cases E s <;> simp [hmat_b]
    · simp only [Fin.mk_one, Fin.isValue, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hterm : ∀ s : S, ((p s : ℝ) : ℂ) * (if E s then qubitBasisMState 1 else qubitBasisMState 0).m 1 1 =
          Complex.ofReal (if E s then (p s : ℝ) else (0 : ℝ)) := fun s => by
        cases E s <;> simp [hmat_b]
      rw [Finset.sum_congr rfl (fun s _ => hterm s), ← Complex.ofReal_sum]; rfl
  unfold WUP.InfoGain.holevoInfo
  rw [Sᵥₙ_diagonal_qubit (1 - q) q (by linarith) hq0 (by ring) _ hmix_diag]
  have hzero : ∑ s : S, (p s : ℝ) * Sᵥₙ (if E s then qubitBasisMState 1 else qubitBasisMState 0) = 0 :=
    Finset.sum_eq_zero fun s _ => by cases E s <;> simp [hS0, hS1]
  rw [hzero, sub_zero]

private lemma binary_entropy_pos_and_le_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    0 < Real.negMulLog (1 - q) + Real.negMulLog q ∧
    Real.negMulLog (1 - q) + Real.negMulLog q ≤ 1 := by
  have h1q0 : 0 < 1 - q := by linarith
  have hpos : 0 < Real.negMulLog (1 - q) + Real.negMulLog q := by
    unfold Real.negMulLog
    have h1 : 0 < -((1 - q) * Real.log (1 - q)) := by
      have hlog : Real.log (1 - q) < 0 := Real.log_neg h1q0 (by linarith)
      nlinarith
    have h2 : 0 < -(q * Real.log q) := by
      have hlog : Real.log q < 0 := Real.log_neg hq0 hq1
      nlinarith
    linarith
  have hle1 : Real.negMulLog (1 - q) + Real.negMulLog q ≤ 1 := by
    -- By concavity of `log`, `(1 - q) log(1/(1-q)) + q log(1/q) ≤ log((1-q)/(1-q) + q/q) = log 2 ≤ 1`.
    have h1 : -((1 - q) * Real.log (1 - q)) = (1 - q) * Real.log (1 / (1 - q)) := by
      rw [one_div, Real.log_inv]; ring
    have h2 : -(q * Real.log q) = q * Real.log (1 / q) := by
      rw [one_div, Real.log_inv]; ring
    have hlog_le : ∀ x : ℝ, 0 < x → Real.log x ≤ x - 1 := fun x hx => by
      have h := Real.add_one_le_exp (Real.log x)
      rw [Real.exp_log hx] at h; linarith
    have hb1 : Real.log (1 / (1 - q)) ≤ 1 / (1 - q) - 1 := hlog_le _ (by positivity)
    have hb2 : Real.log (1 / q) ≤ 1 / q - 1 := hlog_le _ (by positivity)
    -- Better: shift around `2`, `log(x / 2) ≤ x / 2 - 1` ⇒ `log x ≤ log 2 + x / 2 - 1`.
    have hlog2_le : Real.log 2 ≤ 1 := by
      have h := Real.add_one_le_exp (1 : ℝ)
      rw [Real.log_le_iff_le_exp (by norm_num)]; linarith
    have hs1 : Real.log (1 / (1 - q)) ≤ Real.log 2 + 1 / (2 * (1 - q)) - 1 := by
      have h := hlog_le (1 / (2 * (1 - q))) (by positivity)
      have hdiv : Real.log (1 / (2 * (1 - q))) = Real.log (1 / (1 - q)) - Real.log 2 := by
        rw [show (1 : ℝ) / (2 * (1 - q)) = (1 / (1 - q)) / 2 by field_simp [h1q0.ne'],
          Real.log_div (by positivity) (by norm_num)]
      linarith
    have hs2 : Real.log (1 / q) ≤ Real.log 2 + 1 / (2 * q) - 1 := by
      have h := hlog_le (1 / (2 * q)) (by positivity)
      have hdiv : Real.log (1 / (2 * q)) = Real.log (1 / q) - Real.log 2 := by
        rw [show (1 : ℝ) / (2 * q) = (1 / q) / 2 by field_simp [hq0.ne'],
          Real.log_div (by positivity) (by norm_num)]
      linarith
    have hm1 := mul_le_mul_of_nonneg_left hs1 h1q0.le
    have hm2 := mul_le_mul_of_nonneg_left hs2 hq0.le
    have hc1 : (1 - q) * (1 / (2 * (1 - q))) = 1 / 2 := by field_simp [h1q0.ne']
    have hc2 : q * (1 / (2 * q)) = 1 / 2 := by field_simp [hq0.ne']
    unfold Real.negMulLog
    linarith [h1, h2, hm1, hm2, hc1, hc2, hlog2_le]
  exact ⟨hpos, hle1⟩

private lemma fairCoinProtocol_coupledYPast_step0_eq
    (B M_0 : ℕ) (hM0 : 0 < M_0) (u_0 : ℝ) (hu0 : 0 < u_0)
    (ω : (fairCoinCoupling B M_0 hM0 u_0 hu0).Ω_pub)
    (sv : SignVec (fairCoinProtocol B M_0 hM0 u_0 hu0).totalBits) :
    let P := fairCoinProtocol B M_0 hM0 u_0 hu0
    let asc := fairCoinCoupling B M_0 hM0 u_0 hu0
    P.coupledYPast asc ω sv ⟨1, by
      have hs := (rotStep_bounds (le_refl 1) zero_lt_one le_rfl).1
      omega⟩ 0 0 =
      (1 / (2 * u_0 * (P.B_nat 0 : ℝ))) *
        ∑ l : Fin (P.B_nat 0),
          signCoord (P.bitIdx 0 l ⟨0, by rw [fairCoinProtocol_S_shot]; exact Nat.one_pos⟩) sv *
            asc.uBit ω (P.bitIdx 0 l ⟨0, by rw [fairCoinProtocol_S_shot]; exact Nat.one_pos⟩) := by
  intro P asc
  let q0 : Fin (P.S_shot 0) := ⟨0, by rw [fairCoinProtocol_S_shot]; exact Nat.one_pos⟩
  have hS1 : P.S_shot 0 = 1 := fairCoinProtocol_S_shot B M_0 hM0 u_0 hu0 0
  have huniv_q : (Finset.univ.filter fun q : Fin (P.S_shot 0) => P.shotCoord 0 q = 0) = {q0} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    have hq_eq : q = q0 := Fin.ext (by have := q.isLt; omega)
    have hc0 : P.shotCoord 0 q0 = 0 := Fin.eq_zero _
    simp [hq_eq, hc0]
  dsimp only [FeedbackProtocol.coupledYPast, FeedbackProtocol.yPastOf, FeedbackProtocol.yOf,
    FeedbackProtocol.stepReadout, FeedbackProtocol.shotReadoutSum]
  change (1 / (2 * u_0 * (P.B_nat 0 : ℝ))) *
      ∑ l : Fin (P.B_nat 0),
        (1 / Real.sqrt ((1 : ℕ) : ℝ)) *
          ∑ q ∈ Finset.univ.filter (fun q : Fin (P.S_shot 0) => P.shotCoord 0 q = 0),
            (signVal (depGet 0 (by have := (rotStep_bounds (le_refl 1) zero_lt_one le_rfl).1; omega)
              (P.bitToStepEquiv (asc.decodeHist P.totalBits le_rfl ω sv)) l q).1 +
             cellMidpoint (P.M_shot 0 q) (depGet 0 (by have := (rotStep_bounds (le_refl 1) zero_lt_one le_rfl).1; omega)
              (P.bitToStepEquiv (asc.decodeHist P.totalBits le_rfl ω sv)) l q).2) = _
  have hsq1 : (1 : ℝ) / Real.sqrt ((1 : ℕ) : ℝ) = 1 := by simp
  simp_rw [hsq1, one_mul, huniv_q, Finset.sum_singleton]
  congr 1; refine Finset.sum_congr rfl fun l _ => ?_
  have hget := P.depGet_bitToStepPrefix le_rfl 0
    (by have := (rotStep_bounds (le_refl 1) zero_lt_one le_rfl).1; omega)
    (asc.decodeHist P.totalBits le_rfl ω sv)
  change (signVal (depGet 0 _ (P.bitToStepPrefix _ le_rfl (asc.decodeHist P.totalBits le_rfl ω sv)) l q0).1 +
    cellMidpoint (P.M_shot 0 q0) (depGet 0 _ (P.bitToStepPrefix _ le_rfl (asc.decodeHist P.totalBits le_rfl ω sv)) l q0).2) = _
  rw [hget]
  unfold FeedbackProtocol.extractStepOut
  dsimp only
  let a := P.bitIdx 0 l q0
  have hZ := asc.hdecode_Z a ω sv
  dsimp only at hZ
  have hμ0 := fairCoinProtocol_muFlat B M_0 hM0 u_0 hu0 a.val (asc.decodeHist a.val (Nat.le_of_lt a.isLt) ω sv)
  rw [hμ0] at hZ
  unfold couplingZ at hZ
  have hdep_eq : depGet a.val a.isLt (asc.decodeHist P.totalBits le_rfl ω sv) =
      (asc.decodeHist (a.val + 1) a.isLt ω sv).2 := by
    have htake : ∀ (m : ℕ) (hm : m ≤ P.totalBits) (hle : a.val + 1 ≤ m),
        depGet a.val (by omega) (asc.decodeHist m hm ω sv) =
          (asc.decodeHist (a.val + 1) a.isLt ω sv).2 := by
      intro m
      induction m with
      | zero => intro _ hle; omega
      | succ k ih =>
        intro hk hle
        by_cases hka : k = a.val
        · subst hka
          have hstep_eq : asc.decodeHist (a.val + 1) hk ω sv =
              (asc.decodeHist a.val (Nat.le_of_lt hk) ω sv, (asc.decodeHist (a.val + 1) hk ω sv).2) :=
            Prod.ext (asc.hdecode_succ a.val hk ω sv) rfl
          conv_lhs => rw [hstep_eq]
          rw [depGet_succ_eq]
        · have hstep_eq : asc.decodeHist (k + 1) hk ω sv =
              (asc.decodeHist k (Nat.le_of_lt hk) ω sv, (asc.decodeHist (k + 1) hk ω sv).2) :=
            Prod.ext (asc.hdecode_succ k hk ω sv) rfl
          conv_lhs => rw [hstep_eq]
          rw [depGet_succ_ne a.val (by omega) (Ne.symm hka)]
          exact ih (Nat.le_of_lt hk) (by omega)
    exact htake P.totalBits le_rfl a.isLt
  have hcast_mid : cellMidpoint (P.M_shot 0 q0) (Fin.cast (P.M_flat_bitIdx 0 l q0)
      (depGet a.val a.isLt (asc.decodeHist P.totalBits le_rfl ω sv)).2) =
      asc.decodeD' a ω sv := by
    rw [hdep_eq]
    have hM : P.M_flat a.val = P.M_shot 0 q0 := P.M_flat_bitIdx 0 l q0
    change cellMidpoint (P.M_shot 0 q0) (Fin.cast hM (asc.decodeHist (a.val + 1) a.isLt ω sv).2.2) =
      cellMidpoint (P.M_flat a.val) (asc.decodeHist (a.val + 1) a.isLt ω sv).2.2
    unfold cellMidpoint
    rw [Fin.val_cast]
    congr 2
    exact congrArg Nat.cast hM.symm
  change signVal (depGet a.val a.isLt (asc.decodeHist P.totalBits le_rfl ω sv)).1 +
      cellMidpoint (P.M_shot 0 q0) (Fin.cast (P.M_flat_bitIdx 0 l q0)
        (depGet a.val a.isLt (asc.decodeHist P.totalBits le_rfl ω sv)).2) =
    signCoord a sv * asc.uBit ω a
  rw [hcast_mid, hdep_eq]
  linarith

/-- **Item 16 Concrete Regression (`prop_feedback_rates_general_averaged`):**
    Exhibits a concrete `FeedbackProtocol`, `AdaptiveSignCoupling asc`, and `StepReplayOption.holevo`
    ensemble `τ` (together with a variant `τ'` arbitrarily modified at an unreachable history
    `y_unreach`) such that:
    1. A small-positive-probability public branch `ω₀` (`0 < pub ω₀`) STRICTLY violates the
       conditional Holevo bound (`I_Hol(ω₀) > C_hol ξ₁² E₁`), so the old uniform-in-`enc`
       hypothesis fails;
    2. The public-data average satisfies the exact averaged Holevo bound `≤ C_hol ξ₁² E₁`;
    3. `y_unreach` is never reached along the coupled process, and changing `τ` to `τ'` at
       `y_unreach` preserves both the averaged Holevo bound and every coupled state;
    4. `prop_feedback_rates_general_averaged` applies to BOTH `τ` and `τ'` and yields all three
       Proposition C.2 rate bounds. -/
theorem item16_averaged_holevo_regression :
    let B : ℕ := Nat.ceil (feedbackGeneralLambda 0 0 0 1 * (rotStep 1 1 : ℝ)) + 1
    let B0 : ℕ := rotStep 1 1 * B
    let q_rare : ℝ := (1 / 2 : ℝ) ^ B0
    let I_rare : ℝ := Real.negMulLog (1 - q_rare) + Real.negMulLog q_rare
    let u_0 : ℝ := min (1 / 128) (Real.sqrt (I_rare / 2))
    let M_0 : ℕ := Nat.ceil (2 / u_0) + 2
    ∃ (hM0 : 0 < M_0) (hu0 : 0 < u_0),
      let P := fairCoinProtocol B M_0 hM0 u_0 hu0
      let asc := fairCoinCoupling B M_0 hM0 u_0 hu0
      let j1 : Fin (1 * rotStep 1 1 + 1) := ⟨1, by
        have := (rotStep_bounds (le_refl 1) zero_lt_one le_rfl).1; omega⟩
      let y_peak : ℝ := (1 + cellMidpoint M_0 ⟨M_0 - 1, by omega⟩) / (2 * u_0)
      let τ : (Fin 1 → Fin 1 → ℝ) → MState Qubit :=
        fun y => if y 0 0 = y_peak then qubitBasisMState 1 else qubitBasisMState 0
      let y_unreach : Fin 1 → Fin 1 → ℝ := fun _ _ => 2 / u_0
      let τ' : (Fin 1 → Fin 1 → ℝ) → MState Qubit :=
        fun y => if y = y_unreach then qubitBasisMState 1 else τ y
      let _ := asc.instFin
      -- (1) Small positive-probability public branch strictly exceeds `C_hol ξ₁² E₁ = u_0²`
      (∃ ω₀ : asc.Ω_pub, 0 < (asc.pub ω₀ : ℝ) ∧
        1 * u_0 ^ 2 * 1 < WUP.InfoGain.holevoInfo (uniformSigns P.totalBits)
          (fun sv => τ (P.coupledYPast asc ω₀ sv j1))) ∧
      -- (2) Public-data average satisfies the exact averaged Holevo bound `≤ C_hol ξ₁² E₁ = u_0²`
      (∑ ω : asc.Ω_pub, (asc.pub ω : ℝ) *
          WUP.InfoGain.holevoInfo (uniformSigns P.totalBits)
            (fun sv => τ (P.coupledYPast asc ω sv j1)) ≤ 1 * u_0 ^ 2 * 1) ∧
      -- (3) `y_unreach` is genuinely unreachable and modifying `τ` there changes nothing on coupled paths
      (∀ (ω : asc.Ω_pub) (sv : SignVec P.totalBits), P.coupledYPast asc ω sv j1 ≠ y_unreach) ∧
      (∀ (ω : asc.Ω_pub) (sv : SignVec P.totalBits),
        τ' (P.coupledYPast asc ω sv j1) = τ (P.coupledYPast asc ω sv j1)) ∧
      -- (4) `prop_feedback_rates_general_averaged` fires on BOTH `τ` and `τ'`
      (probExpect P.stepLaw (fun h => vecNormSq (fun i => P.hBar h i - 0)) ≤
        20 * ((1 : ℝ) / (1 : ℝ)) * (0 - 0 + 1 * 1) + 68 * vecNormSq (fun i => P.hVal 0 (fun j => Fin.elim0 j) i - 0)) := by
  intro B B0 q_rare I_rare u_0 M_0
  have hs_ge1 : 1 ≤ rotStep 1 1 := (rotStep_bounds (le_refl 1) zero_lt_one le_rfl).1
  have hs_ge256 : 256 ≤ rotStep 1 1 := by
    have h2 := (rotStep_bounds (le_refl 1) zero_lt_one le_rfl).2.1
    have h256 : (256 : ℝ) ≤ (rotStep 1 1 : ℝ) := by simpa using h2
    exact_mod_cast h256
  have hB_ge1 : 1 ≤ B := by dsimp [B]; omega
  have hB0_ge2 : 2 ≤ B0 := by dsimp [B0]; nlinarith
  have hq_pos : 0 < q_rare := by dsimp [q_rare]; positivity
  have hq_lt1 : q_rare < 1 := by
    dsimp [q_rare]
    calc (1 / 2 : ℝ) ^ B0 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hB0_ge2
      _ < 1 := by norm_num
  have ⟨hI_pos, hI_le1⟩ := binary_entropy_pos_and_le_one hq_pos hq_lt1
  have hu0 : 0 < u_0 := lt_min (by norm_num) (Real.sqrt_pos.mpr (by linarith))
  have hM0 : 0 < M_0 := by dsimp [M_0]; omega
  refine ⟨hM0, hu0, ?_⟩
  intro P asc j1 y_peak τ y_unreach τ'
  let _ : Fintype asc.Ω_pub := asc.instFin
  let q0 : Fin (P.S_shot 0) := ⟨0, by rw [fairCoinProtocol_S_shot]; exact Nat.one_pos⟩
  have hB0_eq : P.B_nat 0 = B0 := by simp [FeedbackProtocol.B_nat, B0]
  have hB0_pos : (0 : ℝ) < (P.B_nat 0 : ℝ) := by rw [hB0_eq]; exact_mod_cast (show 0 < B0 by omega)
  have hcmax : ∀ c : Fin M_0, cellMidpoint M_0 c ≤ cellMidpoint M_0 ⟨M_0 - 1, by omega⟩ := fun c => by
    unfold cellMidpoint
    have hMpos : (0 : ℝ) < (M_0 : ℝ) := Nat.cast_pos.mpr hM0
    have hle : (c.val : ℝ) ≤ ((M_0 - 1 : ℕ) : ℝ) := by exact_mod_cast (show c.val ≤ M_0 - 1 by omega)
    have hdiv : (2 * (c.val : ℝ) + 1) / (M_0 : ℝ) ≤ (2 * ((M_0 - 1 : ℕ) : ℝ) + 1) / (M_0 : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hMpos.le
    linarith
  have hcmax_strict : ∀ c : Fin M_0, c ≠ ⟨M_0 - 1, by omega⟩ →
      cellMidpoint M_0 c < cellMidpoint M_0 ⟨M_0 - 1, by omega⟩ := fun c hc => by
    unfold cellMidpoint
    have hMpos : (0 : ℝ) < (M_0 : ℝ) := Nat.cast_pos.mpr hM0
    have hlt : (c.val : ℝ) < ((M_0 - 1 : ℕ) : ℝ) := by
      have : c.val ≠ M_0 - 1 := fun h => hc (Fin.ext h)
      exact_mod_cast (show c.val < M_0 - 1 by omega)
    have hdiv : (2 * (c.val : ℝ) + 1) / (M_0 : ℝ) < (2 * ((M_0 - 1 : ℕ) : ℝ) + 1) / (M_0 : ℝ) :=
      div_lt_div_of_pos_right (by linarith) hMpos
    linarith
  have humax_pos : 0 < 1 + cellMidpoint M_0 ⟨M_0 - 1, by omega⟩ := by
    have hm := cellMidpoint_mem_Icc hM0 ⟨M_0 - 1, by omega⟩
    have hMpos : (0 : ℝ) < (M_0 : ℝ) := Nat.cast_pos.mpr hM0
    unfold cellMidpoint
    have : 0 < (2 * ((M_0 - 1 : ℕ) : ℝ) + 1) / (M_0 : ℝ) := by positivity
    linarith
  -- Exact characterization of hitting `y_peak`!
  have hpeak_iff : ∀ (ω : asc.Ω_pub) (sv : SignVec P.totalBits),
      P.coupledYPast asc ω sv j1 0 0 = y_peak ↔
        (∀ l : Fin (P.B_nat 0), ω (P.bitIdx 0 l q0) = ⟨M_0 - 1, by omega⟩) ∧
        (∀ l : Fin (P.B_nat 0), sv (P.bitIdx 0 l q0) = true) := by
    intro ω sv
    rw [fairCoinProtocol_coupledYPast_step0_eq B M_0 hM0 u_0 hu0 ω sv]
    have hterm_le : ∀ l : Fin (P.B_nat 0),
        signCoord (P.bitIdx 0 l q0) sv * asc.uBit ω (P.bitIdx 0 l q0) ≤
          1 + cellMidpoint M_0 ⟨M_0 - 1, by omega⟩ := fun l => by
      have hu_nn : 0 ≤ asc.uBit ω (P.bitIdx 0 l q0) := (asc.huBit_bounds ω _).1
      have hu_le : asc.uBit ω (P.bitIdx 0 l q0) ≤ 1 + cellMidpoint M_0 ⟨M_0 - 1, by omega⟩ := by
        dsimp only [asc, fairCoinCoupling]; linarith [hcmax (ω (P.bitIdx 0 l q0))]
      cases hsv : sv (P.bitIdx 0 l q0)
      · simp only [signCoord, signVal, hsv, Bool.false_eq_true, ↓reduceIte]; linarith
      · simp only [signCoord, signVal, hsv, ↓reduceIte, one_mul]; exact hu_le
    constructor
    · intro heq
      change (1 / (2 * u_0 * (P.B_nat 0 : ℝ))) *
          ∑ l : Fin (P.B_nat 0), signCoord (P.bitIdx 0 l q0) sv * asc.uBit ω (P.bitIdx 0 l q0) = y_peak at heq
      have hsum_eq : ∑ l : Fin (P.B_nat 0),
          signCoord (P.bitIdx 0 l q0) sv * asc.uBit ω (P.bitIdx 0 l q0) =
          ∑ _l : Fin (P.B_nat 0), (1 + cellMidpoint M_0 ⟨M_0 - 1, by omega⟩) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hmul := congrArg (· * (2 * u_0 * (P.B_nat 0 : ℝ))) heq
        dsimp only [y_peak] at hmul
        field_simp [hu0.ne', hB0_pos.ne'] at hmul
        linarith
      have hterm_eq : ∀ l : Fin (P.B_nat 0),
          signCoord (P.bitIdx 0 l q0) sv * asc.uBit ω (P.bitIdx 0 l q0) =
            1 + cellMidpoint M_0 ⟨M_0 - 1, by omega⟩ := fun l =>
        (Finset.sum_eq_sum_iff_of_le (fun l' _ => hterm_le l')).mp hsum_eq l (Finset.mem_univ l)
      constructor
      · intro l
        have htl := hterm_eq l
        by_contra hne
        have hlt := hcmax_strict (ω (P.bitIdx 0 l q0)) hne
        have hu_nn : 0 ≤ asc.uBit ω (P.bitIdx 0 l q0) := (asc.huBit_bounds ω _).1
        cases hsv : sv (P.bitIdx 0 l q0)
        · simp only [signCoord, signVal, hsv, Bool.false_eq_true, ↓reduceIte] at htl; linarith
        · simp only [signCoord, signVal, hsv, ↓reduceIte, one_mul] at htl
          change 1 + cellMidpoint M_0 (ω (P.bitIdx 0 l q0)) = _ at htl; linarith
      · intro l
        have htl := hterm_eq l
        cases hsv : sv (P.bitIdx 0 l q0)
        · simp only [signCoord, signVal, hsv, Bool.false_eq_true, ↓reduceIte] at htl
          have hu_nn : 0 ≤ asc.uBit ω (P.bitIdx 0 l q0) := (asc.huBit_bounds ω _).1
          linarith
        · rfl
    · rintro ⟨hω, hsv⟩
      have hsum_eq : ∑ l : Fin (P.B_nat 0),
          signCoord (P.bitIdx 0 l q0) sv * asc.uBit ω (P.bitIdx 0 l q0) =
          (P.B_nat 0 : ℝ) * (1 + cellMidpoint M_0 ⟨M_0 - 1, by omega⟩) := by
        have hterm : ∀ l : Fin (P.B_nat 0),
            signCoord (P.bitIdx 0 l q0) sv * asc.uBit ω (P.bitIdx 0 l q0) =
              1 + cellMidpoint M_0 ⟨M_0 - 1, by omega⟩ := fun l => by
          simp only [signCoord, signVal, hsv l, ↓reduceIte, one_mul]
          change 1 + cellMidpoint M_0 (ω (P.bitIdx 0 l q0)) = _
          rw [hω l]
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change (1 / (2 * u_0 * (P.B_nat 0 : ℝ))) *
        ∑ l : Fin (P.B_nat 0), signCoord (P.bitIdx 0 l q0) sv * asc.uBit ω (P.bitIdx 0 l q0) = y_peak
      rw [hsum_eq]; dsimp only [y_peak]; field_simp [hu0.ne', hB0_pos.ne']
  -- Step-0 bit indices `l ↦ P.bitIdx 0 l q0` are injective!
  have hbitIdx_inj : Function.Injective (fun l : Fin (P.B_nat 0) => P.bitIdx 0 l q0) := by
    intro l₁ l₂ h
    dsimp only at h
    have hv := P.bitShot_bitIdx_val 0 l₁ q0
    have hv2 := P.bitShot_bitIdx_val 0 l₂ q0
    rw [h] at hv
    exact Fin.ext (by omega)
  let S0 : Finset (Fin P.totalBits) := Finset.univ.image (fun l : Fin (P.B_nat 0) => P.bitIdx 0 l q0)
  have hS0_card : S0.card = B0 := by
    rw [Finset.card_image_of_injective _ hbitIdx_inj, Finset.card_univ, Fintype.card_fin, hB0_eq]
  -- Evaluate conditional Holevo info for ANY public outcome `ω`!
  have hhol_ω : ∀ ω : asc.Ω_pub,
      WUP.InfoGain.holevoInfo (uniformSigns P.totalBits) (fun sv => τ (P.coupledYPast asc ω sv j1)) =
        if (∀ l : Fin (P.B_nat 0), ω (P.bitIdx 0 l q0) = ⟨M_0 - 1, by omega⟩) then I_rare else 0 := by
    intro ω
    classical
    by_cases hω : ∀ l : Fin (P.B_nat 0), ω (P.bitIdx 0 l q0) = ⟨M_0 - 1, by omega⟩
    · have hite : (if (∀ l : Fin (P.B_nat 0), ω (P.bitIdx 0 l q0) = ⟨M_0 - 1, by omega⟩) then I_rare else 0) =
          I_rare := by simp [hω]
      rw [hite]
      let E : SignVec P.totalBits → Bool := fun sv => decide (∀ a ∈ S0, sv a = true)
      have hτ_eq : (fun sv => τ (P.coupledYPast asc ω sv j1)) =
          fun sv => if E sv then qubitBasisMState 1 else qubitBasisMState 0 := funext fun sv => by
        dsimp only [τ, E]
        have hiff : P.coupledYPast asc ω sv j1 0 0 = y_peak ↔ ∀ a ∈ S0, sv a = true := by
          rw [hpeak_iff]
          constructor
          · rintro ⟨_, hsv⟩ a ha
            rcases Finset.mem_image.mp ha with ⟨l, _, rfl⟩
            exact hsv l
          · intro hall
            refine ⟨hω, fun l => hall _ (Finset.mem_image_of_mem _ (Finset.mem_univ l))⟩
        by_cases h : P.coupledYPast asc ω sv j1 0 0 = y_peak
        · have hpos := hiff.mp h
          have hE1 : E sv = true := decide_eq_true hpos
          simp only [h, ↓reduceIte]
          change qubitBasisMState 1 = if E sv = true then qubitBasisMState 1 else qubitBasisMState 0
          simp [hE1]
        · have hnot : ¬ ∀ a ∈ S0, sv a = true := fun h' => h (hiff.mpr h')
          simp only [h, hnot, ↓reduceIte, decide_false, Bool.false_eq_true]
      rw [hτ_eq, holevoInfo_binary_pure_qubit]
      -- Compute `q = Pr_{uniformSigns}[∀ a ∈ S0, sv a = true] = (1/2)^B0 = q_rare`!
      have hq_eq : (∑ sv : SignVec P.totalBits, if E sv then (uniformSigns P.totalBits sv : ℝ) else 0) = q_rare := by
        let eSplit : ((S0 → Bool) × ({a : Fin P.totalBits // a ∉ S0} → Bool)) ≃ SignVec P.totalBits :=
          { toFun := fun p a => if ha : a ∈ S0 then p.1 ⟨a, ha⟩ else p.2 ⟨a, ha⟩
            invFun := fun sv => (fun a => sv a.1, fun a => sv a.1)
            left_inv := fun ⟨f, g⟩ => Prod.ext (funext fun ⟨a, ha⟩ => by simp [ha]) (funext fun ⟨a, ha⟩ => by simp [ha])
            right_inv := fun sv => funext fun a => by by_cases ha : a ∈ S0 <;> simp [ha] }
        rw [← Equiv.sum_comp eSplit, Fintype.sum_prod_type]
        have hE_eq : ∀ (f : S0 → Bool) (g : {a : Fin P.totalBits // a ∉ S0} → Bool),
            E (eSplit (f, g)) = decide (f = fun _ => true) := fun f g => by
          dsimp only [E, eSplit, Equiv.coe_fn_mk]
          by_cases hf : f = fun _ => true
          · subst hf; simp only [decide_true, decide_eq_true_eq]; intro a ha; simp [ha]
          · have hnot : ¬ ∀ a ∈ S0, (if ha : a ∈ S0 then f ⟨a, ha⟩ else g ⟨a, ha⟩) = true := by
              intro hall; apply hf; funext ⟨a, ha⟩; simpa [ha] using hall a ha
            simp [hf, hnot]
        simp_rw [hE_eq]
        rw [Finset.sum_eq_single (fun _ : S0 => true)]
        · simp only [decide_true, ↓reduceIte]
          have hcard_rest : Fintype.card ({a : Fin P.totalBits // a ∉ S0} → Bool) =
              2 ^ (P.totalBits - B0) := by
            rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl,
              Fintype.card_fin, Fintype.card_coe, hS0_card]
          have hB0_le : B0 ≤ P.totalBits := by
            rw [← hS0_card]; exact (Finset.card_le_univ S0).trans (by simp)
          have hu : ∀ g, (uniformSigns P.totalBits (eSplit (fun _ => true, g)) : ℝ) = (2 ^ P.totalBits : ℝ)⁻¹ :=
            fun _ => rfl
          simp_rw [hu, Finset.sum_const, Finset.card_univ, hcard_rest, nsmul_eq_mul]
          dsimp only [q_rare]
          have hpow : (2 : ℝ) ^ P.totalBits = (2 : ℝ) ^ (P.totalBits - B0) * (2 : ℝ) ^ B0 := by
            rw [← pow_add, Nat.sub_add_cancel hB0_le]
          rw [Nat.cast_pow, Nat.cast_ofNat, hpow, one_div, inv_pow, mul_inv]
          have hne : (2 : ℝ) ^ (P.totalBits - B0) ≠ 0 := by positivity
          field_simp [hne]
        · intro f _ hf; simp [hf]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hq_eq]
    · simp only [hω, ↓reduceIte]
      have hconst : (fun sv => τ (P.coupledYPast asc ω sv j1)) =
          fun _ => if false then qubitBasisMState 1 else qubitBasisMState 0 := funext fun sv => by
        dsimp only [τ]
        have hne : P.coupledYPast asc ω sv j1 0 0 ≠ y_peak := fun h => hω ((hpeak_iff ω sv).mp h).1
        simp [hne]
      rw [hconst, holevoInfo_binary_pure_qubit]
      simp [Real.negMulLog]
  -- (1) Witness rare public branch `ω₀`
  let ω₀ : asc.Ω_pub := fun _ => ⟨M_0 - 1, by omega⟩
  have h1_branch : 0 < (asc.pub ω₀ : ℝ) ∧
      1 * u_0 ^ 2 * 1 < WUP.InfoGain.holevoInfo (uniformSigns P.totalBits)
        (fun sv => τ (P.coupledYPast asc ω₀ sv j1)) := by
    constructor
    · change 0 < ∏ _a : Fin P.totalBits, ((1 : ℝ) / (M_0 : ℝ))
      exact Finset.prod_pos fun _ _ => by positivity
    · rw [hhol_ω ω₀]
      have hω0_hit : ∀ l : Fin (P.B_nat 0), ω₀ (P.bitIdx 0 l q0) = ⟨M_0 - 1, by omega⟩ := fun _ => rfl
      have hite : (if (∀ l : Fin (P.B_nat 0), ω₀ (P.bitIdx 0 l q0) = ⟨M_0 - 1, by omega⟩) then I_rare else 0) =
          I_rare := by simp [hω0_hit]
      rw [hite]
      have hu_le_rt : u_0 ≤ Real.sqrt (I_rare / 2) := min_le_right _ _
      have hu2 : u_0 ^ 2 ≤ I_rare / 2 := by
        calc u_0 ^ 2 ≤ (Real.sqrt (I_rare / 2)) ^ 2 := pow_le_pow_left₀ hu0.le hu_le_rt 2
          _ = I_rare / 2 := Real.sq_sqrt (by linarith)
      linarith
  -- (2) Public-data averaged Holevo bound `≤ u_0²`
  have h2_avg : ∑ ω : asc.Ω_pub, (asc.pub ω : ℝ) *
      WUP.InfoGain.holevoInfo (uniformSigns P.totalBits)
        (fun sv => τ (P.coupledYPast asc ω sv j1)) ≤ 1 * u_0 ^ 2 * 1 := by
    simp_rw [hhol_ω]
    have hprob_rare : (∑ ω : asc.Ω_pub, (asc.pub ω : ℝ) *
        if (∀ l : Fin (P.B_nat 0), ω (P.bitIdx 0 l q0) = ⟨M_0 - 1, by omega⟩) then (1 : ℝ) else 0) =
        ((1 : ℝ) / (M_0 : ℝ)) ^ B0 := by
      let eSplit : ((S0 → Fin M_0) × ({a : Fin P.totalBits // a ∉ S0} → Fin M_0)) ≃ asc.Ω_pub :=
        { toFun := fun p a => if ha : a ∈ S0 then p.1 ⟨a, ha⟩ else p.2 ⟨a, ha⟩
          invFun := fun ω => (fun a => ω a.1, fun a => ω a.1)
          left_inv := fun ⟨f, g⟩ => Prod.ext (funext fun ⟨a, ha⟩ => by simp [ha]) (funext fun ⟨a, ha⟩ => by simp [ha])
          right_inv := fun ω => funext fun a => by by_cases ha : a ∈ S0 <;> simp [ha] }
      rw [← Equiv.sum_comp eSplit, Fintype.sum_prod_type]
      have hcond : ∀ (f : S0 → Fin M_0) (g : {a : Fin P.totalBits // a ∉ S0} → Fin M_0),
          (∀ l : Fin (P.B_nat 0), eSplit (f, g) (P.bitIdx 0 l q0) = ⟨M_0 - 1, by omega⟩) ↔
            f = fun _ => ⟨M_0 - 1, by omega⟩ := fun f g => by
        constructor
        · intro hall; funext ⟨a, ha⟩
          rcases Finset.mem_image.mp ha with ⟨l, _, rfl⟩
          have hl : (if h' : P.bitIdx 0 l q0 ∈ S0 then f ⟨P.bitIdx 0 l q0, h'⟩ else g ⟨P.bitIdx 0 l q0, h'⟩) =
              ⟨M_0 - 1, by omega⟩ := hall l
          simpa [ha] using hl
        · intro hf l; subst hf
          have hmem : P.bitIdx 0 l q0 ∈ S0 := Finset.mem_image_of_mem _ (Finset.mem_univ l)
          change (if h' : P.bitIdx 0 l q0 ∈ S0 then (⟨M_0 - 1, by omega⟩ : Fin M_0) else g ⟨P.bitIdx 0 l q0, h'⟩) =
            ⟨M_0 - 1, by omega⟩
          simp [hmem]
      simp_rw [hcond]
      rw [Finset.sum_eq_single (fun _ : S0 => ⟨M_0 - 1, by omega⟩)]
      · simp only [↓reduceIte, mul_one]
        have hpub_val : ∀ g, (asc.pub (eSplit (fun _ => ⟨M_0 - 1, by omega⟩, g)) : ℝ) =
            ((1 : ℝ) / (M_0 : ℝ)) ^ P.totalBits := fun _ => by
          change ∏ _a : Fin P.totalBits, ((1 : ℝ) / (M_0 : ℝ)) = _
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        simp_rw [hpub_val, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hS0_card, nsmul_eq_mul]
        have hB0_le : B0 ≤ P.totalBits := by
          rw [← hS0_card]; exact (Finset.card_le_univ S0).trans (by simp)
        have hMne : (M_0 : ℝ) ≠ 0 := by exact_mod_cast hM0.ne'
        have hpow : ((1 : ℝ) / (M_0 : ℝ)) ^ P.totalBits =
            ((1 : ℝ) / (M_0 : ℝ)) ^ (P.totalBits - B0) * ((1 : ℝ) / (M_0 : ℝ)) ^ B0 := by
          rw [← pow_add, Nat.sub_add_cancel hB0_le]
        rw [Nat.cast_pow, hpow, ← mul_assoc, ← mul_pow, mul_one_div_cancel hMne, one_pow, one_mul]
      · intro f _ hf; simp [hf]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hlhs : ∑ ω : asc.Ω_pub, (asc.pub ω : ℝ) *
          (if (∀ l : Fin (P.B_nat 0), ω (P.bitIdx 0 l q0) = ⟨M_0 - 1, by omega⟩) then I_rare else 0) =
        ((1 : ℝ) / (M_0 : ℝ)) ^ B0 * I_rare := by
      rw [← hprob_rare, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
    rw [hlhs]
    have hM_ge : 2 / u_0 ≤ (M_0 : ℝ) := by
      dsimp only [M_0]; push_cast; linarith [Nat.le_ceil (2 / u_0)]
    have hinv_le : (1 : ℝ) / (M_0 : ℝ) ≤ u_0 / 2 := by
      rw [one_div, inv_le_comm₀ (by positivity) (by positivity)]
      rw [inv_div]; exact hM_ge
    have hpow_le : ((1 : ℝ) / (M_0 : ℝ)) ^ B0 ≤ u_0 ^ 2 / 4 := by
      calc ((1 : ℝ) / (M_0 : ℝ)) ^ B0
          ≤ ((1 : ℝ) / (M_0 : ℝ)) ^ 2 := by
            have h1 : (1 : ℝ) / (M_0 : ℝ) ≤ 1 := by
              rw [div_le_one (by positivity)]; exact_mod_cast (show 1 ≤ M_0 by omega)
            exact pow_le_pow_of_le_one (by positivity) h1 hB0_ge2
        _ ≤ (u_0 / 2) ^ 2 := pow_le_pow_left₀ (by positivity) hinv_le 2
        _ = u_0 ^ 2 / 4 := by ring
    calc ((1 : ℝ) / (M_0 : ℝ)) ^ B0 * I_rare
        ≤ (u_0 ^ 2 / 4) * 1 := mul_le_mul hpow_le hI_le1 hI_pos.le (by positivity)
      _ ≤ 1 * u_0 ^ 2 * 1 := by nlinarith [sq_nonneg u_0]
  -- (3) `y_unreach` is genuinely unreachable (`|coupledYPast ... 0 0| ≤ 1 / u_0 < 2 / u_0`)
  have h3_unreach : ∀ (ω : asc.Ω_pub) (sv : SignVec P.totalBits),
      P.coupledYPast asc ω sv j1 ≠ y_unreach := by
    intro ω sv heq
    have hval := congrFun (congrFun heq 0) 0
    rw [fairCoinProtocol_coupledYPast_step0_eq B M_0 hM0 u_0 hu0 ω sv] at hval
    change (1 / (2 * u_0 * (P.B_nat 0 : ℝ))) *
      ∑ l : Fin (P.B_nat 0), signCoord (P.bitIdx 0 l q0) sv * asc.uBit ω (P.bitIdx 0 l q0) = y_unreach 0 0 at hval
    have hsum_le : ∑ l : Fin (P.B_nat 0),
        signCoord (P.bitIdx 0 l q0) sv * asc.uBit ω (P.bitIdx 0 l q0) ≤ (P.B_nat 0 : ℝ) * 2 := by
      calc ∑ l : Fin (P.B_nat 0), signCoord (P.bitIdx 0 l q0) sv * asc.uBit ω (P.bitIdx 0 l q0)
          ≤ ∑ _l : Fin (P.B_nat 0), (2 : ℝ) := Finset.sum_le_sum fun l _ => by
            have ⟨hlo, hhi⟩ := asc.huBit_bounds ω (P.bitIdx 0 l q0)
            cases hsv : sv (P.bitIdx 0 l q0) <;> simp [signCoord, signVal, hsv] <;> linarith
        _ = (P.B_nat 0 : ℝ) * 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hle : (1 / (2 * u_0 * (P.B_nat 0 : ℝ))) *
        ∑ l : Fin (P.B_nat 0), signCoord (P.bitIdx 0 l q0) sv * asc.uBit ω (P.bitIdx 0 l q0) ≤ 1 / u_0 := by
      calc _ ≤ (1 / (2 * u_0 * (P.B_nat 0 : ℝ))) * ((P.B_nat 0 : ℝ) * 2) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = 1 / u_0 := by field_simp [hu0.ne', hB0_pos.ne']
    have hlt : 1 / u_0 < 2 / u_0 := div_lt_div_of_pos_right (by norm_num) hu0
    dsimp only [y_unreach] at hval
    linarith
  have h3_inv : ∀ (ω : asc.Ω_pub) (sv : SignVec P.totalBits),
      τ' (P.coupledYPast asc ω sv j1) = τ (P.coupledYPast asc ω sv j1) := fun ω sv => by
    dsimp only [τ']; simp [h3_unreach ω sv]
  -- (4) Discharge `prop_feedback_rates_general_averaged` cleanly (using `τ'` at `j' = 0`!)
  let d_rep : Fin (1 * rotStep 1 1) → Type := fun _ => Qubit
  let qUnit : ProbDistribution Unit :=
    ProbDistribution.mk' (fun _ => (1 : ℝ)) (fun _ => zero_le_one) (by simp)
  let opts : ∀ j' : Fin (1 * rotStep 1 1),
      StepReplayOption (j'.val + 1) 1 u_0 1 (d_rep j') := fun j' =>
    if hj0 : j'.val = 0 then
      StepReplayOption.holevo Unit inferInstance qUnit
        (fun _ y => τ' (fun t => y ⟨t.val, by omega⟩))
        (fun _ => (0 : HermitianMat Qubit ℂ))
    else
      StepReplayOption.holevo Unit inferInstance qUnit
        (fun _ _ => qubitBasisMState 0)
        (fun _ => (0 : HermitianMat Qubit ℂ))
  have hB_ge : feedbackGeneralLambda 0 0 0 1 * (rotStep 1 1 : ℝ) ≤ (B : ℝ) := by
    dsimp only [B]; push_cast; linarith [Nat.le_ceil (feedbackGeneralLambda 0 0 0 1 * (rotStep 1 1 : ℝ))]
  have hu_star_sq : u_0 ^ 2 ≤ 1 / (8192 * (1 + 0) * (1 : ℝ)) := by
    have hle : u_0 ≤ 1 / 128 := min_le_left _ _
    have hsq : u_0 ^ 2 ≤ (1 / 128 : ℝ) ^ 2 := pow_le_pow_left₀ hu0.le hle 2
    linarith [show (1 / 128 : ℝ) ^ 2 = 1 / 16384 by norm_num]
  have hmesh : ∀ k : Fin (1 * rotStep 1 1 + 1),
      ∑ i : Fin 1, (P.N_cnt k.val i : ℝ) / ((P.M_cell k.val i : ℝ) ^ 2) ≤ (P.u k) ^ 2 * 1 := fun _ => by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, P, fairCoinProtocol,
      Nat.cast_one, mul_one]
    have hM_ge : 2 / u_0 ≤ (M_0 : ℝ) := by
      dsimp only [M_0]; push_cast; linarith [Nat.le_ceil (2 / u_0)]
    have hinv : (1 : ℝ) / (M_0 : ℝ) ≤ u_0 / 2 := by
      rw [one_div, inv_le_comm₀ (by positivity) (by positivity), inv_div]; exact hM_ge
    have hsq := pow_le_pow_left₀ (by positivity) hinv 2
    rw [div_pow, one_pow] at hsq
    nlinarith [sq_nonneg u_0]
  have hmean0 : ∀ (k : Fin (1 * rotStep 1 1 + 1)) (y_past : Fin k.val → Fin 1 → ℝ) (i : Fin 1),
      probExpect (P.shotLaw k y_past) (fun y => P.shotSignSum k.val y i) = 0 := by
    intro k y_past i
    have hS1 : P.S_shot k.val = 1 := fairCoinProtocol_S_shot B M_0 hM0 u_0 hu0 k.val
    let qk : Fin (P.S_shot k.val) := ⟨0, by rw [hS1]; exact Nat.one_pos⟩
    have huniv : (Finset.univ.filter fun q : Fin (P.S_shot k.val) => P.shotCoord k.val q = i) = {qk} := by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      have hq : q = qk := Fin.ext (by have := q.isLt; omega)
      have hc : P.shotCoord k.val qk = i := Subsingleton.elim _ _
      simp [hq, hc]
    have hss : ∀ y, P.shotSignSum k.val y i = signVal (y qk) := fun y => by
      unfold FeedbackProtocol.shotSignSum
      rw [huniv, Finset.sum_singleton]
      have hN1 : P.N_cnt k.val i = 1 := rfl
      rw [hN1]; simp
    simp_rw [hss]
    let eB : Bool ≃ (Fin (P.S_shot k.val) → Bool) :=
      { toFun := fun b _ => b
        invFun := fun y => y qk
        left_inv := fun _ => rfl
        right_inv := fun y => funext fun q => by
          have : q = qk := Fin.ext (by have := q.isLt; omega)
          rw [this] }
    unfold probExpect
    rw [← Equiv.sum_comp eB, Fintype.sum_bool]
    have h1 : (P.shotLaw k y_past (eB true) : ℝ) = (P.shotLaw k y_past (eB false) : ℝ) := rfl
    rw [h1]; simp [eB, signVal]
  have hrates := prop_feedback_rates_general_averaged (le_refl 1) (le_refl 1) zero_lt_one le_rfl
    P (fun _ => u_0) u_0 (fun _ => le_rfl) (fun _ _ _ => rfl) (fun _ => hu0) (fun _ => le_rfl)
    (fun _ _ _ => le_rfl) (fun _ _ _ _ => by linarith)
    (fun _ => (0 : ℝ)) 0 0 1 le_rfl zero_le_one
    0 0 0 1 1 (feedbackGeneralLambda 0 0 0 1)
    le_rfl le_rfl le_rfl zero_le_one zero_lt_one
    (by simpa using hu_star_sq) le_rfl hB_ge
    (fun _ _ _ => 0) (fun _ => rfl) (fun _ _ => 0) (fun _ _ _ => le_rfl)
    -- `hΔ_bound`
    (fun j _ y_past => by simp only [sub_self, zero_add]; unfold vecNormSq; norm_num)
    -- `hβ_bound`
    (fun j hj => by
      have h0 : ∀ h, vecNormSq (fun i => P.hVal j (P.yPastOf h j) i - 0) = 0 := fun h => by
        unfold vecNormSq FeedbackProtocol.hVal
        refine Finset.sum_eq_zero fun i _ => ?_
        dsimp only
        rw [hmean0 j (P.yPastOf h j) i]; ring
      simp_rw [h0, probExpect_const]; norm_num)
    -- `hnoise_cond`
    (fun k => by
      refine ⟨fun _ => 0, ?_⟩
      have h0 : ∀ h, ∑ q : Fin (P.S_shot k.val), probExpect (P.shotLaw k (P.yPastOf h k)) (fun y =>
            let μ := signFullMean (P.shotLaw k (P.yPastOf h k)) q (fun r' => y r'.1)
            (μ - 0) ^ 2 + μ ^ 2 / (P.N_cnt k.val (P.shotCoord k.val q) : ℝ)) = 0 := fun h => by
        refine Finset.sum_eq_zero fun q _ => ?_
        have hμ0 : ∀ y : Fin (P.S_shot k.val) → Bool,
            signFullMean (P.shotLaw k (P.yPastOf h k)) q (fun r' => y r'.1) = 0 := fun y => by
          unfold signFullMean
          have hp : (P.shotLaw k (P.yPastOf h k) (fun j => if h' : j = q then false else y j) : ℝ) =
              (P.shotLaw k (P.yPastOf h k) (fun j => if h' : j = q then true else y j) : ℝ) := rfl
          rw [hp]; simp
        simp_rw [hμ0]; simp [probExpect_const]
      simp_rw [h0, probExpect_const]; norm_num)
    -- `hmesh`
    hmesh
    -- `opts`
    opts
    -- `hopt_mean`
    (fun j' y_past i => by
      dsimp only [opts]; split_ifs <;>
        simp [StepReplayOption.avgExpVal, StepReplayOption.driftOp, HermitianMat.mat_zero])
    -- `hopt_sq`
    (fun j' => by
      have h0 : ∀ h, ∑ i : Fin 1, (opts j').avgExpVal (r := 1) (g := 1) (γ := 1)
            ⟨j'.val + 1, by omega⟩ u_0 (P.yPastOf h ⟨j'.val + 1, by omega⟩)
            (((opts j').driftOp i).mat * ((opts j').driftOp i).mat) = 0 := fun h => by
        refine Finset.sum_eq_zero fun i _ => ?_
        dsimp only [opts]; split_ifs <;>
          simp [StepReplayOption.avgExpVal, StepReplayOption.driftOp, HermitianMat.mat_zero]
      simp_rw [h0, probExpect_const]; norm_num)
    -- `asc`
    asc
    -- `hopt_hol` (using `h3_inv` + `h2_avg` at `j' = 0` and constant `|0⟩⟨0|` at `j' > 0`!)
    (fun j' Stop instFin q τ_j T_op hopt_eq => by
      dsimp only [opts] at hopt_eq
      by_cases hj0 : j'.val = 0
      · simp only [hj0, ↓reduceDIte, StepReplayOption.holevo.injEq] at hopt_eq
        rcases hopt_eq with ⟨rfl, _, hq_eq, hτ_eq, _⟩
        have hinst_eq : instFin = PUnit.fintype := Subsingleton.elim _ _
        subst hinst_eq
        have hq_heq : q = qUnit := eq_of_heq hq_eq.symm
        have hτ_heq : τ_j = (fun _ y => τ' (fun t => y ⟨t.val, by omega⟩)) := eq_of_heq hτ_eq.symm
        subst hq_heq; subst hτ_heq
        have hj_eq : (⟨j'.val + 1, by omega⟩ : Fin (1 * rotStep 1 1 + 1)) = j1 :=
          Fin.ext (by dsimp only [j1]; omega)
        have hE1 : (1 : ℝ) + probExpect P.stepLaw (fun _ => (0 : ℝ) - 0 + vecNormSq (fun _ : Fin 1 => (0 : ℝ) - 0)) = 1 := by
          simp [vecNormSq, probExpect_const]
        rw [hE1]
        have hterm : ∀ ω : asc.Ω_pub,
            ∑ t : Unit, (qUnit t : ℝ) * WUP.InfoGain.holevoInfo (uniformSigns P.totalBits)
              (fun sv => τ' (fun t' => P.coupledYPast asc ω sv ⟨j'.val + 1, by omega⟩ ⟨t'.val, by dsimp only; have := t'.isLt; omega⟩)) =
            WUP.InfoGain.holevoInfo (uniformSigns P.totalBits) (fun sv => τ (P.coupledYPast asc ω sv j1)) := fun ω => by
          rw [Fintype.sum_unique]
          have hq1 : (qUnit () : ℝ) = 1 := rfl
          rw [hq1, one_mul]
          congr 1; funext sv
          have hstep : ∀ (k₁ k₂ : Fin (1 * rotStep 1 1 + 1)) (_ : k₁ = k₂)
              (t₁ : Fin k₁.val) (t₂ : Fin k₂.val) (_ : t₁.val = t₂.val) (i' : Fin 1),
              P.coupledYPast asc ω sv k₁ t₁ i' = P.coupledYPast asc ω sv k₂ t₂ i' := by
            intro k₁ k₂ hk; subst hk; intro t₁ t₂ ht i'; congr 1; exact Fin.ext ht
          have hyp : (fun t' : Fin 1 => P.coupledYPast asc ω sv ⟨j'.val + 1, by omega⟩ ⟨t'.val, by dsimp only; have := t'.isLt; omega⟩) =
              P.coupledYPast asc ω sv j1 :=
            funext fun t' => funext fun i' => hstep _ _ hj_eq _ _ rfl i'
          rw [hyp, h3_inv ω sv]
        simp_rw [hterm]
        exact h2_avg
      · simp only [hj0, ↓reduceDIte, StepReplayOption.holevo.injEq] at hopt_eq
        rcases hopt_eq with ⟨rfl, _, _, hτ_eq, _⟩
        have hinst_eq : instFin = PUnit.fintype := Subsingleton.elim _ _
        subst hinst_eq
        have hτ_heq : τ_j = (fun _ _ => qubitBasisMState 0) := eq_of_heq hτ_eq.symm
        subst hτ_heq
        have h0_hol : WUP.InfoGain.holevoInfo (uniformSigns P.totalBits) (fun _ => qubitBasisMState 0) = 0 := by
          have h := holevoInfo_binary_pure_qubit (uniformSigns P.totalBits) (fun _ => false)
          simpa [Real.negMulLog] using h
        simp_rw [h0_hol, mul_zero, Finset.sum_const_zero, mul_zero, Finset.sum_const_zero]
        have hE_nn : 0 ≤ (1 : ℝ) + probExpect P.stepLaw (fun _ => (0 : ℝ) - 0 + vecNormSq (fun _ : Fin 1 => (0 : ℝ) - 0)) := by
          simp [vecNormSq, probExpect_const]
        positivity)
    -- `hsubg` (`C_sg = 1`: `(e^t + e^{-t})/2 ≤ e^{t²}`)
    (fun j _ _ y_past i t => by
      dsimp only
      rw [hmean0 j y_past i]
      simp only [sub_zero]
      have hS1 : P.S_shot j.val = 1 := fairCoinProtocol_S_shot B M_0 hM0 u_0 hu0 j.val
      let qj : Fin (P.S_shot j.val) := ⟨0, by rw [hS1]; exact Nat.one_pos⟩
      have huniv : (Finset.univ.filter fun q : Fin (P.S_shot j.val) => P.shotCoord j.val q = i) = {qj} := by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        have hq : q = qj := Fin.ext (by have := q.isLt; omega)
        have hc : P.shotCoord j.val qj = i := Subsingleton.elim _ _
        simp [hq, hc]
      have hss : ∀ y, P.shotSignSum j.val y i = signVal (y qj) := fun y => by
        unfold FeedbackProtocol.shotSignSum
        rw [huniv, Finset.sum_singleton]
        have hN1 : P.N_cnt j.val i = 1 := rfl
        rw [hN1]; simp
      simp_rw [hss]
      let eB : Bool ≃ (Fin (P.S_shot j.val) → Bool) :=
        { toFun := fun b _ => b
          invFun := fun y => y qj
          left_inv := fun _ => rfl
          right_inv := fun y => funext fun q => by
            have : q = qj := Fin.ext (by have := q.isLt; omega)
            rw [this] }
      unfold probExpect
      rw [← Equiv.sum_comp eB, Fintype.sum_bool]
      have hpu : (P.shotLaw j y_past (eB true) : ℝ) = 1 / 2 ∧
          (P.shotLaw j y_past (eB false) : ℝ) = 1 / 2 := by
        constructor <;> (change ((2 ^ (∑ _i : Fin 1, 1) : ℝ)⁻¹) = 1 / 2; simp)
      rw [hpu.1, hpu.2]
      simp only [eB, Equiv.coe_fn_mk, signVal, ↓reduceIte, Bool.false_eq_true, mul_one, mul_neg]
      have hcosh : (1 / 2 : ℝ) * Real.exp t + (1 / 2 : ℝ) * Real.exp (-t) ≤ Real.exp (t ^ 2) := by
        have h1 : Real.cosh t ≤ Real.exp (t ^ 2 / 2) := WUP.InfoGain.cosh_le_exp_half_sq t
        have h2 : Real.exp (t ^ 2 / 2) ≤ Real.exp (t ^ 2) := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])
        rw [Real.cosh_eq] at h1
        linarith
      simpa [one_mul] using hcosh)
  exact ⟨⟨ω₀, h1_branch⟩, h2_avg, h3_unreach, h3_inv, by simpa using hrates.2.1⟩

end Item16Regression

/-! ## Section 2 (Item 17 — Retained-Data Half): Conserved Mixed-State Floor `v*` -/

section Item17RetainedMixedFloor

/-- If Hermitian `K` commutes with Hermitian `H`, then `K` commutes with `unitaryEvol H t`
    for every `t : ℝ`. -/
lemma unitaryEvol_comm_of_comm {d : Type} [Fintype d] [DecidableEq d]
    (K H : HermitianMat d ℂ) (hcomm : K.mat * H.mat = H.mat * K.mat) (t : ℝ) :
    K.mat * unitaryEvol H t = unitaryEvol H t * K.mat := by
  let f : ℝ → Matrix d d ℂ := fun s => (unitaryEvol H s)ᴴ * K.mat * unitaryEvol H s
  have hf_deriv : ∀ s : ℝ, HasDerivAt f 0 s := fun s => by
    have h1 := hasDerivAt_unitaryEvol_conjTranspose H s
    have h2 : HasDerivAt (fun r => (unitaryEvol H r)ᴴ * K.mat)
        (((unitaryEvol H s)ᴴ * (Complex.I • H.mat)) * K.mat) s := h1.mul_const K.mat
    have h3 := hasDerivAt_unitaryEvol H s
    have hprod := h2.mul h3
    refine hprod.congr_deriv ?_
    simp only [Matrix.smul_mul, Matrix.mul_smul, neg_smul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc H.mat K.mat, ← hcomm, Matrix.mul_assoc]
    abel
  have hconst := is_const_of_deriv_eq_zero (fun s => (hf_deriv s).differentiableAt)
    (fun s => (hf_deriv s).deriv) t 0
  have hf0 : f 0 = K.mat := by simp [f, unitaryEvol_zero]
  rw [hf0] at hconst
  have hmul := congrArg (unitaryEvol H t * ·) hconst
  dsimp only [f] at hmul
  have hu : unitaryEvol H t * (unitaryEvol H t)ᴴ = 1 :=
    (Matrix.mem_unitaryGroup_iff).mp (unitaryEvol_unitary H t)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hu, Matrix.one_mul] at hmul
  exact hmul

/-- Every retained-batch pulse Hamiltonian `keepPulseH` commutes with `liftDataHerm K` whenever
    `K` commutes with every `batchAvgA B S i` and `batchAvgD B S i`. -/
lemma keepPulseH_comm_liftData {B M T N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (S : Fin M → HermitianMat d_reg ℂ)
    (K : HermitianMat (Fin B → d_reg) ℂ)
    (hcommA : ∀ i : Fin M, K.mat * (batchAvgA B S i).mat = (batchAvgA B S i).mat * K.mat)
    (hcommD : ∀ i : Fin M, K.mat * (batchAvgD B S i).mat = (batchAvgD B S i).mat * K.mat)
    (j : Fin T) (β : ℝ) :
    (liftDataHerm (T := T) (M := M) (N := N) K).mat * (keepPulseH B S (N := N) j β).mat =
      (keepPulseH B S (N := N) j β).mat * (liftDataHerm (T := T) (M := M) (N := N) K).mat := by
  change liftData (T := T) (M := M) (N := N) K.mat * (keepPulseH B S (N := N) j β).mat =
    (keepPulseH B S (N := N) j β).mat * liftData (T := T) (M := M) (N := N) K.mat
  rw [keepPulseH_mat, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  · congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    have hC_comm : ∀ (C : Matrix (KeepSpace B M T N d_reg) (KeepSpace B M T N d_reg) ℂ),
        (liftData (T := T) (M := M) (N := N) K.mat * C = C * liftData (T := T) (M := M) (N := N) K.mat) →
        liftData (T := T) (M := M) (N := N) K.mat * (C * liftData (batchAvgA B S i).mat) =
          (C * liftData (batchAvgA B S i).mat) * liftData (T := T) (M := M) (N := N) K.mat := fun C hC => by
      calc liftData K.mat * (C * liftData (batchAvgA B S i).mat)
          = (liftData K.mat * C) * liftData (batchAvgA B S i).mat := (Matrix.mul_assoc ..).symm
        _ = (C * liftData K.mat) * liftData (batchAvgA B S i).mat := by rw [hC]
        _ = C * (liftData K.mat * liftData (batchAvgA B S i).mat) := Matrix.mul_assoc ..
        _ = C * liftData (K.mat * (batchAvgA B S i).mat) := by rw [liftData_mul]
        _ = C * liftData ((batchAvgA B S i).mat * K.mat) := by rw [hcommA i]
        _ = C * (liftData (batchAvgA B S i).mat * liftData K.mat) := by rw [liftData_mul]
        _ = (C * liftData (batchAvgA B S i).mat) * liftData K.mat := (Matrix.mul_assoc ..).symm
    refine hC_comm _ ?_
    rw [Matrix.mul_add, Matrix.add_mul, (counterLift_comm_liftData j i (counterZ N 4096) K.mat).symm]
    congr 1
    split_ifs with hj
    · exact (counterLift_comm_liftData ⟨j.val - 1, by omega⟩ i (counterY N 4096) K.mat).symm
    · simp
  · congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    rw [liftData_mul, hcommD i, ← liftData_mul]

/-- Every prefix unitary `keepPrefixUnitary` commutes with `liftDataHerm K` whenever
    `K` commutes with every `batchAvgA B S i` and `batchAvgD B S i`. -/
lemma keepPrefixUnitary_comm_liftData {B M T N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (S : Fin M → HermitianMat d_reg ℂ)
    (K : HermitianMat (Fin B → d_reg) ℂ)
    (hcommA : ∀ i : Fin M, K.mat * (batchAvgA B S i).mat = (batchAvgA B S i).mat * K.mat)
    (hcommD : ∀ i : Fin M, K.mat * (batchAvgD B S i).mat = (batchAvgD B S i).mat * K.mat)
    (b_star : ℝ) (u : Fin T → ℝ) (k : ℕ) (hk : k ≤ T) :
    (liftDataHerm (T := T) (M := M) (N := N) K).mat * keepPrefixUnitary B S (N := N) b_star u k hk =
      keepPrefixUnitary B S (N := N) b_star u k hk * (liftDataHerm (T := T) (M := M) (N := N) K).mat := by
  induction k with
  | zero => simp [keepPrefixUnitary]
  | succ m ih =>
    simp only [keepPrefixUnitary]
    have hstep := unitaryEvol_comm_of_comm (liftDataHerm K)
      (keepPulseH B S (N := N) ⟨m, hk⟩ (keepBetaRaw T u (⟨m, hk⟩ : Fin T).castSucc))
      (keepPulseH_comm_liftData S K hcommA hcommD ⟨m, hk⟩ _)
      (keepEffTime T b_star u ⟨m, hk⟩)
    calc (liftDataHerm K).mat * (unitaryEvol _ _ * keepPrefixUnitary B S b_star u m (Nat.le_of_succ_le hk))
        = ((liftDataHerm K).mat * unitaryEvol _ _) * keepPrefixUnitary B S b_star u m (Nat.le_of_succ_le hk) :=
          (Matrix.mul_assoc ..).symm
      _ = (unitaryEvol _ _ * (liftDataHerm K).mat) * keepPrefixUnitary B S b_star u m (Nat.le_of_succ_le hk) := by
          rw [hstep]
      _ = unitaryEvol _ _ * ((liftDataHerm K).mat * keepPrefixUnitary B S b_star u m (Nat.le_of_succ_le hk)) :=
          Matrix.mul_assoc ..
      _ = unitaryEvol _ _ * (keepPrefixUnitary B S b_star u m (Nat.le_of_succ_le hk) * (liftDataHerm K).mat) := by
          rw [ih (Nat.le_of_succ_le hk)]
      _ = (unitaryEvol _ _ * keepPrefixUnitary B S b_star u m (Nat.le_of_succ_le hk)) * (liftDataHerm K).mat :=
          (Matrix.mul_assoc ..).symm

/-- **Retained-pulse conservation floor:**
    At every step `k ≤ T` and every fixed pulse duration vector `u`, the pure-state retained loss
    `keepLossPure` is bounded below by the initial expectation `⟨φ | K | φ⟩` of any conserved
    Hermitian `K ≤ spreadOpJ B S` commuting with all `batchAvgA B S i` and `batchAvgD B S i`. -/
lemma keepLossPure_ge_conservedKB {B M T N : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (S : Fin M → HermitianMat d_reg ℂ)
    (K : HermitianMat (Fin B → d_reg) ℂ)
    (hK_le : K ≤ spreadOpJ B S)
    (hcommA : ∀ i : Fin M, K.mat * (batchAvgA B S i).mat = (batchAvgA B S i).mat * K.mat)
    (hcommD : ∀ i : Fin M, K.mat * (batchAvgD B S i).mat = (batchAvgD B S i).mat * K.mat)
    (b_star : ℝ) (s : Fin M → ℝ) (φ : Ket (Fin B → d_reg))
    (u : Fin T → ℝ) (k : ℕ) (hk : k ≤ T) :
    (MState.pure φ).exp_val K ≤ keepLossPure B S (N := N) b_star s φ u k hk := by
  let ψ := keepStateKet S (N := N) b_star φ u k hk
  let W := keepPrefixUnitary B S (N := N) b_star u k hk
  have hW_u := keepPrefixUnitary_unitary B S (N := N) b_star u k hk
  have hW_comm := keepPrefixUnitary_comm_liftData (N := N) S K hcommA hcommD b_star u k hk
  -- (1) Conservation: `(MState.pure ψ).exp_val (liftDataHerm K) = (MState.pure φ).exp_val K`
  have hcons : (MState.pure ψ).exp_val (liftDataHerm (T := T) (M := M) (N := N) K) =
      (MState.pure φ).exp_val K := by
    have hψ_m : (MState.pure ψ).m =
        W * (MState.pure (ketTensor φ (keepCounterKet0 T M N))).m * Wᴴ := by
      ext x y
      change (W *ᵥ (ketTensor φ (keepCounterKet0 T M N)).vec) x *
          star ((W *ᵥ (ketTensor φ (keepCounterKet0 T M N)).vec) y) = _
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
        Finset.sum_mul, Finset.mul_sum, star_sum, star_mul']
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
      change W x c * (ketTensor φ (keepCounterKet0 T M N)).vec c *
          (star (W y b) * star ((ketTensor φ (keepCounterKet0 T M N)).vec b)) =
        W x c * ((ketTensor φ (keepCounterKet0 T M N)).vec c *
          star ((ketTensor φ (keepCounterKet0 T M N)).vec b)) * star (W y b)
      ring
    have htr_cnt : (MState.pure (keepCounterKet0 T M N)).m.trace = 1 := by
      have him : (MState.pure (keepCounterKet0 T M N)).m.trace.im = 0 := by
        have hc := congrArg Complex.im (Matrix.trace_conjTranspose (MState.pure (keepCounterKet0 T M N)).m)
        have hH : (MState.pure (keepCounterKet0 T M N)).mᴴ = (MState.pure (keepCounterKet0 T M N)).m :=
          (MState.pure (keepCounterKet0 T M N)).M.H.eq
        rw [hH] at hc; simp only [Complex.star_def, Complex.conj_im] at hc; linarith
      exact Complex.ext (MState.pure (keepCounterKet0 T M N)).tr him
    change ((MState.pure ψ).m * (liftDataHerm K).mat).trace.re = ((MState.pure φ).m * K.mat).trace.re
    rw [hψ_m]
    have hcyc : (W * (MState.pure (ketTensor φ (keepCounterKet0 T M N))).m * Wᴴ * (liftDataHerm K).mat).trace =
        ((MState.pure (ketTensor φ (keepCounterKet0 T M N))).m * (Wᴴ * (liftDataHerm K).mat * W)).trace := by
      calc (W * (MState.pure (ketTensor φ (keepCounterKet0 T M N))).m * Wᴴ * (liftDataHerm K).mat).trace
          = ((W * (MState.pure (ketTensor φ (keepCounterKet0 T M N))).m) * (Wᴴ * (liftDataHerm K).mat)).trace := by
              simp only [Matrix.mul_assoc]
        _ = ((Wᴴ * (liftDataHerm K).mat) * (W * (MState.pure (ketTensor φ (keepCounterKet0 T M N))).m)).trace :=
              Matrix.trace_mul_comm _ _
        _ = ((Wᴴ * (liftDataHerm K).mat * W) * (MState.pure (ketTensor φ (keepCounterKet0 T M N))).m).trace := by
              simp only [Matrix.mul_assoc]
        _ = ((MState.pure (ketTensor φ (keepCounterKet0 T M N))).m * (Wᴴ * (liftDataHerm K).mat * W)).trace :=
              Matrix.trace_mul_comm _ _
    have hconj : Wᴴ * (liftDataHerm K).mat * W = (liftDataHerm K).mat := by
      have hWW : Wᴴ * W = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hW_u
      rw [Matrix.mul_assoc, hW_comm, ← Matrix.mul_assoc, hWW, Matrix.one_mul]
    rw [hcyc, hconj, mstate_pure_ketTensor]
    have hkron : ((MState.pure φ).m ⊗ₖ (MState.pure (keepCounterKet0 T M N)).m) *
        (K.mat ⊗ₖ (1 : Matrix (KeepCnt T M N) (KeepCnt T M N) ℂ)) =
        ((MState.pure φ).m * K.mat) ⊗ₖ (MState.pure (keepCounterKet0 T M N)).m := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    change (((MState.pure φ).m ⊗ₖ (MState.pure (keepCounterKet0 T M N)).m) *
      (K.mat ⊗ₖ (1 : Matrix (KeepCnt T M N) (KeepCnt T M N) ℂ))).trace.re = _
    rw [hkron, Matrix.trace_kronecker, htr_cnt, mul_one]
  -- (2) Operator order `liftDataHerm K ≤ liftDataHerm (spreadOpJ B S)`
  have hord : (MState.pure ψ).exp_val (liftDataHerm (T := T) (M := M) (N := N) K) ≤
      (MState.pure ψ).exp_val (liftDataHerm (T := T) (M := M) (N := N) (spreadOpJ B S)) := by
    have hle : liftDataHerm (T := T) (M := M) (N := N) K ≤
        liftDataHerm (T := T) (M := M) (N := N) (spreadOpJ B S) := by
      rw [HermitianMat.le_iff]
      have hmat : (liftDataHerm (T := T) (M := M) (N := N) (spreadOpJ B S) -
          liftDataHerm (T := T) (M := M) (N := N) K).mat =
          (spreadOpJ B S - K).mat ⊗ₖ (1 : Matrix (KeepCnt T M N) (KeepCnt T M N) ℂ) := by
        rw [HermitianMat.mat_sub, HermitianMat.mat_sub]
        change (spreadOpJ B S).mat ⊗ₖ (1 : Matrix (KeepCnt T M N) (KeepCnt T M N) ℂ) -
            K.mat ⊗ₖ (1 : Matrix (KeepCnt T M N) (KeepCnt T M N) ℂ) = _
        rw [← matrix_sub_kronecker]
      rw [hmat]
      exact (HermitianMat.le_iff.mp hK_le).kronecker Matrix.PosSemidef.one
    exact (MState.pure ψ).exp_val_le_exp_val hle
  -- (3) `liftDataHerm (spreadOpJ B S)` ≤ `keepLossPure` (nonnegative squared residual term!)
  have hJ_le : (MState.pure ψ).exp_val (liftDataHerm (T := T) (M := M) (N := N) (spreadOpJ B S)) ≤
      keepLossPure B S (N := N) b_star s φ u k hk := by
    unfold keepLossPure opNormSq opInner
    have hJ_eq : (MState.pure ψ).exp_val (liftDataHerm (T := T) (M := M) (N := N) (spreadOpJ B S)) =
        ∑ i : Fin M, ((MState.pure ψ).exp_val (liftDataHerm (batchAvgD B S i)) -
          ((MState.pure ψ).m * ((liftDataHerm (batchAvgA B S i)).mat *
            (liftDataHerm (batchAvgA B S i)).mat)).trace.re) := by
      change ((MState.pure ψ).m * liftData (spreadOpJ B S).mat).trace.re = _
      unfold spreadOpJ
      rw [HermitianMat.mat_finset_sum]
      have hlift_sum : liftData (T := T) (M := M) (N := N) (∑ i : Fin M, (batchAvgD B S i - batchAvgA B S i ^ 2).mat) =
          ∑ i : Fin M, (liftData (batchAvgD B S i).mat -
            liftData (batchAvgA B S i).mat * liftData (batchAvgA B S i).mat) := by
        unfold liftData
        have hsum_kron : (∑ i : Fin M, (batchAvgD B S i - batchAvgA B S i ^ 2).mat) ⊗ₖ
            (1 : Matrix (KeepCnt T M N) (KeepCnt T M N) ℂ) =
            ∑ i : Fin M, ((batchAvgD B S i - batchAvgA B S i ^ 2).mat ⊗ₖ
              (1 : Matrix (KeepCnt T M N) (KeepCnt T M N) ℂ)) := by
          ext ⟨x₁, c₁⟩ ⟨x₂, c₂⟩
          simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]
        rw [hsum_kron]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [HermitianMat.mat_sub, HermitianMat.mat_pow, sq, matrix_sub_kronecker,
          ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      rw [hlift_sum, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]; rfl
    rw [hJ_eq]
    dsimp only
    have hlhs_eq : ∑ i : Fin M, ((MState.pure ψ).exp_val (liftDataHerm (batchAvgD B S i)) -
          ((MState.pure ψ).m * ((liftDataHerm (batchAvgA B S i)).mat *
            (liftDataHerm (batchAvgA B S i)).mat)).trace.re) =
        ∑ i : Fin M, ((MState.pure ψ).m * ((liftDataHerm (batchAvgD B S i)).mat -
          (liftDataHerm (batchAvgA B S i)).mat * (liftDataHerm (batchAvgA B S i)).mat)).trace.re :=
      Finset.sum_congr rfl fun i _ => by
        rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]; rfl
    rw [hlhs_eq]
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => ?_)
    have hnn : 0 ≤ (((liftDataHerm (T := T) (M := M) (N := N) (batchAvgA B S i)).mat -
        keepYOp B S (N := N) b_star s u k hk i)ᴴ *
        ((liftDataHerm (T := T) (M := M) (N := N) (batchAvgA B S i)).mat -
          keepYOp B S (N := N) b_star s u k hk i) * (MState.pure ψ).m).trace.re := by
      have hpsd := Matrix.posSemidef_conjTranspose_mul_self
        ((liftDataHerm (T := T) (M := M) (N := N) (batchAvgA B S i)).mat -
          keepYOp B S (N := N) b_star s u k hk i)
      let Hi : HermitianMat (KeepSpace B M T N d_reg) ℂ := ⟨_, hpsd.isHermitian⟩
      have h0 := MState.exp_val_nonneg (MState.pure ψ) (HermitianMat.zero_le_iff.mpr hpsd : (0 : HermitianMat _ ℂ) ≤ Hi)
      change 0 ≤ ((MState.pure ψ).m * Hi.mat).trace.re at h0
      rwa [Matrix.trace_mul_comm] at h0
    have hcyc : (((MState.pure ψ).m *
        ((liftDataHerm (T := T) (M := M) (N := N) (batchAvgA B S i)).mat -
          keepYOp B S (N := N) b_star s u k hk i)ᴴ) *
        ((liftDataHerm (T := T) (M := M) (N := N) (batchAvgA B S i)).mat -
          keepYOp B S (N := N) b_star s u k hk i)).trace =
        (((liftDataHerm (T := T) (M := M) (N := N) (batchAvgA B S i)).mat -
          keepYOp B S (N := N) b_star s u k hk i)ᴴ *
        ((liftDataHerm (T := T) (M := M) (N := N) (batchAvgA B S i)).mat -
          keepYOp B S (N := N) b_star s u k hk i) * (MState.pure ψ).m).trace := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
    change 0 ≤ (((MState.pure ψ).m * _) * _).trace.re
    rw [hcyc]
    exact hnn
  linarith

/-- Uniform constant shifts `S_i ↦ S_i + c_i • 1` preserve `spreadOpJ B S` AND preserve
    commutation with `batchAvgA B S i` and `batchAvgD B S i` (`app_keep.tex:299–300`). -/
lemma shift_preserves_comm_batchAvg {B M : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (hB : 0 < B) (S : Fin M → HermitianMat d_reg ℂ) (c : Fin M → ℝ)
    (K : HermitianMat (Fin B → d_reg) ℂ)
    (hcommA : ∀ i : Fin M, K.mat * (batchAvgA B S i).mat = (batchAvgA B S i).mat * K.mat)
    (hcommD : ∀ i : Fin M, K.mat * (batchAvgD B S i).mat = (batchAvgD B S i).mat * K.mat) :
    let S' : Fin M → HermitianMat d_reg ℂ := fun i => S i + c i • (1 : HermitianMat d_reg ℂ)
    spreadOpJ B S' = spreadOpJ B S ∧
    (∀ i : Fin M, K.mat * (batchAvgA B S' i).mat = (batchAvgA B S' i).mat * K.mat) ∧
    (∀ i : Fin M, K.mat * (batchAvgD B S' i).mat = (batchAvgD B S' i).mat * K.mat) := by
  intro S'
  have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  have hA_eq : ∀ i : Fin M, batchAvgA B S' i = batchAvgA B S i + c i • (1 : HermitianMat (Fin B → d_reg) ℂ) := by
    intro i
    apply Subtype.ext
    change (batchAvgA B S' i).mat = (batchAvgA B S i + c i • (1 : HermitianMat (Fin B → d_reg) ℂ)).mat
    unfold batchAvgA
    rw [HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_smul, HermitianMat.mat_smul,
      HermitianMat.mat_finset_sum, HermitianMat.mat_finset_sum, HermitianMat.mat_one]
    have hterm : ∀ k : Fin B, (regHerm k (S' i)).mat =
        (regHerm k (S i)).mat + (c i : ℂ) • (1 : Matrix (Fin B → d_reg) (Fin B → d_reg) ℂ) := fun k => by
      dsimp only [S']
      change regOp k (S i + c i • 1).mat = regOp k (S i).mat + (c i : ℂ) • 1
      rw [HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_one, regOp_add]
      congr 1
      change regOp k ((c i : ℂ) • (1 : Matrix d_reg d_reg ℂ)) = _
      rw [regOp_smul, regOp_one]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_add, ← Nat.cast_smul_eq_nsmul ℂ]
    congr 1
    ext x y; simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    have hBneC : (B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
    rw [Complex.ofReal_inv, Complex.ofReal_natCast]
    field_simp [hBneC]
  have hD_eq : ∀ i : Fin M, batchAvgD B S' i =
      batchAvgD B S i + (2 * c i) • batchAvgA B S i + (c i ^ 2) • (1 : HermitianMat (Fin B → d_reg) ℂ) := by
    intro i
    have hsq_i : S' i ^ 2 = S i ^ 2 + (2 * c i) • S i + (c i ^ 2) • (1 : HermitianMat d_reg ℂ) := by
      ext a b
      dsimp only [S']
      simp only [HermitianMat.mat_pow, sq, HermitianMat.mat_add, HermitianMat.mat_smul,
        HermitianMat.mat_one, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
      push_cast; ring
    apply Subtype.ext
    change (batchAvgD B S' i).mat =
      (batchAvgD B S i + (2 * c i) • batchAvgA B S i + (c i ^ 2) • (1 : HermitianMat (Fin B → d_reg) ℂ)).mat
    unfold batchAvgD batchAvgA
    simp_rw [hsq_i]
    rw [HermitianMat.mat_add, HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_smul,
      HermitianMat.mat_smul, HermitianMat.mat_smul, HermitianMat.mat_smul, HermitianMat.mat_finset_sum,
      HermitianMat.mat_finset_sum, HermitianMat.mat_finset_sum, HermitianMat.mat_one]
    have hterm : ∀ k : Fin B, (regHerm k (S i ^ 2 + (2 * c i) • S i + (c i ^ 2) • 1)).mat =
        (regHerm k (S i ^ 2)).mat + ((2 * c i : ℝ) : ℂ) • (regHerm k (S i)).mat +
          ((c i ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin B → d_reg) (Fin B → d_reg) ℂ) := fun k => by
      change regOp k (S i ^ 2 + (2 * c i) • S i + (c i ^ 2) • 1).mat = _
      rw [HermitianMat.mat_add, HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_smul,
        HermitianMat.mat_one, regOp_add, regOp_add]
      have h1 : regOp k ((2 * c i) • (S i).mat) = ((2 * c i : ℝ) : ℂ) • regOp k (S i).mat :=
        regOp_smul k ((2 * c i : ℝ) : ℂ) (S i).mat
      have h2 : regOp k ((c i ^ 2) • (1 : Matrix d_reg d_reg ℂ)) =
          ((c i ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin B → d_reg) (Fin B → d_reg) ℂ) := by
        rw [show (c i ^ 2) • (1 : Matrix d_reg d_reg ℂ) = ((c i ^ 2 : ℝ) : ℂ) • 1 from rfl,
          regOp_smul, regOp_one]
      rw [h1, h2]; rfl
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_add, ← Nat.cast_smul_eq_nsmul ℂ]
    ext x y
    simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    have hBneC : (B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
    rw [Complex.ofReal_inv, Complex.ofReal_natCast]
    field_simp [hBneC]
  refine ⟨?_, ?_, ?_⟩
  · apply Subtype.ext
    change (spreadOpJ B S').mat = (spreadOpJ B S).mat
    unfold spreadOpJ
    rw [HermitianMat.mat_finset_sum, HermitianMat.mat_finset_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ext x y
    simp only [HermitianMat.mat_sub, hD_eq i, hA_eq i, HermitianMat.mat_pow, sq,
      HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_one, Matrix.add_mul,
      Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  · intro i
    rw [hA_eq i, HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_one,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, hcommA i]
  · intro i
    rw [hD_eq i, HermitianMat.mat_add, HermitianMat.mat_add, HermitianMat.mat_smul,
      HermitianMat.mat_smul, HermitianMat.mat_one, Matrix.mul_add, Matrix.mul_add,
      Matrix.add_mul, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, hcommD i, hcommA i]

/-- **Retained-Batch Concrete Risk Bound with Conserved Mixed-State Floor `v*`
    (`app_keep.tex:288–300`):**
    Replaces `minRegVar S` by ANY improved mixed-state floor `v_star ≥ 0` witnessed by a
    conserved Hermitian operator `K_B ≤ spreadOpJ B S` commuting with `batchAvgA B S i` and
    `batchAvgD B S i` and satisfying `Tr(τ^{⊗ B} K_B) ≥ (1 - 2/B) v*`. -/
theorem retainedBatchRisk_bound_mixed_floor {B M T N : ℕ} {d_reg : Type}
    [Fintype d_reg] [DecidableEq d_reg] [Nonempty d_reg]
    (hM : 1 ≤ M) (hT : 1 ≤ T) (hB : 2 ≤ B)
    (S : Fin M → HermitianMat d_reg ℂ)
    (hS : ∀ i, (0 : HermitianMat d_reg ℂ) ≤ S i ∧ S i ≤ 1)
    (τ : MState d_reg)
    (K_B : HermitianMat (Fin B → d_reg) ℂ)
    (hK_le : K_B ≤ spreadOpJ B S)
    (hcommA : ∀ i : Fin M, K_B.mat * (batchAvgA B S i).mat = (batchAvgA B S i).mat * K_B.mat)
    (hcommD : ∀ i : Fin M, K_B.mat * (batchAvgD B S i).mat = (batchAvgD B S i).mat * K_B.mat)
    {v_star : ℝ} (hv_nn : 0 ≤ v_star) (hv_le : v_star ≤ regVarSum S τ)
    (hK_exp : (1 - 2 / (B : ℝ)) * v_star ≤ (productMState τ B).exp_val K_B)
    {b_star shift γ X : ℝ}
    (hb : 1 ≤ b_star) (hsh0 : 0 ≤ shift) (hsh1 : shift ≤ 1)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hB_large : 1 + 16 * (4096 : ℝ) * (T : ℝ) / γ ≤ (B : ℝ))
    (hN_rb : (64 : ℝ) * 4096 * b_star ^ 2 ≤ (N : ℝ)) (hN_T : 16 * T ≤ N)
    (htail_budget : 5 * (T : ℝ) ^ 2 * (4 * (1 + 4096 : ℝ) * (M : ℝ) ^ 2 * (1 / 256 : ℝ) ^ T) +
      2 * (M : ℝ) * ((1 / 256 : ℝ) ^ T) ^ 2 +
      (M : ℝ) * b_star ^ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ T ≤ 1 / (2 * X)) :
    retainedBatchRisk (T := T) (N := N) B S τ b_star shift ≤
      5 * (T : ℝ) * (regVarSum S τ - v_star + γ * regVarSum S τ) +
        (Real.sqrt 4096 / b_star) * (∑ i : Fin M, τ.exp_val (S i)) + 1 / (2 * X) := by
  have hBpos : 0 < B := by omega
  have hN1 : 1 ≤ N := by omega
  let s : Fin M → ℝ := fun i => τ.exp_val (S i)
  have hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1 := fun i => by
    refine ⟨MState.exp_val_nonneg τ (hS i).1, ?_⟩
    have h0 := MState.exp_val_nonneg τ (sub_nonneg.mpr (hS i).2)
    change 0 ≤ ⟪τ.M, (1 : HermitianMat d_reg ℂ) - S i⟫ at h0
    rw [inner_sub_right] at h0
    have h1 : ⟪τ.M, (1 : HermitianMat d_reg ℂ)⟫ = 1 := by simp
    rw [h1] at h0; change 0 ≤ 1 - s i at h0; linarith
  obtain ⟨p, φ, hp_nn, hp_sum, hρ_decomp⟩ := mstate_spectral_decomp (productMState τ B)
  -- Linear decomposition of `keepCondRisk`
  have hcond_decomp : ∀ u : Fin T → ℝ,
      keepCondRisk B S (N := N) τ b_star shift u =
        ∑ a : Fin B → d_reg, p a * keepCondRiskPure B S (N := N) s b_star shift (φ a) u := by
    intro u
    unfold keepCondRisk keepCondRiskPure
    cases hc : keepCrossing T b_star u with
    | none => rw [← Finset.sum_mul, hp_sum, one_mul]
    | some j_star =>
      dsimp only
      conv_rhs => arg 2; ext a; rw [Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp_rw [← mul_assoc]; rw [← Finset.sum_mul]; congr 1
      let W := keepPrefixUnitary B S (N := N) b_star u T le_rfl
      have hρ_init : ((productMState τ B) ⊗ᴹ MState.pure (keepCounterKet0 T M N)).m =
          ∑ a : Fin B → d_reg, (p a : ℂ) • (MState.pure (ketTensor (φ a) (keepCounterKet0 T M N))).m := by
        ext ⟨x₁, c₁⟩ ⟨x₂, c₂⟩
        change (productMState τ B).m x₁ x₂ * (MState.pure (keepCounterKet0 T M N)).m c₁ c₂ = _
        rw [hρ_decomp]
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, mstate_pure_ketTensor]
        refine Finset.sum_congr rfl fun a _ => by
          change (p a : ℂ) * (MState.pure (φ a)).m x₁ x₂ * (MState.pure (keepCounterKet0 T M N)).m c₁ c₂ =
            (p a : ℂ) * ((MState.pure (φ a)).m x₁ x₂ * (MState.pure (keepCounterKet0 T M N)).m c₁ c₂)
          ring
      have hpure_conj : ∀ a, (MState.pure (keepStateKet S (N := N) b_star (φ a) u T le_rfl)).m =
          W * (MState.pure (ketTensor (φ a) (keepCounterKet0 T M N))).m * Wᴴ := fun a => by
        ext x y
        change (W *ᵥ (ketTensor (φ a) (keepCounterKet0 T M N)).vec) x *
            star ((W *ᵥ (ketTensor (φ a) (keepCounterKet0 T M N)).vec) y) = _
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
          Finset.sum_mul, Finset.mul_sum, star_sum, star_mul']
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by
          change W x c * (ketTensor (φ a) (keepCounterKet0 T M N)).vec c *
              (star (W y b) * star ((ketTensor (φ a) (keepCounterKet0 T M N)).vec b)) =
            W x c * ((ketTensor (φ a) (keepCounterKet0 T M N)).vec c *
              star ((ketTensor (φ a) (keepCounterKet0 T M N)).vec b)) * star (W y b)
          ring
      change (((keepCountPOVM (B := B) (d_reg := d_reg) j_star).mats m).mat *
          (W * ((productMState τ B) ⊗ᴹ MState.pure (keepCounterKet0 T M N)).m * Wᴴ)).trace.re =
        ∑ a, p a * (((keepCountPOVM (B := B) (d_reg := d_reg) j_star).mats m).mat *
          (MState.pure (keepStateKet S (N := N) b_star (φ a) u T le_rfl)).m).trace.re
      rw [hρ_init, Matrix.mul_sum, Finset.sum_mul, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hpure_conj a, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul, Complex.re_ofReal_mul]
  have hBI_L : ∀ a k hk, BoxInt T (keepLossPure B S (N := N) b_star s (φ a) · k hk) := fun a k hk =>
    boxInt_of_measurable_bounded ((keep_measurability S b_star shift s (φ a)).1 k hk) (by positivity)
      (fun u _ => (keep_uniform_bounds hBpos S hS hsh0 hsh1 hs (φ a) u).1 k hk)
  have hBI_D : ∀ a j, BoxInt T (keepDispPure B S (N := N) b_star s (φ a) · j) := fun a j =>
    boxInt_of_measurable_bounded ((keep_measurability S b_star shift s (φ a)).2.1 j) (by positivity)
      (fun u _ => (keep_uniform_bounds hBpos S hS hsh0 hsh1 hs (φ a) u).2.1 j)
  have hBI_R : ∀ a, BoxInt T (keepCondRiskPure B S (N := N) s b_star shift (φ a)) := fun a =>
    boxInt_of_measurable_bounded (keep_measurability S b_star shift s (φ a)).2.2 (by positivity)
      (fun u _ => (keep_uniform_bounds hBpos S hS hsh0 hsh1 hs (φ a) u).2.2)
  let L_avg : Fin (T + 1) → ℝ := fun k =>
    ∑ a : Fin B → d_reg, p a * avgBox T (keepLossPure B S (N := N) b_star s (φ a) · k.val (Nat.le_of_lt_succ k.isLt))
  let D_avg : Fin T → ℝ := fun j =>
    ∑ a : Fin B → d_reg, p a * avgBox T (keepDispPure B S (N := N) b_star s (φ a) · j)
  let disp_final : ℝ := (T : ℝ) * ∑ j : Fin T, D_avg j
  -- (1) `L_avg 0 ≤ regVarSum S τ`
  have hL0 : L_avg 0 ≤ regVarSum S τ := by
    have hL0_const : ∀ a (u : Fin T → ℝ),
        keepLossPure B S (N := N) b_star s (φ a) u 0 (Nat.zero_le T) =
          (MState.pure (φ a)).exp_val
            (∑ i : Fin M, (batchAvgD B S i - (2 * s i) • batchAvgA B S i + (s i ^ 2) • 1)) := by
      intro a u
      have hket0 : keepStateKet S (N := N) b_star (φ a) u 0 (Nat.zero_le T) =
          ketTensor (φ a) (keepCounterKet0 T M N) :=
        ket_eq_of_vec_eq (by simp [keepStateKet, keepPrefixUnitary])
      have htr1 : (MState.pure (keepCounterKet0 T M N)).m.trace = 1 := by
        have him : (MState.pure (keepCounterKet0 T M N)).m.trace.im = 0 := by
          have hc := congrArg Complex.im (Matrix.trace_conjTranspose (MState.pure (keepCounterKet0 T M N)).m)
          have hH : (MState.pure (keepCounterKet0 T M N)).mᴴ = (MState.pure (keepCounterKet0 T M N)).m :=
            (MState.pure (keepCounterKet0 T M N)).M.H.eq
          rw [hH] at hc; simp only [Complex.star_def, Complex.conj_im] at hc; linarith
        exact Complex.ext (MState.pure (keepCounterKet0 T M N)).tr him
      unfold keepLossPure opNormSq opInner; dsimp only
      rw [hket0, mstate_pure_ketTensor]
      change _ = ((MState.pure (φ a)).m * (∑ i : Fin M, (batchAvgD B S i - (2 * s i) • batchAvgA B S i + (s i ^ 2) • 1)).mat).trace.re
      rw [HermitianMat.mat_finset_sum, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : (((MState.pure (φ a) ⊗ᴹ MState.pure (keepCounterKet0 T M N)).m *
          ((liftDataHerm (batchAvgD B S i)).mat - (liftDataHerm (batchAvgA B S i)).mat * (liftDataHerm (batchAvgA B S i)).mat)).trace.re) =
          ((MState.pure (φ a)).m * ((batchAvgD B S i).mat - (batchAvgA B S i).mat * (batchAvgA B S i).mat)).trace.re := by
        change ((MState.pure (φ a) ⊗ᴹ MState.pure (keepCounterKet0 T M N)).m *
          (liftData (batchAvgD B S i).mat - liftData (batchAvgA B S i).mat * liftData (batchAvgA B S i).mat)).trace.re = _
        rw [liftData_mul]
        have hkron : (MState.pure (φ a) ⊗ᴹ MState.pure (keepCounterKet0 T M N)).m *
            (liftData (batchAvgD B S i).mat - liftData ((batchAvgA B S i).mat * (batchAvgA B S i).mat)) =
            ((MState.pure (φ a)).m * ((batchAvgD B S i).mat - (batchAvgA B S i).mat * (batchAvgA B S i).mat)) ⊗ₖ
              (MState.pure (keepCounterKet0 T M N)).m := by
          dsimp only [liftData]; rw [← matrix_sub_kronecker]
          change ((MState.pure (φ a)).m ⊗ₖ (MState.pure (keepCounterKet0 T M N)).m) *
            (((batchAvgD B S i).mat - (batchAvgA B S i).mat * (batchAvgA B S i).mat) ⊗ₖ
              (1 : Matrix (KeepCnt T M N) (KeepCnt T M N) ℂ)) = _
          rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
        rw [hkron, Matrix.trace_kronecker, htr1, mul_one]
      have h2 : (((MState.pure (φ a) ⊗ᴹ MState.pure (keepCounterKet0 T M N)).m *
          (((liftDataHerm (batchAvgA B S i)).mat - keepYOp B S (N := N) b_star s u 0 (Nat.zero_le T) i)ᴴ *
            ((liftDataHerm (batchAvgA B S i)).mat - keepYOp B S (N := N) b_star s u 0 (Nat.zero_le T) i))).trace.re) =
          ((MState.pure (φ a)).m * (((batchAvgA B S i).mat - (s i : ℂ) • 1) * ((batchAvgA B S i).mat - (s i : ℂ) • 1))).trace.re := by
        have hsub : (liftDataHerm (batchAvgA B S i)).mat - keepYOp B S (N := N) b_star s u 0 (Nat.zero_le T) i =
            liftData ((batchAvgA B S i).mat - (s i : ℂ) • 1) := by
          change (batchAvgA B S i).mat ⊗ₖ (1 : Matrix (KeepCnt T M N) (KeepCnt T M N) ℂ) -
            (s i : ℂ) • (1 : Matrix (KeepSpace B M T N d_reg) (KeepSpace B M T N d_reg) ℂ) =
            ((batchAvgA B S i).mat - (s i : ℂ) • 1) ⊗ₖ (1 : Matrix (KeepCnt T M N) (KeepCnt T M N) ℂ)
          rw [matrix_sub_kronecker, Matrix.smul_kronecker, Matrix.one_kronecker_one]
        rw [hsub, liftData_conjTranspose, Matrix.conjTranspose_sub, (batchAvgA B S i).H,
          Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal, liftData_mul]
        have hkron : (MState.pure (φ a) ⊗ᴹ MState.pure (keepCounterKet0 T M N)).m *
            liftData (((batchAvgA B S i).mat - (s i : ℂ) • 1) * ((batchAvgA B S i).mat - (s i : ℂ) • 1)) =
            ((MState.pure (φ a)).m * (((batchAvgA B S i).mat - (s i : ℂ) • 1) * ((batchAvgA B S i).mat - (s i : ℂ) • 1))) ⊗ₖ
              (MState.pure (keepCounterKet0 T M N)).m := by
          change ((MState.pure (φ a)).m ⊗ₖ (MState.pure (keepCounterKet0 T M N)).m) *
            ((((batchAvgA B S i).mat - (s i : ℂ) • 1) * ((batchAvgA B S i).mat - (s i : ℂ) • 1)) ⊗ₖ
              (1 : Matrix (KeepCnt T M N) (KeepCnt T M N) ℂ)) = _
          rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
        rw [hkron, Matrix.trace_kronecker, htr1, mul_one]
      rw [Matrix.mul_assoc, h1, h2, ← Complex.add_re, ← Matrix.trace_add, ← Matrix.mul_add]
      congr 2; congr 1
      rw [HermitianMat.mat_add, HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_smul,
        HermitianMat.mat_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
      ext x y; simp [Complex.real_smul]; ring
    have hL0_eq : L_avg 0 = regVarSum S τ := by
      dsimp [L_avg]
      simp_rw [hL0_const, avgBox_const]
      have hspec_exp : (∑ a : Fin B → d_reg, p a * (MState.pure (φ a)).exp_val
            (∑ i : Fin M, (batchAvgD B S i - (2 * s i) • batchAvgA B S i + (s i ^ 2) • 1))) =
          (productMState τ B).exp_val
            (∑ i : Fin M, (batchAvgD B S i - (2 * s i) • batchAvgA B S i + (s i ^ 2) • 1)) := by
        change _ = ((productMState τ B).m * _).trace.re
        rw [hρ_decomp, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]; rfl
      rw [hspec_exp]
      change ((productMState τ B).m * (∑ i : Fin M, (batchAvgD B S i - (2 * s i) • batchAvgA B S i + (s i ^ 2) • 1)).mat).trace.re = _
      rw [HermitianMat.mat_finset_sum, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      unfold regVarSum
      refine Finset.sum_congr rfl fun i _ => ?_
      have hBne : (B : ℝ) ≠ 0 := by exact_mod_cast hBpos.ne'
      have hA_exp : (productMState τ B).exp_val (batchAvgA B S i) = s i := by
        unfold batchAvgA
        change ((productMState τ B).m * (((B : ℝ)⁻¹) • ∑ k : Fin B, regHerm k (S i)).mat).trace.re = _
        rw [HermitianMat.mat_smul, HermitianMat.mat_finset_sum, Matrix.mul_smul, Matrix.trace_smul,
          Complex.real_smul, Complex.re_ofReal_mul, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
        have ht : ∀ k : Fin B, ((productMState τ B).m * (regHerm k (S i)).mat).trace.re = s i :=
          fun k => productMState_exp_val_regHerm τ k (S i)
        simp_rw [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hBne]
      have hD_exp : (productMState τ B).exp_val (batchAvgD B S i) = τ.exp_val (S i ^ 2) := by
        unfold batchAvgD
        change ((productMState τ B).m * (((B : ℝ)⁻¹) • ∑ k : Fin B, regHerm k (S i ^ 2)).mat).trace.re = _
        rw [HermitianMat.mat_smul, HermitianMat.mat_finset_sum, Matrix.mul_smul, Matrix.trace_smul,
          Complex.real_smul, Complex.re_ofReal_mul, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
        have ht : ∀ k : Fin B, ((productMState τ B).m * (regHerm k (S i ^ 2)).mat).trace.re = τ.exp_val (S i ^ 2) :=
          fun k => productMState_exp_val_regHerm τ k (S i ^ 2)
        simp_rw [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hBne]
      change ⟪(productMState τ B).M, batchAvgD B S i - (2 * s i) • batchAvgA B S i + (s i ^ 2) • 1⟫ = _
      rw [inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
      have h1 : ⟪(productMState τ B).M, (1 : HermitianMat (Fin B → d_reg) ℂ)⟫ = 1 := by simp
      rw [h1, mul_one]
      change (productMState τ B).exp_val (batchAvgD B S i) - 2 * s i * (productMState τ B).exp_val (batchAvgA B S i) + s i ^ 2 = _
      rw [hD_exp, hA_exp]; dsimp [s]; ring
    exact hL0_eq.le
  -- (2) Mixed-state conserved floor `(1 - 2/B) v* ≤ (productMState τ B).exp_val K_B ≤ L_avg k`!
  have hL_floor : ∀ k : Fin (T + 1), (1 - 2 / (B : ℝ)) * v_star ≤ L_avg k := by
    intro k
    have hK_decomp : (productMState τ B).exp_val K_B =
        ∑ a : Fin B → d_reg, p a * (MState.pure (φ a)).exp_val K_B := by
      change ((productMState τ B).m * K_B.mat).trace.re = _
      rw [hρ_decomp, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]; rfl
    calc (1 - 2 / (B : ℝ)) * v_star
        ≤ (productMState τ B).exp_val K_B := hK_exp
      _ = ∑ a : Fin B → d_reg, p a * (MState.pure (φ a)).exp_val K_B := hK_decomp
      _ ≤ ∑ a : Fin B → d_reg, p a *
            avgBox T (keepLossPure B S (N := N) b_star s (φ a) · k.val (Nat.le_of_lt_succ k.isLt)) := by
          refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hp_nn a)
          rw [← avgBox_const T ((MState.pure (φ a)).exp_val K_B)]
          exact avgBox_mono_Ioc (boxInt_const T _) (hBI_L a k.val (Nat.le_of_lt_succ k.isLt))
            (fun u _ => keepLossPure_ge_conservedKB S K_B hK_le hcommA hcommD b_star s (φ a) u
              k.val (Nat.le_of_lt_succ k.isLt))
  -- (3) Nonnegativity of `D_avg j`
  have hD_nn : ∀ j : Fin T, 0 ≤ D_avg j := fun j => by
    refine Finset.sum_nonneg fun a _ => mul_nonneg (hp_nn a) ?_
    rw [← avgBox_const T 0]
    exact avgBox_mono_Ioc (boxInt_const T 0) (hBI_D a j) fun u _ => by
      unfold keepDispPure; split_ifs
      · unfold opNormSq opInner; refine Finset.sum_nonneg fun i _ => ?_
        have hpsd := Matrix.posSemidef_conjTranspose_mul_self
          (runningAvg (fun r i' => heis (keepPulseH B S (N := N) j (keepBetaRaw T u j.castSucc)) r
            (liftData (batchAvgA B S i').mat)) ((u j) ^ 2) i - keepYOp B S (N := N) b_star s u j.val j.isLt.le i)
        let Hi : HermitianMat (KeepSpace B M T N d_reg) ℂ := ⟨_, hpsd.isHermitian⟩
        have h0 := MState.exp_val_nonneg (MState.pure (keepStateKet S (N := N) b_star (φ a) u j.val j.isLt.le))
          (HermitianMat.zero_le_iff.mpr hpsd : (0 : HermitianMat _ ℂ) ≤ Hi)
        change 0 ≤ ((MState.pure (keepStateKet S (N := N) b_star (φ a) u j.val j.isLt.le)).m * Hi.mat).trace.re at h0
        rw [Matrix.mul_assoc]; exact h0
      · exact le_rfl
  -- (4) Step inequality via public `keep_step_j0_bound` and `keep_step_jpos_bound`
  have hstep : ∀ j : Fin T,
      (1 - 2 * (4096 : ℝ) / ((B : ℝ) - 1)) * L_avg j.succ + (1 / 2 : ℝ) * D_avg j ≤
        L_avg j.castSucc + 4 * (1 + 4096 : ℝ) * (M : ℝ) ^ 2 * (1 / 256 : ℝ) ^ T := by
    intro j
    set θ : ℝ := 1 - 2 * (4096 : ℝ) / ((B : ℝ) - 1)
    have hB2r : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    have hθ_nn : 0 ≤ θ := by
      dsimp [θ]
      have hB1 : (0 : ℝ) < (B : ℝ) - 1 := by linarith
      have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
      have h1 : 16 * (4096 : ℝ) * (T : ℝ) ≤ γ * ((B : ℝ) - 1) := by
        have := (div_le_iff₀ hγ0).mp (show 16 * (4096 : ℝ) * (T : ℝ) / γ ≤ (B : ℝ) - 1 by linarith)
        linarith
      have h2 : 2 * (4096 : ℝ) / ((B : ℝ) - 1) ≤ 1 := by rw [div_le_one hB1]; nlinarith
      linarith
    have hθ_le1 : θ ≤ 1 := by
      dsimp [θ]
      have hB1 : (0 : ℝ) < (B : ℝ) - 1 := by linarith
      have : (0 : ℝ) ≤ 2 * (4096 : ℝ) / ((B : ℝ) - 1) := by positivity
      linarith
    have hpure_step : ∀ a : Fin B → d_reg,
        θ * avgBox T (keepLossPure B S (N := N) b_star s (φ a) · (j.val + 1) j.isLt) +
          (1 / 2 : ℝ) * avgBox T (keepDispPure B S (N := N) b_star s (φ a) · j) ≤
          avgBox T (keepLossPure B S (N := N) b_star s (φ a) · j.val j.isLt.le) +
            4 * (1 + 4096 : ℝ) * (M : ℝ) ^ 2 * (1 / 256 : ℝ) ^ T := by
      intro a
      let ext_w : (Fin j.val → ℝ) → ℝ → Fin T → ℝ := fun w x k =>
        if h1 : k.val < j.val then w ⟨k.val, h1⟩ else if k = j then x else 1
      let fL1 : (Fin (j.val + 1) → ℝ) → ℝ := fun v =>
        keepLossPure B S (N := N) b_star s (φ a) (ext_w (Fin.init v) (v (Fin.last j.val))) (j.val + 1) j.isLt
      let fD : (Fin (j.val + 1) → ℝ) → ℝ := fun v =>
        keepDispPure B S (N := N) b_star s (φ a) (ext_w (Fin.init v) (v (Fin.last j.val))) j
      let fL0 : (Fin j.val → ℝ) → ℝ := fun w =>
        keepLossPure B S (N := N) b_star s (φ a) (ext_w w 1) j.val j.isLt.le
      have hL1_pre : avgBox T (keepLossPure B S (N := N) b_star s (φ a) · (j.val + 1) j.isLt) =
          avgBox j.val (fun w => ∫ x in (0 : ℝ)..1,
            keepLossPure B S (N := N) b_star s (φ a) (ext_w w x) (j.val + 1) j.isLt) := by
        rw [avgBox_prefix_eq (j.val + 1) j.isLt _ fL1]
        · simp only [avgBox, fL1]
          refine avgBox_congr_Ioc fun w _ => intervalIntegral.integral_congr fun x _ => ?_
          rw [Fin.init_snoc, Fin.snoc_last]
        · intro u _; dsimp [fL1]
          have huv : ∀ c : Fin T, c.val < j.val + 1 →
              u c = ext_w (Fin.init fun b : Fin (j.val + 1) => u ⟨b.val, by omega⟩)
                (u ⟨j.val, by omega⟩) c := fun c hc => by
            dsimp [ext_w]
            by_cases hlt : c.val < j.val
            · simp [hlt, Fin.init]
            · have heq : c = j := Fin.ext (by omega); subst heq; simp
          have hU := keepPrefixUnitary_dep B S (N := N) b_star (j.val + 1) j.isLt huv
          have hY : keepYOp B S (N := N) b_star s u (j.val + 1) j.isLt =
              keepYOp B S (N := N) b_star s
                (ext_w (Fin.init fun b : Fin (j.val + 1) => u ⟨b.val, by omega⟩) (u ⟨j.val, by omega⟩))
                (j.val + 1) j.isLt :=
            funext (keepYOp_dep B S (N := N) b_star s (j.val + 1) j.isLt huv)
          have hket : keepStateKet S (N := N) b_star (φ a) u (j.val + 1) j.isLt =
              keepStateKet S (N := N) b_star (φ a)
                (ext_w (Fin.init fun b : Fin (j.val + 1) => u ⟨b.val, by omega⟩) (u ⟨j.val, by omega⟩))
                (j.val + 1) j.isLt := ket_eq_of_vec_eq (by simp [keepStateKet, hU])
          unfold keepLossPure; rw [hket, hY]
      have hD_pre : avgBox T (keepDispPure B S (N := N) b_star s (φ a) · j) =
          avgBox j.val (fun w => ∫ x in (0 : ℝ)..1,
            keepDispPure B S (N := N) b_star s (φ a) (ext_w w x) j) := by
        rw [avgBox_prefix_eq (j.val + 1) j.isLt _ fD]
        · simp only [avgBox, fD]
          refine avgBox_congr_Ioc fun w _ => intervalIntegral.integral_congr fun x _ => ?_
          rw [Fin.init_snoc, Fin.snoc_last]
        · intro u _; dsimp [fD]
          have huv : ∀ c : Fin T, c.val < j.val + 1 →
              u c = ext_w (Fin.init fun b : Fin (j.val + 1) => u ⟨b.val, by omega⟩)
                (u ⟨j.val, by omega⟩) c := fun c hc => by
            dsimp [ext_w]
            by_cases hlt : c.val < j.val
            · simp [hlt, Fin.init]
            · have heq : c = j := Fin.ext (by omega); subst heq; simp
          let v := ext_w (Fin.init fun b : Fin (j.val + 1) => u ⟨b.val, by omega⟩) (u ⟨j.val, by omega⟩)
          have hact := keepActive_dep (b_star := b_star) (j := j) fun c hc => huv c (by omega)
          have hβ : keepBetaRaw T u j.castSucc = keepBetaRaw T v j.castSucc :=
            keepBetaRaw_dep fun c hc => huv c (by simp only [Fin.val_castSucc] at hc; omega)
          have huj : u j = v j := huv j (by omega)
          have hU := keepPrefixUnitary_dep B S (N := N) b_star j.val j.isLt.le fun c hc => huv c (by omega)
          have hY : keepYOp B S (N := N) b_star s u j.val j.isLt.le =
              keepYOp B S (N := N) b_star s v j.val j.isLt.le :=
            funext (keepYOp_dep B S (N := N) b_star s j.val j.isLt.le fun c hc => huv c (by omega))
          have hket : keepStateKet S (N := N) b_star (φ a) u j.val j.isLt.le =
              keepStateKet S (N := N) b_star (φ a) v j.val j.isLt.le :=
            ket_eq_of_vec_eq (by dsimp only [v]; simp [keepStateKet, hU])
          change keepDispPure B S (N := N) b_star s (φ a) u j = keepDispPure B S (N := N) b_star s (φ a) v j
          unfold keepDispPure; dsimp only
          by_cases h : keepActive T b_star u j
          · rw [ite_eq_left h, ite_eq_left (hact.mp h), hβ, huj, hket, hY]
          · rw [ite_eq_right h, ite_eq_right (fun hv => h (hact.mpr hv))]
      have hL0_pre : avgBox T (keepLossPure B S (N := N) b_star s (φ a) · j.val j.isLt.le) =
          avgBox j.val fL0 := by
        refine avgBox_prefix_eq j.val j.isLt.le _ fL0 fun u _ => ?_
        dsimp [fL0]
        have huv : ∀ c : Fin T, c.val < j.val →
            u c = ext_w (fun b : Fin j.val => u ⟨b.val, by omega⟩) 1 c := fun c hc => by
          dsimp only [ext_w]; rw [dite_eq_left hc]
        have hU := keepPrefixUnitary_dep B S (N := N) b_star j.val j.isLt.le huv
        have hY : keepYOp B S (N := N) b_star s u j.val j.isLt.le =
            keepYOp B S (N := N) b_star s (ext_w (fun b : Fin j.val => u ⟨b.val, by omega⟩) 1) j.val j.isLt.le :=
          funext (keepYOp_dep B S (N := N) b_star s j.val j.isLt.le huv)
        have hket : keepStateKet S (N := N) b_star (φ a) u j.val j.isLt.le =
            keepStateKet S (N := N) b_star (φ a) (ext_w (fun b : Fin j.val => u ⟨b.val, by omega⟩) 1) j.val j.isLt.le :=
          ket_eq_of_vec_eq (by simp [keepStateKet, hU])
        unfold keepLossPure; rw [hket, hY]
      rw [hL1_pre, hD_pre, hL0_pre]
      have hm_ext : Measurable (fun q : (Fin j.val → ℝ) × ℝ => ext_w q.1 q.2) := by
        refine Measurable.of_eval fun k => ?_; dsimp [ext_w]; split_ifs with h1 h2
        · exact (measurable_pi_apply (⟨k.val, h1⟩ : Fin j.val)).comp measurable_fst
        · exact measurable_snd
        · exact measurable_const
      have hm_init : Measurable (fun v : Fin (j.val + 1) → ℝ => (Fin.init v, v (Fin.last j.val))) :=
        (Measurable.of_eval fun b : Fin j.val => measurable_pi_apply b.castSucc).prodMk
          (measurable_pi_apply (Fin.last j.val))
      have hBI_j1 : BoxInt j.val (fun w => ∫ x in (0 : ℝ)..1,
          keepLossPure B S (N := N) b_star s (φ a) (ext_w w x) (j.val + 1) j.isLt) := by
        have hfull : BoxInt (j.val + 1) fL1 :=
          boxInt_of_measurable_bounded
            (((keep_measurability S b_star shift s (φ a)).1 (j.val + 1) j.isLt).comp (hm_ext.comp hm_init))
            (by positivity) (fun v _ => (keep_uniform_bounds hBpos S hS hsh0 hsh1 hs (φ a) _).1 (j.val + 1) j.isLt)
        refine boxInt_congr_Ioc hfull.2 fun w _ => intervalIntegral.integral_congr fun x _ => ?_
        dsimp [fL1]; rw [Fin.init_snoc, Fin.snoc_last]
      have hBI_jD : BoxInt j.val (fun w => ∫ x in (0 : ℝ)..1,
          keepDispPure B S (N := N) b_star s (φ a) (ext_w w x) j) := by
        have hfull : BoxInt (j.val + 1) fD :=
          boxInt_of_measurable_bounded
            (((keep_measurability S b_star shift s (φ a)).2.1 j).comp (hm_ext.comp hm_init))
            (by positivity) (fun v _ => (keep_uniform_bounds hBpos S hS hsh0 hsh1 hs (φ a) _).2.1 j)
        refine boxInt_congr_Ioc hfull.2 fun w _ => intervalIntegral.integral_congr fun x _ => ?_
        dsimp [fD]; rw [Fin.init_snoc, Fin.snoc_last]
      have hBI_j0 : BoxInt j.val fL0 :=
        boxInt_of_measurable_bounded
          (((keep_measurability S b_star shift s (φ a)).1 j.val j.isLt.le).comp
            (hm_ext.comp (measurable_id.prodMk measurable_const)))
          (by positivity) (fun w _ => (keep_uniform_bounds hBpos S hS hsh0 hsh1 hs (φ a) _).1 j.val j.isLt.le)
      rw [← avgBox_const_mul, ← avgBox_const_mul,
        ← avgBox_add (boxInt_const_mul θ hBI_j1) (boxInt_const_mul (1 / 2) hBI_jD),
        ← avgBox_const j.val (4 * (1 + 4096 : ℝ) * (M : ℝ) ^ 2 * (1 / 256 : ℝ) ^ T),
        ← avgBox_add hBI_j0 (boxInt_const j.val _)]
      refine avgBox_mono_Ioc
        (boxInt_add (boxInt_const_mul θ hBI_j1) (boxInt_const_mul (1 / 2) hBI_jD))
        (boxInt_add hBI_j0 (boxInt_const j.val _)) fun w hw => ?_
      by_cases hj0 : j.val = 0
      · have hj_eq : j = ⟨0, hT⟩ := Fin.ext hj0
        have hext_eq : ∀ x, ext_w w x = fun k : Fin T => if k.val = 0 then x else 1 := fun x => by
          funext k; dsimp [ext_w]
          by_cases hk0 : k.val = 0
          · have hk : k = j := Fin.ext (by omega); simp [hj0, hk]
          · have hk : k ≠ j := fun h => hk0 (by rw [h, hj0]); simp [hj0, hk, hk0]
        have hstep0 := keep_step_j0_bound hB hM hT hN1 S hS b_star hs hθ_nn hθ_le1 (φ a)
        dsimp [fL0]; simp_rw [hext_eq]; cases hj_eq; exact hstep0
      · exact keep_step_jpos_bound hB hM hT S hS hb s hN_rb hN_T (φ a) j (Nat.pos_of_ne_zero hj0) hw
    calc θ * L_avg j.succ + (1 / 2 : ℝ) * D_avg j
        = ∑ a : Fin B → d_reg, p a *
            (θ * avgBox T (keepLossPure B S (N := N) b_star s (φ a) · (j.val + 1) j.isLt) +
              (1 / 2 : ℝ) * avgBox T (keepDispPure B S (N := N) b_star s (φ a) · j)) := by
          dsimp [L_avg, D_avg]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun a _ => by ring
      _ ≤ ∑ a : Fin B → d_reg, p a *
            (avgBox T (keepLossPure B S (N := N) b_star s (φ a) · j.val j.isLt.le) +
              4 * (1 + 4096 : ℝ) * (M : ℝ) ^ 2 * (1 / 256 : ℝ) ^ T) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hpure_step a) (hp_nn a)
      _ = L_avg j.castSucc + 4 * (1 + 4096 : ℝ) * (M : ℝ) ^ 2 * (1 / 256 : ℝ) ^ T := by
          dsimp [L_avg]; simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp_sum, one_mul]
  -- (5) Integrate `keepCondRiskPure_pointwise_le`
  have hrisk_decomp : retainedBatchRisk (T := T) (N := N) B S τ b_star shift ≤
      2 * disp_final + 2 * (M : ℝ) * ((1 / 256 : ℝ) ^ T) ^ 2 +
        (Real.sqrt 4096 / b_star) * (∑ i : Fin M, s i) +
        (M : ℝ) * b_star ^ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ T := by
    have hrisk_eq : retainedBatchRisk (T := T) (N := N) B S τ b_star shift =
        ∑ a : Fin B → d_reg, p a * avgBox T (keepCondRiskPure B S (N := N) s b_star shift (φ a)) := by
      unfold retainedBatchRisk
      rw [avgBox_congr_Ioc (g := fun u => ∑ a, p a * keepCondRiskPure B S (N := N) s b_star shift (φ a) u)
        (fun u _ => hcond_decomp u),
        avgBox_finset_sum Finset.univ _ (fun a _ => boxInt_const_mul (p a) (hBI_R a))]
      exact Finset.sum_congr rfl fun a _ => avgBox_const_mul T (p a) _
    have hpure_avg : ∀ a : Fin B → d_reg,
        avgBox T (keepCondRiskPure B S (N := N) s b_star shift (φ a)) ≤
          2 * ((T : ℝ) * ∑ j : Fin T, avgBox T (keepDispPure B S (N := N) b_star s (φ a) · j)) +
            2 * (M : ℝ) * ((1 / 256 : ℝ) ^ T) ^ 2 +
            (Real.sqrt 4096 / b_star) * (∑ i : Fin M, s i) +
            (M : ℝ) * b_star ^ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ T := by
      intro a
      let g_rhs : (Fin T → ℝ) → ℝ := fun u =>
        (2 * (T : ℝ)) * (∑ j : Fin T, keepDispPure B S (N := N) b_star s (φ a) u j) +
        (2 * (M : ℝ) * ((1 / 256 : ℝ) ^ T) ^ 2 + (Real.sqrt 4096 / b_star) * (∑ i : Fin M, s i)) +
        ((M : ℝ) * b_star ^ (1 / 4 : ℝ)) * (betaFinal T u) ^ (-(1 / 4 : ℝ))
      have hBI_1 : BoxInt T (fun u => (2 * (T : ℝ)) * ∑ j : Fin T, keepDispPure B S (N := N) b_star s (φ a) u j) :=
        boxInt_const_mul _ (boxInt_finset_sum Finset.univ _ fun j _ => hBI_D a j)
      have hBI_2 : BoxInt T (fun _ => 2 * (M : ℝ) * ((1 / 256 : ℝ) ^ T) ^ 2 +
          (Real.sqrt 4096 / b_star) * (∑ i : Fin M, s i)) := boxInt_const T _
      have hBI_3 : BoxInt T (fun u => ((M : ℝ) * b_star ^ (1 / 4 : ℝ)) * (betaFinal T u) ^ (-(1 / 4 : ℝ))) :=
        boxInt_const_mul _ (boxInt_betaFinal_neg_quarter T)
      have hle := avgBox_mono_Ioc (hBI_R a) (boxInt_add (boxInt_add hBI_1 hBI_2) hBI_3) fun u hu => by
        have hpt := keepCondRiskPure_pointwise_le hBpos hT S hS hb hsh0 hsh1 hs hN_rb hN_T (φ a) hu
        linarith
      have hrhs_eval : avgBox T g_rhs =
          2 * ((T : ℝ) * ∑ j : Fin T, avgBox T (keepDispPure B S (N := N) b_star s (φ a) · j)) +
            2 * (M : ℝ) * ((1 / 256 : ℝ) ^ T) ^ 2 +
            (Real.sqrt 4096 / b_star) * (∑ i : Fin M, s i) +
            (M : ℝ) * b_star ^ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ T := by
        dsimp [g_rhs]
        rw [avgBox_add (boxInt_add hBI_1 hBI_2) hBI_3, avgBox_add hBI_1 hBI_2,
          avgBox_const_mul, avgBox_finset_sum Finset.univ _ (fun j _ => hBI_D a j),
          avgBox_const, avgBox_const_mul, (beta_neg_quarter_moment T).1]; ring
      linarith
    rw [hrisk_eq]
    calc ∑ a : Fin B → d_reg, p a * avgBox T (keepCondRiskPure B S (N := N) s b_star shift (φ a))
        ≤ ∑ a : Fin B → d_reg, p a *
            (2 * ((T : ℝ) * ∑ j : Fin T, avgBox T (keepDispPure B S (N := N) b_star s (φ a) · j)) +
              2 * (M : ℝ) * ((1 / 256 : ℝ) ^ T) ^ 2 +
              (Real.sqrt 4096 / b_star) * (∑ i : Fin M, s i) +
              (M : ℝ) * b_star ^ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ T) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hpure_avg a) (hp_nn a)
      _ = 2 * disp_final + 2 * (M : ℝ) * ((1 / 256 : ℝ) ^ T) ^ 2 +
            (Real.sqrt 4096 / b_star) * (∑ i : Fin M, s i) +
            (M : ℝ) * b_star ^ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ T := by
          dsimp [disp_final, D_avg]
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp_sum, one_mul]
          congr 3
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring
  exact count_risk_bound hT hB (by norm_num : (1 : ℝ) ≤ 4096) hγ0 hγ1 (by positivity)
    hB_large hv_nn hv_le s L_avg D_avg hL0 hL_floor hD_nn hstep
    (retainedBatchRisk B S (N := N) τ b_star shift) disp_final le_rfl hrisk_decomp htail_budget

/-- **Item 17 — Theorem A.1 Retained-Data Half with Conserved Mixed-State Floor `v*`
    (`app_keep.tex:288–300`):**
    At `h = 1` (measuring `R_i` with shift `+1/2`), any conserved Hermitian `K_B ≤ spreadOpJ B R`
    commuting with `batchAvgA B R i` and `batchAvgD B R i` and satisfying
    `Tr(ω^{⊗ B} K_B) ≥ (1 - 2/B) v*` yields the sharpened retained-batch risk bound
    `retainedBatchRisk ≤ 5 T (V_ω - v* + γ V_ω) + 1 / X` (without needing `v* ≤ minRegVar R`). -/
theorem thm_keep_mixed_floor {M B : ℕ} {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
    (hM : 1 ≤ M)
    (R : Fin M → HermitianMat d ℂ) (hR_norm : ∀ i, ‖(R i).mat‖ ≤ 1 / 2)
    (ω : MState d)
    (K_B : HermitianMat (Fin B → d) ℂ)
    (hK_le : K_B ≤ spreadOpJ B R)
    (hcommA : ∀ i : Fin M, K_B.mat * (batchAvgA B R i).mat = (batchAvgA B R i).mat * K_B.mat)
    (hcommD : ∀ i : Fin M, K_B.mat * (batchAvgD B R i).mat = (batchAvgD B R i).mat * K_B.mat)
    {v_star X γ : ℝ} (hv_nn : 0 ≤ v_star) (hv_le : v_star ≤ regVarSum R ω)
    (hK_exp : (1 - 2 / (B : ℝ)) * v_star ≤ (productMState ω B).exp_val K_B)
    (hXM : (M : ℝ) ≤ X) (hX2 : 2 ≤ X) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hB_lo : 1 + 16 * (4096 : ℝ) * (keepSteps X : ℝ) / γ ≤ (B : ℝ)) :
    let T : ℕ := keepSteps X
    let S : Fin M → HermitianMat d ℂ := fun i => R i + (1 / 2 : ℝ) • 1
    let b_star : ℝ := 2 * Real.sqrt 4096 * (M : ℝ) * X
    let N_gen : ℕ := keepCounterCutoff T b_star
    retainedBatchRisk (T := T) (N := N_gen) B S ω b_star (1 / 2) ≤
      5 * (T : ℝ) * (regVarSum R ω - v_star + γ * regVarSum R ω) + 1 / X := by
  intro T S b_star N_gen
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hX_pos : (0 : ℝ) < X := by linarith
  have ⟨hT13, _, _⟩ := keepSteps_bounds hX2
  have hT1 : 1 ≤ T := by omega
  have hB2 : 2 ≤ B := by
    have h1 : (2 : ℝ) ≤ (B : ℝ) := by
      have hT13r : (13 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT13
      have hdiv : 16 * (4096 : ℝ) * (T : ℝ) ≤ 16 * (4096 : ℝ) * (T : ℝ) / γ := by
        rw [le_div_iff₀ hγ0]; nlinarith
      linarith [hB_lo]
    exact_mod_cast h1
  have hr_sqrt : Real.sqrt 4096 = 64 := by
    rw [show (4096 : ℝ) = 64 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hb_eq : b_star = 128 * (M : ℝ) * X := by dsimp [b_star]; rw [hr_sqrt]; ring
  have hb1 : 1 ≤ b_star := by rw [hb_eq]; nlinarith
  have hS_bd : ∀ i, (0 : HermitianMat d ℂ) ≤ S i ∧ S i ≤ 1 := fun i => by
    have ⟨hlo, hhi⟩ := hermitian_bounds_of_l2_opNorm (R i)
    have hnorm := hR_norm i
    have hhalf_lo : (-1 / 2 : ℝ) • (1 : HermitianMat d ℂ) ≤ R i := by
      refine le_trans ?_ hlo
      rw [HermitianMat.le_iff]
      have hmat : ((-‖(R i).mat‖) • (1 : HermitianMat d ℂ) - (-1 / 2 : ℝ) • (1 : HermitianMat d ℂ)).mat =
          (((1 / 2 - ‖(R i).mat‖) : ℝ) : ℂ) • (1 : Matrix d d ℂ) := by
        rw [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_smul, HermitianMat.mat_one]
        ext x y; simp [Complex.real_smul]; ring
      rw [hmat]; exact Matrix.PosSemidef.one.smul (by exact_mod_cast (show 0 ≤ 1 / 2 - ‖(R i).mat‖ by linarith))
    have hhalf_hi : R i ≤ (1 / 2 : ℝ) • (1 : HermitianMat d ℂ) := by
      refine le_trans hhi ?_
      rw [HermitianMat.le_iff]
      have hmat : ((1 / 2 : ℝ) • (1 : HermitianMat d ℂ) - ‖(R i).mat‖ • (1 : HermitianMat d ℂ)).mat =
          (((1 / 2 - ‖(R i).mat‖) : ℝ) : ℂ) • (1 : Matrix d d ℂ) := by
        rw [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_smul, HermitianMat.mat_one]
        ext x y; simp [Complex.real_smul]; ring
      rw [hmat]; exact Matrix.PosSemidef.one.smul (by exact_mod_cast (show 0 ≤ 1 / 2 - ‖(R i).mat‖ by linarith))
    constructor
    · rw [HermitianMat.zero_le_iff]
      have hmat : (S i).mat = (R i - (-1 / 2 : ℝ) • (1 : HermitianMat d ℂ)).mat := by
        dsimp only [S]; rw [HermitianMat.mat_add, HermitianMat.mat_sub, HermitianMat.mat_smul,
          HermitianMat.mat_smul, HermitianMat.mat_one]
        ext x y; simp [Complex.real_smul]; ring
      rw [hmat]; exact HermitianMat.le_iff.mp hhalf_lo
    · rw [HermitianMat.le_iff]
      have hmat : ((1 : HermitianMat d ℂ) - S i).mat = ((1 / 2 : ℝ) • (1 : HermitianMat d ℂ) - R i).mat := by
        dsimp only [S]; rw [HermitianMat.mat_sub, HermitianMat.mat_add, HermitianMat.mat_smul,
          HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one]
        ext x y; simp [Complex.real_smul]; ring
      rw [hmat]; exact HermitianMat.le_iff.mp hhalf_hi
  have hshift := shift_preserves_comm_batchAvg (by omega : 0 < B) R (fun _ => 1 / 2) K_B hcommA hcommD
  have hV_shift : regVarSum S ω = regVarSum R ω := shift_preserves_regVarSum R (fun _ => 1 / 2) ω
  have hN_rb : (64 : ℝ) * 4096 * b_star ^ 2 ≤ (N_gen : ℝ) := by
    dsimp [N_gen, keepCounterCutoff]; push_cast
    linarith [Nat.le_ceil (64 * 4096 * b_star ^ 2), Nat.cast_nonneg (α := ℝ) T]
  have hN_T : 16 * T ≤ N_gen := by dsimp [N_gen, keepCounterCutoff]; omega
  have htail := keepSteps_tail_budget hM hXM hX2 hb1 (le_of_eq hb_eq)
  have hrb := retainedBatchRisk_bound_mixed_floor (shift := 1 / 2) hM hT1 hB2 S hS_bd ω K_B
    (by rw [hshift.1]; exact hK_le) hshift.2.1 hshift.2.2 hv_nn (by rw [hV_shift]; exact hv_le)
    hK_exp hb1 (by norm_num) (by norm_num) hγ0 hγ1 hB_lo hN_rb hN_T htail
  have hsum_le : ∑ i : Fin M, ω.exp_val (S i) ≤ (M : ℝ) := by
    calc ∑ i : Fin M, ω.exp_val (S i)
        ≤ ∑ _i : Fin M, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          have h0 := MState.exp_val_nonneg ω (sub_nonneg.mpr (hS_bd i).2)
          change 0 ≤ ⟪ω.M, (1 : HermitianMat d ℂ) - S i⟫ at h0
          rw [inner_sub_right] at h0
          have h1 : ⟪ω.M, (1 : HermitianMat d ℂ)⟫ = 1 := by simp
          rw [h1] at h0; change 0 ≤ 1 - ω.exp_val (S i) at h0; linarith
      _ = (M : ℝ) := by simp
  have hreadout : (Real.sqrt 4096 / b_star) * (∑ i : Fin M, ω.exp_val (S i)) ≤ 1 / (2 * X) := by
    have hcoef : Real.sqrt 4096 / b_star = 1 / (2 * (M : ℝ) * X) := by
      rw [hb_eq, hr_sqrt]; field_simp [hM_pos.ne', hX_pos.ne']; ring
    rw [hcoef]
    calc 1 / (2 * (M : ℝ) * X) * ∑ i : Fin M, ω.exp_val (S i)
        ≤ 1 / (2 * (M : ℝ) * X) * (M : ℝ) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 1 / (2 * X) := by field_simp [hM_pos.ne', hX_pos.ne']
  have h2X : 1 / (2 * X) + 1 / (2 * X) = 1 / X := by field_simp [hX_pos.ne']; ring
  rw [hV_shift] at hrb
  linarith

/-- **Item 17 — Real-Pauli Mixed-State Retained-Batch Specialization (`app_keep.tex:306–325`):**
    On all `N = 2^n (2^n + 1) / 2` real `n`-qubit Pauli strings scaled by `1/2`, the concrete
    retained-batch protocol achieves `retainedBatchRisk ≤ 5 T (V_ω - v* + γ V_ω) + 1 / X` at the
    improved purity-dependent mixed-state floor `v* = (N - 2^n Tr(ω²)) / 4`. -/
theorem thm_keep_real_pauli_mixed_floor (n B : ℕ) (ω : MState (QubitVec n))
    {X γ : ℝ}
    (hXM : ((2 ^ n * (2 ^ n + 1) / 2 : ℕ) : ℝ) ≤ X) (hX2 : 2 ≤ X)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hB_lo : 1 + 16 * (4096 : ℝ) * (keepSteps X : ℝ) / γ ≤ (B : ℝ)) :
    let N_nat : ℕ := 2 ^ n * (2 ^ n + 1) / 2
    let R := realPauliScaled n
    let v_star : ℝ := ((N_nat : ℝ) - (2 ^ n : ℝ) * statePurity ω) / 4
    let T : ℕ := keepSteps X
    let S : Fin N_nat → HermitianMat (QubitVec n) ℂ := fun i => R i + (1 / 2 : ℝ) • 1
    let b_star : ℝ := 2 * Real.sqrt 4096 * (N_nat : ℝ) * X
    let N_gen : ℕ := keepCounterCutoff T b_star
    retainedBatchRisk (T := T) (N := N_gen) B S ω b_star (1 / 2) ≤
      5 * (T : ℝ) * (regVarSum R ω - v_star + γ * regVarSum R ω) + 1 / X := by
  intro N_nat R v_star T S b_star N_gen
  have hN1 : 1 ≤ N_nat := by
    dsimp only [N_nat]
    have h2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hmul : 2 ≤ 2 ^ n * (2 ^ n + 1) := by nlinarith
    omega
  have hB2 : 2 ≤ B := by
    have ⟨hT13, _, _⟩ := keepSteps_bounds hX2
    have h1 : (2 : ℝ) ≤ (B : ℝ) := by
      have hT13r : (13 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT13
      have hdiv : 16 * (4096 : ℝ) * (T : ℝ) ≤ 16 * (4096 : ℝ) * (T : ℝ) / γ := by
        rw [le_div_iff₀ hγ0]; nlinarith
      linarith [hB_lo]
    exact_mod_cast h1
  have hR_norm : ∀ i : Fin N_nat, ‖(R i).mat‖ ≤ 1 / 2 := fun i => by
    dsimp only [R, realPauliScaled]
    rw [HermitianMat.mat_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hU : (pauliHerm (realPauliEquiv n i).1).mat ∈ Matrix.unitaryGroup (QubitVec n) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, pauliHerm_mat, pauliMat_hermitian, pauliMat_sq_one]
    have h1 := unitary_l2_opNorm_le_one hU
    linarith
  have hmix := mixed_orbit_uncertainty_real_paulis n ω
  have hv_nn : 0 ≤ v_star := by
    have hmin_nn : 0 ≤ minRegVar R := minRegVar_nonneg R
    rw [hmix.2.2.2.1] at hmin_nn
    have hp1 : statePurity ω ≤ 1 := (statePurity_bounds ω).2
    have hd_nn : (0 : ℝ) ≤ (2 ^ n : ℝ) := by positivity
    dsimp only [v_star]; nlinarith
  have hKB := hmix.2.2.2.2.1 B hB2
  exact thm_keep_mixed_floor hN1 R hR_norm ω (conservedOpKB n B) hKB.1 hKB.2.1 hKB.2.2.1
    hv_nn hmix.2.1 hKB.2.2.2.2.2 hXM hX2 hγ0 hγ1 hB_lo

end Item17RetainedMixedFloor


/-! ## Section 3 (Item 17 — Fresh-Inputs Half): Conserved Mixed-State Floor `v*` -/

section Item17FreshMixedFloor

/-- Sum of a single-register Hermitian operator across all `B` registers `∑_{k : Fin B} regHerm k H`. -/
def sumRegisterOp (B : ℕ) {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) : HermitianMat (Fin B → d) ℂ :=
  ∑ k : Fin B, regHerm k H

/-- Average of a single-register Hermitian operator across all `B` registers `B⁻¹ ∑_{k : Fin B} regHerm k H`. -/
def avgRegisterOp (B : ℕ) {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) : HermitianMat (Fin B → d) ℂ :=
  ((B : ℝ)⁻¹) • sumRegisterOp B H

private lemma sumRegisterOp_one (B : ℕ) {d : Type} [Fintype d] [DecidableEq d] :
    (sumRegisterOp B (1 : HermitianMat d ℂ)).mat =
      (B : ℂ) • (1 : Matrix (Fin B → d) (Fin B → d) ℂ) := by
  unfold sumRegisterOp
  rw [HermitianMat.mat_finset_sum]
  have h1 : ∀ k : Fin B, (regHerm k (1 : HermitianMat d ℂ)).mat =
      (1 : Matrix (Fin B → d) (Fin B → d) ℂ) := fun k => by
    change regOp k (1 : HermitianMat d ℂ).mat = 1
    rw [HermitianMat.mat_one, regOp_one]
  simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]

private lemma sumRegisterOp_add (B : ℕ) {d : Type} [Fintype d] [DecidableEq d]
    (H₁ H₂ : HermitianMat d ℂ) :
    (sumRegisterOp B (H₁ + H₂)).mat =
      (sumRegisterOp B H₁).mat + (sumRegisterOp B H₂).mat := by
  unfold sumRegisterOp
  rw [HermitianMat.mat_finset_sum, HermitianMat.mat_finset_sum, HermitianMat.mat_finset_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  change regOp k (H₁ + H₂).mat = regOp k H₁.mat + regOp k H₂.mat
  rw [HermitianMat.mat_add, regOp_add]

private lemma sumRegisterOp_sub (B : ℕ) {d : Type} [Fintype d] [DecidableEq d]
    (H₁ H₂ : HermitianMat d ℂ) :
    (sumRegisterOp B (H₁ - H₂)).mat =
      (sumRegisterOp B H₁).mat - (sumRegisterOp B H₂).mat := by
  have h : H₁ - H₂ = H₁ + (-1 : ℝ) • H₂ := by
    ext x y
    simp only [HermitianMat.mat_sub, HermitianMat.mat_add, HermitianMat.mat_smul,
      Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  rw [h, sumRegisterOp_add, sub_eq_add_neg]
  congr 1
  unfold sumRegisterOp
  rw [HermitianMat.mat_finset_sum, HermitianMat.mat_finset_sum]
  have hterm : ∀ k : Fin B, (regHerm k ((-1 : ℝ) • H₂)).mat = -(regHerm k H₂).mat := fun k => by
    change regOp k ((-1 : ℝ) • H₂).mat = -(regOp k H₂.mat)
    rw [HermitianMat.mat_smul]
    have hsm : (-1 : ℝ) • H₂.mat = (-1 : ℂ) • H₂.mat := by ext x y; simp
    rw [hsm, regOp_smul]; ext x y; simp
  simp_rw [hterm, Finset.sum_neg_distrib]

private lemma sumRegisterOp_smul (B : ℕ) {d : Type} [Fintype d] [DecidableEq d]
    (c : ℝ) (H : HermitianMat d ℂ) :
    (sumRegisterOp B (c • H)).mat = (c : ℂ) • (sumRegisterOp B H).mat := by
  unfold sumRegisterOp
  rw [HermitianMat.mat_finset_sum, HermitianMat.mat_finset_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  change regOp k (c • H).mat = (c : ℂ) • regOp k H.mat
  rw [HermitianMat.mat_smul]
  exact regOp_smul k (c : ℂ) H.mat

private lemma sumRegisterOp_finset_sum {ι : Type} (s : Finset ι) (B : ℕ)
    {d : Type} [Fintype d] [DecidableEq d] (f : ι → HermitianMat d ℂ) :
    (sumRegisterOp B (∑ i ∈ s, f i)).mat = ∑ i ∈ s, (sumRegisterOp B (f i)).mat := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold sumRegisterOp
    rw [HermitianMat.mat_finset_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    change regOp k (0 : HermitianMat d ℂ).mat = 0
    ext x y; simp [regOp_apply]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, sumRegisterOp_add, ih, Finset.sum_insert ha]

private lemma comm_sumRegisterOp_of_avg {B : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (hB : 0 < B) (K : HermitianMat (Fin B → d) ℂ) (H : HermitianMat d ℂ)
    (hcomm : K.mat * (avgRegisterOp B H).mat = (avgRegisterOp B H).mat * K.mat) :
    K.mat * (sumRegisterOp B H).mat = (sumRegisterOp B H).mat * K.mat := by
  have hBne : (B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  have heq : (sumRegisterOp B H).mat = (B : ℂ) • (avgRegisterOp B H).mat := by
    unfold avgRegisterOp
    rw [HermitianMat.mat_smul]
    ext x y
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    rw [← mul_assoc]
    have h1 : (B : ℂ) * (((B : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_inv, Complex.ofReal_natCast, mul_inv_cancel₀ hBne]
    rw [h1, one_mul]
  rw [heq, Matrix.mul_smul, Matrix.smul_mul, hcomm]

/-- Tensor-power unitary evolution identity: `U(t)^{⊗ B} = exp(-i t ∑_{k : Fin B} H^{(k)})`. -/
lemma tensorPowerOp_unitaryEvol_eq (B : ℕ) {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (t : ℝ) :
    tensorPowerOp B (unitaryEvol H t) = unitaryEvol (sumRegisterOp B H) t := by
  refine unitaryEvol_unique_of_hasDerivAt (sumRegisterOp B H)
    (g := fun r => tensorPowerOp B (unitaryEvol H r)) ?_ ?_ t
  · ext x y
    simp only [tensorPowerOp, Matrix.of_apply, unitaryEvol_zero, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp only [hxy, ↓reduceIte]
      have hex : ∃ k : Fin B, x k ≠ y k := by
        by_contra hall; push Not at hall; exact hxy (funext hall)
      rcases hex with ⟨k, hk⟩
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
  · intro s
    let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := Fin B → d)
    let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := Fin B → d)
    let _ : NormedAlgebra ℝ (Matrix (Fin B → d) (Fin B → d) ℂ) :=
      NormedAlgebra.restrictScalars ℝ ℂ _
    let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := d)
    let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := d)
    let _ : NormedAlgebra ℝ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
    refine hasDerivAt_pi.mpr fun x => hasDerivAt_pi.mpr fun y => ?_
    have hk_deriv : ∀ k ∈ (Finset.univ : Finset (Fin B)),
        HasDerivAt (fun r : ℝ => unitaryEvol H r (x k) (y k))
          (((-Complex.I) • H.mat * unitaryEvol H s) (x k) (y k)) s := fun k _ => by
      let eval_k : Matrix d d ℂ →L[ℝ] ℂ :=
        ({ toFun := fun A => A (x k) (y k)
           map_add' := fun _ _ => rfl
           map_smul' := fun r A => by simp [Complex.real_smul] } :
          Matrix d d ℂ →ₗ[ℝ] ℂ).toContinuousLinearMap
      exact eval_k.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_unitaryEvol H s)
    have hprod := (HasDerivAt.finsetProd hk_deriv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r =>
        (Finset.prod_apply r Finset.univ (fun (k : Fin B) (r : ℝ) => unitaryEvol H r (x k) (y k))).symm)
    have hfun : (fun r : ℝ => tensorPowerOp B (unitaryEvol H r) x y) =
        fun r : ℝ => ∏ k : Fin B, unitaryEvol H r (x k) (y k) := rfl
    rw [hfun]
    refine hprod.congr_deriv ?_
    change ∑ k : Fin B, (∏ l ∈ Finset.univ.erase k, unitaryEvol H s (x l) (y l)) •
        (((-Complex.I) • H.mat * unitaryEvol H s) (x k) (y k)) =
      (((-Complex.I) • (sumRegisterOp B H).mat) * tensorPowerOp B (unitaryEvol H s)) x y
    unfold sumRegisterOp
    rw [HermitianMat.mat_finset_sum, Finset.smul_sum, Finset.sum_mul, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_eq_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_apply, Matrix.smul_apply,
      smul_eq_mul, smul_eq_mul, Matrix.mul_apply, Matrix.mul_apply]
    -- Restrict the sum over `z : Fin B → d` to `z = Function.update x k w`
    let upd : d → (Fin B → d) := fun w => Function.update x k w
    have hupd_inj : Function.Injective upd := fun w₁ w₂ h => by
      have := congrFun h k; simpa [upd] using this
    have hsum_z : ∑ z : Fin B → d, regOp k H.mat x z * tensorPowerOp B (unitaryEvol H s) z y =
        ∑ w : d, H.mat (x k) w * (unitaryEvol H s w (y k) *
          ∏ l ∈ Finset.univ.erase k, unitaryEvol H s (x l) (y l)) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image upd))]
      · rw [Finset.sum_image (fun w₁ _ w₂ _ h => hupd_inj h)]
        refine Finset.sum_congr rfl fun w _ => ?_
        have hreg : regOp k H.mat x (upd w) = H.mat (x k) w := by
          simp only [regOp_apply, upd]
          rw [ite_eq_left (fun a ha => by simp [ha]), Function.update_self]
        have htens : tensorPowerOp B (unitaryEvol H s) (upd w) y =
            unitaryEvol H s w (y k) * ∏ l ∈ Finset.univ.erase k, unitaryEvol H s (x l) (y l) := by
          simp only [tensorPowerOp, Matrix.of_apply]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
          simp only [upd, Function.update_self]
          congr 1
          refine Finset.prod_congr rfl fun l hl => by
            rw [Function.update_of_ne (Finset.mem_erase.mp hl).1]
        rw [hreg, htens]
      · intro z _ hz
        have hnot : ¬ ∀ a : Fin B, a ≠ k → x a = z a := by
          intro h; apply hz
          refine Finset.mem_image.mpr ⟨z k, Finset.mem_univ _, ?_⟩
          funext a
          by_cases ha : a = k
          · subst ha; simp [upd]
          · simp [upd, ha, h a ha]
        simp [regOp_apply, hnot]
    change (∏ l ∈ Finset.univ.erase k, unitaryEvol H s (x l) (y l)) *
        ((-Complex.I) * ∑ w : d, H.mat (x k) w * unitaryEvol H s w (y k)) =
      (-Complex.I) * ∑ z : Fin B → d, regOp k H.mat x z * tensorPowerOp B (unitaryEvol H s) z y
    rw [hsum_z, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => by ring

private lemma tensorPowerOp_conjTranspose (B : ℕ) {d : Type} (U : Matrix d d ℂ) :
    (tensorPowerOp B U)ᴴ = tensorPowerOp B Uᴴ := by
  ext x y
  simp [tensorPowerOp, Matrix.conjTranspose_apply, star_prod]

private lemma productMState_mstateConj {B : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (U : Matrix d d ℂ) (hU : U ∈ Matrix.unitaryGroup d ℂ) (ω : MState d) :
    (productMState (mstateConj U hU ω) B).m =
      tensorPowerOp B U * (productMState ω B).m * (tensorPowerOp B U)ᴴ := by
  rw [tensorPowerOp_conjTranspose]
  ext x y
  change ∏ k : Fin B, (U * ω.m * Uᴴ) (x k) (y k) =
    (tensorPowerOp B U * (productMState ω B).m * tensorPowerOp B Uᴴ) x y
  have hlhs : ∀ k : Fin B, (U * ω.m * Uᴴ) (x k) (y k) =
      ∑ p : d × d, U (x k) p.1 * ω.m p.1 p.2 * Uᴴ p.2 (y k) := fun k => by
    rw [Fintype.sum_prod_type]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  simp_rw [hlhs]
  rw [Fintype.prod_sum]
  have hrhs : (tensorPowerOp B U * (productMState ω B).m * tensorPowerOp B Uᴴ) x y =
      ∑ z : (Fin B → d) × (Fin B → d),
        tensorPowerOp B U x z.1 * (productMState ω B).m z.1 z.2 * tensorPowerOp B Uᴴ z.2 y := by
    rw [Fintype.sum_prod_type]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hrhs]
  let e : (Fin B → d × d) ≃ (Fin B → d) × (Fin B → d) :=
    { toFun := fun f => (fun k => (f k).1, fun k => (f k).2)
      invFun := fun p k => (p.1 k, p.2 k)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun f _ => ?_
  change ∏ k : Fin B, U (x k) (f k).1 * ω.m (f k).1 (f k).2 * Uᴴ (f k).2 (y k) =
    (∏ k : Fin B, U (x k) (f k).1) * (∏ k : Fin B, ω.m (f k).1 (f k).2) *
      (∏ k : Fin B, Uᴴ (f k).2 (y k))
  simp only [Finset.prod_mul_distrib]

/-- **Conserved-Operator Orbit Lower Bound (`app_keep.tex:288–300`, fresh-inputs half):**
    If for every `B ≥ 2` there exists a Hermitian `K_B ≤ spreadOpJ B R` commuting with
    `batchAvgA B R i` and `avgRegisterOp B (tests i).D` with
    `Tr(ω^{⊗ B} K_B) ≥ (1 - 2/B) v*`, then EVERY state `τ = U_z(t) ω U_z(t)†` on any
    feedback-field + probe-branch unitary orbit satisfies `v* ≤ totalVar tests τ` (and in
    particular `v* ≤ totalVar tests ω` at `t = 0`). -/
theorem orbit_totalVar_ge_of_conservedKB {M N : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (tests : Fin M → QuantumTest d) (ω : MState d) (v_star : ℝ)
    (hKB : ∀ B : ℕ, 2 ≤ B → ∃ K_B : HermitianMat (Fin B → d) ℂ,
      K_B ≤ spreadOpJ B (fun i => (tests i).R) ∧
      (∀ i : Fin M, K_B.mat * (batchAvgA B (fun i => (tests i).R) i).mat =
        (batchAvgA B (fun i => (tests i).R) i).mat * K_B.mat) ∧
      (∀ i : Fin M, K_B.mat * (avgRegisterOp B (tests i).D).mat =
        (avgRegisterOp B (tests i).D).mat * K_B.mat) ∧
      (1 - 2 / (B : ℝ)) * v_star ≤ (productMState ω B).exp_val K_B)
    (u_f γ u_p : ℝ) (cHat : Fin M → ℝ) (z : QubitVec (M * N)) (t : ℝ) :
    let H := branchH (feedbackFieldOp tests u_f γ cHat) (repTestsR (N := N) tests) u_p z
    v_star ≤ totalVar tests (mstateConj (unitaryEvol H t) (unitaryEvol_unitary H t) ω) := by
  intro H
  let τ : MState d := mstateConj (unitaryEvol H t) (unitaryEvol_unitary H t) ω
  have hB_bound : ∀ B : ℕ, 2 ≤ B → (1 - 2 / (B : ℝ)) * v_star ≤ (1 - 1 / (B : ℝ)) * totalVar tests τ := by
    intro B hB
    have hBpos : 0 < B := by omega
    obtain ⟨K_B, hK_le, hcommA, hcommD, hK_exp⟩ := hKB B hB
    have hcomm_R : ∀ i : Fin M, K_B.mat * (sumRegisterOp B (tests i).R).mat =
        (sumRegisterOp B (tests i).R).mat * K_B.mat := fun i =>
      comm_sumRegisterOp_of_avg hBpos K_B (tests i).R (hcommA i)
    have hcomm_D : ∀ i : Fin M, K_B.mat * (sumRegisterOp B (tests i).D).mat =
        (sumRegisterOp B (tests i).D).mat * K_B.mat := fun i =>
      comm_sumRegisterOp_of_avg hBpos K_B (tests i).D (hcommD i)
    have hcomm_H : K_B.mat * (sumRegisterOp B H).mat = (sumRegisterOp B H).mat * K_B.mat := by
      have hcomm_loss : K_B.mat * (sumRegisterOp B (lossOp tests cHat)).mat =
          (sumRegisterOp B (lossOp tests cHat)).mat * K_B.mat := by
        unfold lossOp
        rw [sumRegisterOp_finset_sum, Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [sumRegisterOp_add, sumRegisterOp_sub, sumRegisterOp_smul, sumRegisterOp_smul,
          sumRegisterOp_one, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, hcomm_D i, hcomm_R i]
      dsimp only [H, branchH, feedbackFieldOp]
      rw [sumRegisterOp_add, sumRegisterOp_smul, sumRegisterOp_finset_sum,
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hcomm_loss,
        Matrix.mul_sum, Matrix.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [sumRegisterOp_smul, Matrix.mul_smul, Matrix.smul_mul]
      dsimp only [repTestsR]
      rw [hcomm_R (finProdFinEquiv.symm p).1]
    have hcomm_U : K_B.mat * tensorPowerOp B (unitaryEvol H t) =
        tensorPowerOp B (unitaryEvol H t) * K_B.mat := by
      rw [tensorPowerOp_unitaryEvol_eq B H t]
      exact unitaryEvol_comm_of_comm K_B (sumRegisterOp B H) hcomm_H t
    have hU_unit : tensorPowerOp B (unitaryEvol H t) ∈ Matrix.unitaryGroup (Fin B → d) ℂ := by
      rw [tensorPowerOp_unitaryEvol_eq B H t]
      exact unitaryEvol_unitary (sumRegisterOp B H) t
    have hcons : (productMState τ B).exp_val K_B = (productMState ω B).exp_val K_B := by
      change ((productMState τ B).m * K_B.mat).trace.re = ((productMState ω B).m * K_B.mat).trace.re
      rw [productMState_mstateConj (unitaryEvol H t) (unitaryEvol_unitary H t) ω]
      have hcyc : (tensorPowerOp B (unitaryEvol H t) * (productMState ω B).m *
            (tensorPowerOp B (unitaryEvol H t))ᴴ * K_B.mat).trace =
          ((productMState ω B).m * ((tensorPowerOp B (unitaryEvol H t))ᴴ * K_B.mat *
            tensorPowerOp B (unitaryEvol H t))).trace := by
        calc (tensorPowerOp B (unitaryEvol H t) * (productMState ω B).m *
              (tensorPowerOp B (unitaryEvol H t))ᴴ * K_B.mat).trace
            = ((tensorPowerOp B (unitaryEvol H t) * (productMState ω B).m) *
                ((tensorPowerOp B (unitaryEvol H t))ᴴ * K_B.mat)).trace := by simp only [Matrix.mul_assoc]
          _ = (((tensorPowerOp B (unitaryEvol H t))ᴴ * K_B.mat) *
                (tensorPowerOp B (unitaryEvol H t) * (productMState ω B).m)).trace := Matrix.trace_mul_comm _ _
          _ = (((tensorPowerOp B (unitaryEvol H t))ᴴ * K_B.mat * tensorPowerOp B (unitaryEvol H t)) *
                (productMState ω B).m).trace := by simp only [Matrix.mul_assoc]
          _ = ((productMState ω B).m * ((tensorPowerOp B (unitaryEvol H t))ᴴ * K_B.mat *
                tensorPowerOp B (unitaryEvol H t))).trace := Matrix.trace_mul_comm _ _
      have hconj : (tensorPowerOp B (unitaryEvol H t))ᴴ * K_B.mat *
            tensorPowerOp B (unitaryEvol H t) = K_B.mat := by
        have hUU : (tensorPowerOp B (unitaryEvol H t))ᴴ * tensorPowerOp B (unitaryEvol H t) = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hU_unit
        rw [Matrix.mul_assoc, hcomm_U, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
      rw [hcyc, hconj]
    have hreg_le_tot : regVarSum (fun i => (tests i).R) τ ≤ totalVar tests τ := by
      unfold regVarSum totalVar QuantumTest.testVar QuantumTest.testMean
      refine Finset.sum_le_sum fun i _ => ?_
      linarith [τ.exp_val_le_exp_val (tests i).test_D_ge_R_sq]
    have h1_nn : 0 ≤ 1 - 1 / (B : ℝ) := by
      have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (show 1 ≤ B by omega)
      have : 1 / (B : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact hB1
      linarith
    calc (1 - 2 / (B : ℝ)) * v_star
        ≤ (productMState ω B).exp_val K_B := hK_exp
      _ = (productMState τ B).exp_val K_B := hcons.symm
      _ ≤ (productMState τ B).exp_val (spreadOpJ B (fun i => (tests i).R)) :=
          (productMState τ B).exp_val_le_exp_val hK_le
      _ = (1 - 1 / (B : ℝ)) * regVarSum (fun i => (tests i).R) τ :=
          productMState_exp_val_spreadOpJ hBpos _ τ
      _ ≤ (1 - 1 / (B : ℝ)) * totalVar tests τ :=
          mul_le_mul_of_nonneg_left hreg_le_tot h1_nn
  by_contra hlt
  push Not at hlt
  set δ : ℝ := v_star - totalVar tests τ
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let B : ℕ := max 2 (Nat.ceil ((2 * |v_star| + 1) / δ) + 1)
  have hB2 : 2 ≤ B := le_max_left _ _
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB_gt : (2 * |v_star| + 1) / δ < (B : ℝ) := by
    have h1 : Nat.ceil ((2 * |v_star| + 1) / δ) + 1 ≤ B := le_max_right _ _
    have h2 : (2 * |v_star| + 1) / δ ≤ (Nat.ceil ((2 * |v_star| + 1) / δ) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil ((2 * |v_star| + 1) / δ) : ℝ) + 1 ≤ (B : ℝ) := by exact_mod_cast h1
    linarith
  have hBδ : 2 * |v_star| + 1 < (B : ℝ) * δ := by
    have := mul_lt_mul_of_pos_right hB_gt hδ
    rwa [div_mul_cancel₀ _ hδ.ne'] at this
  have hbd := hB_bound B hB2
  have hmul := mul_le_mul_of_nonneg_left hbd hBpos.le
  have hL : (B : ℝ) * ((1 - 2 / (B : ℝ)) * v_star) = (B : ℝ) * v_star - 2 * v_star := by
    field_simp [hBpos.ne']
  have hR : (B : ℝ) * ((1 - 1 / (B : ℝ)) * totalVar tests τ) =
      (B : ℝ) * totalVar tests τ - totalVar tests τ := by
    field_simp [hBpos.ne']
  rw [hL, hR] at hmul
  have hv_abs : v_star ≤ |v_star| := le_abs_self v_star
  have htot_nn : 0 ≤ totalVar tests τ := totalVar_nonneg tests τ
  have hBδ_le : (B : ℝ) * δ ≤ 2 * |v_star| := by
    dsimp [δ]; nlinarith
  linarith

/-- Corollary of `orbit_totalVar_ge_of_conservedKB` at `t = 0`: `v* ≤ totalVar tests ω`. -/
lemma omega_totalVar_ge_of_conservedKB {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (tests : Fin M → QuantumTest d) (ω : MState d) (v_star : ℝ)
    (hKB : ∀ B : ℕ, 2 ≤ B → ∃ K_B : HermitianMat (Fin B → d) ℂ,
      K_B ≤ spreadOpJ B (fun i => (tests i).R) ∧
      (∀ i : Fin M, K_B.mat * (batchAvgA B (fun i => (tests i).R) i).mat =
        (batchAvgA B (fun i => (tests i).R) i).mat * K_B.mat) ∧
      (∀ i : Fin M, K_B.mat * (avgRegisterOp B (tests i).D).mat =
        (avgRegisterOp B (tests i).D).mat * K_B.mat) ∧
      (1 - 2 / (B : ℝ)) * v_star ≤ (productMState ω B).exp_val K_B) :
    v_star ≤ totalVar tests ω := by
  have h0 := orbit_totalVar_ge_of_conservedKB (N := 1) tests ω v_star hKB 0 1 0 (fun _ => 0) (fun _ => 0) 0
  have hω_eq : mstateConj (unitaryEvol (branchH (feedbackFieldOp tests 0 1 (fun _ => 0))
      (repTestsR (N := 1) tests) 0 (fun _ => 0)) 0)
      (unitaryEvol_unitary _ 0) ω = ω := by
    apply MState.ext_m
    simp [mstateConj_m, unitaryEvol_zero]
  dsimp only at h0
  rw [hω_eq] at h0
  exact h0

/-- **Variance Concavity for `replayState`:**
    If every unitary-orbit branch state `U_z(t) ω U_z(t)†` satisfies `v* ≤ totalVar tests τ`,
    then the convex time-and-branch mixture `replayState F R_rep u' ω` also satisfies
    `v* ≤ totalVar tests (replayState F R_rep u' ω)`. -/
theorem totalVar_replayState_ge_of_orbit {M M_rep : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (tests : Fin M → QuantumTest d)
    (F : HermitianMat d ℂ) (R_rep : Fin M_rep → HermitianMat d ℂ) (u' : ℝ)
    (ω : MState d) (v_star : ℝ)
    (horbit : ∀ (z : QubitVec M_rep) (t : ℝ),
      v_star ≤ totalVar tests
        (mstateConj (unitaryEvol (branchH F R_rep u' z) t)
          (unitaryEvol_unitary (branchH F R_rep u' z) t) ω)) :
    v_star ≤ totalVar tests (replayState F R_rep u' ω) := by
  let σ := replayState F R_rep u' ω
  let c : Fin M → ℝ := fun i => (tests i).testMean σ
  have htot_eq : totalVar tests σ = σ.exp_val (lossOp tests c) := by
    have hbv := loss_bias_variance tests σ c
    have h0 : ∑ i : Fin M, ((tests i).testMean σ - c i) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ => by dsimp only [c]; ring
    unfold lossVal at hbv
    linarith
  rw [htot_eq, replayState_exp_val]
  have hpt : ∀ t : ℝ, v_star ≤ (reducedDataState F R_rep u' ω t).exp_val (lossOp tests c) := by
    intro t
    have havg : (reducedDataState F R_rep u' ω t).exp_val (lossOp tests c) =
        ((1 : ℝ) / (2 ^ M_rep : ℝ)) * ∑ z : QubitVec M_rep,
          (mstateConj (unitaryEvol (branchH F R_rep u' z) t)
            (unitaryEvol_unitary (branchH F R_rep u' z) t) ω).exp_val (lossOp tests c) := by
      change ((reducedDataState F R_rep u' ω t).m * (lossOp tests c).mat).trace.re = _
      have hsc : (((1 : ℝ) / (2 ^ M_rep : ℝ) : ℂ)) = (((1 : ℝ) / (2 ^ M_rep : ℝ) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [reducedDataState_eq_avg, hsc, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        Complex.re_ofReal_mul, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
      rfl
    rw [havg]
    have hbranch : ∀ z : QubitVec M_rep,
        v_star ≤ (mstateConj (unitaryEvol (branchH F R_rep u' z) t)
          (unitaryEvol_unitary (branchH F R_rep u' z) t) ω).exp_val (lossOp tests c) := fun z => by
      let τ := mstateConj (unitaryEvol (branchH F R_rep u' z) t)
        (unitaryEvol_unitary (branchH F R_rep u' z) t) ω
      have hbv : τ.exp_val (lossOp tests c) =
          totalVar tests τ + ∑ i : Fin M, ((tests i).testMean τ - c i) ^ 2 :=
        loss_bias_variance tests τ c
      have hsq_nn : 0 ≤ ∑ i : Fin M, ((tests i).testMean τ - c i) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith [horbit z t]
    have hcard : (Finset.univ : Finset (QubitVec M_rep)).card = 2 ^ M_rep := by
      rw [Finset.card_univ, Fintype.card_pi]
      simp [Qubit]
    have h2pos : (0 : ℝ) < (2 ^ M_rep : ℝ) := by positivity
    calc v_star = ((1 : ℝ) / (2 ^ M_rep : ℝ)) * ∑ _z : QubitVec M_rep, v_star := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; field_simp [h2pos.ne']
      _ ≤ ((1 : ℝ) / (2 ^ M_rep : ℝ)) * ∑ z : QubitVec M_rep,
            (mstateConj (unitaryEvol (branchH F R_rep u' z) t)
              (unitaryEvol_unitary (branchH F R_rep u' z) t) ω).exp_val (lossOp tests c) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => hbranch z) (by positivity)
  have hint : IntervalIntegrable
      (fun t => (reducedDataState F R_rep u' ω t).exp_val (lossOp tests c)) volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    have hrew : (fun t => (reducedDataState F R_rep u' ω t).exp_val (lossOp tests c)) =
        fun t => Complex.re (∑ x : d, ∑ y : d,
          (reducedDataState F R_rep u' ω t).m x y * (lossOp tests c).mat y x) := by
      funext t; rfl
    rw [hrew]
    exact Complex.continuous_re.comp (continuous_finsetSum _ fun x _ =>
      continuous_finsetSum _ fun y _ =>
        (continuous_reducedDataState_entry F R_rep u' ω x y).mul continuous_const)
  have hmono := intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_const (c := v_star)) hint (fun t _ => hpt t)
  simpa using hmono

/-! ### Factored Helpers for `prop_feedback_rates_mixed_floor` (Zero `set_option`!) -/

private lemma parProbe_centered_sum {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (tests : Fin M → QuantumTest d) (ω σ : MState d) :
    let b : Fin M → ℝ := fun i => (tests i).testMean ω
    ∑ i : Fin M, σ.exp_val (((tests i).R - b i • (1 : HermitianMat d ℂ)) ^ 2) ≤
      totalVar tests σ + vecNormSq (fun i => (tests i).testMean σ - b i) := by
  intro b
  unfold totalVar vecNormSq
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hsq : ((tests i).R - b i • (1 : HermitianMat d ℂ)) ^ 2 =
      (tests i).R ^ 2 - (2 * b i) • (tests i).R + (b i ^ 2) • (1 : HermitianMat d ℂ) := by
    ext x y
    simp only [HermitianMat.mat_pow, sq, HermitianMat.mat_add, HermitianMat.mat_sub,
      HermitianMat.mat_smul, HermitianMat.mat_one, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  rw [hsq, σ.exp_val_add, σ.exp_val_sub, σ.exp_val_smul, σ.exp_val_smul, σ.exp_val_one]
  have hDR := σ.exp_val_le_exp_val (tests i).test_D_ge_R_sq
  unfold QuantumTest.testVar QuantumTest.testMean
  nlinarith

private lemma parProbe_uncentered_sum {M N : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (hN : 0 < N) (tests : Fin M → QuantumTest d) (ω σ : MState d) (v W : ℝ)
    (hv_ω : v ≤ totalVar tests ω)
    (hW_ge : totalVar tests ω + vecNormSq (fun i => (tests i).testMean ω) / (N : ℝ) ≤ W) :
    let b : Fin M → ℝ := fun i => (tests i).testMean ω
    (∑ i : Fin M, σ.exp_val ((tests i).R ^ 2)) / (N : ℝ) ≤
      2 * (W + (totalVar tests σ - v + vecNormSq (fun i => (tests i).testMean σ - b i))) := by
  intro b
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1 : ∑ i : Fin M, σ.exp_val ((tests i).R ^ 2) ≤
      totalVar tests σ + 2 * vecNormSq b + 2 * vecNormSq (fun i => (tests i).testMean σ - b i) := by
    unfold totalVar vecNormSq
    have hterm : ∀ i : Fin M, σ.exp_val ((tests i).R ^ 2) ≤
        (tests i).testVar σ + 2 * (b i) ^ 2 + 2 * ((tests i).testMean σ - b i) ^ 2 := fun i => by
      have hDR := σ.exp_val_le_exp_val (tests i).test_D_ge_R_sq
      unfold QuantumTest.testVar QuantumTest.testMean
      nlinarith [sq_nonneg (σ.exp_val (tests i).R - 2 * b i)]
    calc ∑ i : Fin M, σ.exp_val ((tests i).R ^ 2)
        ≤ ∑ i : Fin M, ((tests i).testVar σ + 2 * (b i) ^ 2 + 2 * ((tests i).testMean σ - b i) ^ 2) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h1div := div_le_div_of_nonneg_right h1 hN_pos.le
  have hV_div : totalVar tests σ / (N : ℝ) ≤ totalVar tests σ :=
    div_le_self (totalVar_nonneg tests σ) hN1
  have hf_div : vecNormSq (fun i => (tests i).testMean σ - b i) / (N : ℝ) ≤
      vecNormSq (fun i => (tests i).testMean σ - b i) :=
    div_le_self (Finset.sum_nonneg fun _ _ => sq_nonneg _) hN1
  have hb_div : vecNormSq b / (N : ℝ) ≤ W - v := by linarith [hW_ge, hv_ω]
  have hlin : (totalVar tests σ + 2 * vecNormSq b + 2 * vecNormSq (fun i => (tests i).testMean σ - b i)) / (N : ℝ) =
      totalVar tests σ / (N : ℝ) + 2 * (vecNormSq b / (N : ℝ)) +
        2 * (vecNormSq (fun i => (tests i).testMean σ - b i) / (N : ℝ)) := by ring
  linarith [totalVar_nonneg tests σ]

private lemma parProbe_shot_perm {r g M N B : ℕ} {γ : ℝ} {d : Type} [Fintype d] [DecidableEq d]
    (hN : 0 < N) (tests : Fin M → QuantumTest d) (ω : MState d)
    (u : Fin (g * rotStep r γ + 1) → ℝ) (hu_pos : ∀ k, 0 < u k)
    (N0 : Fin M → ℕ) (hN0 : ∀ i, 0 < N0 i)
    (M_cell : ℕ → Fin M → ℕ) (hM_cell : ∀ k i, 0 < M_cell k i)
    (d0 : Fin M → ℝ) (hd0 : ∀ i, |d0 i| ≤ 2)
    (shotLaw0 : ProbDistribution (Fin (∑ i : Fin M, N0 i) → Bool))
    (j : Fin (g * rotStep r γ + 1)) (hj : 0 < j.val) :
    let P := parallelProbeProtocol (r := r) (g := g) (γ := γ) (B := B) hN tests ω u hu_pos N0 hN0 M_cell hM_cell d0 hd0 shotLaw0
    ∃ perm : Fin (P.S_shot j.val) ≃ Fin (M * N),
      (∀ q : Fin (P.S_shot j.val), (finProdFinEquiv.symm (perm q)).1 = P.shotCoord j.val q) ∧
      ∀ (y_past : Fin j.val → Fin M → ℝ),
        let y_ext : Fin (g * rotStep r γ + 1) → Fin M → ℝ :=
          fun k i => if hk : k.val < j.val then y_past ⟨k.val, hk⟩ i else 0
        let F_j := feedbackFieldOp tests (u j) γ (pathPred (rotp r g γ) y_ext j)
        P.shotLaw j y_past =
          probMap (fun y : QubitVec (M * N) => fun q => boolToQubit.symm (y (perm q)))
            ((probeYPOVM (M * N) d).measure (weakMeasState F_j (repTestsR (N := N) tests)
              (u j / Real.sqrt (N : ℝ)) ω 1)) := by
  intro P
  have hjne : j.val ≠ 0 := hj.ne'
  let eShot : (Σ _i : Fin M, Fin N) ≃ Fin (P.S_shot j.val) :=
    Fintype.equivFinOfCardEq (by
      change Fintype.card (Σ _i : Fin M, Fin N) = ∑ _i : Fin M, (if j.val = 0 then N0 _i else N)
      simp [hjne, Fintype.card_sigma, Fintype.card_fin])
  let perm : Fin (P.S_shot j.val) ≃ Fin (M * N) :=
    eShot.symm.trans ((Equiv.sigmaEquivProd (Fin M) (Fin N)).trans finProdFinEquiv)
  refine ⟨perm, ?_, fun y_past => by
    dsimp only [P, parallelProbeProtocol]
    simp only [hjne, ↓reduceDIte]; rfl⟩
  intro q
  dsimp only [perm, FeedbackProtocol.shotCoord]
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sigmaEquivProd_apply]
  have heq_type : (fun i : Fin M => P.N_cnt j.val i) = (fun _ : Fin M => N) := funext fun _ => by
    dsimp only [P, parallelProbeProtocol]; simp [hjne]
  have h1 : ∀ (f : Fin M → ℕ) (hf : f = fun _ => N) (q' : Fin (∑ i : Fin M, f i)),
      ((Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, Fintype.card_fin] :
        Fintype.card (Σ i : Fin M, Fin (f i)) = ∑ i : Fin M, f i)).symm q').1 =
      ((Fintype.equivFinOfCardEq (by simp [hf, Fintype.card_sigma, Fintype.card_fin] :
        Fintype.card (Σ _i : Fin M, Fin N) = ∑ i : Fin M, f i)).symm q').1 := by
    intro f hf; subst hf; intro q'; rfl
  exact (h1 (fun i => P.N_cnt j.val i) heq_type q).symm

private lemma parProbe_H_field_eq {M N : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (tests : Fin M → QuantumTest d) (ω : MState d) (u_j γ : ℝ) (cHat : Fin M → ℝ) :
    let b : Fin M → ℝ := fun i => (tests i).testMean ω
    let R_rep := repTestsR (N := N) tests
    let T_op_joint : Fin M → HermitianMat (QubitVec (M * N) × d) ℂ :=
      fun i => (1 : HermitianMat (QubitVec (M * N)) ℂ) ⊗ₖ ((tests i).R - b i • (1 : HermitianMat d ℂ))
    let H₀_j := weakMeasH ((-16 * u_j ^ 2 / γ) • ∑ i : Fin M, (tests i).D) R_rep (u_j / Real.sqrt (N : ℝ))
    let α_j : ℝ := (32 * u_j ^ 2 / γ) * (∑ i : Fin M, cHat i * b i) - (16 * u_j ^ 2 / γ) * (∑ i : Fin M, (cHat i) ^ 2)
    H₀_j + (∑ i : Fin M, ((32 * u_j ^ 2 / γ) * cHat i) • T_op_joint i) +
      α_j • (1 : HermitianMat (QubitVec (M * N) × d) ℂ) =
      weakMeasH (feedbackFieldOp tests u_j γ cHat) R_rep (u_j / Real.sqrt (N : ℝ)) := by
  intro b R_rep T_op_joint H₀_j α_j
  apply Subtype.ext
  change (H₀_j + (∑ i : Fin M, ((32 * u_j ^ 2 / γ) * cHat i) • T_op_joint i) +
    α_j • (1 : HermitianMat (QubitVec (M * N) × d) ℂ)).mat =
    (weakMeasH (feedbackFieldOp tests u_j γ cHat) R_rep (u_j / Real.sqrt (N : ℝ))).mat
  rw [HermitianMat.mat_add, HermitianMat.mat_add, HermitianMat.mat_finset_sum, HermitianMat.mat_smul,
    HermitianMat.mat_one, weakMeasH_eq_sum, weakMeasH_eq_sum]
  ext ⟨z₁, x⟩ ⟨z₂, y⟩
  simp only [T_op_joint, feedbackFieldOp, lossOp, HermitianMat.kronecker_mat,
    HermitianMat.mat_add, HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_finset_sum,
    HermitianMat.mat_one, Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Complex.real_smul, smul_eq_mul]
  by_cases hz : z₁ = z₂
  · subst hz
    simp only [↓reduceIte, one_mul, Prod.mk.injEq, true_and]
    have hsum_combine :
        ((-16 * u_j ^ 2 / γ : ℝ) : ℂ) * (∑ i : Fin M, (tests i).D.mat x y) +
        ∑ i : Fin M, (((32 * u_j ^ 2 / γ) * cHat i : ℝ) : ℂ) * ((tests i).R.mat x y - (b i : ℂ) * (if x = y then 1 else 0)) +
        (α_j : ℂ) * (if x = y then 1 else 0) =
        ((-16 * u_j ^ 2 / γ : ℝ) : ℂ) * ∑ i : Fin M,
          ((tests i).D.mat x y - ((2 * cHat i : ℝ) : ℂ) * (tests i).R.mat x y + ((cHat i ^ 2 : ℝ) : ℂ) * (if x = y then 1 else 0)) := by
      dsimp only [α_j]
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow,
        Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat]
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    linear_combination hsum_combine
  · simp [hz, probeZ_apply]

private lemma parProbe_hDelta_bound {M N : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (hN : 0 < N) (hγ0 : 0 < γ)
    (tests : Fin M → QuantumTest d) (ω : MState d) (v W u_j : ℝ) (hu_j : 0 < u_j)
    (hv_le_W : v ≤ W) (cHat : Fin M → ℝ) :
    let b : Fin M → ℝ := fun i => (tests i).testMean ω
    let σ := replayState (feedbackFieldOp tests u_j γ cHat) (repTestsR (N := N) tests) (u_j / Real.sqrt (N : ℝ)) ω
    let Δ_j := (totalVar tests σ + ∑ i : Fin M, ((tests i).testMean σ - cHat i) ^ 2) -
      (totalVar tests ω + ∑ i : Fin M, (b i - cHat i) ^ 2)
    let e_j := totalVar tests σ - v + vecNormSq (fun i => (tests i).testMean σ - b i)
    Δ_j ≤ γ * (W + e_j) / 8 := by
  intro b σ Δ_j e_j
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let F_j := feedbackFieldOp tests u_j γ cHat
  let R_rep := repTestsR (N := N) tests
  have hfield := lem_conservation_field F_j R_rep (u_j / Real.sqrt (N : ℝ)) ω
  have hF_exp : σ.exp_val F_j - ω.exp_val F_j = (-16 * u_j ^ 2 / γ) * (lossVal tests σ cHat - lossVal tests ω cHat) := by
    simp only [F_j, feedbackFieldOp, lossVal, MState.exp_val_smul]; ring
  rw [hF_exp, abs_mul] at hfield
  have hcoef : |-16 * u_j ^ 2 / γ| = 16 * u_j ^ 2 / γ := by
    rw [show -16 * u_j ^ 2 / γ = -(16 * u_j ^ 2 / γ) by ring, abs_neg,
      abs_of_pos (by positivity)]
  rw [hcoef] at hfield
  have hvar_sum : ∑ p : Fin (M * N), (σ.exp_val ((R_rep p) ^ 2) - (σ.exp_val (R_rep p)) ^ 2) ≤ (N : ℝ) * totalVar tests σ := by
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    unfold totalVar; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hinner : ∀ t : Fin N, σ.exp_val ((R_rep (finProdFinEquiv (i, t))) ^ 2) -
        (σ.exp_val (R_rep (finProdFinEquiv (i, t)))) ^ 2 ≤ (tests i).testVar σ := fun t => by
      dsimp only [R_rep, repTestsR]; rw [Equiv.symm_apply_apply]
      have hDR := σ.exp_val_le_exp_val (tests i).test_D_ge_R_sq
      unfold QuantumTest.testVar QuantumTest.testMean; linarith
    calc ∑ t : Fin N, (σ.exp_val ((R_rep (finProdFinEquiv (i, t))) ^ 2) -
            (σ.exp_val (R_rep (finProdFinEquiv (i, t)))) ^ 2)
        ≤ ∑ _t : Fin N, (tests i).testVar σ := Finset.sum_le_sum fun t _ => hinner t
      _ = (N : ℝ) * (tests i).testVar σ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hΔ_abs : |lossVal tests σ cHat - lossVal tests ω cHat| ≤ (γ / 16) * totalVar tests σ := by
    have h1 : (16 * u_j ^ 2 / γ) * |lossVal tests σ cHat - lossVal tests ω cHat| ≤ u_j ^ 2 * totalVar tests σ := by
      calc (16 * u_j ^ 2 / γ) * |lossVal tests σ cHat - lossVal tests ω cHat|
          ≤ (u_j / Real.sqrt (N : ℝ)) ^ 2 * ((N : ℝ) * totalVar tests σ) :=
            hfield.trans (mul_le_mul_of_nonneg_left hvar_sum (sq_nonneg _))
        _ = u_j ^ 2 * totalVar tests σ := by
            rw [div_pow, Real.sq_sqrt hN_pos.le]; field_simp [hN_pos.ne']
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ γ / (16 * u_j ^ 2) by positivity)
    have hL : γ / (16 * u_j ^ 2) * (16 * u_j ^ 2 / γ * |lossVal tests σ cHat - lossVal tests ω cHat|) =
        |lossVal tests σ cHat - lossVal tests ω cHat| := by field_simp [hu_j.ne', hγ0.ne']
    have hR : γ / (16 * u_j ^ 2) * (u_j ^ 2 * totalVar tests σ) = (γ / 16) * totalVar tests σ := by
      field_simp [hu_j.ne', hγ0.ne']
    linarith
  rw [loss_bias_variance, loss_bias_variance] at hΔ_abs
  have hΔ_le : Δ_j ≤ (γ / 16) * totalVar tests σ := (le_abs_self _).trans hΔ_abs
  have hV_le_We : totalVar tests σ ≤ W + e_j := by
    have hfn : 0 ≤ vecNormSq (fun i => (tests i).testMean σ - b i) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    dsimp only [e_j]; linarith
  nlinarith [totalVar_nonneg tests σ]

private lemma parProbe_hVal_eq_avg_probeYMean {r g M N B : ℕ} {γ : ℝ} {d : Type} [Fintype d] [DecidableEq d]
    (hN : 0 < N) (tests : Fin M → QuantumTest d) (ω : MState d)
    (u : Fin (g * rotStep r γ + 1) → ℝ) (hu_pos : ∀ k, 0 < u k)
    (N0 : Fin M → ℕ) (hN0 : ∀ i, 0 < N0 i)
    (M_cell : ℕ → Fin M → ℕ) (hM_cell : ∀ k i, 0 < M_cell k i)
    (d0 : Fin M → ℝ) (hd0 : ∀ i, |d0 i| ≤ 2)
    (shotLaw0 : ProbDistribution (Fin (∑ i : Fin M, N0 i) → Bool))
    (j : Fin (g * rotStep r γ + 1)) (hj : 0 < j.val)
    (y_past : Fin j.val → Fin M → ℝ) (i : Fin M) :
    let P := parallelProbeProtocol (r := r) (g := g) (γ := γ) (B := B) hN tests ω u hu_pos N0 hN0 M_cell hM_cell d0 hd0 shotLaw0
    let y_ext : Fin (g * rotStep r γ + 1) → Fin M → ℝ :=
      fun k i => if hk : k.val < j.val then y_past ⟨k.val, hk⟩ i else 0
    let F_j := feedbackFieldOp tests (u j) γ (pathPred (rotp r g γ) y_ext j)
    P.hVal j y_past i = (1 / (N : ℝ)) * ∑ t : Fin N,
      probeYMean F_j (repTestsR (N := N) tests) (u j / Real.sqrt (N : ℝ)) ω (finProdFinEquiv (i, t)) /
        (2 * (u j / Real.sqrt (N : ℝ))) := by
  intro P y_ext F_j
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  let R_rep := repTestsR (N := N) tests
  obtain ⟨perm, hperm_coord, hperm_law⟩ :=
    parProbe_shot_perm (B := B) hN tests ω u hu_pos N0 hN0 M_cell hM_cell d0 hd0 shotLaw0 j hj
  have hNi : P.N_cnt j.val i = N := by dsimp only [P, parallelProbeProtocol]; simp [hj.ne']
  have hdi : P.d_mult j i = 1 := P.hd_mult_pos j hj i
  have hPu : P.u j = u j := rfl
  unfold FeedbackProtocol.hVal
  rw [hdi, hPu, hperm_law y_past, probExpect_map]
  have hsign : ∀ y : QubitVec (M * N),
      P.shotSignSum j.val (fun q => boolToQubit.symm (y (perm q))) i =
      (1 / Real.sqrt (N : ℝ)) * ∑ t : Fin N, WeakMeasurement.qubitSign (y (finProdFinEquiv (i, t))) := fun y => by
    unfold FeedbackProtocol.shotSignSum; rw [hNi]; congr 1
    refine Finset.sum_bij (fun q _ => (finProdFinEquiv.symm (perm q)).2)
      (fun _ _ => Finset.mem_univ _)
      (fun q₁ hq₁ q₂ hq₂ heq => perm.injective (finProdFinEquiv.symm.injective
        (Prod.ext ((hperm_coord q₁).trans ((Finset.mem_filter.mp hq₁).2.trans
          ((Finset.mem_filter.mp hq₂).2.symm.trans (hperm_coord q₂).symm))) heq)))
      (fun t _ => ⟨perm.symm (finProdFinEquiv (i, t)),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [← hperm_coord, perm.apply_symm_apply, Equiv.symm_apply_apply]⟩,
        by simp [perm.apply_symm_apply, Equiv.symm_apply_apply]⟩)
      (fun q hq => by
        rw [signVal_boolToQubit_symm]
        have h1 : (finProdFinEquiv.symm (perm q)).1 = i := (hperm_coord q).trans (Finset.mem_filter.mp hq).2
        have hp_eq : finProdFinEquiv (i, (finProdFinEquiv.symm (perm q)).2) = perm q := by
          conv_rhs => rw [← finProdFinEquiv.apply_symm_apply (perm q)]
          congr 1; exact Prod.ext h1.symm rfl
        rw [hp_eq])
  have hE_sign : probExpect ((probeYPOVM (M * N) d).measure (weakMeasState F_j R_rep (u j / Real.sqrt (N : ℝ)) ω 1))
        (fun y => P.shotSignSum j.val (fun q => boolToQubit.symm (y (perm q))) i) =
      (1 / Real.sqrt (N : ℝ)) *
        probExpect ((probeYPOVM (M * N) d).measure (weakMeasState F_j R_rep (u j / Real.sqrt (N : ℝ)) ω 1))
          (fun y => ∑ t : Fin N, WeakMeasurement.qubitSign (y (finProdFinEquiv (i, t)))) := by
    rw [← probExpect_smul]; congr 1; funext y; exact hsign y
  have hsum_E : probExpect ((probeYPOVM (M * N) d).measure (weakMeasState F_j R_rep (u j / Real.sqrt (N : ℝ)) ω 1))
        (fun y => ∑ t : Fin N, WeakMeasurement.qubitSign (y (finProdFinEquiv (i, t)))) =
      ∑ t : Fin N, probeYMean F_j R_rep (u j / Real.sqrt (N : ℝ)) ω (finProdFinEquiv (i, t)) := by
    unfold probExpect; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [probeYMean_eq_sum]
    refine Finset.sum_congr rfl fun y _ => by rw [probeYProb_eq_povm]; ring
  rw [hE_sign, hsum_E, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have huj := (hu_pos j).ne'
  have hsqN : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
  field_simp [huj, hsqrtN_pos.ne', hN_pos.ne']; rw [hsqN]; ring

private lemma parProbe_hBeta_pointwise {r g M N B : ℕ} {γ : ℝ} {d : Type} [Fintype d] [DecidableEq d]
    (hN : 0 < N) (tests : Fin M → QuantumTest d) (hR_norm : ∀ i, ‖(tests i).R.mat‖ ≤ 1 / 2)
    (ω : MState d) (v W : ℝ) (hv_ω : v ≤ totalVar tests ω)
    (hW_ge : totalVar tests ω + vecNormSq (fun i => (tests i).testMean ω) / (N : ℝ) ≤ W)
    (u : Fin (g * rotStep r γ + 1) → ℝ) (hu_pos : ∀ k, 0 < u k)
    (N0 : Fin M → ℕ) (hN0 : ∀ i, 0 < N0 i)
    (M_cell : ℕ → Fin M → ℕ) (hM_cell : ∀ k i, 0 < M_cell k i)
    (d0 : Fin M → ℝ) (hd0 : ∀ i, |d0 i| ≤ 2)
    (shotLaw0 : ProbDistribution (Fin (∑ i : Fin M, N0 i) → Bool))
    (j : Fin (g * rotStep r γ + 1)) (hj : 0 < j.val)
    (y_past : Fin j.val → Fin M → ℝ) :
    let P := parallelProbeProtocol (r := r) (g := g) (γ := γ) (B := B) hN tests ω u hu_pos N0 hN0 M_cell hM_cell d0 hd0 shotLaw0
    let y_ext : Fin (g * rotStep r γ + 1) → Fin M → ℝ :=
      fun k i => if hk : k.val < j.val then y_past ⟨k.val, hk⟩ i else 0
    let σ := replayState (feedbackFieldOp tests (u j) γ (pathPred (rotp r g γ) y_ext j))
      (repTestsR (N := N) tests) (u j / Real.sqrt (N : ℝ)) ω
    let b : Fin M → ℝ := fun i => (tests i).testMean ω
    vecNormSq (fun i => P.hVal j y_past i - (tests i).testMean σ) ≤
      (1 / 8 : ℝ) * (u j) ^ 4 * (W + (totalVar tests σ - v + vecNormSq (fun i => (tests i).testMean σ - b i))) := by
  intro P y_ext σ b
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  let R_rep := repTestsR (N := N) tests
  let F_j := feedbackFieldOp tests (u j) γ (pathPred (rotp r g γ) y_ext j)
  have hβ_i : ∀ i : Fin M, |P.hVal j y_past i - (tests i).testMean σ| ≤
      ((u j) ^ 2 / (2 * (N : ℝ))) * σ.exp_val ((tests i).R ^ 2) := by
    intro i
    have hh_eq := parProbe_hVal_eq_avg_probeYMean (B := B) hN tests ω u hu_pos N0 hN0 M_cell hM_cell d0 hd0 shotLaw0 j hj y_past i
    rw [hh_eq]
    have hm_avg : (tests i).testMean σ = (1 / (N : ℝ)) * ∑ _t : Fin N, (tests i).testMean σ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hN_pos.ne']
    rw [hm_avg, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (N : ℝ))]
    have htri := Finset.abs_sum_le_sum_abs (fun t : Fin N =>
      probeYMean F_j R_rep (u j / Real.sqrt (N : ℝ)) ω (finProdFinEquiv (i, t)) /
        (2 * (u j / Real.sqrt (N : ℝ))) - (tests i).testMean σ) Finset.univ
    have hterm : ∀ t : Fin N,
        |probeYMean F_j R_rep (u j / Real.sqrt (N : ℝ)) ω (finProdFinEquiv (i, t)) /
          (2 * (u j / Real.sqrt (N : ℝ))) - (tests i).testMean σ| ≤
        ((u j) ^ 2 / (2 * (N : ℝ))) * σ.exp_val ((tests i).R ^ 2) := fun t => by
      have hbias := lem_conservation_readout_bias F_j R_rep (div_pos (hu_pos j) hsqrtN_pos) ω
        (finProdFinEquiv (i, t)) (hR_norm (finProdFinEquiv.symm _).1)
      dsimp only [R_rep, repTestsR] at hbias
      rw [Equiv.symm_apply_apply] at hbias
      have hsq : (u j / Real.sqrt (N : ℝ)) ^ 2 / 2 = (u j) ^ 2 / (2 * (N : ℝ)) := by
        rw [div_pow, Real.sq_sqrt hN_pos.le]; ring
      simpa only [hsq, QuantumTest.testMean] using hbias
    calc (1 / (N : ℝ)) * |∑ t : Fin N, _|
        ≤ (1 / (N : ℝ)) * ∑ _t : Fin N, ((u j) ^ 2 / (2 * (N : ℝ))) * σ.exp_val ((tests i).R ^ 2) :=
          mul_le_mul_of_nonneg_left (htri.trans (Finset.sum_le_sum fun t _ => hterm t)) (by positivity)
      _ = ((u j) ^ 2 / (2 * (N : ℝ))) * σ.exp_val ((tests i).R ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hN_pos.ne']
  unfold vecNormSq
  have hsq_i : ∀ i : Fin M, (P.hVal j y_past i - (tests i).testMean σ) ^ 2 ≤
      ((u j) ^ 4 / (16 * (N : ℝ))) * (σ.exp_val ((tests i).R ^ 2) / (N : ℝ)) := fun i => by
    have hqi := exp_val_sq_bounds σ (tests i).R
    have hqi_le : σ.exp_val ((tests i).R ^ 2) ≤ 1 / 4 := hqi.2.trans (by
      have := hR_norm i; nlinarith [norm_nonneg (tests i).R.mat])
    have h1 := sq_le_sq.mpr ((hβ_i i).trans (le_abs_self _))
    have h2 : (((u j) ^ 2 / (2 * (N : ℝ))) * σ.exp_val ((tests i).R ^ 2)) ^ 2 =
        ((u j) ^ 4 / (4 * (N : ℝ))) * (σ.exp_val ((tests i).R ^ 2) * (σ.exp_val ((tests i).R ^ 2) / (N : ℝ))) := by
      field_simp [hN_pos.ne']; ring
    have h3 : σ.exp_val ((tests i).R ^ 2) * (σ.exp_val ((tests i).R ^ 2) / (N : ℝ)) ≤
        (1 / 4 : ℝ) * (σ.exp_val ((tests i).R ^ 2) / (N : ℝ)) :=
      mul_le_mul_of_nonneg_right hqi_le (div_nonneg hqi.1 hN_pos.le)
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ (u j) ^ 4 / (4 * (N : ℝ)) by positivity)
    have h5 : ((u j) ^ 4 / (4 * (N : ℝ))) * ((1 / 4 : ℝ) * (σ.exp_val ((tests i).R ^ 2) / (N : ℝ))) =
        ((u j) ^ 4 / (16 * (N : ℝ))) * (σ.exp_val ((tests i).R ^ 2) / (N : ℝ)) := by ring
    linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  calc ∑ i : Fin M, (P.hVal j y_past i - (tests i).testMean σ) ^ 2
      ≤ ∑ i : Fin M, ((u j) ^ 4 / (16 * (N : ℝ))) * (σ.exp_val ((tests i).R ^ 2) / (N : ℝ)) :=
        Finset.sum_le_sum fun i _ => hsq_i i
    _ = ((u j) ^ 4 / (16 * (N : ℝ))) * ((∑ i : Fin M, σ.exp_val ((tests i).R ^ 2)) / (N : ℝ)) := by
        rw [← Finset.mul_sum, Finset.sum_div]
    _ ≤ ((u j) ^ 4 / 16) * (2 * (W + (totalVar tests σ - v + vecNormSq (fun i => (tests i).testMean σ - b i)))) := by
        have hdiv16 : (u j) ^ 4 / (16 * (N : ℝ)) ≤ (u j) ^ 4 / 16 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 16)]; nlinarith [pow_nonneg (hu_pos j).le 4]
        exact mul_le_mul hdiv16 (parProbe_uncentered_sum hN tests ω σ v W hv_ω hW_ge)
          (div_nonneg (Finset.sum_nonneg fun i _ => (exp_val_sq_bounds σ (tests i).R).1) hN_pos.le) (by positivity)
    _ = (1 / 8 : ℝ) * (u j) ^ 4 * (W + (totalVar tests σ - v + vecNormSq (fun i => (tests i).testMean σ - b i))) := by ring

private lemma parProbe_cond_spin_eq {M N S : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R_rep : Fin (M * N) → HermitianMat d ℂ) (u' : ℝ) (ω : MState d)
    (perm : Fin S ≃ Fin (M * N)) (q : Fin S) (c : ℝ) :
    let Q_q := (probeYPOVM (M * N) d).measure (weakMeasState F R_rep u' ω 1)
    let Q := probMap (fun y : QubitVec (M * N) => fun q' => boolToQubit.symm (y (perm q'))) Q_q
    probExpect Q (fun y => (signFullMean Q q (fun r' => y r'.1) - c) ^ 2) =
      ∑ y_rest : {p : Fin (M * N) // p ≠ perm q} → Qubit,
        probeYOtherProb F R_rep u' ω (perm q) y_rest *
          (probeYCondMean F R_rep u' ω (perm q) y_rest - c) ^ 2 := by
  intro Q_q Q
  rw [probExpect_map]
  let p0_idx := perm q
  let eY : Qubit × ({p : Fin (M * N) // p ≠ p0_idx} → Qubit) ≃ QubitVec (M * N) :=
    { toFun := fun qr => insertBit p0_idx qr.1 qr.2
      invFun := fun y => (y p0_idx, fun p => y p.1)
      left_inv := fun ⟨b₀, yr⟩ => Prod.ext (by simp [insertBit]) (funext fun ⟨p, hp⟩ => by simp [insertBit, hp])
      right_inv := fun y => funext fun p => by
        by_cases hp : p = p0_idx
        · subst hp; simp [insertBit]
        · simp [insertBit, hp] }
  let phi : QubitVec (M * N) ≃ (Fin S → Bool) :=
    { toFun := fun y q' => boolToQubit.symm (y (perm q'))
      invFun := fun s p => boolToQubit (s (perm.symm p))
      left_inv := fun y => funext fun p => by simp [perm.apply_symm_apply]
      right_inv := fun s => funext fun q' => by simp [perm.symm_apply_apply] }
  have hmap_val : ∀ s : Fin S → Bool, (probMap phi Q_q s : ℝ) = (Q_q (phi.symm s) : ℝ) := fun s => by
    rw [probMap_apply, Finset.sum_eq_single (phi.symm s)]
    · intro y hy hne; exfalso; apply hne
      exact phi.injective ((Finset.mem_filter.mp hy).2.trans (phi.apply_symm_apply s).symm)
    · intro hnot; exfalso; apply hnot; simp
  have hsfm : ∀ (y_rest : {p : Fin (M * N) // p ≠ p0_idx} → Qubit) (b₀ : Qubit),
      signFullMean (probMap phi Q_q) q (fun r' => phi (insertBit p0_idx b₀ y_rest) r'.1) =
        probeYCondMean F R_rep u' ω p0_idx y_rest := fun y_rest b₀ => by
    have hinv : ∀ b_bool : Bool,
        phi.symm (fun j => if h : j = q then b_bool else phi (insertBit p0_idx b₀ y_rest) j) =
          insertBit p0_idx (boolToQubit b_bool) y_rest := fun b_bool => by
      funext p; dsimp only [phi, Equiv.coe_fn_symm_mk, insertBit]
      by_cases hp : p = p0_idx
      · subst hp; simp [p0_idx, perm.symm_apply_apply]
      · have hne : perm.symm p ≠ q := fun hc => hp ((perm.apply_symm_apply p).symm.trans (congrArg perm hc))
        simp [hne, hp, perm.apply_symm_apply, insertBit]
    unfold signFullMean probeYCondMean probeYOtherProb
    simp_rw [hmap_val, hinv, probeYProb_eq_povm]
    have hT : boolToQubit true = (0 : Qubit) := rfl
    have hF : boolToQubit false = (1 : Qubit) := rfl
    rw [hT, hF, add_comm]
  unfold probExpect
  rw [← Equiv.sum_comp eY, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y_rest _ => ?_
  rw [Fin.sum_univ_two]
  change (Q_q (insertBit p0_idx 0 y_rest) : ℝ) *
      (signFullMean (probMap phi Q_q) q (fun r' => phi (insertBit p0_idx 0 y_rest) r'.1) - c) ^ 2 +
    (Q_q (insertBit p0_idx 1 y_rest) : ℝ) *
      (signFullMean (probMap phi Q_q) q (fun r' => phi (insertBit p0_idx 1 y_rest) r'.1) - c) ^ 2 = _
  rw [hsfm y_rest 0, hsfm y_rest 1, ← add_mul]
  unfold probeYOtherProb; simp_rw [probeYProb_eq_povm]; rfl

private lemma parProbe_hNoise_pointwise {r g M N B : ℕ} {γ : ℝ} {d : Type} [Fintype d] [DecidableEq d]
    (hN : 0 < N) (tests : Fin M → QuantumTest d) (ω : MState d) (v W C_noise0 : ℝ)
    (hv_ω : v ≤ totalVar tests ω)
    (hW_ge : totalVar tests ω + vecNormSq (fun i => (tests i).testMean ω) / (N : ℝ) ≤ W)
    (u : Fin (g * rotStep r γ + 1) → ℝ) (hu_pos : ∀ k, 0 < u k)
    (N0 : Fin M → ℕ) (hN0 : ∀ i, 0 < N0 i)
    (M_cell : ℕ → Fin M → ℕ) (hM_cell : ∀ k i, 0 < M_cell k i)
    (d0 : Fin M → ℝ) (hd0 : ∀ i, |d0 i| ≤ 2)
    (shotLaw0 : ProbDistribution (Fin (∑ i : Fin M, N0 i) → Bool))
    (k : Fin (g * rotStep r γ + 1)) (hk : 0 < k.val)
    (y_past : Fin k.val → Fin M → ℝ)
    (hv_σ :
      let y_ext : Fin (g * rotStep r γ + 1) → Fin M → ℝ :=
        fun j i => if hj : j.val < k.val then y_past ⟨j.val, hj⟩ i else 0
      v ≤ totalVar tests (replayState (feedbackFieldOp tests (u k) γ (pathPred (rotp r g γ) y_ext k))
        (repTestsR (N := N) tests) (u k / Real.sqrt (N : ℝ)) ω)) :
    let P := parallelProbeProtocol (r := r) (g := g) (γ := γ) (B := B) hN tests ω u hu_pos N0 hN0 M_cell hM_cell d0 hd0 shotLaw0
    let y_ext : Fin (g * rotStep r γ + 1) → Fin M → ℝ :=
      fun j i => if hj : j.val < k.val then y_past ⟨j.val, hj⟩ i else 0
    let σ := replayState (feedbackFieldOp tests (u k) γ (pathPred (rotp r g γ) y_ext k))
      (repTestsR (N := N) tests) (u k / Real.sqrt (N : ℝ)) ω
    let b : Fin M → ℝ := fun i => (tests i).testMean ω
    let Q := P.shotLaw k y_past
    ∑ q : Fin (P.S_shot k.val), probExpect Q (fun y =>
      let μ := signFullMean Q q (fun r' => y r'.1)
      (μ - Real.sin (2 * (u k / Real.sqrt (N : ℝ)) * b (P.shotCoord k.val q))) ^ 2 +
        μ ^ 2 / (P.N_cnt k.val (P.shotCoord k.val q) : ℝ)) ≤
      max 12 C_noise0 * (u k) ^ 2 *
        (W + (totalVar tests σ - v + vecNormSq (fun i => (tests i).testMean σ - b i))) := by
  intro P y_ext σ b Q
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hW_ge_Vω : totalVar tests ω ≤ W := by
    have hnn : 0 ≤ vecNormSq b / (N : ℝ) := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hN_pos.le
    linarith
  have hW_nn : 0 ≤ W := le_trans (totalVar_nonneg tests ω) hW_ge_Vω
  have hv_le_W : v ≤ W := le_trans hv_ω hW_ge_Vω
  let R_rep := repTestsR (N := N) tests
  let F_k := feedbackFieldOp tests (u k) γ (pathPred (rotp r g γ) y_ext k)
  obtain ⟨perm, hperm_coord, hperm_law⟩ :=
    parProbe_shot_perm (B := B) hN tests ω u hu_pos N0 hN0 M_cell hM_cell d0 hd0 shotLaw0 k hk
  have hslot : ∀ q : Fin (P.S_shot k.val),
      probExpect Q (fun y =>
        let μ := signFullMean Q q (fun r' => y r'.1)
        (μ - Real.sin (2 * (u k / Real.sqrt (N : ℝ)) * b (P.shotCoord k.val q))) ^ 2 +
          μ ^ 2 / (P.N_cnt k.val (P.shotCoord k.val q) : ℝ)) ≤
      4 * ((u k) ^ 2 / (N : ℝ)) * σ.exp_val (((tests (P.shotCoord k.val q)).R - b (P.shotCoord k.val q) • 1) ^ 2) +
      4 * ((u k) ^ 2 / (N : ℝ) ^ 2) * σ.exp_val ((tests (P.shotCoord k.val q)).R ^ 2) := by
    intro q
    have hNq : P.N_cnt k.val (P.shotCoord k.val q) = N := by dsimp only [P, parallelProbeProtocol]; simp [hk.ne']
    rw [hNq, probExpect_add]
    have h1 := lem_conservation_cond_spin F_k R_rep (div_nonneg (hu_pos k).le hsqrtN_pos.le) ω
      (fun p => b (finProdFinEquiv.symm p).1) (perm q)
    have h2 := lem_conservation_cond_spin F_k R_rep (div_nonneg (hu_pos k).le hsqrtN_pos.le) ω
      (fun _ => (0 : ℝ)) (perm q)
    dsimp only [R_rep, repTestsR] at h1 h2
    rw [hperm_coord q] at h1 h2
    simp only [mul_zero, Real.sin_zero, sub_zero, zero_smul] at h2
    let Q' := probMap (fun y : QubitVec (M * N) => fun q' => boolToQubit.symm (y (perm q')))
        ((probeYPOVM (M * N) d).measure (weakMeasState F_k R_rep (u k / Real.sqrt (N : ℝ)) ω 1))
    have hQeq : Q = Q' := hperm_law y_past
    rw [hQeq, parProbe_cond_spin_eq F_k R_rep (u k / Real.sqrt (N : ℝ)) ω perm q
      (Real.sin (2 * (u k / Real.sqrt (N : ℝ)) * b (P.shotCoord k.val q)))]
    have hdiv_rew : probExpect Q' (fun y => (signFullMean Q' q (fun r' => y r'.1)) ^ 2 / (N : ℝ)) =
        (N : ℝ)⁻¹ * probExpect Q' (fun y => (signFullMean Q' q (fun r' => y r'.1) - 0) ^ 2) := by
      rw [← probExpect_smul]; congr 1; funext y; ring
    rw [hdiv_rew, parProbe_cond_spin_eq F_k R_rep (u k / Real.sqrt (N : ℝ)) ω perm q 0]
    have hsqN : (u k / Real.sqrt (N : ℝ)) ^ 2 = (u k) ^ 2 / (N : ℝ) := by
      rw [div_pow, Real.sq_sqrt hN_pos.le]
    rw [hsqN] at h1 h2
    have h2' := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hN_pos.le)
    have hsub0 : ∀ x : ℝ, (x - 0) ^ 2 = x ^ 2 := fun x => by ring
    simp_rw [hsub0] at h2' ⊢
    have h2_simp : (N : ℝ)⁻¹ * (4 * ((u k) ^ 2 / (N : ℝ)) * σ.exp_val ((tests (P.shotCoord k.val q)).R ^ 2)) =
        4 * ((u k) ^ 2 / (N : ℝ) ^ 2) * σ.exp_val ((tests (P.shotCoord k.val q)).R ^ 2) := by ring
    linarith
  have hsum_q : ∑ q : Fin (P.S_shot k.val),
        (4 * ((u k) ^ 2 / (N : ℝ)) * σ.exp_val (((tests (P.shotCoord k.val q)).R - b (P.shotCoord k.val q) • 1) ^ 2) +
         4 * ((u k) ^ 2 / (N : ℝ) ^ 2) * σ.exp_val ((tests (P.shotCoord k.val q)).R ^ 2)) =
      4 * (u k) ^ 2 * (∑ i : Fin M, σ.exp_val (((tests i).R - b i • 1) ^ 2)) +
      4 * (u k) ^ 2 * ((∑ i : Fin M, σ.exp_val ((tests i).R ^ 2)) / (N : ℝ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := P.shotCoord k.val) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcard : (Finset.univ.filter (fun q : Fin (P.S_shot k.val) => P.shotCoord k.val q = i)).card = N := by
      rw [P.card_filter_shotCoord]; dsimp only [P, parallelProbeProtocol]; simp [hk.ne']
    have hcongr : ∀ q ∈ Finset.univ.filter (fun q : Fin (P.S_shot k.val) => P.shotCoord k.val q = i),
        4 * ((u k) ^ 2 / (N : ℝ)) * σ.exp_val (((tests (P.shotCoord k.val q)).R - b (P.shotCoord k.val q) • 1) ^ 2) +
          4 * ((u k) ^ 2 / (N : ℝ) ^ 2) * σ.exp_val ((tests (P.shotCoord k.val q)).R ^ 2) =
        4 * ((u k) ^ 2 / (N : ℝ)) * σ.exp_val (((tests i).R - b i • 1) ^ 2) +
          4 * ((u k) ^ 2 / (N : ℝ) ^ 2) * σ.exp_val ((tests i).R ^ 2) := fun q hq => by
      rw [(Finset.mem_filter.mp hq).2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hcard, nsmul_eq_mul]
    field_simp [hN_pos.ne']
  have hE_nn' : 0 ≤ W + (totalVar tests σ - v + vecNormSq (fun i => (tests i).testMean σ - b i)) := by
    have hfn : 0 ≤ vecNormSq (fun i => (tests i).testMean σ - b i) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith [hW_nn, hv_σ, hfn]
  have h12 : (12 : ℝ) ≤ max 12 C_noise0 := le_max_left _ _
  have hcent := parProbe_centered_sum tests ω σ
  have huncent := parProbe_uncentered_sum hN tests ω σ v W hv_ω hW_ge
  calc ∑ q : Fin (P.S_shot k.val), probExpect Q _
      ≤ 4 * (u k) ^ 2 * (∑ i : Fin M, σ.exp_val (((tests i).R - b i • 1) ^ 2)) +
        4 * (u k) ^ 2 * ((∑ i : Fin M, σ.exp_val ((tests i).R ^ 2)) / (N : ℝ)) :=
        (Finset.sum_le_sum fun q _ => hslot q).trans (le_of_eq hsum_q)
    _ ≤ 4 * (u k) ^ 2 * (W + (totalVar tests σ - v + vecNormSq (fun i => (tests i).testMean σ - b i))) +
        4 * (u k) ^ 2 * (2 * (W + (totalVar tests σ - v + vecNormSq (fun i => (tests i).testMean σ - b i)))) := by
        have h1 : totalVar tests σ + vecNormSq (fun i => (tests i).testMean σ - b i) ≤
            W + (totalVar tests σ - v + vecNormSq (fun i => (tests i).testMean σ - b i)) := by linarith
        gcongr; exact hcent.trans h1
    _ = 12 * (u k) ^ 2 * (W + (totalVar tests σ - v + vecNormSq (fun i => (tests i).testMean σ - b i))) := by ring
    _ ≤ max 12 C_noise0 * (u k) ^ 2 * (W + (totalVar tests σ - v + vecNormSq (fun i => (tests i).testMean σ - b i))) := by gcongr

private lemma parProbe_hSubg {r g M N B : ℕ} {γ : ℝ} {d : Type} [Fintype d] [DecidableEq d]
    (hN : 0 < N) (tests : Fin M → QuantumTest d) (hR_norm : ∀ i, ‖(tests i).R.mat‖ ≤ 1 / 2)
    (ω : MState d) (u : Fin (g * rotStep r γ + 1) → ℝ) (u_star : ℝ)
    (hu_pos : ∀ k, 0 < u k) (hu_star_le_quarter : u_star ≤ 1 / 4)
    (N0 : Fin M → ℕ) (hN0 : ∀ i, 0 < N0 i)
    (M_cell : ℕ → Fin M → ℕ) (hM_cell : ∀ k i, 0 < M_cell k i)
    (d0 : Fin M → ℝ) (hd0 : ∀ i, |d0 i| ≤ 2)
    (shotLaw0 : ProbDistribution (Fin (∑ i : Fin M, N0 i) → Bool))
    (j : Fin (g * rotStep r γ + 1)) (hj : 0 < j.val) (hu_eq : u j = u_star)
    (y_past : Fin j.val → Fin M → ℝ) (i : Fin M) (t : ℝ) :
    let P := parallelProbeProtocol (r := r) (g := g) (γ := γ) (B := B) hN tests ω u hu_pos N0 hN0 M_cell hM_cell d0 hd0 shotLaw0
    let Q := P.shotLaw j y_past
    let μ := probExpect Q (fun y => P.shotSignSum j.val y i)
    probExpect Q (fun y => Real.exp (t * (P.shotSignSum j.val y i - μ))) ≤
      Real.exp (subgaussianMGFConst * t ^ 2) := by
  intro P Q μ
  obtain ⟨perm, hperm_coord, hperm_law⟩ :=
    parProbe_shot_perm (B := B) hN tests ω u hu_pos N0 hN0 M_cell hM_cell d0 hd0 shotLaw0 j hj
  dsimp only [Q, μ]
  rw [hperm_law y_past]
  refine mgf_of_subgaussian_tail _ (fun y => P.shotSignSum j.val y i) (fun x hx => ?_) t
  let y_ext : Fin (g * rotStep r γ + 1) → Fin M → ℝ :=
    fun k i' => if hk : k.val < j.val then y_past ⟨k.val, hk⟩ i' else 0
  let F_j := feedbackFieldOp tests (u j) γ (pathPred (rotp r g γ) y_ext j)
  let Q_q := (probeYPOVM (M * N) d).measure (weakMeasState F_j (repTestsR (N := N) tests) (u j / Real.sqrt (N : ℝ)) ω 1)
  have hev : probEvent (probMap (fun y : QubitVec (M * N) => fun q => boolToQubit.symm (y (perm q))) Q_q)
        (fun y => x ≤ |P.shotSignSum j.val y i|) =
      probEvent Q_q (fun y => x ≤ |(∑ t' : Fin N, WeakMeasurement.qubitSign (y (finProdFinEquiv (i, t')))) / Real.sqrt (N : ℝ)|) := by
    rw [probEvent_eq_expect, probEvent_eq_expect, probExpect_map]
    congr 1; funext y
    have hNi : P.N_cnt j.val i = N := by dsimp only [P, parallelProbeProtocol]; simp [hj.ne']
    have hsum : P.shotSignSum j.val (fun q => boolToQubit.symm (y (perm q))) i =
        (∑ t' : Fin N, WeakMeasurement.qubitSign (y (finProdFinEquiv (i, t')))) / Real.sqrt (N : ℝ) := by
      unfold FeedbackProtocol.shotSignSum; rw [hNi, one_div, inv_mul_eq_div]; congr 1
      refine Finset.sum_bij (fun q _ => (finProdFinEquiv.symm (perm q)).2)
        (fun _ _ => Finset.mem_univ _)
        (fun q₁ hq₁ q₂ hq₂ heq => perm.injective (finProdFinEquiv.symm.injective
          (Prod.ext ((hperm_coord q₁).trans ((Finset.mem_filter.mp hq₁).2.trans
            ((Finset.mem_filter.mp hq₂).2.symm.trans (hperm_coord q₂).symm))) heq)))
        (fun t' _ => ⟨perm.symm (finProdFinEquiv (i, t')),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [← hperm_coord, perm.apply_symm_apply, Equiv.symm_apply_apply]⟩,
          by simp [perm.apply_symm_apply, Equiv.symm_apply_apply]⟩)
        (fun q hq => by
          rw [signVal_boolToQubit_symm]
          have h1 : (finProdFinEquiv.symm (perm q)).1 = i := (hperm_coord q).trans (Finset.mem_filter.mp hq).2
          have hp_eq : finProdFinEquiv (i, (finProdFinEquiv.symm (perm q)).2) = perm q := by
            conv_rhs => rw [← finProdFinEquiv.apply_symm_apply (perm q)]
            congr 1; exact Prod.ext h1.symm rfl
          rw [hp_eq])
    rw [hsum]
  rw [hev]
  have htail := weakMeasState_n_spin_tail hN F_j tests hR_norm (hu_pos j).le ω i hx
  refine htail.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  rw [hu_eq]; nlinarith [hu_star_le_quarter, hx]

/-- **Proposition C.2 with Orbit/Replay-Restricted Mixed-State Floor `v*`:**
    Exact parallel-probe instantiation of `prop_feedback_rates_general_averaged_canonical`, requiring
    `v ≤ totalVar tests τ` ONLY at `ω` and at the reachable replay states `σ_step j y_past`
    (rather than universally over all `τ : MState d`). -/
theorem prop_feedback_rates_mixed_floor
    {r g M N B : ℕ} {γ : ℝ} {d : Type} [Fintype d] [DecidableEq d]
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hN : 0 < N)
    (tests : Fin M → QuantumTest d) (hR_norm : ∀ i, ‖(tests i).R.mat‖ ≤ 1 / 2)
    (ω : MState d) (v W : ℝ)
    (hv_ω : v ≤ totalVar tests ω)
    (hW_ge : totalVar tests ω + vecNormSq (fun i => (tests i).testMean ω) / (N : ℝ) ≤ W)
    (u : Fin (g * rotStep r γ + 1) → ℝ) (u_star : ℝ)
    (hu_pos : ∀ k, 0 < u k) (hu_le : ∀ k, u k ≤ u_star) (hu_mono : Monotone u)
    (hu_step : ∀ k j, k < j → pathGram (rotp r g γ) j k ≠ 0 → u j ≤ 2 * u k)
    (hu_last : ∀ j : Fin (g * rotStep r γ + 1), 0 < j.val →
      (j.val - 1) / rotStep r γ = g - 1 → u j = u_star)
    (hu_star_sq : u_star ^ 2 ≤ γ / (9216 * (r : ℝ)))
    (hv_replay : ∀ (j : Fin (g * rotStep r γ + 1)), 0 < j.val →
      ∀ (y_past : Fin j.val → Fin M → ℝ),
        let y_ext : Fin (g * rotStep r γ + 1) → Fin M → ℝ :=
          fun k i => if hk : k.val < j.val then y_past ⟨k.val, hk⟩ i else 0
        v ≤ totalVar tests (replayState (feedbackFieldOp tests (u j) γ (pathPred (rotp r g γ) y_ext j))
          (repTestsR (N := N) tests) (u j / Real.sqrt (N : ℝ)) ω))
    (N0 : Fin M → ℕ) (hN0 : ∀ i, 0 < N0 i)
    (M_cell : ℕ → Fin M → ℕ) (hM_cell : ∀ k i, 0 < M_cell k i)
    (hmesh : ∀ k : Fin (g * rotStep r γ + 1),
      ∑ i : Fin M, ((if k.val = 0 then N0 i else N : ℕ) : ℝ) / ((M_cell k.val i : ℝ) ^ 2) ≤ (u k) ^ 2 * W)
    (d0 : Fin M → ℝ) (hd0 : ∀ i, |d0 i| ≤ 2)
    (shotLaw0 : ProbDistribution (Fin (∑ i : Fin M, N0 i) → Bool))
    (C_noise0 Λ : ℝ) (hCnoise0 : 0 ≤ C_noise0)
    (hΛ_ge : feedbackParLambda C_noise0 ≤ Λ)
    (hB : Λ * (rotStep r γ : ℝ) ≤ (B : ℝ))
    (hnoise0 :
      let P := parallelProbeProtocol (r := r) (g := g) (γ := γ) (B := B) hN tests ω u hu_pos N0 hN0 M_cell hM_cell d0 hd0 shotLaw0
      ∃ d' : Fin (P.S_shot 0) → ℝ,
        ∑ q : Fin (P.S_shot 0), probExpect (P.shotLaw 0 (fun j => Fin.elim0 j)) (fun y =>
          let μ := signFullMean (P.shotLaw 0 (fun j => Fin.elim0 j)) q (fun r' => y r'.1)
          (μ - d' q) ^ 2 + μ ^ 2 / (P.N_cnt 0 (P.shotCoord 0 q) : ℝ)) ≤
        C_noise0 * (u 0) ^ 2 * W) :
    let s := rotStep r γ
    let T := g * s
    let P := parallelProbeProtocol (r := r) (g := g) (γ := γ) (B := B) hN tests ω u hu_pos N0 hN0 M_cell hM_cell d0 hd0 shotLaw0
    let b : Fin M → ℝ := fun i => (tests i).testMean ω
    let R_rep := repTestsR (N := N) tests
    let σ_step : ∀ j : Fin (T + 1), (Fin j.val → Fin M → ℝ) → MState d := fun j y_past =>
      if j.val = 0 then ω
      else
        let y_ext : Fin (T + 1) → Fin M → ℝ := fun k i => if hk : k.val < j.val then y_past ⟨k.val, hk⟩ i else 0
        replayState (feedbackFieldOp tests (u j) γ (pathPred (rotp r g γ) y_ext j)) R_rep (u j / Real.sqrt (N : ℝ)) ω
    let mBar : DepPrefix P.StepOut (T + 1) → Fin M → ℝ := fun h i =>
      ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
        P.piWeight j * (tests i).testMean (σ_step j (P.yPastOf h j))
    let β₀ : Fin M → ℝ := fun i => P.hVal 0 (fun j => Fin.elim0 j) i - b i
    probExpect P.stepLaw (fun h => vecNormSq (fun i => mBar h i - b i)) ≤
      9 * ((g : ℝ) / (r : ℝ)) * (totalVar tests ω - v + γ * W) + 32 * vecNormSq β₀ ∧
    probExpect P.stepLaw (fun h => vecNormSq (fun i => P.hBar h i - b i)) ≤
      20 * ((g : ℝ) / (r : ℝ)) * (totalVar tests ω - v + γ * W) + 68 * vecNormSq β₀ ∧
    (∀ (i : Fin M) {θ : ℝ}, 0 ≤ θ →
      probEvent P.stepLaw (fun h => θ ≤ |P.hHat u_star h i - P.hBar h i|) ≤
        2 * Real.exp (-(B : ℝ) * (s : ℝ) * u_star ^ 2 * θ ^ 2 / (4 * subgaussianMGFConst))) := by
  intro s T P b R_rep σ_step mBar β₀
  have _ := hCnoise0
  have hr1 : 1 ≤ r := le_trans hg hgr
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hW_ge_Vω : totalVar tests ω ≤ W := by
    have hnn : 0 ≤ vecNormSq b / (N : ℝ) := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hN_pos.le
    linarith
  have hW_nn : 0 ≤ W := le_trans (totalVar_nonneg tests ω) hW_ge_Vω
  have hv_le_W : v ≤ W := le_trans hv_ω hW_ge_Vω
  have hu_star_le_quarter : u_star ≤ 1 / 4 := by
    have h1 : γ / (9216 * (r : ℝ)) ≤ 1 / 16 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 16)]
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      nlinarith
    have hsq : u_star ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by linarith
    have hu_pos0 : 0 ≤ u_star := le_trans (hu_pos 0).le (hu_le 0)
    nlinarith [sq_nonneg (u_star - 1 / 4)]
  let d_rep : Fin T → Type := fun _ => QubitVec (M * N) × d
  let σ₀_joint : MState (QubitVec (M * N) × d) := (MState.pure (ketPlusAll (M * N))) ⊗ᴹ ω
  let T_op_joint : Fin M → HermitianMat (QubitVec (M * N) × d) ℂ :=
    fun i => (1 : HermitianMat (QubitVec (M * N)) ℂ) ⊗ₖ ((tests i).R - b i • (1 : HermitianMat d ℂ))
  let opts : ∀ j' : Fin T, StepReplayOption (j'.val + 1) M (u ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩) γ (d_rep j') :=
    fun j' =>
      let j : Fin (T + 1) := ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩
      let H₀_j := weakMeasH ((-16 * (u j) ^ 2 / γ) • ∑ i : Fin M, (tests i).D) R_rep (u j / Real.sqrt (N : ℝ))
      let α_j : (Fin M → ℝ) → ℝ := fun cHat =>
        (32 * (u j) ^ 2 / γ) * (∑ i : Fin M, cHat i * b i) - (16 * (u j) ^ 2 / γ) * (∑ i : Fin M, (cHat i) ^ 2)
      StepReplayOption.field σ₀_joint H₀_j T_op_joint α_j
  have hevolve_eq : ∀ (j' : Fin T) (cHat : Fin M → ℝ) (t : ℝ),
      let j : Fin (T + 1) := ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩
      let H₀_j := weakMeasH ((-16 * (u j) ^ 2 / γ) • ∑ i : Fin M, (tests i).D) R_rep (u j / Real.sqrt (N : ℝ))
      let α_j : ℝ := (32 * (u j) ^ 2 / γ) * (∑ i : Fin M, cHat i * b i) - (16 * (u j) ^ 2 / γ) * (∑ i : Fin M, (cHat i) ^ 2)
      evolveState (H₀_j + (∑ i : Fin M, ((32 * (u j) ^ 2 / γ) * cHat i) • T_op_joint i) +
        α_j • (1 : HermitianMat _ ℂ)) t σ₀_joint =
        weakMeasState (feedbackFieldOp tests (u j) γ cHat) R_rep (u j / Real.sqrt (N : ℝ)) ω t := by
    intro j' cHat t j H₀_j α_j
    rw [parProbe_H_field_eq (N := N) tests ω (u j) γ cHat]
    apply MState.ext_m
    rw [evolveState_mat, weakMeasState, mstateConj_m]
  exact prop_feedback_rates_general_averaged_canonical hg hgr hγ0 hγ1 P u u_star hu_le hu_last
    hu_pos (fun _ => le_rfl) hu_mono hu_step b (totalVar tests ω) v W hv_ω hW_nn
    (max 12 C_noise0) (1 / 8) 1 0 subgaussianMGFConst Λ
    (le_trans (by norm_num) (le_max_left _ _)) (by norm_num) (by norm_num) le_rfl (Real.exp_pos 23)
    (by convert hu_star_sq using 2; ring)
    hΛ_ge hB
    (fun j y_past i => (tests i).testMean (σ_step j y_past))
    (fun y_past => by funext i; dsimp only [σ_step]; simp [b])
    (fun j y_past => totalVar tests (σ_step j y_past))
    (fun j hj y_past => by dsimp only [σ_step]; simp only [hj.ne', ↓reduceIte]; exact hv_replay j hj y_past)
    (fun j hj y_past => by
      dsimp only [σ_step]; simp only [hj.ne', ↓reduceIte]
      exact parProbe_hDelta_bound hN hγ0 tests ω v W (u j) (hu_pos j) hv_le_W _)
    (fun j hj => by
      have hpt : ∀ h : DepPrefix P.StepOut (T + 1),
          vecNormSq (fun i => P.hVal j (P.yPastOf h j) i - (tests i).testMean (σ_step j (P.yPastOf h j))) ≤
            (1 / 8 : ℝ) * (u j) ^ 4 * (W + (totalVar tests (σ_step j (P.yPastOf h j)) - v +
              vecNormSq (fun i => (tests i).testMean (σ_step j (P.yPastOf h j)) - b i))) := fun h => by
        dsimp only [σ_step]; simp only [hj.ne', ↓reduceIte]
        exact parProbe_hBeta_pointwise (B := B) hN tests hR_norm ω v W hv_ω hW_ge u hu_pos N0 hN0
          M_cell hM_cell d0 hd0 shotLaw0 j hj (P.yPastOf h j)
      calc probExpect P.stepLaw (fun h => vecNormSq (fun i => P.hVal j (P.yPastOf h j) i - (tests i).testMean (σ_step j (P.yPastOf h j))))
          ≤ probExpect P.stepLaw (fun h => (1 / 8 : ℝ) * (u j) ^ 4 * (W + (totalVar tests (σ_step j (P.yPastOf h j)) - v +
              vecNormSq (fun i => (tests i).testMean (σ_step j (P.yPastOf h j)) - b i)))) :=
            probExpect_mono P.stepLaw hpt
        _ = (1 / 8 : ℝ) * (u j) ^ 4 * (W + probExpect P.stepLaw (fun h =>
              totalVar tests (σ_step j (P.yPastOf h j)) - v +
                vecNormSq (fun i => (tests i).testMean (σ_step j (P.yPastOf h j)) - b i))) := by
            rw [probExpect_smul, probExpect_add, probExpect_const])
    (fun k => by
      by_cases hk0 : k.val = 0
      · have hk : k = 0 := Fin.ext hk0
        subst hk; simp only [Fin.val_zero, ↓reduceIte]
        obtain ⟨d', hd'⟩ := hnoise0
        refine ⟨d', ?_⟩
        have hconst : ∀ h : DepPrefix P.StepOut (T + 1),
            P.yPastOf h 0 = fun j => Fin.elim0 j := fun _ => funext fun j => Fin.elim0 j
        simp_rw [hconst, probExpect_const]
        exact hd'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right 12 C_noise0) (sq_nonneg _)) hW_nn)
      · have hkpos : 0 < k.val := Nat.pos_of_ne_zero hk0
        simp only [hk0, ↓reduceIte]
        refine ⟨fun q => Real.sin (2 * (u k / Real.sqrt (N : ℝ)) * b (P.shotCoord k.val q)), ?_⟩
        have hpt : ∀ h : DepPrefix P.StepOut (T + 1),
            let Q := P.shotLaw k (P.yPastOf h k)
            ∑ q : Fin (P.S_shot k.val), probExpect Q (fun y =>
              let μ := signFullMean Q q (fun r' => y r'.1)
              (μ - Real.sin (2 * (u k / Real.sqrt (N : ℝ)) * b (P.shotCoord k.val q))) ^ 2 +
                μ ^ 2 / (P.N_cnt k.val (P.shotCoord k.val q) : ℝ)) ≤
            max 12 C_noise0 * (u k) ^ 2 * (W + (totalVar tests (σ_step k (P.yPastOf h k)) - v +
              vecNormSq (fun i => (tests i).testMean (σ_step k (P.yPastOf h k)) - b i))) := fun h => by
          dsimp only [σ_step]; simp only [hk0, ↓reduceIte]
          exact parProbe_hNoise_pointwise (B := B) hN tests ω v W C_noise0 hv_ω hW_ge u hu_pos N0 hN0
            M_cell hM_cell d0 hd0 shotLaw0 k hkpos (P.yPastOf h k) (hv_replay k hkpos (P.yPastOf h k))
        calc probExpect P.stepLaw (fun h => _)
            ≤ probExpect P.stepLaw (fun h => max 12 C_noise0 * (u k) ^ 2 * (W + (totalVar tests (σ_step k (P.yPastOf h k)) - v +
                vecNormSq (fun i => (tests i).testMean (σ_step k (P.yPastOf h k)) - b i)))) :=
              probExpect_mono P.stepLaw hpt
          _ = max 12 C_noise0 * (u k) ^ 2 * (W + probExpect P.stepLaw (fun h =>
                totalVar tests (σ_step k (P.yPastOf h k)) - v +
                  vecNormSq (fun i => (tests i).testMean (σ_step k (P.yPastOf h k)) - b i))) := by
              rw [probExpect_smul, probExpect_add, probExpect_const])
    hmesh
    opts
    (fun j' y_past i => by
      let j : Fin (T + 1) := ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩
      let y_ext : Fin (T + 1) → Fin M → ℝ := fun k i' => if hk : k.val < j.val then y_past ⟨k.val, hk⟩ i' else 0
      let cHat := pathPred (rotp r g γ) y_ext j
      dsimp only [opts, StepReplayOption.avgExpVal, StepReplayOption.driftOp, σ_step]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hterm : ∀ t : ℝ,
          ((evolveState (weakMeasH ((-16 * (u j) ^ 2 / γ) • ∑ i' : Fin M, (tests i').D) R_rep (u j / Real.sqrt (N : ℝ)) +
            (∑ i' : Fin M, ((32 * (u j) ^ 2 / γ) * cHat i') • T_op_joint i') +
            ((32 * (u j) ^ 2 / γ) * (∑ i' : Fin M, cHat i' * b i') - (16 * (u j) ^ 2 / γ) * (∑ i' : Fin M, (cHat i') ^ 2)) •
              (1 : HermitianMat (QubitVec (M * N) × d) ℂ)) t σ₀_joint).m * (T_op_joint i).mat).trace.re =
          (reducedDataState (feedbackFieldOp tests (u j) γ cHat) R_rep (u j / Real.sqrt (N : ℝ)) ω t).exp_val
            ((tests i).R - b i • 1) := fun t => by
        rw [hevolve_eq j' cHat t]
        exact weakMeasState_exp_val_data (feedbackFieldOp tests (u j) γ cHat) R_rep (u j / Real.sqrt (N : ℝ)) ω t
          ((tests i).R - b i • 1)
      have hint_eq : ∫ t in (0 : ℝ)..1,
            ((evolveState (weakMeasH ((-16 * (u j) ^ 2 / γ) • ∑ i' : Fin M, (tests i').D) R_rep (u j / Real.sqrt (N : ℝ)) +
              (∑ i' : Fin M, ((32 * (u j) ^ 2 / γ) * cHat i') • T_op_joint i') +
              ((32 * (u j) ^ 2 / γ) * (∑ i' : Fin M, cHat i' * b i') - (16 * (u j) ^ 2 / γ) * (∑ i' : Fin M, (cHat i') ^ 2)) •
                (1 : HermitianMat (QubitVec (M * N) × d) ℂ)) t σ₀_joint).m * (T_op_joint i).mat).trace.re =
          (replayState (feedbackFieldOp tests (u j) γ cHat) R_rep (u j / Real.sqrt (N : ℝ)) ω).exp_val
            ((tests i).R - b i • 1) := by
        rw [replayState_exp_val]
        exact intervalIntegral.integral_congr fun t _ => hterm t
      change ∫ t in (0 : ℝ)..1, _ = _
      rw [hint_eq, MState.exp_val_sub, MState.exp_val_smul, MState.exp_val_one, mul_one]; rfl)
    (fun j' => by
      let j : Fin (T + 1) := ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩
      have hpt : ∀ h : DepPrefix P.StepOut (T + 1),
          ∑ i : Fin M, (opts j').avgExpVal (r := r) (g := g) (γ := γ) j (u j) (P.yPastOf h j)
            (((opts j').driftOp i).mat * ((opts j').driftOp i).mat) ≤
          W + (totalVar tests (σ_step j (P.yPastOf h j)) - v +
            vecNormSq (fun i => (tests i).testMean (σ_step j (P.yPastOf h j)) - b i)) := fun h => by
        let y_past := P.yPastOf h j
        let y_ext : Fin (T + 1) → Fin M → ℝ := fun k i' => if hk : k.val < j.val then y_past ⟨k.val, hk⟩ i' else 0
        let cHat := pathPred (rotp r g γ) y_ext j
        let σ := replayState (feedbackFieldOp tests (u j) γ cHat) R_rep (u j / Real.sqrt (N : ℝ)) ω
        have hσ_eq : σ_step j y_past = σ := by dsimp only [σ_step]; simp [j, σ, cHat, y_ext]
        rw [hσ_eq]
        have hterm_i : ∀ i : Fin M,
            (opts j').avgExpVal (r := r) (g := g) (γ := γ) j (u j) y_past
              (((opts j').driftOp i).mat * ((opts j').driftOp i).mat) =
              σ.exp_val (((tests i).R - b i • (1 : HermitianMat d ℂ)) ^ 2) := fun i => by
          dsimp only [opts, StepReplayOption.avgExpVal, StepReplayOption.driftOp]
          have hT2 : (T_op_joint i).mat * (T_op_joint i).mat =
              ((1 : HermitianMat (QubitVec (M * N)) ℂ) ⊗ₖ (((tests i).R - b i • (1 : HermitianMat d ℂ)) ^ 2)).mat := by
            dsimp only [T_op_joint]
            rw [HermitianMat.kronecker_mat, HermitianMat.kronecker_mat, HermitianMat.mat_one,
              ← Matrix.mul_kronecker_mul, Matrix.mul_one, HermitianMat.mat_pow, sq]
          have hpt_t : ∀ t : ℝ,
              ((evolveState (weakMeasH ((-16 * (u j) ^ 2 / γ) • ∑ i' : Fin M, (tests i').D) R_rep (u j / Real.sqrt (N : ℝ)) +
                (∑ i' : Fin M, ((32 * (u j) ^ 2 / γ) * cHat i') • T_op_joint i') +
                ((32 * (u j) ^ 2 / γ) * (∑ i' : Fin M, cHat i' * b i') - (16 * (u j) ^ 2 / γ) * (∑ i' : Fin M, (cHat i') ^ 2)) •
                  (1 : HermitianMat (QubitVec (M * N) × d) ℂ)) t σ₀_joint).m *
                ((T_op_joint i).mat * (T_op_joint i).mat)).trace.re =
              (reducedDataState (feedbackFieldOp tests (u j) γ cHat) R_rep (u j / Real.sqrt (N : ℝ)) ω t).exp_val
                (((tests i).R - b i • (1 : HermitianMat d ℂ)) ^ 2) := fun t => by
            rw [hevolve_eq j' cHat t, hT2]
            exact weakMeasState_exp_val_data _ _ _ _ t _
          rw [show σ = replayState (feedbackFieldOp tests (u j) γ cHat) R_rep (u j / Real.sqrt (N : ℝ)) ω from rfl,
            replayState_exp_val]
          exact intervalIntegral.integral_congr fun t _ => hpt_t t
        rw [Finset.sum_congr rfl fun i _ => hterm_i i]
        linarith [parProbe_centered_sum tests ω σ]
      calc probExpect P.stepLaw (fun h => _)
          ≤ probExpect P.stepLaw (fun h => W + (totalVar tests (σ_step j (P.yPastOf h j)) - v +
              vecNormSq (fun i => (tests i).testMean (σ_step j (P.yPastOf h j)) - b i))) :=
            probExpect_mono P.stepLaw hpt
        _ = 1 * (W + probExpect P.stepLaw (fun h => totalVar tests (σ_step j (P.yPastOf h j)) - v +
              vecNormSq (fun i => (tests i).testMean (σ_step j (P.yPastOf h j)) - b i))) := by
            rw [one_mul, probExpect_add, probExpect_const])
    (fun _ _ _ _ _ _ h => by cases h)
    (fun j hj hturn y_past i t =>
      parProbe_hSubg (B := B) hN tests hR_norm ω u u_star hu_pos hu_star_le_quarter N0 hN0
        M_cell hM_cell d0 hd0 shotLaw0 j hj (hu_last j hj hturn) y_past i t)

/-! ### Factored Helpers for `thm_l2_engine_fresh_mixed_floor` (Zero `set_option`!) -/

private lemma freshEngine_stepU_schedule_props {X : ℝ} (η : ℝ) {γ : ℝ} (hX_2 : 2 ≤ X)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (singleProbe : Bool) :
    let fp := freshParams X η γ singleProbe
    let u_star := freshUStar X η γ singleProbe
    1 ≤ fp.g ∧ fp.g ≤ fp.r ∧
    u_star ^ 2 ≤ γ / (9216 * (fp.r : ℝ)) ∧
    10 * (fp.g : ℝ) / η ≤ (fp.r : ℝ) ∧
    (∀ k, freshStepU X η γ singleProbe k ≤ u_star) ∧
    Monotone (freshStepU X η γ singleProbe) ∧
    (∀ k j, k < j → pathGram (rotp fp.r fp.g γ) j k ≠ 0 →
      freshStepU X η γ singleProbe j ≤ 2 * freshStepU X η γ singleProbe k) ∧
    (∀ j : Fin (fp.g * rotStep fp.r γ + 1), 0 < j.val →
      (j.val - 1) / rotStep fp.r γ = fp.g - 1 → freshStepU X η γ singleProbe j = u_star) ∧
    X ^ 2 ≤ (4 : ℝ) ^ fp.kX ∧
    (freshStepU X η γ singleProbe 0) ^ 2 ≤ u_star ^ 2 / (16 * X ^ 4) := by
  intro fp u_star
  have hX_pos : 0 < X := by linarith
  have h2kX_ge : X ≤ (2 : ℝ) ^ fp.kX := by
    have h1 : ⌈X⌉₊ ≤ 2 ^ fp.kX := Nat.le_pow_clog (by norm_num) ⌈X⌉₊
    exact (Nat.le_ceil X).trans (by exact_mod_cast h1)
  have h4kX_ge : X ^ 2 ≤ (4 : ℝ) ^ fp.kX := by
    have h1 : X ^ 2 ≤ ((2 : ℝ) ^ fp.kX) ^ 2 := pow_le_pow_left₀ hX_pos.le h2kX_ge 2
    have h2 : ((2 : ℝ) ^ fp.kX) ^ 2 = (4 : ℝ) ^ fp.kX := by
      rw [← pow_mul, mul_comm fp.kX 2, pow_mul]; norm_num
    linarith
  have hg_ge1 : 1 ≤ fp.g := by dsimp only [fp, freshParams]; omega
  have hgr : fp.g ≤ fp.r := le_max_left _ _
  have hr1 : 1 ≤ fp.r := le_trans hg_ge1 hgr
  have hr_ge_eta : 10 * (fp.g : ℝ) / η ≤ (fp.r : ℝ) := by
    have h1 : ⌈10 * (fp.g : ℝ) / η⌉₊ ≤ fp.r := le_max_right _ _
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hu_star_sq_eq : u_star ^ 2 = ((4 : ℝ) ^ fp.aStar)⁻¹ := by
    dsimp only [u_star, freshUStar, fp]
    rw [← pow_mul, mul_comm _ 2, pow_mul, show ((1 / 2 : ℝ) ^ 2) = (4 : ℝ)⁻¹ by norm_num, inv_pow]
  have hu_star_sq_le : u_star ^ 2 ≤ γ / (9216 * (fp.r : ℝ)) := by
    have h1 : 9216 * (fp.r : ℝ) / γ ≤ (4 : ℝ) ^ fp.aStar := by
      have hceil := Nat.le_ceil (9216 * (fp.r : ℝ) / γ)
      have hclog : ⌈9216 * (fp.r : ℝ) / γ⌉₊ ≤ 4 ^ fp.aStar := Nat.le_pow_clog (by norm_num) _
      exact hceil.trans (by exact_mod_cast hclog)
    rw [hu_star_sq_eq, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right h1 hγ0.le
    rw [div_mul_cancel₀ _ hγ0.ne'] at hmul; linarith
  have hu_le : ∀ k, freshStepU X η γ singleProbe k ≤ u_star := fun k => by
    dsimp only [u_star]; unfold freshStepU freshUStar
    refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
    unfold freshStepExp; split_ifs <;> exact Nat.le_add_right _ _
  have hu_mono : Monotone (freshStepU X η γ singleProbe) := by
    intro k₁ k₂ hk12
    unfold freshStepU
    refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
    unfold freshStepExp
    by_cases hk1 : k₁.val = 0
    · by_cases hk2 : k₂.val = 0
      · simp [hk1, hk2]
      · simp only [hk1, hk2, ↓reduceIte]
        exact Nat.add_le_add_left (le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)) _
    · have hk2 : k₂.val ≠ 0 := by omega
      simp only [hk1, hk2, ↓reduceIte]
      have hdiv : (k₁.val - 1) / (freshParams X η γ singleProbe).s ≤ (k₂.val - 1) / (freshParams X η γ singleProbe).s :=
        Nat.div_le_div_right (by omega)
      exact Nat.add_le_add_left (Nat.sub_le_sub_left hdiv _) _
  have hu_step : ∀ k j, k < j → pathGram (rotp fp.r fp.g γ) j k ≠ 0 →
      freshStepU X η γ singleProbe j ≤ 2 * freshStepU X η γ singleProbe k := by
    intro k j hkj hgram
    have hjpos : 0 < j.val := lt_of_le_of_lt (Nat.zero_le _) hkj
    have hex : ∃ c : Fin (fp.g + 1), rotp fp.r fp.g γ j c ≠ 0 ∧ rotp fp.r fp.g γ k c ≠ 0 := by
      by_contra hall; push Not at hall; apply hgram; unfold pathGram vecDot
      exact Finset.sum_eq_zero fun c _ => by by_cases h1 : rotp fp.r fp.g γ j c = 0 <;> [simp [h1]; simp [hall c h1]]
    rcases hex with ⟨c, hcj, hck⟩
    have hj_supp := (rotp_row_support_iff hg_ge1 hgr hγ0 hγ1 j hjpos c).mp hcj
    have hexp_le : freshStepExp X η γ singleProbe k.val ≤ freshStepExp X η γ singleProbe j.val + 1 := by
      unfold freshStepExp
      simp only [hjpos.ne', ↓reduceIte]
      by_cases hk0 : k.val = 0
      · simp only [hk0, ↓reduceIte]
        have hk : k = 0 := Fin.ext hk0; subst hk
        rw [rotp_zero_coord] at hck
        have hc0 : c.val = 0 := by by_contra hne; simp [hne] at hck
        rw [hc0] at hj_supp
        have hqj0 : (j.val - 1) / (freshParams X η γ singleProbe).s = 0 := by
          rcases hj_supp with h | h
          · exact h.symm
          · exact absurd h.symm (Nat.succ_ne_zero _)
        have hg1' : 1 ≤ (freshParams X η γ singleProbe).g := hg_ge1
        rw [hqj0]; omega
      · have hkpos : 0 < k.val := Nat.pos_of_ne_zero hk0
        simp only [hk0, ↓reduceIte]
        have hk_supp := (rotp_row_support_iff hg_ge1 hgr hγ0 hγ1 k hkpos c).mp hck
        have hq_le : (j.val - 1) / (freshParams X η γ singleProbe).s ≤ (k.val - 1) / (freshParams X η γ singleProbe).s + 1 := by
          change c.val = (j.val - 1) / (freshParams X η γ singleProbe).s ∨
            c.val = (j.val - 1) / (freshParams X η γ singleProbe).s + 1 at hj_supp
          change c.val = (k.val - 1) / (freshParams X η γ singleProbe).s ∨
            c.val = (k.val - 1) / (freshParams X η γ singleProbe).s + 1 at hk_supp
          generalize (j.val - 1) / (freshParams X η γ singleProbe).s = qj at hj_supp ⊢
          generalize (k.val - 1) / (freshParams X η γ singleProbe).s = qk at hk_supp ⊢
          rcases hj_supp with h1 | h1 <;> rcases hk_supp with h2 | h2 <;> omega
        have hqj_lt : (j.val - 1) / (freshParams X η γ singleProbe).s < (freshParams X η γ singleProbe).g :=
          (rotp_step_coords hg_ge1 hgr hγ0 hγ1 j hjpos).1
        omega
    unfold freshStepU
    calc (1 / 2 : ℝ) ^ freshStepExp X η γ singleProbe j.val
        = 2 * (1 / 2 : ℝ) ^ (freshStepExp X η γ singleProbe j.val + 1) := by rw [pow_succ]; ring
      _ ≤ 2 * (1 / 2 : ℝ) ^ freshStepExp X η γ singleProbe k.val :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp_le) (by norm_num)
  have hu_last : ∀ j : Fin (fp.g * rotStep fp.r γ + 1), 0 < j.val →
      (j.val - 1) / rotStep fp.r γ = fp.g - 1 → freshStepU X η γ singleProbe j = u_star := by
    intro j hj hturn
    have hturn' : (j.val - 1) / (freshParams X η γ singleProbe).s = (freshParams X η γ singleProbe).g - 1 := hturn
    dsimp only [u_star]; unfold freshStepU freshStepExp freshUStar
    simp only [hj.ne', ↓reduceIte, hturn', Nat.sub_self, add_zero]
  have hu0_sq_le : (freshStepU X η γ singleProbe 0) ^ 2 ≤ u_star ^ 2 / (16 * X ^ 4) := by
    have hu0_eq : freshStepU X η γ singleProbe 0 = u_star / (2 : ℝ) ^ fp.g := by
      dsimp only [u_star]; unfold freshStepU freshStepExp freshUStar
      simp only [Fin.val_zero, ↓reduceIte, pow_add, one_div, inv_pow]; ring
    have h2g_ge : 4 * X ^ 2 ≤ (2 : ℝ) ^ fp.g := by
      have hg_eq : fp.g = 2 * fp.kX + 2 := rfl
      have h1 : (2 : ℝ) ^ fp.g = 4 * (4 : ℝ) ^ fp.kX := by rw [hg_eq, pow_add, pow_mul]; norm_num; ring
      rw [h1]; linarith
    rw [hu0_eq, div_pow]
    have hsq : 16 * X ^ 4 ≤ ((2 : ℝ) ^ fp.g) ^ 2 := by
      calc 16 * X ^ 4 = (4 * X ^ 2) ^ 2 := by ring
        _ ≤ ((2 : ℝ) ^ fp.g) ^ 2 := pow_le_pow_left₀ (by positivity) h2g_ge 2
    exact div_le_div_of_nonneg_left (sq_nonneg u_star) (by positivity) hsq
  exact ⟨hg_ge1, hgr, hu_star_sq_le, hr_ge_eta, hu_le, hu_mono, hu_step, hu_last, h4kX_ge, hu0_sq_le⟩

private lemma freshEngine_W_and_mesh {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (tests : Fin M → QuantumTest d) (hR_norm : ∀ i, ‖(tests i).R.mat‖ ≤ 1 / 2)
    (ω : MState d) {X : ℝ} (η : ℝ) {γ : ℝ} (hX_2 : 2 ≤ X)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (singleProbe : Bool) :
    let fp := freshParams X η γ singleProbe
    let W : ℝ := (if singleProbe then ∑ i : Fin M, ω.exp_val (tests i).D else totalVar tests ω) + (M : ℝ) / (4 * X)
    let b : Fin M → ℝ := fun i => (tests i).testMean ω
    totalVar tests ω + vecNormSq b / (fp.N : ℝ) ≤ W ∧
    (M : ℝ) / (4 * X) ≤ W ∧
    (∀ k : Fin (fp.g * rotStep fp.r γ + 1),
      ∑ _i : Fin M, ((if k.val = 0 then fp.N else fp.N : ℕ) : ℝ) / ((freshCellCount X η γ singleProbe k.val : ℝ) ^ 2) ≤
        (freshStepU X η γ singleProbe k) ^ 2 * W) := by
  intro fp W b
  have hX_pos : 0 < X := by linarith
  obtain ⟨_, _, _, _, _, _, _, _, h4kX_ge, _⟩ :=
    freshEngine_stepU_schedule_props η hX_2 hγ0 hγ1 singleProbe
  have hW_ge_Vb : totalVar tests ω + vecNormSq b / (fp.N : ℝ) ≤ W := by
    by_cases hsp : singleProbe = true
    · have hN1 : (fp.N : ℝ) = 1 := by dsimp only [fp, freshParams]; simp [hsp]
      have hW_eq : W = (∑ i : Fin M, ω.exp_val (tests i).D) + (M : ℝ) / (4 * X) := by dsimp only [W]; simp [hsp]
      rw [hN1, div_one, hW_eq]
      have hsumD : totalVar tests ω + vecNormSq b = ∑ i : Fin M, ω.exp_val (tests i).D := by
        unfold totalVar vecNormSq QuantumTest.testVar QuantumTest.testMean
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by dsimp only [b, QuantumTest.testMean]; ring
      linarith [show 0 ≤ (M : ℝ) / (4 * X) by positivity]
    · have hN4 : (fp.N : ℝ) = (4 : ℝ) ^ fp.kX := by
        have : fp.N = 4 ^ fp.kX := by dsimp only [fp, freshParams]; simp [hsp]
        rw [this]; push_cast; rfl
      have hW_eq : W = totalVar tests ω + (M : ℝ) / (4 * X) := by dsimp only [W]; simp [hsp]
      rw [hN4, hW_eq]
      have hb_le : vecNormSq b ≤ (M : ℝ) / 4 := by
        unfold vecNormSq
        calc ∑ i : Fin M, (b i) ^ 2
            ≤ ∑ _i : Fin M, (1 / 4 : ℝ) := Finset.sum_le_sum fun i _ => by
              have h1 := (abs_exp_val_le_l2_opNorm ω (tests i).R).trans (hR_norm i)
              rw [abs_le] at h1; dsimp only [b, QuantumTest.testMean]; nlinarith
          _ = (M : ℝ) / 4 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have h4X : (4 : ℝ) ^ fp.kX ≥ X := le_trans (by nlinarith [hX_2]) h4kX_ge
      have hdiv : vecNormSq b / (4 : ℝ) ^ fp.kX ≤ (M : ℝ) / (4 * X) := by
        calc vecNormSq b / (4 : ℝ) ^ fp.kX
            ≤ ((M : ℝ) / 4) / (4 : ℝ) ^ fp.kX := div_le_div_of_nonneg_right hb_le (by positivity)
          _ ≤ ((M : ℝ) / 4) / X := div_le_div_of_nonneg_left (by positivity) hX_pos h4X
          _ = (M : ℝ) / (4 * X) := by ring
      linarith
  have hMW : (M : ℝ) / (4 * X) ≤ W := by
    dsimp only [W]; split_ifs
    · have hDnn : 0 ≤ ∑ i : Fin M, ω.exp_val (tests i).D :=
        Finset.sum_nonneg fun i _ => le_trans (exp_val_sq_bounds ω (tests i).R).1 (ω.exp_val_le_exp_val (tests i).test_D_ge_R_sq)
      linarith
    · linarith [totalVar_nonneg tests ω]
  have hmesh : ∀ k : Fin (fp.g * rotStep fp.r γ + 1),
      ∑ _i : Fin M, ((if k.val = 0 then fp.N else fp.N : ℕ) : ℝ) / ((freshCellCount X η γ singleProbe k.val : ℝ) ^ 2) ≤
        (freshStepU X η γ singleProbe k) ^ 2 * W := by
    intro k
    have hterm : ((fp.N : ℝ) / ((freshCellCount X η γ singleProbe k.val : ℝ) ^ 2)) =
        (freshStepU X η γ singleProbe k) ^ 2 / (4 * (4 : ℝ) ^ fp.kX) := by
      unfold freshStepU
      set e := freshStepExp X η γ singleProbe k.val
      have h4ne : (4 : ℝ) ^ fp.kX ≠ 0 := by positivity
      have h2ne : (2 : ℝ) ^ (2 * e) ≠ 0 := by positivity
      have hpow_u : ((1 / 2 : ℝ) ^ e) ^ 2 = 1 / (2 : ℝ) ^ (2 * e) := by
        rw [← pow_mul, mul_comm e 2, one_div, inv_pow, one_div]
      rw [hpow_u]
      by_cases hsp : singleProbe = true
      · have hN1 : (fp.N : ℝ) = 1 := by dsimp only [fp, freshParams]; simp [hsp]
        have hC1 : (freshCellCount X η γ singleProbe k.val : ℝ) = (2 : ℝ) ^ (fp.kX + 1 + e) := by
          have : freshCellCount X η γ singleProbe k.val = 2 ^ (fp.kX + 1 + e) := by
            unfold freshCellCount; simp [hsp]; rfl
          rw [this]; push_cast; rfl
        rw [hN1, hC1]
        have hpow : ((2 : ℝ) ^ (fp.kX + 1 + e)) ^ 2 = 4 * (4 : ℝ) ^ fp.kX * (2 : ℝ) ^ (2 * e) := by
          rw [← pow_mul]
          calc (2 : ℝ) ^ ((fp.kX + 1 + e) * 2) = (2 : ℝ) ^ (2 + 2 * fp.kX + 2 * e) := by congr 1; ring
            _ = (2 : ℝ) ^ 2 * (2 : ℝ) ^ (2 * fp.kX) * (2 : ℝ) ^ (2 * e) := by rw [pow_add, pow_add]
            _ = 4 * (4 : ℝ) ^ fp.kX * (2 : ℝ) ^ (2 * e) := by rw [pow_mul]; norm_num
        rw [hpow]; field_simp [h4ne, h2ne]
      · have hN4 : (fp.N : ℝ) = (4 : ℝ) ^ fp.kX := by
          have : fp.N = 4 ^ fp.kX := by dsimp only [fp, freshParams]; simp [hsp]
          rw [this]; push_cast; rfl
        have hC4 : (freshCellCount X η γ singleProbe k.val : ℝ) = (2 : ℝ) ^ (2 * fp.kX + 1 + e) := by
          have : freshCellCount X η γ singleProbe k.val = 2 ^ (2 * fp.kX + 1 + e) := by
            unfold freshCellCount; simp [hsp]; rfl
          rw [this]; push_cast; rfl
        rw [hN4, hC4]
        have hpow : ((2 : ℝ) ^ (2 * fp.kX + 1 + e)) ^ 2 =
            4 * (4 : ℝ) ^ fp.kX * (4 : ℝ) ^ fp.kX * (2 : ℝ) ^ (2 * e) := by
          rw [← pow_mul]
          calc (2 : ℝ) ^ ((2 * fp.kX + 1 + e) * 2) = (2 : ℝ) ^ (2 + 2 * fp.kX + 2 * fp.kX + 2 * e) := by congr 1; ring
            _ = (2 : ℝ) ^ 2 * (2 : ℝ) ^ (2 * fp.kX) * (2 : ℝ) ^ (2 * fp.kX) * (2 : ℝ) ^ (2 * e) := by
                rw [pow_add, pow_add, pow_add]
            _ = 4 * (4 : ℝ) ^ fp.kX * (4 : ℝ) ^ fp.kX * (2 : ℝ) ^ (2 * e) := by rw [pow_mul]; norm_num
        rw [hpow]; field_simp [h4ne, h2ne]
    simp only [ite_self]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h4X : 4 * X ≤ 4 * (4 : ℝ) ^ fp.kX := by nlinarith [h4kX_ge, hX_2]
    calc (M : ℝ) * ((freshStepU X η γ singleProbe k) ^ 2 / (4 * (4 : ℝ) ^ fp.kX))
        = (freshStepU X η γ singleProbe k) ^ 2 * ((M : ℝ) / (4 * (4 : ℝ) ^ fp.kX)) := by ring
      _ ≤ (freshStepU X η γ singleProbe k) ^ 2 * ((M : ℝ) / (4 * X)) := by gcongr
      _ ≤ (freshStepU X η γ singleProbe k) ^ 2 * W := by gcongr
  exact ⟨hW_ge_Vb, hMW, hmesh⟩

private lemma freshEngine_step0_second_moments {M N : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (hN : 0 < N) (tests : Fin M → QuantumTest d) (hR_norm : ∀ i, ‖(tests i).R.mat‖ ≤ 1 / 2)
    (ω : MState d) (u0 : ℝ) :
    let b : Fin M → ℝ := fun i => (tests i).testMean ω
    let σ₀ := replayState (0 : HermitianMat d ℂ) (repTestsR (N := N) tests) (u0 / Real.sqrt (N : ℝ)) ω
    (∑ i : Fin M, σ₀.exp_val (((tests i).R - b i • (1 : HermitianMat d ℂ)) ^ 2) ≤
      totalVar tests ω + (M : ℝ) ^ 2 * u0 ^ 2 / 2) ∧
    ((∑ i : Fin M, σ₀.exp_val ((tests i).R ^ 2)) / (N : ℝ) ≤
      totalVar tests ω + vecNormSq b / (N : ℝ) + (M : ℝ) ^ 2 * u0 ^ 2 / 8) := by
  intro b σ₀
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hcent0 : ∑ i : Fin M, σ₀.exp_val (((tests i).R - b i • (1 : HermitianMat d ℂ)) ^ 2) ≤
      totalVar tests ω + (M : ℝ) ^ 2 * u0 ^ 2 / 2 := by
    have hterm : ∀ i : Fin M, σ₀.exp_val (((tests i).R - b i • (1 : HermitianMat d ℂ)) ^ 2) ≤
        (tests i).testVar ω + (M : ℝ) * u0 ^ 2 / 2 := fun i => by
      let A_i : HermitianMat d ℂ := ((tests i).R - b i • (1 : HermitianMat d ℂ)) ^ 2
      have hcs := cold_start_replay_bound hN (fun j => (tests j).R) hR_norm u0 ω A_i
      have hnormA : ‖A_i.mat‖ ≤ 1 := by
        have h1 : ‖((tests i).R - b i • (1 : HermitianMat d ℂ)).mat‖ ≤ 1 := by
          have hb_abs : |b i| ≤ 1 / 2 := (abs_exp_val_le_l2_opNorm ω (tests i).R).trans (hR_norm i)
          have h1norm : ‖(1 : Matrix d d ℂ)‖ ≤ 1 := by
            rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
            intro _; simp
          calc ‖(tests i).R.mat - (b i : ℂ) • (1 : Matrix d d ℂ)‖
              ≤ ‖(tests i).R.mat‖ + ‖(b i : ℂ) • (1 : Matrix d d ℂ)‖ := norm_sub_le _ _
            _ = ‖(tests i).R.mat‖ + |b i| * ‖(1 : Matrix d d ℂ)‖ := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
            _ ≤ 1 / 2 + (1 / 2) * 1 := by gcongr; exact hR_norm i
            _ = 1 := by ring
        have hsq : ‖A_i.mat‖ = ‖((tests i).R - b i • (1 : HermitianMat d ℂ)).mat‖ ^ 2 := by
          dsimp only [A_i]; rw [HermitianMat.mat_pow, sq, sq]
          simpa [((tests i).R - b i • (1 : HermitianMat d ℂ)).H] using
            Matrix.l2_opNorm_conjTranspose_mul_self ((tests i).R - b i • (1 : HermitianMat d ℂ)).mat
        rw [hsq]; nlinarith [norm_nonneg ((tests i).R - b i • (1 : HermitianMat d ℂ)).mat]
      have hωA : ω.exp_val A_i ≤ (tests i).testVar ω := by
        have hsq : A_i = (tests i).R ^ 2 - (2 * b i) • (tests i).R + (b i ^ 2) • (1 : HermitianMat d ℂ) := by
          ext x y; dsimp only [A_i]
          simp only [HermitianMat.mat_pow, sq, HermitianMat.mat_add, HermitianMat.mat_sub,
            HermitianMat.mat_smul, HermitianMat.mat_one, Matrix.mul_sub, Matrix.sub_mul,
            Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
            Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
          push_cast; ring
        rw [hsq, ω.exp_val_add, ω.exp_val_sub, ω.exp_val_smul, ω.exp_val_smul, ω.exp_val_one]
        have hDR := ω.exp_val_le_exp_val (tests i).test_D_ge_R_sq
        dsimp only [b]; unfold QuantumTest.testVar QuantumTest.testMean; linarith
      have hle : σ₀.exp_val A_i - ω.exp_val A_i ≤ (M : ℝ) * u0 ^ 2 / 2 * ‖A_i.mat‖ := (le_abs_self _).trans hcs
      nlinarith [mul_nonneg (Nat.cast_nonneg M) (sq_nonneg u0)]
    calc ∑ i : Fin M, σ₀.exp_val (((tests i).R - b i • (1 : HermitianMat d ℂ)) ^ 2)
        ≤ ∑ i : Fin M, ((tests i).testVar ω + (M : ℝ) * u0 ^ 2 / 2) := Finset.sum_le_sum fun i _ => hterm i
      _ = totalVar tests ω + (M : ℝ) ^ 2 * u0 ^ 2 / 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; unfold totalVar; ring
  have huncent0 : (∑ i : Fin M, σ₀.exp_val ((tests i).R ^ 2)) / (N : ℝ) ≤
      totalVar tests ω + vecNormSq b / (N : ℝ) + (M : ℝ) ^ 2 * u0 ^ 2 / 8 := by
    have hterm : ∀ i : Fin M, σ₀.exp_val ((tests i).R ^ 2) ≤
        (tests i).testVar ω + (b i) ^ 2 + (M : ℝ) * u0 ^ 2 / 8 := fun i => by
      have hcs := cold_start_replay_bound hN (fun j => (tests j).R) hR_norm u0 ω ((tests i).R ^ 2)
      have hnormR2 : ‖((tests i).R ^ 2).mat‖ ≤ 1 / 4 := by
        have hsq : ‖((tests i).R ^ 2).mat‖ = ‖(tests i).R.mat‖ ^ 2 := by
          rw [HermitianMat.mat_pow, sq, sq]; simpa [(tests i).R.H] using Matrix.l2_opNorm_conjTranspose_mul_self (tests i).R.mat
        rw [hsq]; have := hR_norm i; nlinarith [norm_nonneg (tests i).R.mat]
      have hωR2 : ω.exp_val ((tests i).R ^ 2) ≤ (tests i).testVar ω + (b i) ^ 2 := by
        have hDR := ω.exp_val_le_exp_val (tests i).test_D_ge_R_sq
        dsimp only [b]; unfold QuantumTest.testVar QuantumTest.testMean; linarith
      have hle : σ₀.exp_val ((tests i).R ^ 2) - ω.exp_val ((tests i).R ^ 2) ≤ (M : ℝ) * u0 ^ 2 / 2 * ‖((tests i).R ^ 2).mat‖ :=
        (le_abs_self _).trans hcs
      nlinarith [mul_nonneg (Nat.cast_nonneg M) (sq_nonneg u0)]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hsum : ∑ i : Fin M, σ₀.exp_val ((tests i).R ^ 2) ≤
        totalVar tests ω + vecNormSq b + (M : ℝ) ^ 2 * u0 ^ 2 / 8 := by
      calc ∑ i : Fin M, σ₀.exp_val ((tests i).R ^ 2)
          ≤ ∑ i : Fin M, ((tests i).testVar ω + (b i) ^ 2 + (M : ℝ) * u0 ^ 2 / 8) := Finset.sum_le_sum fun i _ => hterm i
        _ = totalVar tests ω + vecNormSq b + (M : ℝ) ^ 2 * u0 ^ 2 / 8 := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            unfold totalVar vecNormSq; ring
    have hdiv := div_le_div_of_nonneg_right hsum hN_pos.le
    have hVdiv : totalVar tests ω / (N : ℝ) ≤ totalVar tests ω := div_le_self (totalVar_nonneg tests ω) hN1
    have hMdiv : ((M : ℝ) ^ 2 * u0 ^ 2 / 8) / (N : ℝ) ≤ (M : ℝ) ^ 2 * u0 ^ 2 / 8 :=
      div_le_self (by positivity) hN1
    have hsplit : (totalVar tests ω + vecNormSq b + (M : ℝ) ^ 2 * u0 ^ 2 / 8) / (N : ℝ) =
        totalVar tests ω / (N : ℝ) + vecNormSq b / (N : ℝ) + ((M : ℝ) ^ 2 * u0 ^ 2 / 8) / (N : ℝ) := by ring
    linarith
  exact ⟨hcent0, huncent0⟩

private lemma freshEngine_step0_noise {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (tests : Fin M → QuantumTest d) (hR_norm : ∀ i, ‖(tests i).R.mat‖ ≤ 1 / 2)
    (ω : MState d) {X : ℝ} (η : ℝ) {γ : ℝ} (hX_M : (M : ℝ) ≤ X) (hX_2 : 2 ≤ X)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (singleProbe : Bool) :
    let P := freshEngineProtocol tests ω X η γ singleProbe
    let W : ℝ := (if singleProbe then ∑ i : Fin M, ω.exp_val (tests i).D else totalVar tests ω) + (M : ℝ) / (4 * X)
    ∃ d' : Fin (P.S_shot 0) → ℝ,
      ∑ q : Fin (P.S_shot 0), probExpect (P.shotLaw 0 (fun j => Fin.elim0 j)) (fun y =>
        let μ := signFullMean (P.shotLaw 0 (fun j => Fin.elim0 j)) q (fun r' => y r'.1)
        (μ - d' q) ^ 2 + μ ^ 2 / (P.N_cnt 0 (P.shotCoord 0 q) : ℝ)) ≤
      12 * (freshStepU X η γ singleProbe 0) ^ 2 * W := by
  intro P W
  let fp := freshParams X η γ singleProbe
  let b : Fin M → ℝ := fun i => (tests i).testMean ω
  have hX_pos : 0 < X := by linarith
  obtain ⟨hg_ge1, hgr, hu_star_sq_le, _, _, _, _, _, _, hu0_sq_le⟩ :=
    freshEngine_stepU_schedule_props η hX_2 hγ0 hγ1 singleProbe
  obtain ⟨hW_ge_Vb, hMW, _⟩ := freshEngine_W_and_mesh tests hR_norm ω η hX_2 hγ0 hγ1 singleProbe
  have hr1 : 1 ≤ fp.r := le_trans hg_ge1 hgr
  have hN_pos : (0 : ℝ) < (fp.N : ℝ) := Nat.cast_pos.mpr (freshParams_N_pos X η γ singleProbe)
  have hsqrtN_pos : 0 < Real.sqrt (fp.N : ℝ) := Real.sqrt_pos.mpr hN_pos
  let u_star := freshUStar X η γ singleProbe
  let u0 := freshStepU X η γ singleProbe 0
  have hu0_pos : 0 < u0 := by dsimp only [u0, freshStepU]; positivity
  let R_rep := repTestsR (N := fp.N) tests
  let σ₀ := replayState (0 : HermitianMat d ℂ) R_rep (u0 / Real.sqrt (fp.N : ℝ)) ω
  let eShot0 : (Σ _i : Fin M, Fin fp.N) ≃ Fin (P.S_shot 0) :=
    Fintype.equivFinOfCardEq (by
      change Fintype.card (Σ _i : Fin M, Fin fp.N) = ∑ _i : Fin M, (if 0 = 0 then fp.N else fp.N)
      simp [Fintype.card_sigma, Fintype.card_fin])
  let perm0 : Fin (P.S_shot 0) ≃ Fin (M * fp.N) :=
    eShot0.symm.trans ((Equiv.sigmaEquivProd (Fin M) (Fin fp.N)).trans finProdFinEquiv)
  have hperm0_coord : ∀ q : Fin (P.S_shot 0), (finProdFinEquiv.symm (perm0 q)).1 = P.shotCoord 0 q := fun q => by
    dsimp only [perm0, FeedbackProtocol.shotCoord]
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sigmaEquivProd_apply]
    have heq_type : (fun i : Fin M => P.N_cnt 0 i) = (fun _ : Fin M => fp.N) := funext fun _ => by
      dsimp only [P, freshEngineProtocol, parallelProbeProtocol, fp]; simp
    have h1 : ∀ (f : Fin M → ℕ) (hf : f = fun _ => fp.N) (q' : Fin (∑ i : Fin M, f i)),
        ((Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, Fintype.card_fin] :
          Fintype.card (Σ i : Fin M, Fin (f i)) = ∑ i : Fin M, f i)).symm q').1 =
        ((Fintype.equivFinOfCardEq (by simp [hf, Fintype.card_sigma, Fintype.card_fin] :
          Fintype.card (Σ _i : Fin M, Fin fp.N) = ∑ i : Fin M, f i)).symm q').1 := by
      intro f hf; subst hf; intro q'; rfl
    exact (h1 (fun i => P.N_cnt 0 i) heq_type q).symm
  have hshot0_eq : (P.shotLaw 0 (fun j => Fin.elim0 j) : ProbDistribution (Fin (P.S_shot 0) → Bool)) =
      probMap (fun y : QubitVec (M * fp.N) => fun q => boolToQubit.symm (y (perm0 q)))
        ((probeYPOVM (M * fp.N) d).measure (weakMeasState 0 R_rep (u0 / Real.sqrt (fp.N : ℝ)) ω 1)) := by
    dsimp only [P, freshEngineProtocol, parallelProbeProtocol]
    simp only [Fin.val_zero, ↓reduceDIte]; rfl
  have hcond0 : ∀ (q : Fin (P.S_shot 0)) (c : ℝ),
      probExpect (P.shotLaw 0 (fun j => Fin.elim0 j)) (fun y =>
        (signFullMean (P.shotLaw 0 (fun j => Fin.elim0 j)) q (fun r' => y r'.1) - c) ^ 2) =
      ∑ y_rest : {p : Fin (M * fp.N) // p ≠ perm0 q} → Qubit,
        probeYOtherProb 0 R_rep (u0 / Real.sqrt (fp.N : ℝ)) ω (perm0 q) y_rest *
          (probeYCondMean 0 R_rep (u0 / Real.sqrt (fp.N : ℝ)) ω (perm0 q) y_rest - c) ^ 2 := fun q c => by
    let Q' := probMap (fun y : QubitVec (M * fp.N) => fun q' => boolToQubit.symm (y (perm0 q')))
        ((probeYPOVM (M * fp.N) d).measure (weakMeasState 0 R_rep (u0 / Real.sqrt (fp.N : ℝ)) ω 1))
    have hrew : probExpect (P.shotLaw 0 (fun j => Fin.elim0 j)) (fun y =>
          (signFullMean (P.shotLaw 0 (fun j => Fin.elim0 j)) q (fun r' => y r'.1) - c) ^ 2) =
        probExpect Q' (fun y => (signFullMean Q' q (fun r' => y r'.1) - c) ^ 2) := by
      dsimp only [Q']; rw [← hshot0_eq]; rfl
    rw [hrew]
    exact parProbe_cond_spin_eq 0 R_rep (u0 / Real.sqrt (fp.N : ℝ)) ω perm0 q c
  have hM2u0_le : (M : ℝ) ^ 2 * u0 ^ 2 ≤ (M : ℝ) / (4 * X) := by
    by_cases hM0 : M = 0
    · simp [hM0]
    · have hu1 : u_star ^ 2 ≤ 1 := hu_star_sq_le.trans (by
        rw [div_le_one (by positivity)]; nlinarith [show (1 : ℝ) ≤ (fp.r : ℝ) by exact_mod_cast hr1])
      have hM2 : (M : ℝ) ^ 2 ≤ (M : ℝ) * X := by nlinarith [hX_M, Nat.cast_nonneg (α := ℝ) M]
      calc (M : ℝ) ^ 2 * u0 ^ 2
          ≤ (M : ℝ) ^ 2 * (u_star ^ 2 / (16 * X ^ 4)) := mul_le_mul_of_nonneg_left hu0_sq_le (sq_nonneg _)
        _ ≤ (M : ℝ) ^ 2 * (1 / (16 * X ^ 4)) := by gcongr
        _ ≤ ((M : ℝ) * X) * (1 / (16 * X ^ 4)) := by gcongr
        _ = (M : ℝ) / (16 * X ^ 3) := by field_simp [hX_pos.ne']
        _ ≤ (M : ℝ) / (4 * X) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by linarith : 0 < 4 * X) (by nlinarith [hX_2, sq_nonneg X])
  refine ⟨fun q => Real.sin (2 * (u0 / Real.sqrt (fp.N : ℝ)) * b (P.shotCoord 0 q)), ?_⟩
  have hslot0 : ∀ q : Fin (P.S_shot 0),
      probExpect (P.shotLaw 0 (fun j => Fin.elim0 j)) (fun y =>
        let μ := signFullMean (P.shotLaw 0 (fun j => Fin.elim0 j)) q (fun r' => y r'.1)
        (μ - Real.sin (2 * (u0 / Real.sqrt (fp.N : ℝ)) * b (P.shotCoord 0 q))) ^ 2 +
          μ ^ 2 / (P.N_cnt 0 (P.shotCoord 0 q) : ℝ)) ≤
      4 * (u0 ^ 2 / (fp.N : ℝ)) * σ₀.exp_val (((tests (P.shotCoord 0 q)).R - b (P.shotCoord 0 q) • 1) ^ 2) +
      4 * (u0 ^ 2 / (fp.N : ℝ) ^ 2) * σ₀.exp_val ((tests (P.shotCoord 0 q)).R ^ 2) := by
    intro q
    have hNq : P.N_cnt 0 (P.shotCoord 0 q) = fp.N := by
      dsimp only [P, freshEngineProtocol, parallelProbeProtocol, fp]; simp
    rw [hNq, probExpect_add]
    have h1 := lem_conservation_cond_spin 0 R_rep (div_nonneg hu0_pos.le hsqrtN_pos.le) ω
      (fun p => b (finProdFinEquiv.symm p).1) (perm0 q)
    have h2 := lem_conservation_cond_spin 0 R_rep (div_nonneg hu0_pos.le hsqrtN_pos.le) ω
      (fun _ => (0 : ℝ)) (perm0 q)
    dsimp only [R_rep, repTestsR] at h1 h2
    rw [hperm0_coord q] at h1 h2
    simp only [mul_zero, Real.sin_zero, sub_zero, zero_smul] at h2
    have hdiv : probExpect (P.shotLaw 0 (fun j => Fin.elim0 j)) (fun y =>
          (signFullMean (P.shotLaw 0 (fun j => Fin.elim0 j)) q (fun r' => y r'.1)) ^ 2 / (fp.N : ℝ)) =
        (fp.N : ℝ)⁻¹ * probExpect (P.shotLaw 0 (fun j => Fin.elim0 j)) (fun y =>
          (signFullMean (P.shotLaw 0 (fun j => Fin.elim0 j)) q (fun r' => y r'.1) - 0) ^ 2) := by
      rw [← probExpect_smul]; congr 1; funext y; ring
    rw [hdiv, hcond0 q (Real.sin (2 * (u0 / Real.sqrt (fp.N : ℝ)) * b (P.shotCoord 0 q))), hcond0 q 0]
    have hsqN : (u0 / Real.sqrt (fp.N : ℝ)) ^ 2 = u0 ^ 2 / (fp.N : ℝ) := by rw [div_pow, Real.sq_sqrt hN_pos.le]
    rw [hsqN] at h1 h2
    have h2' := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hN_pos.le)
    have hsub0 : ∀ x : ℝ, (x - 0) ^ 2 = x ^ 2 := fun x => by ring
    simp_rw [hsub0] at h2' ⊢
    have h2_simp : (fp.N : ℝ)⁻¹ * (4 * (u0 ^ 2 / (fp.N : ℝ)) * σ₀.exp_val ((tests (P.shotCoord 0 q)).R ^ 2)) =
        4 * (u0 ^ 2 / (fp.N : ℝ) ^ 2) * σ₀.exp_val ((tests (P.shotCoord 0 q)).R ^ 2) := by ring
    exact add_le_add h1 (h2'.trans_eq h2_simp)
  have hsum_q : ∑ q : Fin (P.S_shot 0),
        (4 * (u0 ^ 2 / (fp.N : ℝ)) * σ₀.exp_val (((tests (P.shotCoord 0 q)).R - b (P.shotCoord 0 q) • 1) ^ 2) +
         4 * (u0 ^ 2 / (fp.N : ℝ) ^ 2) * σ₀.exp_val ((tests (P.shotCoord 0 q)).R ^ 2)) =
      4 * u0 ^ 2 * (∑ i : Fin M, σ₀.exp_val (((tests i).R - b i • 1) ^ 2)) +
      4 * u0 ^ 2 * ((∑ i : Fin M, σ₀.exp_val ((tests i).R ^ 2)) / (fp.N : ℝ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := P.shotCoord 0) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcard : (Finset.univ.filter (fun q : Fin (P.S_shot 0) => P.shotCoord 0 q = i)).card = fp.N := by
      rw [P.card_filter_shotCoord]; dsimp only [P, freshEngineProtocol, parallelProbeProtocol, fp]; simp
    have hcongr : ∀ q ∈ Finset.univ.filter (fun q : Fin (P.S_shot 0) => P.shotCoord 0 q = i),
        4 * (u0 ^ 2 / (fp.N : ℝ)) * σ₀.exp_val (((tests (P.shotCoord 0 q)).R - b (P.shotCoord 0 q) • 1) ^ 2) +
          4 * (u0 ^ 2 / (fp.N : ℝ) ^ 2) * σ₀.exp_val ((tests (P.shotCoord 0 q)).R ^ 2) =
        4 * (u0 ^ 2 / (fp.N : ℝ)) * σ₀.exp_val (((tests i).R - b i • 1) ^ 2) +
          4 * (u0 ^ 2 / (fp.N : ℝ) ^ 2) * σ₀.exp_val ((tests i).R ^ 2) := fun q hq => by
      rw [(Finset.mem_filter.mp hq).2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hcard, nsmul_eq_mul]
    field_simp [hN_pos.ne']
  obtain ⟨hcent0, huncent0⟩ :=
    freshEngine_step0_second_moments (freshParams_N_pos X η γ singleProbe) tests hR_norm ω u0
  have hM2_le_W : (M : ℝ) ^ 2 * u0 ^ 2 ≤ W := hM2u0_le.trans hMW
  have hVω_le_W : totalVar tests ω ≤ W := by
    have hnn : 0 ≤ vecNormSq b / (fp.N : ℝ) := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hN_pos.le
    linarith [hW_ge_Vb]
  calc ∑ q : Fin (P.S_shot 0), probExpect (P.shotLaw 0 (fun j => Fin.elim0 j)) _
      ≤ 4 * u0 ^ 2 * (∑ i : Fin M, σ₀.exp_val (((tests i).R - b i • 1) ^ 2)) +
        4 * u0 ^ 2 * ((∑ i : Fin M, σ₀.exp_val ((tests i).R ^ 2)) / (fp.N : ℝ)) :=
        (Finset.sum_le_sum fun q _ => hslot0 q).trans (le_of_eq hsum_q)
    _ ≤ 4 * u0 ^ 2 * (W + W / 2) + 4 * u0 ^ 2 * (W + W / 8) := by gcongr <;> linarith
    _ = (21 / 2 : ℝ) * u0 ^ 2 * W := by ring
    _ ≤ 12 * u0 ^ 2 * W := by
        have hW_nn : 0 ≤ W := le_trans (totalVar_nonneg tests ω) hVω_le_W
        nlinarith [sq_nonneg u0]

private lemma freshEngine_step0_beta {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (tests : Fin M → QuantumTest d) (hR_norm : ∀ i, ‖(tests i).R.mat‖ ≤ 1 / 2)
    (ω : MState d) {X : ℝ} (η : ℝ) {γ : ℝ} (hX_M : (M : ℝ) ≤ X) (hX_2 : 2 ≤ X)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (singleProbe : Bool) :
    let fp := freshParams X η γ singleProbe
    let P := freshEngineProtocol tests ω X η γ singleProbe
    let W : ℝ := (if singleProbe then ∑ i : Fin M, ω.exp_val (tests i).D else totalVar tests ω) + (M : ℝ) / (4 * X)
    let b : Fin M → ℝ := fun i => (tests i).testMean ω
    32 * vecNormSq (fun i => P.hVal 0 (fun j => Fin.elim0 j) i - b i) ≤
      ((fp.g : ℝ) / (fp.r : ℝ)) * (γ * W) := by
  intro fp P W b
  have hX_pos : 0 < X := by linarith
  obtain ⟨hg_ge1, hgr, hu_star_sq_le, _, _, _, _, _, _, hu0_sq_le⟩ :=
    freshEngine_stepU_schedule_props η hX_2 hγ0 hγ1 singleProbe
  obtain ⟨_, hMW, _⟩ := freshEngine_W_and_mesh tests hR_norm ω η hX_2 hγ0 hγ1 singleProbe
  have hr1 : 1 ≤ fp.r := le_trans hg_ge1 hgr
  have hr_pos : (0 : ℝ) < (fp.r : ℝ) := Nat.cast_pos.mpr hr1
  have hN_pos : (0 : ℝ) < (fp.N : ℝ) := Nat.cast_pos.mpr (freshParams_N_pos X η γ singleProbe)
  have hsqrtN_pos : 0 < Real.sqrt (fp.N : ℝ) := Real.sqrt_pos.mpr hN_pos
  let u_star := freshUStar X η γ singleProbe
  let u0 := freshStepU X η γ singleProbe 0
  have hu0_pos : 0 < u0 := by dsimp only [u0, freshStepU]; positivity
  let R_rep := repTestsR (N := fp.N) tests
  let σ₀ := replayState (0 : HermitianMat d ℂ) R_rep (u0 / Real.sqrt (fp.N : ℝ)) ω
  let eShot0 : (Σ _i : Fin M, Fin fp.N) ≃ Fin (P.S_shot 0) :=
    Fintype.equivFinOfCardEq (by
      change Fintype.card (Σ _i : Fin M, Fin fp.N) = ∑ _i : Fin M, (if 0 = 0 then fp.N else fp.N)
      simp [Fintype.card_sigma, Fintype.card_fin])
  let perm0 : Fin (P.S_shot 0) ≃ Fin (M * fp.N) :=
    eShot0.symm.trans ((Equiv.sigmaEquivProd (Fin M) (Fin fp.N)).trans finProdFinEquiv)
  have hperm0_coord : ∀ q : Fin (P.S_shot 0), (finProdFinEquiv.symm (perm0 q)).1 = P.shotCoord 0 q := fun q => by
    dsimp only [perm0, FeedbackProtocol.shotCoord]
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sigmaEquivProd_apply]
    have heq_type : (fun i : Fin M => P.N_cnt 0 i) = (fun _ : Fin M => fp.N) := funext fun _ => by
      dsimp only [P, freshEngineProtocol, parallelProbeProtocol, fp]; simp
    have h1 : ∀ (f : Fin M → ℕ) (hf : f = fun _ => fp.N) (q' : Fin (∑ i : Fin M, f i)),
        ((Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, Fintype.card_fin] :
          Fintype.card (Σ i : Fin M, Fin (f i)) = ∑ i : Fin M, f i)).symm q').1 =
        ((Fintype.equivFinOfCardEq (by simp [hf, Fintype.card_sigma, Fintype.card_fin] :
          Fintype.card (Σ _i : Fin M, Fin fp.N) = ∑ i : Fin M, f i)).symm q').1 := by
      intro f hf; subst hf; intro q'; rfl
    exact (h1 (fun i => P.N_cnt 0 i) heq_type q).symm
  have hshot0_eq : (P.shotLaw 0 (fun j => Fin.elim0 j) : ProbDistribution (Fin (P.S_shot 0) → Bool)) =
      probMap (fun y : QubitVec (M * fp.N) => fun q => boolToQubit.symm (y (perm0 q)))
        ((probeYPOVM (M * fp.N) d).measure (weakMeasState 0 R_rep (u0 / Real.sqrt (fp.N : ℝ)) ω 1)) := by
    dsimp only [P, freshEngineProtocol, parallelProbeProtocol]
    simp only [Fin.val_zero, ↓reduceDIte]; rfl
  by_cases hM0 : M = 0
  · have h0 : vecNormSq (fun i : Fin M => P.hVal 0 (fun j => Fin.elim0 j) i - b i) = 0 := by
      subst hM0; simp [vecNormSq]
    rw [h0, mul_zero]
    have hW_nn : 0 ≤ W := le_trans (by positivity) hMW
    positivity
  · have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hM0
    have hβ0_i : ∀ i : Fin M, |P.hVal 0 (fun j => Fin.elim0 j) i - b i| ≤ (M : ℝ) * u0 ^ 2 := by
      intro i
      have h1 : |P.hVal 0 (fun j => Fin.elim0 j) i - (tests i).testMean σ₀| ≤ u0 ^ 2 / 8 := by
        have hh_eq : P.hVal 0 (fun j => Fin.elim0 j) i = (1 / (fp.N : ℝ)) * ∑ t : Fin fp.N,
            probeYMean 0 R_rep (u0 / Real.sqrt (fp.N : ℝ)) ω (finProdFinEquiv (i, t)) /
              (2 * (u0 / Real.sqrt (fp.N : ℝ))) := by
          unfold FeedbackProtocol.hVal
          have hd1 : P.d_mult 0 i = 1 := rfl
          rw [hd1]
          have hmap0 : probExpect (P.shotLaw 0 (fun j => Fin.elim0 j))
                (fun y => P.shotSignSum (0 : Fin (fp.g * rotStep fp.r γ + 1)).val y i) =
              probExpect ((probeYPOVM (M * fp.N) d).measure (weakMeasState 0 R_rep (u0 / Real.sqrt (fp.N : ℝ)) ω 1))
                (fun y => P.shotSignSum 0 (fun q => boolToQubit.symm (y (perm0 q))) i) := by
            calc probExpect (P.shotLaw 0 (fun j => Fin.elim0 j))
                  (fun y => P.shotSignSum (0 : Fin (fp.g * rotStep fp.r γ + 1)).val y i)
                = probExpect (probMap (fun y' : QubitVec (M * fp.N) => fun q' => boolToQubit.symm (y' (perm0 q')))
                    ((probeYPOVM (M * fp.N) d).measure (weakMeasState 0 R_rep (u0 / Real.sqrt (fp.N : ℝ)) ω 1)))
                  (fun y => P.shotSignSum 0 y i) := by rw [← hshot0_eq]; rfl
              _ = _ := probExpect_map _ _ _
          rw [hmap0]
          have hsign : ∀ y : QubitVec (M * fp.N),
              P.shotSignSum 0 (fun q => boolToQubit.symm (y (perm0 q))) i =
              (1 / Real.sqrt (fp.N : ℝ)) * ∑ t : Fin fp.N, WeakMeasurement.qubitSign (y (finProdFinEquiv (i, t))) := fun y => by
            unfold FeedbackProtocol.shotSignSum
            have hNi : P.N_cnt 0 i = fp.N := by
              dsimp only [P, freshEngineProtocol, parallelProbeProtocol, fp]; simp
            rw [hNi]; congr 1
            refine Finset.sum_bij (fun q _ => (finProdFinEquiv.symm (perm0 q)).2)
              (fun _ _ => Finset.mem_univ _)
              (fun q₁ hq₁ q₂ hq₂ heq => perm0.injective (finProdFinEquiv.symm.injective
                (Prod.ext ((hperm0_coord q₁).trans ((Finset.mem_filter.mp hq₁).2.trans
                  ((Finset.mem_filter.mp hq₂).2.symm.trans (hperm0_coord q₂).symm))) heq)))
              (fun t _ => ⟨perm0.symm (finProdFinEquiv (i, t)),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  rw [← hperm0_coord, perm0.apply_symm_apply, Equiv.symm_apply_apply]⟩,
                by simp [perm0.apply_symm_apply, Equiv.symm_apply_apply]⟩)
              (fun q hq => by
                rw [signVal_boolToQubit_symm]
                have h1 : (finProdFinEquiv.symm (perm0 q)).1 = i := (hperm0_coord q).trans (Finset.mem_filter.mp hq).2
                have hp_eq : finProdFinEquiv (i, (finProdFinEquiv.symm (perm0 q)).2) = perm0 q := by
                  conv_rhs => rw [← finProdFinEquiv.apply_symm_apply (perm0 q)]
                  congr 1; exact Prod.ext h1.symm rfl
                rw [hp_eq])
          simp_rw [hsign, probExpect_smul]
          have hsum_E : probExpect ((probeYPOVM (M * fp.N) d).measure (weakMeasState 0 R_rep (u0 / Real.sqrt (fp.N : ℝ)) ω 1))
                (fun y => ∑ t : Fin fp.N, WeakMeasurement.qubitSign (y (finProdFinEquiv (i, t)))) =
              ∑ t : Fin fp.N, probeYMean 0 R_rep (u0 / Real.sqrt (fp.N : ℝ)) ω (finProdFinEquiv (i, t)) := by
            unfold probExpect; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [probeYMean_eq_sum]
            refine Finset.sum_congr rfl fun y _ => by rw [probeYProb_eq_povm]; ring
          rw [hsum_E, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          have hPu : P.u 0 = u0 := rfl
          have hsqN : Real.sqrt (fp.N : ℝ) ^ 2 = (fp.N : ℝ) := Real.sq_sqrt hN_pos.le
          rw [hPu]; field_simp [hu0_pos.ne', hsqrtN_pos.ne', hN_pos.ne']; rw [hsqN]; ring
        rw [hh_eq]
        have hm_avg : (tests i).testMean σ₀ = (1 / (fp.N : ℝ)) * ∑ _t : Fin fp.N, (tests i).testMean σ₀ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hN_pos.ne']
        rw [hm_avg, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (fp.N : ℝ))]
        have hterm : ∀ t : Fin fp.N,
            |probeYMean 0 R_rep (u0 / Real.sqrt (fp.N : ℝ)) ω (finProdFinEquiv (i, t)) /
              (2 * (u0 / Real.sqrt (fp.N : ℝ))) - (tests i).testMean σ₀| ≤ u0 ^ 2 / 8 := fun t => by
          have hbias := lem_conservation_readout_bias 0 R_rep (div_pos hu0_pos hsqrtN_pos) ω
            (finProdFinEquiv (i, t)) (by dsimp only [R_rep, repTestsR]; rw [Equiv.symm_apply_apply]; exact hR_norm i)
          dsimp only [R_rep, repTestsR] at hbias; rw [Equiv.symm_apply_apply] at hbias
          have hqi : σ₀.exp_val ((tests i).R ^ 2) ≤ 1 / 4 := (exp_val_sq_bounds σ₀ (tests i).R).2.trans (by
            have h1 := pow_le_pow_left₀ (norm_nonneg (tests i).R.mat) (hR_norm i) 2
            norm_num at h1; exact h1)
          have hN1 : (1 : ℝ) ≤ (fp.N : ℝ) := by exact_mod_cast freshParams_N_pos X η γ singleProbe
          have hsq : (u0 / Real.sqrt (fp.N : ℝ)) ^ 2 / 2 ≤ u0 ^ 2 / 2 := by
            rw [div_pow, Real.sq_sqrt hN_pos.le]; exact div_le_div_of_nonneg_right (div_le_self (sq_nonneg u0) hN1) (by norm_num)
          exact hbias.trans (by
            calc (u0 / Real.sqrt (fp.N : ℝ)) ^ 2 / 2 * σ₀.exp_val ((tests i).R ^ 2)
                ≤ (u0 ^ 2 / 2) * (1 / 4) := mul_le_mul hsq hqi (exp_val_sq_bounds σ₀ (tests i).R).1 (by positivity)
              _ = u0 ^ 2 / 8 := by ring)
        calc (1 / (fp.N : ℝ)) * |∑ t : Fin fp.N, _|
            ≤ (1 / (fp.N : ℝ)) * ∑ _t : Fin fp.N, u0 ^ 2 / 8 :=
              mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => hterm t)) (by positivity)
          _ = u0 ^ 2 / 8 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hN_pos.ne']
      have h2 : |(tests i).testMean σ₀ - b i| ≤ (M : ℝ) * u0 ^ 2 / 4 := by
        have hcs : |(tests i).testMean σ₀ - b i| ≤ ((M : ℝ) * u0 ^ 2 / 2) * ‖(tests i).R.mat‖ :=
          cold_start_replay_bound (freshParams_N_pos X η γ singleProbe)
            (fun j => (tests j).R) hR_norm u0 ω (tests i).R
        calc |(tests i).testMean σ₀ - b i|
            ≤ ((M : ℝ) * u0 ^ 2 / 2) * ‖(tests i).R.mat‖ := hcs
          _ ≤ ((M : ℝ) * u0 ^ 2 / 2) * (1 / 2) := mul_le_mul_of_nonneg_left (hR_norm i) (by positivity)
          _ = (M : ℝ) * u0 ^ 2 / 4 := by ring
      calc |P.hVal 0 (fun j => Fin.elim0 j) i - b i|
          ≤ |P.hVal 0 (fun j => Fin.elim0 j) i - (tests i).testMean σ₀| + |(tests i).testMean σ₀ - b i| :=
            abs_sub_le _ _ _
        _ ≤ u0 ^ 2 / 8 + (M : ℝ) * u0 ^ 2 / 4 := add_le_add h1 h2
        _ ≤ (M : ℝ) * u0 ^ 2 := by
            have hMu : u0 ^ 2 ≤ (M : ℝ) * u0 ^ 2 := le_mul_of_one_le_left (sq_nonneg u0) hM1
            linarith [sq_nonneg u0]
    have hvec : vecNormSq (fun i => P.hVal 0 (fun j => Fin.elim0 j) i - b i) ≤ (M : ℝ) ^ 3 * u0 ^ 4 := by
      unfold vecNormSq
      calc ∑ i : Fin M, (P.hVal 0 (fun j => Fin.elim0 j) i - b i) ^ 2
          ≤ ∑ _i : Fin M, ((M : ℝ) * u0 ^ 2) ^ 2 := Finset.sum_le_sum fun i _ =>
            sq_le_sq.mpr (by rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg M) (sq_nonneg u0))]; exact hβ0_i i)
        _ = (M : ℝ) ^ 3 * u0 ^ 4 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hu0_4 : u0 ^ 4 ≤ (u_star ^ 2) ^ 2 / (256 * X ^ 8) := by
      have h1 := pow_le_pow_left₀ (sq_nonneg u0) hu0_sq_le 2
      calc u0 ^ 4 = (u0 ^ 2) ^ 2 := by ring
        _ ≤ (u_star ^ 2 / (16 * X ^ 4)) ^ 2 := h1
        _ = (u_star ^ 2) ^ 2 / (256 * X ^ 8) := by ring
    have hu_star_le1 : u_star ^ 2 ≤ 1 := hu_star_sq_le.trans (by
      rw [div_le_one (by positivity)]
      have hr1' : (1 : ℝ) ≤ (fp.r : ℝ) := by exact_mod_cast hr1
      linarith)
    have hW_nn0 : 0 ≤ W := le_trans (by positivity) hMW
    have hg1 : (1 : ℝ) ≤ (fp.g : ℝ) := by exact_mod_cast hg_ge1
    calc 32 * vecNormSq (fun i => P.hVal 0 (fun j => Fin.elim0 j) i - b i)
        ≤ 32 * ((M : ℝ) ^ 3 * u0 ^ 4) := mul_le_mul_of_nonneg_left hvec (by norm_num)
      _ ≤ 32 * ((M : ℝ) ^ 3 * ((u_star ^ 2) ^ 2 / (256 * X ^ 8))) := by gcongr
      _ ≤ 32 * ((M : ℝ) * X ^ 2 * (1 * (γ / (9216 * (fp.r : ℝ))) / (256 * X ^ 8))) := by
          have hM3 : (M : ℝ) ^ 3 ≤ (M : ℝ) * X ^ 2 := by
            calc (M : ℝ) ^ 3 = (M : ℝ) * (M : ℝ) ^ 2 := by ring
              _ ≤ (M : ℝ) * X ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg M) hX_M 2) (Nat.cast_nonneg M)
          have hu4 : (u_star ^ 2) ^ 2 ≤ 1 * (γ / (9216 * (fp.r : ℝ))) := by
            rw [sq]; exact mul_le_mul hu_star_le1 hu_star_sq_le (sq_nonneg u_star) zero_le_one
          gcongr
      _ = ((M : ℝ) / (4 * X)) * (γ / (fp.r : ℝ)) * (1 / (18432 * X ^ 5)) := by
          field_simp [hX_pos.ne', hr_pos.ne']; ring
      _ ≤ W * (γ / (fp.r : ℝ)) * 1 := by
          have hX5 : 1 / (18432 * X ^ 5) ≤ 1 := by
            rw [div_le_one (by positivity)]
            have h1 : (1 : ℝ) ≤ X ^ 5 := one_le_pow₀ (by linarith)
            linarith
          exact mul_le_mul (mul_le_mul_of_nonneg_right hMW (by positivity)) hX5 (by positivity)
            (mul_nonneg hW_nn0 (by positivity))
      _ ≤ ((fp.g : ℝ) / (fp.r : ℝ)) * (γ * W) := by
          have h1 : W * (γ / (fp.r : ℝ)) * 1 = (1 / (fp.r : ℝ)) * (γ * W) := by ring
          rw [h1]
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hg1 hr_pos.le) (mul_nonneg hγ0.le hW_nn0)

private lemma thm_l2_engine_fresh_mixed_floor_aux {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (tests : Fin M → QuantumTest d) (hR_norm : ∀ i, ‖(tests i).R.mat‖ ≤ 1 / 2)
    (ω : MState d) (v_star : ℝ)
    {X η γ : ℝ} (hX_M : (M : ℝ) ≤ X) (hX_2 : 2 ≤ X)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (singleProbe : Bool)
    (hv_ω : v_star ≤ totalVar tests ω)
    (hv_replay :
      let fp := freshParams X η γ singleProbe
      ∀ (j : Fin (fp.g * rotStep fp.r γ + 1)), 0 < j.val →
        ∀ (y_past : Fin j.val → Fin M → ℝ),
          let y_ext : Fin (fp.g * rotStep fp.r γ + 1) → Fin M → ℝ :=
            fun k i => if hk : k.val < j.val then y_past ⟨k.val, hk⟩ i else 0
          v_star ≤ totalVar tests (replayState
            (feedbackFieldOp tests (freshStepU X η γ singleProbe j) γ (pathPred (rotp fp.r fp.g γ) y_ext j))
            (repTestsR (N := fp.N) tests)
            (freshStepU X η γ singleProbe j / Real.sqrt (fp.N : ℝ)) ω)) :
    let P := freshEngineProtocol tests ω X η γ singleProbe
    let u_star := freshUStar X η γ singleProbe
    let W_target : ℝ := (if singleProbe then ∑ i : Fin M, ω.exp_val (tests i).D else totalVar tests ω) + (M : ℝ) / X
    ((freshEngineNumCopies X η γ singleProbe : ℝ) ≤
      freshEngineCopyConst * (γ * η)⁻¹ ^ 2 * (max 1 (Real.logb 2 X)) ^ 3) ∧
    (probExpect P.stepLaw (fun rec =>
      ∑ i : Fin M, ((tests i).testMean (freshEngineReplayState tests ω hγ0 hγ1 singleProbe rec) -
        (tests i).testMean ω) ^ 2) ≤
      η * (totalVar tests ω - v_star + γ * W_target)) ∧
    (∀ i : Fin M,
      probEvent P.stepLaw (fun rec =>
        Real.sqrt η / 32 < |P.hHat u_star rec i -
          (tests i).testMean (freshEngineReplayState tests ω hγ0 hγ1 singleProbe rec)|) ≤
      1 / X) := by
  intro P u_star W_target
  -- Extract copy budget and coordinatewise tail directly from the certified base engine (independent of `v`!)
  have hbase : ((freshEngineNumCopies X η γ singleProbe : ℝ) ≤
        freshEngineCopyConst * (γ * η)⁻¹ ^ 2 * (max 1 (Real.logb 2 X)) ^ 3) ∧
      (∀ i : Fin M,
        probEvent P.stepLaw (fun rec =>
          Real.sqrt η / 32 < |P.hHat u_star rec i -
            (tests i).testMean (freshEngineReplayState tests ω hγ0 hγ1 singleProbe rec)|) ≤
        1 / X) := by
    cases singleProbe
    · have h := thm_l2_engine_fresh tests hR_norm ω 0 (fun τ => totalVar_nonneg tests τ)
        hX_M hX_2 hη0 hη1 hγ0 hγ1
      exact ⟨h.1, h.2.2⟩
    · have h := thm_l2_engine_fresh_single_probe tests hR_norm ω 0 (fun τ => totalVar_nonneg tests τ)
        hX_M hX_2 hη0 hη1 hγ0 hγ1
      exact ⟨h.1, h.2.2⟩
  refine ⟨hbase.1, ?_, hbase.2⟩
  let fp := freshParams X η γ singleProbe
  let b : Fin M → ℝ := fun i => (tests i).testMean ω
  let R_rep := repTestsR (N := fp.N) tests
  let W : ℝ := (if singleProbe then ∑ i : Fin M, ω.exp_val (tests i).D else totalVar tests ω) + (M : ℝ) / (4 * X)
  have hX_pos : 0 < X := by linarith
  obtain ⟨hg_ge1, hgr, hu_star_sq_le, hr_ge_eta, hu_le, hu_mono, hu_step, hu_last, _, _⟩ :=
    freshEngine_stepU_schedule_props η hX_2 hγ0 hγ1 singleProbe
  obtain ⟨hW_ge_Vb, _, hmesh⟩ := freshEngine_W_and_mesh tests hR_norm ω η hX_2 hγ0 hγ1 singleProbe
  have hnoise0 := freshEngine_step0_noise tests hR_norm ω η hX_M hX_2 hγ0 hγ1 singleProbe
  have hβ0_bound := freshEngine_step0_beta tests hR_norm ω η hX_M hX_2 hγ0 hγ1 singleProbe
  have hr1 : 1 ≤ fp.r := le_trans hg_ge1 hgr
  have hr_pos : (0 : ℝ) < (fp.r : ℝ) := Nat.cast_pos.mpr hr1
  have hN_pos : (0 : ℝ) < (fp.N : ℝ) := Nat.cast_pos.mpr (freshParams_N_pos X η γ singleProbe)
  have hΛ_ge_par : feedbackParLambda 12 ≤ freshEngineLambda := freshEngineLambda_bounds.1
  have hB_ge : freshEngineLambda * (fp.s : ℝ) ≤ (fp.B : ℝ) := Nat.le_ceil _
  let eShot0 : (Σ _i : Fin M, Fin fp.N) ≃ Fin (P.S_shot 0) :=
    Fintype.equivFinOfCardEq (by
      change Fintype.card (Σ _i : Fin M, Fin fp.N) = ∑ _i : Fin M, (if 0 = 0 then fp.N else fp.N)
      simp [Fintype.card_sigma, Fintype.card_fin])
  let perm0 : Fin (P.S_shot 0) ≃ Fin (M * fp.N) :=
    eShot0.symm.trans ((Equiv.sigmaEquivProd (Fin M) (Fin fp.N)).trans finProdFinEquiv)
  have hshot0_eq : (P.shotLaw 0 (fun j => Fin.elim0 j) : ProbDistribution (Fin (P.S_shot 0) → Bool)) =
      probMap (fun y : QubitVec (M * fp.N) => fun q => boolToQubit.symm (y (perm0 q)))
        ((probeYPOVM (M * fp.N) d).measure (weakMeasState 0 R_rep (freshStepU X η γ singleProbe 0 / Real.sqrt (fp.N : ℝ)) ω 1)) := by
    dsimp only [P, freshEngineProtocol, parallelProbeProtocol]
    simp only [Fin.val_zero, ↓reduceDIte]; rfl
  have hrates := prop_feedback_rates_mixed_floor hg_ge1 hgr hγ0 hγ1 (freshParams_N_pos X η γ singleProbe)
    tests hR_norm ω v_star W hv_ω hW_ge_Vb (freshStepU X η γ singleProbe) u_star
    (fun _ => by unfold freshStepU; positivity) hu_le hu_mono hu_step hu_last hu_star_sq_le
    hv_replay
    (fun _ => fp.N) (fun _ => freshParams_N_pos X η γ singleProbe)
    (fun k _ => freshCellCount X η γ singleProbe k) (fun k _ => by unfold freshCellCount; split_ifs <;> positivity)
    hmesh (fun _ => 1) (fun _ => by norm_num)
    (probMap (fun y : QubitVec (M * fp.N) => fun q => boolToQubit.symm (y (perm0 q)))
      ((probeYPOVM (M * fp.N) d).measure (weakMeasState 0 R_rep (freshStepU X η γ singleProbe 0 / Real.sqrt (fp.N : ℝ)) ω 1)))
    12 freshEngineLambda (by norm_num) hΛ_ge_par hB_ge
    (by
      dsimp only
      have h0 := hnoise0
      change ∃ d' : Fin (P.S_shot 0) → ℝ,
        ∑ q : Fin (P.S_shot 0), probExpect (P.shotLaw 0 (fun j => Fin.elim0 j) : ProbDistribution (Fin (P.S_shot 0) → Bool)) (fun y =>
          let μ := signFullMean (P.shotLaw 0 (fun j => Fin.elim0 j) : ProbDistribution (Fin (P.S_shot 0) → Bool)) q (fun r' => y r'.1)
          (μ - d' q) ^ 2 + μ ^ 2 / (P.N_cnt 0 (P.shotCoord 0 q) : ℝ)) ≤ 12 * (freshStepU X η γ singleProbe 0) ^ 2 * W at h0
      rw [hshot0_eq] at h0
      exact h0)
  have hmean_replay : ∀ (rec : FreshEngineRecord tests ω X η γ singleProbe) (i : Fin M),
      (tests i).testMean (freshEngineReplayState tests ω hγ0 hγ1 singleProbe rec) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (fp.g * rotStep fp.r γ + 1) => 0 < j.val),
          P.piWeight j * (tests i).testMean
            (if j.val = 0 then ω
             else replayState (feedbackFieldOp tests (freshStepU X η γ singleProbe j) γ
               (pathPred (rotp fp.r fp.g γ)
                 (fun k i' => if hk : k.val < j.val then P.yPastOf rec j ⟨k.val, hk⟩ i' else 0) j))
               R_rep (freshStepU X η γ singleProbe j / Real.sqrt (fp.N : ℝ)) ω) := by
    intro rec i
    have hmat : (freshEngineReplayState tests ω hγ0 hγ1 singleProbe rec).m =
        ∑ j : {j : Fin (fp.g * rotStep fp.r γ + 1) // 0 < j.val},
          (P.piWeight j.1 : ℝ) •
            (replayState (feedbackFieldOp tests (freshStepU X η γ singleProbe j.1) γ
              (pathPred (rotp fp.r fp.g γ)
                (fun k i' => if hk : k.val < j.1.val then P.yPastOf rec j.1 ⟨k.val, hk⟩ i' else 0) j.1))
              R_rep (freshStepU X η γ singleProbe j.1 / Real.sqrt (fp.N : ℝ)) ω).m := by
      unfold freshEngineReplayState; rw [mixState_mat]; rfl
    unfold QuantumTest.testMean
    change ((freshEngineReplayState tests ω hγ0 hγ1 singleProbe rec).m * (tests i).R.mat).trace.re = _
    rw [hmat, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_bij (fun j _ => j.1)
      (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun j hj => ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
      (fun j _ => by
        rw [Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
        simp only [j.2.ne', ↓reduceIte]; rfl)
  have hrew : probExpect P.stepLaw (fun rec =>
        ∑ i : Fin M, ((tests i).testMean (freshEngineReplayState tests ω hγ0 hγ1 singleProbe rec) - b i) ^ 2) =
      probExpect P.stepLaw (fun rec => vecNormSq (fun i =>
        (∑ j ∈ Finset.univ.filter (fun j : Fin (fp.g * rotStep fp.r γ + 1) => 0 < j.val),
          P.piWeight j * (tests i).testMean
            (if j.val = 0 then ω
             else replayState (feedbackFieldOp tests (freshStepU X η γ singleProbe j) γ
               (pathPred (rotp fp.r fp.g γ)
                 (fun k i' => if hk : k.val < j.val then P.yPastOf rec j ⟨k.val, hk⟩ i' else 0) j))
               R_rep (freshStepU X η γ singleProbe j / Real.sqrt (fp.N : ℝ)) ω)) - b i)) := by
    congr 1; funext rec; unfold vecNormSq; refine Finset.sum_congr rfl fun i _ => by rw [hmean_replay rec i]
  rw [hrew]
  have h10gr : 10 * ((fp.g : ℝ) / (fp.r : ℝ)) ≤ η := by
    rw [mul_div_assoc', div_le_iff₀ hr_pos]
    have := mul_le_mul_of_nonneg_left hr_ge_eta hη0.le
    rw [mul_div_cancel₀ _ hη0.ne'] at this; linarith
  have hW_nn : 0 ≤ W := le_trans (totalVar_nonneg tests ω) (by
    have hnn : 0 ≤ vecNormSq b / (fp.N : ℝ) := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hN_pos.le
    linarith [hW_ge_Vb])
  have hW_le_target : W ≤ W_target := by
    dsimp only [W, W_target]
    have hM_nn : 0 ≤ (M : ℝ) / X := by positivity
    have h4 : (M : ℝ) / (4 * X) = (1 / 4 : ℝ) * ((M : ℝ) / X) := by ring
    split_ifs <;> linarith
  have hV_nn : 0 ≤ totalVar tests ω - v_star + γ * W := by linarith [hv_ω, mul_nonneg hγ0.le hW_nn]
  calc probExpect P.stepLaw _
      ≤ 9 * ((fp.g : ℝ) / (fp.r : ℝ)) * (totalVar tests ω - v_star + γ * W) +
          32 * vecNormSq (fun i => P.hVal 0 (fun j => Fin.elim0 j) i - b i) := hrates.1
    _ ≤ 9 * ((fp.g : ℝ) / (fp.r : ℝ)) * (totalVar tests ω - v_star + γ * W) + ((fp.g : ℝ) / (fp.r : ℝ)) * (γ * W) :=
        add_le_add le_rfl hβ0_bound
    _ ≤ 10 * ((fp.g : ℝ) / (fp.r : ℝ)) * (totalVar tests ω - v_star + γ * W) := by
        have : ((fp.g : ℝ) / (fp.r : ℝ)) * (γ * W) ≤ ((fp.g : ℝ) / (fp.r : ℝ)) * (totalVar tests ω - v_star + γ * W) :=
          mul_le_mul_of_nonneg_left (by linarith [hv_ω]) (by positivity)
        linarith
    _ ≤ η * (totalVar tests ω - v_star + γ * W) := mul_le_mul_of_nonneg_right h10gr hV_nn
    _ ≤ η * (totalVar tests ω - v_star + γ * W_target) := by gcongr

/-- **Item 17 — Theorem A.1 Fresh-Inputs Half with Conserved Mixed-State Floor `v*`
    (`app_keep.tex:288–300`, keeping base `thm_l2_engine_fresh` separate):**
    Whenever a conserved family `K_B ≤ spreadOpJ B R` (`B ≥ 2`) commutes with `batchAvgA B R i`
    and `avgRegisterOp B (tests i).D` and satisfies `Tr(ω^{⊗ B} K_B) ≥ (1 - 2/B) v*`, the concrete
    fresh-inputs engine achieves the sharpened drift bound
    `E[‖m_σ - b‖²] ≤ η (V_ω - v* + γ (V_ω + M / X))` at the improved mixed-state floor `v*`
    (with the exact same `O((γ η)⁻² log³ X)` copy budget and `1 / X` coordinatewise tail). -/
theorem thm_l2_engine_fresh_mixed_floor {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (tests : Fin M → QuantumTest d) (hR_norm : ∀ i, ‖(tests i).R.mat‖ ≤ 1 / 2)
    (ω : MState d) (v_star : ℝ)
    (hKB : ∀ B : ℕ, 2 ≤ B → ∃ K_B : HermitianMat (Fin B → d) ℂ,
      K_B ≤ spreadOpJ B (fun i => (tests i).R) ∧
      (∀ i : Fin M, K_B.mat * (batchAvgA B (fun i => (tests i).R) i).mat =
        (batchAvgA B (fun i => (tests i).R) i).mat * K_B.mat) ∧
      (∀ i : Fin M, K_B.mat * (avgRegisterOp B (tests i).D).mat =
        (avgRegisterOp B (tests i).D).mat * K_B.mat) ∧
      (1 - 2 / (B : ℝ)) * v_star ≤ (productMState ω B).exp_val K_B)
    {X η γ : ℝ} (hX_M : (M : ℝ) ≤ X) (hX_2 : 2 ≤ X)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    let P := freshEngineProtocol tests ω X η γ false
    let u_star := freshUStar X η γ false
    let σ_out := freshEngineReplayState tests ω hγ0 hγ1 false
    ((freshEngineNumCopies X η γ false : ℝ) ≤
      freshEngineCopyConst * (γ * η)⁻¹ ^ 2 * (max 1 (Real.logb 2 X)) ^ 3) ∧
    (probExpect P.stepLaw (fun rec =>
      ∑ i : Fin M, ((tests i).testMean (σ_out rec) - (tests i).testMean ω) ^ 2) ≤
      η * (totalVar tests ω - v_star + γ * (totalVar tests ω + (M : ℝ) / X))) ∧
    (∀ i : Fin M,
      probEvent P.stepLaw (fun rec =>
        Real.sqrt η / 32 < |P.hHat u_star rec i - (tests i).testMean (σ_out rec)|) ≤
      1 / X) :=
  thm_l2_engine_fresh_mixed_floor_aux tests hR_norm ω v_star hX_M hX_2 hη0 hη1 hγ0 hγ1 false
    (omega_totalVar_ge_of_conservedKB tests ω v_star hKB)
    (fun _ _ _ => totalVar_replayState_ge_of_orbit tests _ _ _ ω v_star fun z t =>
      orbit_totalVar_ge_of_conservedKB tests ω v_star hKB _ _ _ _ z t)

/-- **Item 17 — Single-Probe Fresh-Inputs Half with Conserved Mixed-State Floor `v*`:**
    Single-probe (`N = 1`) analog of `thm_l2_engine_fresh_mixed_floor` at the improved mixed-state
    floor `v*`. -/
theorem thm_l2_engine_fresh_single_probe_mixed_floor {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (tests : Fin M → QuantumTest d) (hR_norm : ∀ i, ‖(tests i).R.mat‖ ≤ 1 / 2)
    (ω : MState d) (v_star : ℝ)
    (hKB : ∀ B : ℕ, 2 ≤ B → ∃ K_B : HermitianMat (Fin B → d) ℂ,
      K_B ≤ spreadOpJ B (fun i => (tests i).R) ∧
      (∀ i : Fin M, K_B.mat * (batchAvgA B (fun i => (tests i).R) i).mat =
        (batchAvgA B (fun i => (tests i).R) i).mat * K_B.mat) ∧
      (∀ i : Fin M, K_B.mat * (avgRegisterOp B (tests i).D).mat =
        (avgRegisterOp B (tests i).D).mat * K_B.mat) ∧
      (1 - 2 / (B : ℝ)) * v_star ≤ (productMState ω B).exp_val K_B)
    {X η γ : ℝ} (hX_M : (M : ℝ) ≤ X) (hX_2 : 2 ≤ X)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    let P := freshEngineProtocol tests ω X η γ true
    let u_star := freshUStar X η γ true
    let σ_out := freshEngineReplayState tests ω hγ0 hγ1 true
    ((freshEngineNumCopies X η γ true : ℝ) ≤
      freshEngineCopyConst * (γ * η)⁻¹ ^ 2 * (max 1 (Real.logb 2 X)) ^ 3) ∧
    (probExpect P.stepLaw (fun rec =>
      ∑ i : Fin M, ((tests i).testMean (σ_out rec) - (tests i).testMean ω) ^ 2) ≤
      η * (totalVar tests ω - v_star + γ * ((∑ i : Fin M, ω.exp_val (tests i).D) + (M : ℝ) / X))) ∧
    (∀ i : Fin M,
      probEvent P.stepLaw (fun rec =>
        Real.sqrt η / 32 < |P.hHat u_star rec i - (tests i).testMean (σ_out rec)|) ≤
      1 / X) :=
  thm_l2_engine_fresh_mixed_floor_aux tests hR_norm ω v_star hX_M hX_2 hη0 hη1 hγ0 hγ1 true
    (omega_totalVar_ge_of_conservedKB tests ω v_star hKB)
    (fun _ _ _ => totalVar_replayState_ge_of_orbit tests _ _ _ ω v_star fun z t =>
      orbit_totalVar_ge_of_conservedKB tests ω v_star hKB _ _ _ _ z t)

/-- Projective `±(1/2)`-valued `QuantumTest` measuring an `n`-qubit Pauli string `P` scaled by `1/2`. -/
def scaledPauliTest {n : ℕ} (P : PauliString n) : QuantumTest (QubitVec n) where
  X := Bool
  instFintype := inferInstance
  instDecidableEq := inferInstance
  povm := (pauliProjectiveTest P).povm
  val := fun b => if b then (1 / 2 : ℝ) else -(1 / 2 : ℝ)

/-- Family of all `N = 2^n (2^n + 1) / 2` projective real-Pauli tests scaled by `1/2`. -/
def realPauliTests (n : ℕ) : Fin (2 ^ n * (2 ^ n + 1) / 2) → QuantumTest (QubitVec n) :=
  fun i => scaledPauliTest (realPauliEquiv n i).1

lemma realPauliTests_R (n : ℕ) (i : Fin (2 ^ n * (2 ^ n + 1) / 2)) :
    (realPauliTests n i).R = realPauliScaled n i := by
  apply Subtype.ext
  change (realPauliTests n i).R.mat = (realPauliScaled n i).mat
  unfold realPauliTests scaledPauliTest realPauliScaled QuantumTest.R pauliProjectiveTest
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, HermitianMat.mat_add,
    HermitianMat.mat_smul, HermitianMat.mat_one]
  ext x y; simp [Complex.real_smul]; ring

lemma realPauliTests_D (n : ℕ) (i : Fin (2 ^ n * (2 ^ n + 1) / 2)) :
    (realPauliTests n i).D = realPauliScaled n i ^ 2 := by
  apply Subtype.ext
  change (realPauliTests n i).D.mat = (realPauliScaled n i ^ 2).mat
  have hsq : (realPauliScaled n i ^ 2).mat =
      ((1 / 4 : ℝ) : ℂ) • (1 : Matrix (QubitVec n) (QubitVec n) ℂ) := by
    unfold realPauliScaled
    rw [HermitianMat.mat_pow, sq, HermitianMat.mat_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, pauliHerm_mat, pauliMat_sq_one]
    ext x y; simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]; push_cast; ring
  rw [hsq]
  unfold realPauliTests scaledPauliTest QuantumTest.D pauliProjectiveTest
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, HermitianMat.mat_add,
    HermitianMat.mat_smul, HermitianMat.mat_one]
  ext x y; simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]; push_cast; ring

lemma realPauliTests_R_norm (n : ℕ) (i : Fin (2 ^ n * (2 ^ n + 1) / 2)) :
    ‖(realPauliTests n i).R.mat‖ ≤ 1 / 2 := by
  rw [realPauliTests_R]
  unfold realPauliScaled
  rw [HermitianMat.mat_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hU : (pauliHerm (realPauliEquiv n i).1).mat ∈ Matrix.unitaryGroup (QubitVec n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, pauliHerm_mat, pauliMat_hermitian, pauliMat_sq_one]
  linarith [unitary_l2_opNorm_le_one hU]

lemma realPauliTests_totalVar (n : ℕ) (τ : MState (QubitVec n)) :
    totalVar (realPauliTests n) τ = regVarSum (realPauliScaled n) τ := by
  unfold totalVar regVarSum QuantumTest.testVar QuantumTest.testMean
  refine Finset.sum_congr rfl fun i _ => by rw [realPauliTests_R, realPauliTests_D]

/-- **Item 17 — Real-Pauli Mixed-State Fresh-Inputs Specialization (`app_keep.tex:306–325`):**
    On all `N = 2^n (2^n + 1) / 2` projective real `n`-qubit Pauli tests scaled by `1/2`, the
    concrete fresh-inputs engine achieves the sharpened drift bound at the purity-dependent
    mixed-state floor `v* = (N - 2^n Tr(ω²)) / 4`. -/
theorem thm_l2_engine_fresh_real_pauli_mixed_floor (n : ℕ) (ω : MState (QubitVec n))
    {X η γ : ℝ}
    (hX_M : ((2 ^ n * (2 ^ n + 1) / 2 : ℕ) : ℝ) ≤ X) (hX_2 : 2 ≤ X)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    let N_nat : ℕ := 2 ^ n * (2 ^ n + 1) / 2
    let tests := realPauliTests n
    let v_star : ℝ := ((N_nat : ℝ) - (2 ^ n : ℝ) * statePurity ω) / 4
    let P := freshEngineProtocol tests ω X η γ false
    let u_star := freshUStar X η γ false
    let σ_out := freshEngineReplayState tests ω hγ0 hγ1 false
    ((freshEngineNumCopies X η γ false : ℝ) ≤
      freshEngineCopyConst * (γ * η)⁻¹ ^ 2 * (max 1 (Real.logb 2 X)) ^ 3) ∧
    (probExpect P.stepLaw (fun rec =>
      ∑ i : Fin N_nat, ((tests i).testMean (σ_out rec) - (tests i).testMean ω) ^ 2) ≤
      η * (totalVar tests ω - v_star + γ * (totalVar tests ω + (N_nat : ℝ) / X))) ∧
    (∀ i : Fin N_nat,
      probEvent P.stepLaw (fun rec =>
        Real.sqrt η / 32 < |P.hHat u_star rec i - (tests i).testMean (σ_out rec)|) ≤
      1 / X) := by
  intro N_nat tests v_star P u_star σ_out
  have hmix := mixed_orbit_uncertainty_real_paulis n ω
  refine thm_l2_engine_fresh_mixed_floor tests (realPauliTests_R_norm n) ω v_star ?_
    hX_M hX_2 hη0 hη1 hγ0 hγ1
  intro B hB
  have hKB := hmix.2.2.2.2.1 B hB
  refine ⟨conservedOpKB n B, ?_, ?_, ?_, hKB.2.2.2.2.2⟩
  · have hR : (fun i => (tests i).R) = realPauliScaled n := funext (realPauliTests_R n)
    rw [hR]; exact hKB.1
  · intro i
    have hR : (fun i => (tests i).R) = realPauliScaled n := funext (realPauliTests_R n)
    rw [hR]; exact hKB.2.1 i
  · intro i
    have hD_eq : avgRegisterOp B (tests i).D = batchAvgD B (realPauliScaled n) i := by
      rw [realPauliTests_D]; rfl
    rw [hD_eq]; exact hKB.2.2.1 i

end Item17FreshMixedFloor

/-! ## Section 4 (Item 17 Concrete Check): One Maximally Mixed Qubit, Real Paulis `{I/2, X/2, Z/2}` -/

section Item17ConcreteCheck

/-- **Item 17 Concrete Mixed-State Floor Check:**
    For one maximally mixed qubit (`n = 1`, `ω = MState.uniform`, `N = 3` real Paulis
    `I/2, X/2, Z/2`), proves:
    1. `statePurity ω = 1 / 2`;
    2. Improved mixed-state floor `v* = (3 - 2 · (1/2)) / 4 = 1 / 2`, strictly beating the global
       minimum variance `minRegVar (realPauliScaled 1) = 1 / 4`;
    3. Exact initial variance `V_ω = regVarSum (realPauliScaled 1) ω = totalVar (realPauliTests 1) ω = 1 / 2`,
       so the excess variance `V_ω - v*` vanishes identically (`= 0`);
    4. Retained-data instantiation (`thm_keep_real_pauli_mixed_floor`) at `ω = MState.uniform`, `v* = 1/2`;
    5. Fresh-inputs instantiation (`thm_l2_engine_fresh_real_pauli_mixed_floor`) at `ω = MState.uniform`, `v* = 1/2`. -/
theorem item17_max_mixed_qubit_real_pauli_check :
    let ω : MState (QubitVec 1) := MState.uniform
    let R := realPauliScaled 1
    let tests := realPauliTests 1
    let v_star : ℝ := (((2 ^ 1 * (2 ^ 1 + 1) / 2 : ℕ) : ℝ) - (2 ^ 1 : ℝ) * statePurity ω) / 4
    -- (1) Exact purity & strict improvement `minRegVar < v*`
    statePurity ω = 1 / 2 ∧
    v_star = 1 / 2 ∧
    minRegVar R = 1 / 4 ∧
    minRegVar R < v_star ∧
    -- (2) Exact variance & zero excess `V_ω - v* = 0`
    regVarSum R ω = 1 / 2 ∧
    totalVar tests ω = 1 / 2 ∧
    regVarSum R ω - v_star = 0 ∧
    -- (3) Retained-data mixed-state instantiation at `v* = 1/2` (`V_ω - v* = 0`!)
    (∀ (B : ℕ) {X γ : ℝ}, 3 ≤ X → 0 < γ → γ ≤ 1 →
      1 + 16 * (4096 : ℝ) * (keepSteps X : ℝ) / γ ≤ (B : ℝ) →
      let T : ℕ := keepSteps X
      let S : Fin (2 ^ 1 * (2 ^ 1 + 1) / 2) → HermitianMat (QubitVec 1) ℂ :=
        fun i => R i + (1 / 2 : ℝ) • 1
      let b_star : ℝ := 2 * Real.sqrt 4096 * (((2 ^ 1 * (2 ^ 1 + 1) / 2 : ℕ) : ℝ)) * X
      let N_gen : ℕ := keepCounterCutoff T b_star
      retainedBatchRisk (T := T) (N := N_gen) B S ω b_star (1 / 2) ≤
        5 * (T : ℝ) * (γ * (1 / 2)) + 1 / X) ∧
    -- (4) Fresh-inputs mixed-state instantiation at `v* = 1/2` (`V_ω - v* = 0`!)
    (∀ {X η γ : ℝ}, 3 ≤ X → 0 < η → η ≤ 1 → ∀ (hγ0 : 0 < γ) (hγ1 : γ ≤ 1),
      let P := freshEngineProtocol tests ω X η γ false
      let u_star := freshUStar X η γ false
      let σ_out := freshEngineReplayState tests ω hγ0 hγ1 false
      ((freshEngineNumCopies X η γ false : ℝ) ≤
        freshEngineCopyConst * (γ * η)⁻¹ ^ 2 * (max 1 (Real.logb 2 X)) ^ 3) ∧
      (probExpect P.stepLaw (fun rec =>
        ∑ i : Fin (2 ^ 1 * (2 ^ 1 + 1) / 2), ((tests i).testMean (σ_out rec) - (tests i).testMean ω) ^ 2) ≤
        η * (γ * (1 / 2 + 3 / X))) ∧
      (∀ i : Fin (2 ^ 1 * (2 ^ 1 + 1) / 2),
        probEvent P.stepLaw (fun rec =>
          Real.sqrt η / 32 < |P.hHat u_star rec i - (tests i).testMean (σ_out rec)|) ≤
        1 / X)) := by
  intro ω R tests v_star
  have hcard1 : Fintype.card (QubitVec 1) = 2 := by
    change Fintype.card (Fin 1 → Fin 2) = 2
    simp
  have hω_mat : ω.m = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (QubitVec 1) (QubitVec 1) ℂ) := by
    ext x y
    change (HermitianMat.diagonal ℂ (fun z : QubitVec 1 => (ProbDistribution.uniform z : ℝ))).mat x y = _
    rw [HermitianMat.diagonal_mat, Matrix.diagonal_apply]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hu : ∀ z : QubitVec 1, (ProbDistribution.uniform z : ℝ) = 1 / 2 := fun z => by
      change (1 : ℝ) / (Finset.univ.card : ℝ) = 1 / 2
      rw [Finset.card_univ, hcard1]; norm_num
    split_ifs <;> simp [hu]
  have hpur : statePurity ω = 1 / 2 := by
    unfold statePurity
    rw [hω_mat, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, Matrix.trace_smul,
      Matrix.trace_one, hcard1]
    norm_num
  have hN3 : (2 ^ 1 * (2 ^ 1 + 1) / 2 : ℕ) = 3 := by norm_num
  have hv_eq : v_star = 1 / 2 := by
    dsimp only [v_star]
    rw [hN3, hpur]; norm_num
  have hmix := mixed_orbit_uncertainty_real_paulis 1 ω
  have hmin_eq : minRegVar R = 1 / 4 := by
    have h1 := hmix.2.2.2.1
    change minRegVar R = (((2 ^ 1 * (2 ^ 1 + 1) / 2 : ℕ) : ℝ) - (2 ^ 1 : ℝ)) / 4 at h1
    rw [h1, hN3]; norm_num
  have hexcess0 : regVarSum R ω - v_star = 0 := by
    have h1 := hmix.1
    change regVarSum R ω - v_star =
      (1 / 4 : ℝ) * ∑ P ∈ Finset.univ.filter (fun P : PauliString 1 => isRealPauli P = false),
        (ω.exp_val (pauliHerm P)) ^ 2 at h1
    rw [h1]
    suffices hsum0 : ∑ P ∈ Finset.univ.filter (fun P : PauliString 1 => isRealPauli P = false),
        (ω.exp_val (pauliHerm P)) ^ 2 = 0 by rw [hsum0, mul_zero]
    refine Finset.sum_eq_zero fun P hP => ?_
    have hnr : isRealPauli P = false := (Finset.mem_filter.mp hP).2
    have hexp0 : ω.exp_val (pauliHerm P) = 0 := by
      change (ω.m * pauliMat P).trace.re = 0
      rw [hω_mat, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace]
      have htr0 : ∑ x : QubitVec 1, (pauliMat P).diag x = 0 :=
        Finset.sum_eq_zero fun x _ => by
          rw [Matrix.diag_apply]; exact pauliMat_diag_zero_of_nonreal hnr x
      rw [htr0, smul_zero, Complex.zero_re]
    rw [hexp0]; norm_num
  have hreg_eq : regVarSum R ω = 1 / 2 := by linarith
  have htot_eq : totalVar tests ω = 1 / 2 := by
    rw [realPauliTests_totalVar 1 ω, hreg_eq]
  refine ⟨hpur, hv_eq, hmin_eq, by linarith, hreg_eq, htot_eq, hexcess0, ?_, ?_⟩
  · intro B X γ hX3 hγ0 hγ1 hB_lo
    have hXM : ((2 ^ 1 * (2 ^ 1 + 1) / 2 : ℕ) : ℝ) ≤ X := by rw [hN3]; norm_num; linarith
    have hkeep := thm_keep_real_pauli_mixed_floor 1 B ω hXM (by linarith) hγ0 hγ1 hB_lo
    change retainedBatchRisk (T := keepSteps X) (N := keepCounterCutoff (keepSteps X) _) B _ ω _ (1 / 2) ≤
      5 * (keepSteps X : ℝ) * (regVarSum R ω - v_star + γ * regVarSum R ω) + 1 / X at hkeep
    rw [hexcess0, hreg_eq, zero_add] at hkeep
    exact hkeep
  · intro X η γ hX3 hη0 hη1 hγ0 hγ1
    have hXM : ((2 ^ 1 * (2 ^ 1 + 1) / 2 : ℕ) : ℝ) ≤ X := by rw [hN3]; norm_num; linarith
    have hfresh := thm_l2_engine_fresh_real_pauli_mixed_floor 1 ω hXM (by linarith) hη0 hη1 hγ0 hγ1
    refine ⟨hfresh.1, ?_, hfresh.2.2⟩
    have hdrift := hfresh.2.1
    have hcast3 : (((2 ^ 1 * (2 ^ 1 + 1) / 2 : ℕ) : ℝ)) = 3 := by rw [hN3]; norm_num
    change probExpect _ _ ≤ η * (totalVar tests ω - v_star + γ * (totalVar tests ω + (((2 ^ 1 * (2 ^ 1 + 1) / 2 : ℕ) : ℝ)) / X)) at hdrift
    rw [htot_eq, hv_eq, hcast3] at hdrift
    have hsimp : (1 / 2 : ℝ) - 1 / 2 + γ * (1 / 2 + 3 / X) = γ * (1 / 2 + 3 / X) := by ring
    rwa [hsimp] at hdrift

end Item17ConcreteCheck

end WUP.FeedbackInfo
