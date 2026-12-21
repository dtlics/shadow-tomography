import WUP.GeneralTomography.StructuralFreshReadout
import WUP.GeneralTomography.StructuralFreshH5Shot
import WUP.GeneralTomography.StructuralFreshExactPrecision
import WUP.GeneralTomography.StructuralFiniteFreshShot
import WUP.GeneralTomography.StructuralFreshH5Field

/-! # Physical, precision-selected shared shot with finite readout -/
noncomputable section
namespace WUP.GeneralTomography
open SynthesisWork
open BigOperators Matrix WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator Kronecker
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096
private lemma fresh_pow_clog_le_two_mul {M : ℕ} (hM : 1 ≤ M) : 2 ^ Nat.clog 2 M ≤ 2 * M := by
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

lemma freshTree_measure_explicit {n B K M m : ℕ}
    (s : RealizedQuantumStep n B) (hk : s.k = K)
    (f : QubitVec (s.k * n + s.q_anc) → QubitVec M)
    (R : Fin M → HermitianMat (Fin K → QubitVec n) ℂ)
    (F : HermitianMat (Fin K → QubitVec n) ℂ) (u : ℝ)
    (ξ G Q : ℝ) (hG : (s.stepGateCount : ℝ) ≤ G) (hQ : (s.stepLiveQubits : ℝ) ≤ Q)
    (htv : ∀ ρ, tvDist (probMap f (s.stepPOVM.measure (ρ ⊗ᴹ^ s.k)))
      ((weakMeas1CopyPOVM F R u).measure (ρ ⊗ᴹ^ K)) ≤ ξ)
    (hm : m = M)
    (R' : Fin m → HermitianMat (Fin K → QubitVec n) ℂ)
    (hR : ∀ i, R' i = R (finCongr hm i)) :
    ∃ t : FreshTree n B (QubitVec m), t = .measure s (fun y => .halt (fun i => f y (finCongr hm i))) ∧ t.BoundsR K G Q Q ∧
      ∀ ρ, tvDist (t.law ρ) ((weakMeas1CopyPOVM F R' (u / Real.sqrt (1 : ℕ))).measure (ρ ⊗ᴹ^ K)) ≤ ξ := by
  subst m
  have hReq : R' = R := funext hR
  subst R'
  refine ⟨.measure s (fun y => .halt (f y)), rfl, ⟨?_, Nat.cast_nonneg _, (Nat.cast_nonneg _).trans hG,
    (Nat.cast_nonneg _).trans hQ, (Nat.cast_nonneg _).trans hQ⟩, ?_⟩
  · rw [FreshTree.Bounds]
    exact ⟨by simp [hk], Nat.le_floor hG, Nat.le_floor hQ, Nat.le_floor hQ, fun _ => trivial⟩
  · intro ρ
    rw [freshTree_measure_law]
    simpa only [Nat.cast_one, Real.sqrt_one, div_one] using htv ρ

theorem finiteTree_shot {N_idx w_anc q_M q_D K n M P B : ℕ}
    (hM : 1 ≤ M) (hqM : M ≤ 2 ^ q_M)
    (hqm : q_M = Nat.clog 2 M) (hK : K ≤ B)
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
    {u : ℝ} (e : ℕ) (he : u = (1 / 2 : ℝ)^e) (hu : 0 < u) (isZero : Bool) (cHat : Fin M → ℝ)

    {V L : ℕ} {ξ : ℝ} (hP : 1 ≤ P) (hu1 : u ≤ 1) (hV : 1 ≤ (V:ℝ)) (hL : 1 ≤ (L:ℝ))
    (huV : u * (1 + V) ≤ L) (hξ : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hPow : (M : ℝ) * V * L / ξ ≤ (2 : ℝ) ^ P)
    (hv : ∀ i, |if isZero then (0 : ℝ) else 32 * u * (cHat i - 1 / 4)| ≤ V)
    (s : Fin M → Bool) (d : Fin M → ℕ)
    (hs : s = fun i => decide ((if isZero then (0 : ℝ) else 32 * u * (cHat i - 1 / 4)) < 0))
    (hd' : d = fun i => ⌊|if isZero then (0 : ℝ) else 32 * u * (cHat i - 1 / 4)| * 2 ^ (P+1)⌋₊) :
    let fsk := unconditionalFiniteSynthSpec
    let a := w_anc + q_D + effExtraWidth (q_M + q_D) 0
    let G := 2 * w_idx.length + 2 * q_M + 2 ^ q_M * 2 ^ q_D * (108 * (q_M + q_D) + 96)
    let Q := (K : ℝ) * n + M + 2000 * ((a : ℝ) + P)
    let F := if isZero then 0 else WUP.FeedbackInfo.feedbackFieldOp tests u 1 cHat
    let p := 3*P+20
    let Bv := P+1 + Nat.clog 2 (V+1)
    let q := h7QLen Bv
    let r := 8*M*L
    let m := 2*(P+8)
    ∃ hB : Bv+1 ≤ 2^q,
      let b := P+1
      let num := 2^q_M * bitWeightTotal b Bv
      let den := 2^(e+1+b)
      let A := h7AncCount m (sharedAncWidth a q_M q)
      let w := finiteFreshShotWord p b Bv hB hqM num den r m
        e_s e_coh_wire addrEmb yEmb w_idx acc s d
      let step : RealizedQuantumStep n B := ⟨K,hK,M+A,w⟩
      1 ≤ p ∧ p ≤ 32*P ∧ Bv ≤ 4*P ∧ 2^q ≤ 12*P ∧ 1 ≤ r ∧
      (r:ℝ) ≤ 9*M*L ∧ m ≤ 18*P ∧ |((num:ℝ)/den)/r| ≤ 1/2 ∧
      ∃ t : FreshTree n B (QubitVec (M * 1)),
      t = .measure step (fun y => .halt
        (fun i => extractFreshProbeBits K n M A y (finCongr (Nat.mul_one M) i))) ∧
      t.BoundsR K (freshShotGateConst fsk * M * L * (P : ℝ) ^ (fsk.polyDeg + 3) *
        ((G : ℝ) + M + a)) Q Q ∧ ∀ ρ, tvDist (t.law ρ)
          ((weakMeas1CopyPOVM F (WUP.FeedbackInfo.repTestsR (N := 1) tests)
            (u / Real.sqrt (1 : ℕ))).measure (ρ ⊗ᴹ^ K)) ≤ ξ := by
  intro fsk a G Q F p Bv q r m
  have hq : 2 ^ q_M ≤ 2 * M := hqm ▸ fresh_pow_clog_le_two_mul hM
  have hqP : q_M ≤ P := by
    rw [hqm]
    refine Nat.clog_le_of_le_pow ?_
    have h : (M : ℝ) ≤ (2 : ℝ) ^ P := calc
      _ ≤ (M : ℝ) * V := le_mul_of_one_le_right (by positivity) hV
      _ ≤ (M : ℝ) * V * L := le_mul_of_one_le_right (by positivity) hL
      _ ≤ _ := ((div_le_iff₀ hξ).mp hPow).trans (mul_le_of_le_one_right (by positivity) hξ1)
    exact_mod_cast h
  let b := P+1
  have hpr := FiniteShot.precision hM hq hP hu hu1 hV hL huV hξ hξ1 hPow _ hv
  have her : ⌈8*(M:ℝ)*L⌉₊ = 8*M*L := by
    rw [show 8*(M:ℝ)*L = ((8*M*L:ℕ):ℝ) by push_cast; rfl, Nat.ceil_natCast]
  rw [Nat.floor_natCast,her] at hpr
  obtain ⟨hp,hB,hr,hd,hx,hp',hB',hq',hr',hm,htv⟩ := hpr
  let v := fun i => if isZero then (0 : ℝ) else 32 * u * (cHat i - 1 / 4)
  change (∀ i, (⌊|v i| * 2 ^ b⌋₊ : ℕ) < 2 ^ Bv) at hd
  have hd0 : ∀ i, d i < 2^Bv := hd' ▸ hd
  let num := 2 ^ q_M * bitWeightTotal b Bv
  let den := 2 ^ (e+1+b)
  have hden : 0 < den := Nat.two_pow_pos _
  have hscale : sharedStaticScale q_M b Bv u = (num : ℝ) / den := by
    rw [he]
    exact FiniteShot.scale_eq _ _ _ _
  let w := finiteFreshShotWord p b Bv hB hqM num den r m
    e_s e_coh_wire addrEmb yEmb w_idx acc s d
  let A := h7AncCount m (sharedAncWidth a q_M q)
  let step : RealizedQuantumStep n B := ⟨K,hK,M + A,w⟩
  obtain ⟨ha,hg⟩ := freshShotCost_bounds fsk M q_M q a G p Bv r m P L hM hqP hP hL hp hp' hB' hq' hr' hm
  have hlen := finiteFreshShotWord_length_le p hp b Bv hB hqM num den r m
    e_s e_coh_wire addrEmb yEmb w_idx acc s d
  have hnum : |((num : ℝ) / den) / r| ≤ 1/2 := hscale ▸ hx
  refine ⟨hB,hp,hp',hB',hq',hr,hr',hm,hnum,?_⟩
  refine freshTree_measure_explicit step rfl (extractFreshProbeBits K n M A)
    (fun i => (tests i).R) F u _ _ _ ((Nat.cast_le.mpr hlen).trans hg) ?_ ?_ (Nat.mul_one M) _ ?_
  · change ((K * n + (M + A) : ℕ) : ℝ) ≤ Q
    have hA : (A : ℝ) ≤ 2000 * ((a : ℝ) + P) := by exact_mod_cast ha
    dsimp only [Q]
    push_cast
    linarith only [hA]
  · intro ρ
    have hle : |((num : ℝ) / den) / r| ≤ 1/2 := hscale ▸ hx
    have hrp := finiteFreshShotWord_replaces p hp b Bv hB hqM num den r m
      e_s e_coh_wire addrEmb yEmb w_idx acc s d hden hr hle
    rw [← hscale] at hrp
    obtain ⟨φ,hφ⟩ := hrp
    let refWord := freshShotCircuitWord fsk p b Bv hB hqM (sharedStaticScale q_M b Bv u) r m
      e_s e_coh_wire addrEmb yEmb w_idx acc s d
    have hr0 := (realizedUnitaryCompPOVM_tvDist_le_opNorm_phase K n (M+A)
      (evalCliffordTWord w) (evalCliffordTWord refWord) (evalCliffordTWord_mem_unitary _)
        (evalCliffordTWord_mem_unitary _) φ (ρ ⊗ᴹ^ K)).trans hφ
    have hr1 := (tvDist_pushforward_le (extractFreshProbeBits K n M A) _ _).trans hr0
    have hr2 := evalCliffordTWord_freshShotCircuit_tvLe fsk p hp b Bv hB hqM r m hr
      e_s e_coh_wire hAlign addrEmb yEmb w_idx acc E hE_norm tests hR hD hBE_coh
      hu isZero cHat s d hd0 hx (ρ ⊗ᴹ^ K)
    refine (tvDist_triangle _ _ _).trans ((add_le_add hr1 hr2).trans ?_)
    rw [hs,hd']
    refine (le_of_eq ?_).trans htv
    dsimp only [b]
    ring
  · intro i
    dsimp only [WUP.FeedbackInfo.repTestsR]
    congr 2
    ext
    change i.val / 1 = i.val
    exact Nat.div_one i.val

end WUP.GeneralTomography
