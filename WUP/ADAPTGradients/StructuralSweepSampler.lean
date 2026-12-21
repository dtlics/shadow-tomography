import WUP.ADAPTGradients.PaperClaimsClosureSweep
import WUP.GeneralTomography.StructuralFreshSampler

noncomputable section
open BigOperators Matrix WUP.Foundations WUP.BlockEncoding WUP.WeakMeasurement WUP.GeneralTomography
open WUP.PauliTomography
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

namespace WUP.ADAPTGradients

/-- The grouped sampler and its coherent lookup use one shared sweep. Keep separate
bounds for the phase word, the lookup including its controls, and both clean widths. -/
private theorem sweepResource {R m n a_w : ℕ} {ε : ℝ}
    (fsk : FiniteSynthSpec) (kExp xExp b_acc c_acc : ℕ)
    (hm : 1 ≤ m) (hk1 : 1 ≤ kExp) (hx1 : 1 ≤ xExp) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hmeps2 : 2 ≤ (m : ℝ) / ε)
    (hK_poly : ((2 ^ kExp : ℕ) : ℝ) ≤ ((m : ℝ) / ε) ^ (29 : ℕ))
    (hX_poly : ((2 ^ xExp : ℕ) : ℝ) ≤ ((m : ℝ) / ε) ^ (29 : ℕ))
    (hb_acc : b_acc ≤ c_acc * xExp)
    (G_circ : Fin R → List (CliffordTGate (n + a_w)))
    (G_mat : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hG_u : ∀ r : Fin R, G_mat r ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (hG_impl : ∀ r : Fin R, LayerImplementsUnitary (G_circ r) (G_mat r))
    (gap : Fin m → Fin R) (Q : Fin m → PauliString n) :
    let q_M : ℕ := Nat.clog 2 m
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
    let len : ℕ := (singleSweepFlagCircuitWord G_circ gap Q).length
    let Ξ : ℕ := len + a_w + m
    let p_g : ℕ := max 1 ⌈Real.logb 2 (4 * (X : ℝ) *
      (((q_D ^ 2 + D : ℕ) : ℝ) +
        3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * (len : ℝ) + 4 * ((m_tay : ℝ) + 2))))⌉₊
    let w_idx := compiledSweepPhaseSamplerWord (J := J) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
      fsk p_g m_win c_win r_g G_circ gap Q
    let L_gate : ℝ := paperLog (max 2 ((m : ℝ) * ((n + 2 : ℕ) : ℝ) * (Ξ : ℝ) / ε))

    ((h1IdxAnc q_M m_tay q_b q_D a_w + q_M : ℕ) : ℝ) ≤
      75 * ((Ξ : ℝ) + 450 * paperLog ((m : ℝ) / ε)) ∧
    ((h1IdxAnc q_M m_tay q_b q_D a_w + q_M + q_D + effExtraWidth (q_M + q_D) b_acc : ℕ) : ℝ) ≤
      75 * ((Ξ : ℝ) + (452 + 2 * (c_acc : ℝ)) * paperLog ((m : ℝ) / ε)) ∧
    (w_idx.length : ℝ) ≤
      (2 : ℝ)^42 * max 1 fsk.constC * (1520 : ℝ)^fsk.polyDeg *
        ((K : ℝ) * ((n + 1 : ℕ) : ℝ) + Real.sqrt (K : ℝ) * (Ξ : ℝ)) *
        L_gate ^ (fsk.polyDeg + 3) ∧
    ((2 * w_idx.length + (2 * q_M + 2 * b_acc +
      2 ^ q_M * 2 ^ q_D * (108 * (q_M + q_D) + 120 * b_acc + 96)) : ℕ) : ℝ) ≤
      (2 : ℝ)^44 * max 1 fsk.constC * ((c_acc + 1 : ℕ) : ℝ) * (1520 : ℝ)^fsk.polyDeg *
        ((K : ℝ) * ((n + 1 : ℕ) : ℝ) + Real.sqrt (K : ℝ) * (Ξ : ℝ)) *
        L_gate ^ (fsk.polyDeg + 3) := by
  intro q_M q_J q_b J K X c_win m_win q_D D r_g m_tay len Ξ p_g w_idx L_gate
  have hlen_bd := singleSweepFlagCircuitWord_length_bounds G_circ gap Q
  have hlen_ge_2m : 2 * m ≤ len := by have := hlen_bd.1; dsimp only [len]; omega
  have hΞ_ge_2m : 2 * m ≤ Ξ := by dsimp only [Ξ]; omega
  have hlen_le_Ξ : len ≤ Ξ := by dsimp only [Ξ]; omega
  have haw_le_Ξ : a_w ≤ Ξ := by dsimp only [Ξ]; omega
  have hΞ1 : (1 : ℝ) ≤ (Ξ : ℝ) := by exact_mod_cast (show 1 ≤ Ξ by omega)
  have hn2 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 2 by omega)
  have hmain := lem_sweep_coherent_indexed_effect fsk kExp xExp b_acc hx1 G_circ G_mat hG_u hG_impl gap Q
  have hK_eq : K = 2 ^ kExp := hmain.1
  have hK_ge1 : 1 ≤ K := by rw [hK_eq]; exact Nat.one_le_pow _ _ (by norm_num)
  have hsqrtK1 : (1 : ℝ) ≤ Real.sqrt (K : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hK_ge1)
  have hPL_ge1 : (1 : ℝ) ≤ paperLog ((m : ℝ) / ε) := paperLog_ge_one _
  have hPL_le_L : paperLog ((m : ℝ) / ε) ≤ L_gate := by
    apply WUP.Foundations.paperLog_mono (by positivity)
    have hmul : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) * (Ξ : ℝ) := one_le_mul_of_one_le_of_one_le hn2 hΞ1
    have h1 : (m : ℝ) / ε ≤ (m : ℝ) * ((n + 2 : ℕ) : ℝ) * (Ξ : ℝ) / ε := by
      calc (m : ℝ) / ε = (m : ℝ) * 1 / ε := by ring
        _ ≤ (m : ℝ) * (((n + 2 : ℕ) : ℝ) * (Ξ : ℝ)) / ε := by gcongr
        _ = (m : ℝ) * ((n + 2 : ℕ) : ℝ) * (Ξ : ℝ) / ε := by ring
    exact le_max_of_le_right h1
  have hL1 : (1 : ℝ) ≤ L_gate := hPL_ge1.trans hPL_le_L
  obtain ⟨hkExp_le, hxExp_le, hqM_le, h2qM_le, hD_le, hqD_le, hJ_ge, h2qb_le, hrg_le, hmtay_le, hpg_le⟩ :=
    sweep_asymp_param_bounds m n kExp xExp len Ξ ε hm hε0 hε1 hmeps2 hK_poly hX_poly hlen_le_Ξ (by omega)
  -- Clean ancilla bound (part 2)
  have haw : (a_w : ℝ) ≤ (Ξ : ℝ) := by exact_mod_cast haw_le_Ξ
  have haw0 : (0 : ℝ) ≤ (a_w : ℝ) := Nat.cast_nonneg _
  have hf := h1IdxAnc_formula q_M m_tay q_b q_D a_w
  have he := effExtraWidth_formula (q_M + q_D) b_acc
  have hclog_mt : (Nat.clog 2 (m_tay + 2) : ℝ) ≤ (m_tay : ℝ) + 2 := by
    exact_mod_cast (Nat.clog_le_iff_le_pow one_lt_two).mpr (Nat.lt_two_pow_self.le)
  have hcnt : (counterBits m_tay : ℝ) ≤ (m_tay : ℝ) + 2 := by
    unfold counterBits
    have : (Nat.clog 2 (m_tay + 1) : ℝ) ≤ (m_tay : ℝ) + 1 := by
      exact_mod_cast (Nat.clog_le_iff_le_pow one_lt_two).mpr (Nat.lt_two_pow_self.le)
    linarith
  have hqb_le : (q_b : ℝ) ≤ 29 * paperLog ((m : ℝ) / ε) := by
    have : (q_b : ℝ) ≤ (kExp : ℝ) := by exact_mod_cast (show q_b ≤ kExp by dsimp only [q_b]; omega)
    linarith only [this, hkExp_le]
  have hb_le : (b_acc : ℝ) ≤ 29 * (c_acc : ℝ) * paperLog ((m : ℝ) / ε) := by
    have : (b_acc : ℝ) ≤ (c_acc : ℝ) * (xExp : ℝ) := by exact_mod_cast hb_acc
    nlinarith [hxExp_le, Nat.cast_nonneg (α := ℝ) c_acc]
  refine ⟨?_, ?_, ?_⟩
  · rw [hf]; push_cast
    linarith only [haw, haw0, hclog_mt, hcnt, hmtay_le, hqM_le, hqb_le, hqD_le, hPL_ge1]
  · rw [hf, he]; push_cast
    linarith only [haw, haw0, hclog_mt, hcnt, hmtay_le, hqM_le, hqb_le, hqD_le, hb_le, hPL_ge1,
      show 0 ≤ (c_acc : ℝ) * paperLog ((m : ℝ) / ε) by positivity]
  have hw_len := hmain.2.1
  have hqb_L : (q_b : ℝ) ≤ 29 * L_gate := by
    have : (q_b : ℝ) ≤ (kExp : ℝ) := by exact_mod_cast (show q_b ≤ kExp by dsimp only [q_b]; omega)
    linarith only [this, hkExp_le, hPL_le_L]
  have hb_L : (b_acc : ℝ) ≤ 29 * (c_acc : ℝ) * L_gate := by
    have : (b_acc : ℝ) ≤ (c_acc : ℝ) * (xExp : ℝ) := by exact_mod_cast hb_acc
    nlinarith only [this, hxExp_le, hPL_le_L, show (0 : ℝ) ≤ (c_acc : ℝ) by positivity]
  exact sweep_asymp_gate_bound fsk m n a_w q_M q_b J K q_D D r_g m_tay p_g b_acc c_acc len Ξ
    w_idx.length _ L_gate hL1 hΞ1 hsqrtK1 hlen_le_Ξ haw_le_Ξ hΞ_ge_2m (le_max_left 1 _) rfl
    (by linarith only [hqM_le, hPL_le_L]) h2qM_le hqb_L
    (by nlinarith only [hD_le, hPL_le_L, hsqrtK1])
    (by linarith only [hqD_le, hPL_le_L]) hJ_ge.2 h2qb_le
    (by linarith only [hrg_le, hPL_le_L])
    (by linarith only [hmtay_le, hPL_le_L]) hpg_le hb_L hw_len le_rfl

theorem transportSweepSampler {n M a S k_q j l N_idx w_anc q_D q_M K₁ : ℕ} {ε : ℝ}
    (fsk : FiniteSynthSpec) (hm : 1 ≤ M) (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hK : K₁ = peelingK M k_q j l)
    (hqM_eq : q_M = Nat.clog 2 M)
    (hqM_le : M ≤ 2 ^ q_M)
    (w_idx : List (CliffordTGate N_idx))
    (w_at : Fin M → List (CliffordTGate N_idx))
    (e_s : (QubitVec w_anc × Fin (2 ^ q_D)) × (Fin K₁ → QubitVec n) ≃ QubitVec N_idx)
    (addrEmb : Fin q_M ↪ Fin N_idx)
    (yEmb : Fin q_D ↪ Fin N_idx)
    (hyEmb : ∀ av y xs r, e_s ((av, y), xs) (yEmb r) = (qubitVecEquivFin q_D).symm y r)
    (z : Fin (2 ^ q_D) → ℝ)
    (hD_ge : (1 + peelingAExp M l) * (2 ^ Nat.clog 2 ⌈64 * Real.sqrt (K₁ : ℝ)⌉₊) ≤ 2 ^ q_D)
    (htv : ∀ (ρ : MState (QubitVec n)) (i : Fin M),
      tvDist ((samplerPOVM (WUP.GeneralTomography.reindexMat e_s (evalCliffordTWord (w_at i)))
          (WUP.GeneralTomography.reindexMat_mem_unitary e_s (evalCliffordTWord_mem_unitary (w_at i)))).measure (ρ ⊗ᴹ^ K₁))
        ((samplerPOVM (idealPhaseUnitary (K := K₁) (O i)
            (2 ^ Nat.clog 2 ⌈64 * Real.sqrt (K₁ : ℝ)⌉₊) (1 + peelingAExp M l) (2 ^ q_D)
            (Nat.pow_pos Nat.zero_lt_two))
          (idealPhaseUnitary_unitary (O i) (Nat.pow_pos Nat.zero_lt_two) (by omega) hD_ge)).measure
          (ρ ⊗ᴹ^ K₁)) ≤ 1 / (2 * (peelingX M l : ℝ)))
    (hcpl : ∀ (ρ : MState (QubitVec n)) (i : Fin M),
      ∃ π : ProbDistribution (Fin (2 ^ q_D) × (Fin K₁ → QubitVec n)),
        probMap Prod.fst π = (samplerPOVM (WUP.GeneralTomography.reindexMat e_s (evalCliffordTWord (w_at i)))
          (WUP.GeneralTomography.reindexMat_mem_unitary e_s (evalCliffordTWord_mem_unitary (w_at i)))).measure (ρ ⊗ᴹ^ K₁) ∧
        probMap Prod.snd π = probProdPi (fun _ => spectralLaw (O i) ρ) ∧
        probEvent π (fun p => 1 / (2 * Real.sqrt (K₁ : ℝ)) <
          |z p.1 - copyAvgEig K₁ (O i) p.2|) ≤ 1 / (peelingX M l : ℝ))
    (hgate : (w_idx.length : ℝ) ≤
      (2 : ℝ) ^ (42 : ℕ) * max 1 fsk.constC * (1520 : ℝ) ^ fsk.polyDeg *
        ((K₁ : ℝ) * (n : ℝ) + Real.sqrt (K₁ : ℝ) * (S : ℝ)) *
        (paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))) ^ (fsk.polyDeg + 3))
    (haux : (w_anc : ℝ) ≤ 75 * ((S : ℝ) + 450 * paperLog ((M : ℝ) / ε)))
    (hcoh : ∀ (b_acc c_acc : ℕ) (_hb : b_acc ≤ c_acc * peelingAExp M l)
        (acc : Fin M → Fin (2 ^ q_D) → ℕ) (_hacc : ∀ i y, acc i y ≤ 2 ^ b_acc)
        (flipOnReject : Bool),
      let w_coh := coherentIndexedEffectWord (b_acc := b_acc) addrEmb yEmb w_idx
        (padAccTable M hqM_le acc) flipOnReject
      let U_coh := WUP.GeneralTomography.reindexMat (cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s)
        (evalCliffordTWord w_coh)
      let E_target := paddedIndexedBlockDiag M hqM_le
        (fun i => if flipOnReject then
            (compiledEffect (b := b_acc) (fun k => WUP.GeneralTomography.reindexMat e_s (evalCliffordTWord (w_at k)))
              (fun k => WUP.GeneralTomography.reindexMat_mem_unitary e_s (evalCliffordTWord_mem_unitary (w_at k))) acc i).mat
          else 1 - (compiledEffect (b := b_acc) (fun k => WUP.GeneralTomography.reindexMat e_s (evalCliffordTWord (w_at k)))
              (fun k => WUP.GeneralTomography.reindexMat_mem_unitary e_s (evalCliffordTWord_mem_unitary (w_at k))) acc i).mat)
        (if flipOnReject then 0 else 1)
      (w_coh.length : ℝ) ≤
        (2 : ℝ) ^ (44 : ℕ) * max 1 fsk.constC * ((c_acc + 1 : ℕ) : ℝ) * (1520 : ℝ) ^ fsk.polyDeg *
          ((K₁ : ℝ) * (n : ℝ) + Real.sqrt (K₁ : ℝ) * (S : ℝ)) *
          (paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))) ^ (fsk.polyDeg + 3) ∧
      ((w_anc + q_D + effExtraWidth (q_M + q_D) b_acc : ℕ) : ℝ) ≤
        75 * ((S : ℝ) + (452 + 2 * (c_acc : ℝ)) * paperLog ((M : ℝ) / ε)) ∧
      IsBlockEncoding U_coh E_target 1 0) 
    (halign : ∃ e, CohWireAligned (q_M := q_M) e_s e)
    (hperm : ∀ av : QubitVec q_M, ∃ σ : QubitVec w_anc ≃ QubitVec w_anc,
      ∀ w y x, xorPatternEquiv addrEmb av (e_s ((w,y),x)) = e_s ((σ w,y),x))
    (hzero : ∀ x r, e_s ((0,0),x) (addrEmb r) = 0)
    (hat : ∀ i, w_at i =
      let w_x := xorPatternWord addrEmb (natToQubitVec q_M i.val)
      w_x ++ w_idx ++ w_x)
    (hcost : ((2 * w_idx.length + 2 * q_M + 2 ^ q_M * 2 ^ q_D *
      (108 * (q_M + q_D) + 96) : ℕ) : ℝ) ≤
    (2 : ℝ) ^ (46 : ℕ) * max 1 fsk.constC * (1520 : ℝ) ^ fsk.polyDeg *
      ((K₁ : ℝ) * (n : ℝ) + Real.sqrt (K₁ : ℝ) * (S : ℝ)) *
      (paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))) ^ (fsk.polyDeg + 3)) :
    ∃ s : FreshLevelSampler (ε := ε) fsk C O k_q j l,
    ((2 * s.base.w_idx.length + 2 * s.base.q_M + 2 ^ s.base.q_M * 2 ^ s.base.q_D *
      (108 * (s.base.q_M + s.base.q_D) + 96) : ℕ) : ℝ) ≤
    (2 : ℝ) ^ (46 : ℕ) * max 1 fsk.constC * (1520 : ℝ) ^ fsk.polyDeg *
      ((peelingK M k_q j l : ℝ) * (n : ℝ) + Real.sqrt (peelingK M k_q j l : ℝ) * (S : ℝ)) *
      (paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))) ^ (fsk.polyDeg + 3) := by
  subst hK
  have hM : (1 : ℝ) ≤ M := by exact_mod_cast hm
  have hL := paperLog_ge_one (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
  have hC : 0 ≤ max 1 fsk.constC := zero_le_one.trans (le_max_left _ _)
  have hmul := le_mul_of_one_le_right (show 0 ≤ Real.sqrt (peelingK M k_q j l : ℝ) by positivity) hM
  have hw_at_len : ∀ i, (w_at i).length ≤ w_idx.length + 12 * q_M := by
    intro i
    have hx := xorPatternWord_length_le addrEmb (natToQubitVec q_M i.val)
    simp only [hat, List.length_append]
    omega
  let s : FreshLevelSampler (ε := ε) fsk C O k_q j l :=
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
          V_real := fun i => WUP.GeneralTomography.reindexMat e_s (evalCliffordTWord (w_at i))
          hV_eq := fun _ => rfl
          hV_u := fun i => WUP.GeneralTomography.reindexMat_mem_unitary e_s (evalCliffordTWord_mem_unitary (w_at i))
          z := z
          htv_ideal := fun ρ i => ⟨hD_ge, htv ρ i⟩
          hcouple := hcpl
          heffect := fun i _ acc hacc flip =>
            evalCliffordTWord_compiledEffectWord e_s yEmb hyEmb (w_at i) acc hacc flip
          hgate_actual := by apply hgate.trans; gcongr
          haux_actual := haux }
      addrEmb := addrEmb
      hqM_le := hqM_le
      hcoh_effect := by
        intro b c hb acc ha flip
        have h := hcoh b c hb acc ha flip
        exact ⟨h.1.trans (by gcongr), h.2⟩
      e_coh_wire := halign.choose
      hAlign := halign.choose_spec
      hAddrPerm := hperm
      hAddrZero := hzero
      w_at_eq := hat
      hgate_coh := by apply hcost.trans; gcongr }
  exact ⟨s,hcost⟩

/-- Realize a peeling level by the grouped sweep itself. The circuit-description
parameter is an index of the common sampler interface. All executed words, laws
and bounds below come from the implementing layers and their shared sweep. -/
theorem compiled_sweep_sampler {R m n a_w : ℕ} {ε : ℝ} (fsk : FiniteSynthSpec)
    (hm : 2 ≤ m) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (G_circ : Fin R → List (CliffordTGate (n + a_w)))
    (G_mat : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hG_u : ∀ r : Fin R, G_mat r ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (hG_impl : ∀ r : Fin R, LayerImplementsUnitary (G_circ r) (G_mat r))
    (gap : Fin m → Fin R) (Q : Fin m → PauliString n)
    (C : Fin m → LocalGateCircuitDesc 0 (n+1) ((singleSweepFlagCircuitWord G_circ gap Q).length + a_w + m))
    (j : Fin (peelingLevels ε)) :
    let S := (singleSweepFlagCircuitWord G_circ gap Q).length + a_w + m
    let l := peelingLevels ε - 1 - j.val
    ∃ s : FreshLevelSampler (ε := ε) fsk C
      (fun i : Fin m => sweepExtObs G_mat gap Q ⟨i.val, i.isLt.trans_le (Nat.le_pow_clog (by norm_num) m)⟩)
      1 j.val l,
    ((2 * s.base.w_idx.length + 2 * s.base.q_M + 2 ^ s.base.q_M * 2 ^ s.base.q_D *
      (108 * (s.base.q_M + s.base.q_D) + 96) : ℕ) : ℝ) ≤
    (2 : ℝ) ^ (46 : ℕ) * max 1 fsk.constC * (1520 : ℝ) ^ fsk.polyDeg *
      ((peelingK m 1 j.val l : ℝ) * ((n+1 : ℕ) : ℝ) + Real.sqrt (peelingK m 1 j.val l : ℝ) * (S : ℝ)) *
      (paperLog (max 2 ((m : ℝ) * ((n + 2 : ℕ) : ℝ) * (S : ℝ) / ε))) ^ (fsk.polyDeg + 3) := by
  intro S l
  let W : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ := fun r => ((List.ofFn G_mat).take r.val).prod
  let O := fun i : Fin m => liftFlagHerm (negYFlagOp (unitaryConjHerm (W (gap i)) (pauliHerm (Q i))))
  have hO : (fun i : Fin m => sweepExtObs G_mat gap Q
      ⟨i.val, i.isLt.trans_le (Nat.le_pow_clog (by norm_num) m)⟩) = O := by
    funext i
    simp [sweepExtObs, O, W, i.isLt]
  rw [hO]
  have hM : 1 ≤ m := by omega
  have hmeps : 2 ≤ (m : ℝ) / ε := by
    rw [le_div_iff₀ hε0]
    linarith [show (2:ℝ) ≤ m by exact_mod_cast hm]
  have hpoly := peeling_polyK_bounds hM hε0 hε1 hmeps j.isLt (le_refl 1)
    (kq_le_peelingAExp (M := m) (k_q := 1) (by omega) l)
  set kExp := peelingKExp m 1 j.val l
  set xExp := peelingAExp m l
  have hk1 : 1 ≤ kExp := le_max_left _ _
  have hx1 : 1 ≤ xExp := by dsimp only [xExp, peelingAExp]; omega
  have hmain := lem_sweep_coherent_indexed_effect fsk kExp xExp 0 hx1 G_circ G_mat hG_u hG_impl gap Q
  have hres := sweepResource fsk kExp xExp 0 0 hM hk1 hx1 hε0 hε1 hmeps hpoly.1 hpoly.2
    (Nat.zero_le _) G_circ G_mat hG_u hG_impl gap Q
  let len := (singleSweepFlagCircuitWord G_circ gap Q).length
  set q_M : ℕ := Nat.clog 2 m
  have hqM : m ≤ 2 ^ q_M := Nat.le_pow_clog (by norm_num) m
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
      3 * (J_g : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * (len : ℝ) + 4 * ((m_tay : ℝ) + 2))))⌉₊
  have hK_eq : K_raw = peelingK m 1 j.val l := by
    change K_raw = 2 ^ kExp; exact hmain.1
  have hD_ge_raw : (1 + peelingAExp m l) * (2 ^ Nat.clog 2 ⌈64 * Real.sqrt (K_raw : ℝ)⌉₊) ≤ 2 ^ q_D :=
    Nat.le_pow_clog (by norm_num) _

  let wi := compiledSweepPhaseSamplerWord (J := J_g) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
    fsk p_g m_win c_win r_g G_circ gap Q
  let wa := fun i => compiledSweepPhaseSamplerAtWord (J := J_g) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
    fsk p_g m_win c_win r_g G_circ gap Q i
  refine transportSweepSampler (k_q := 1) (j := j.val) (l := l) fsk hM C O hK_eq rfl hqM wi wa
    (h1IdxSplitEquiv q_M J_g q_b m_tay q_D a_w (n+1))
    (h1IdxAddrEmb q_M J_g q_b m_tay q_D a_w (n+1))
    (h1IdxJRegEmb q_M J_g q_b m_tay q_D a_w (n+1))
    (fun av y xs r => h1IdxSplitEquiv_jReg q_M J_g q_b m_tay q_D a_w (n+1) av y xs r)
    (dyadicPhase s_dyad (2 ^ q_D))
    hD_ge_raw
    (fun ρ i => (hmain.2.2.1 i ρ).1)
    (fun ρ i => (hmain.2.2.1 i ρ).2)
    hres.2.2.1 hres.1 ?_
    (h1Idx_wire_aligned q_M J_g q_b m_tay q_D a_w (n+1))
    (h1IdxSplitEquiv_xorAddr q_M J_g q_b m_tay q_D a_w (n+1))
    (h1IdxSplitEquiv_addrZero q_M J_g q_b m_tay q_D a_w (n+1)) (fun _ => rfl) ?_

  · intro b c hb acc ha flip
    have hcoh := (lem_sweep_coherent_indexed_effect fsk kExp xExp b hx1
      G_circ G_mat hG_u hG_impl gap Q).2.2.2 acc ha flip
    have hbound := sweepResource fsk kExp xExp b c hM hk1 hx1 hε0 hε1 hmeps hpoly.1 hpoly.2
      hb G_circ G_mat hG_u hG_impl gap Q
    refine ⟨?_,hbound.2.1,hcoh.2.2⟩
    refine le_trans ?_ hbound.2.2.2
    apply Nat.cast_le.mpr
    apply hcoh.1.trans
    change 2 * wi.length + 2 * q_M + 2 * b + 2 ^ q_M * 2 ^ q_D * (108 * (q_M + q_D) + 120*b + 51) ≤ 2 * wi.length + (2 * q_M + 2*b + 2 ^ q_M * 2 ^ q_D * (108*(q_M+q_D)+120*b+96))
    rw [add_assoc (2 * wi.length) (2 * q_M) (2 * b), add_assoc]
    gcongr; norm_num
  · have h := hres.2.2.2
    simp only [zero_add, Nat.cast_one, mul_one, mul_zero, add_zero] at h
    rw [add_assoc (2 * wi.length) (2 * q_M)]
    apply h.trans
    have hC : 0 ≤ max 1 fsk.constC := zero_le_one.trans (le_max_left _ _)
    have hL := paperLog_ge_one (max 2 ((m : ℝ) * ((n + 2 : ℕ) : ℝ) * (S : ℝ) / ε))
    gcongr <;> norm_num

end WUP.ADAPTGradients
