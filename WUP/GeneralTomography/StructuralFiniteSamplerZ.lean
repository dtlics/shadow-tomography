import WUP.GeneralTomography.StructuralFinitePhaseRead

noncomputable section
namespace WUP.GeneralTomography
open BigOperators Matrix WUP.Foundations WUP.BlockEncoding WUP.PauliTomography SynthesisWork
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 8000000
set_option maxRecDepth 5000

def IsFiniteSamplerWithZ {n M a S k_q : ℕ} {ε : ℝ}
    {C : Fin M → LocalGateCircuitDesc a n S} {O : Fin M → HermitianMat (QubitVec n) ℂ}
    (j : Fin (peelingLevels ε))
    (s : FreshLevelSampler (ε := ε) unconditionalFiniteSynthSpec C O k_q j.val (peelingLevels ε - 1 - j.val)) : Prop :=
  IsFiniteSampler j s ∧
  s.base.q_D = finiteAccQD M k_q j.val (peelingLevels ε - 1 - j.val) ∧
  s.base.z = finitePhase (peelingK M k_q j.val (peelingLevels ε - 1 - j.val)) (2^s.base.q_D)

private lemma phase_heq {K q q' : ℕ} {z : Fin (2^q) → ℝ} (h : q = q')
    (hz : HEq z (finitePhase K (2^q'))) : z = finitePhase K (2^q) := by
  subst q'; exact eq_of_heq hz

private def transportSamplerZ {n M a S k_q j l N_idx w_anc q_D q_M K₁ : ℕ} {ε : ℝ}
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
      ((K₁ : ℝ) * (n : ℝ) + Real.sqrt (K₁ : ℝ) * (M : ℝ) * (S : ℝ)) *
      (paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))) ^ (fsk.polyDeg + 3)) :
    {s : FreshLevelSampler (ε := ε) fsk C O k_q j l //
      (HEq s.base.w_idx w_idx ∧ ∀ i, HEq (s.base.w_at i) (w_at i)) ∧ s.base.q_D = q_D ∧ HEq s.base.z z} := by
  subst hK
  exact ⟨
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
      hcoh_effect := hcoh
      e_coh_wire := halign.choose
      hAlign := halign.choose_spec
      hAddrPerm := hperm
      hAddrZero := hzero
      w_at_eq := hat
      hgate_coh := hcost }, ⟨HEq.rfl, fun _ => HEq.rfl⟩, rfl, HEq.rfl⟩

theorem exists_finite_sampler_with_z {n M a S k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO_norm : ∀ i, ‖(O i).mat‖ ≤ 1)
    (hO_zb : ∀ i, zeroBlock (evalLocalCircuit (C i)) = (O i).mat)
    (j : Fin (peelingLevels ε)) :

    ∃ s : FreshLevelSampler (ε := ε) unconditionalFiniteSynthSpec C O k_q j.val (peelingLevels ε - 1 - j.val),
      IsFiniteSamplerWithZ j s := by
  set l : ℕ := peelingLevels ε - 1 - j.val
  set kExp : ℕ := peelingKExp M k_q j.val l
  set xExp : ℕ := peelingAExp M l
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
  set r_g : ℕ := max 1 ⌈2 * ((D_val : ℝ) / (J_g : ℝ))⌉₊
  set m_tay : ℕ := ⌈2 * Real.logb 2 (16 * (J_g : ℝ) * (r_g : ℝ) * ((2 ^ xExp : ℕ) : ℝ))⌉₊
  set p_g : ℕ := max 1 ⌈Real.logb 2 (4 * ((2 ^ xExp : ℕ) : ℝ) *
    (((q_D ^ 2 + D_val : ℕ) : ℝ) +
      3 * (J_g : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2))))⌉₊
  have hk1 : 1 ≤ kExp := le_max_left _ _
  have hx1 : 1 ≤ xExp := by dsimp only [xExp, peelingAExp]; omega
  have hpoly := peeling_polyK_bounds hM hε0 hε1 hMeps2 j.isLt hkq (kq_le_peelingAExp hkq_le l)
  have hmain := lem_finite_indexed_projective_phase kExp xExp hx1 C O hO_norm hO_zb
  have hasymp := lem_finite_indexed_projective_phase_asymptotic kExp xExp hM haS hS hk1 hx1
    hε0 hε1 hMeps2 hpoly.1 hpoly.2 C O hO_norm hO_zb
  have hK_eq : K_raw = peelingK M k_q j.val l := by
    change K_raw = 2 ^ kExp; exact hmain.1
  have hD_ge_raw : (1 + peelingAExp M l) * (2 ^ Nat.clog 2 ⌈64 * Real.sqrt (K_raw : ℝ)⌉₊) ≤ 2 ^ q_D :=
    Nat.le_pow_clog (by norm_num) _

  let w_idx := finiteIndexedSampler (J := J_g) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
    p_g q_M hqM m_win c_win r_g C
  let w_at := finiteAddressWrapper (J := J_g) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
    p_g q_M hqM m_win c_win r_g C
  let fsk := unconditionalFiniteSynthSpec
  have hcost (b c : ℕ) (hb : b ≤ c * xExp) :=
    finiteSamplerCoherentBounds (a := a) (n := n) fsk kExp xExp b c hM hS hε0 hε1
      hpoly.1 hpoly.2 hb w_idx.length hasymp.1 hasymp.2
  let h := transportSamplerZ fsk C O hK_eq rfl hqM w_idx w_at
    hmain.2.2.1
    (h1IdxSplitEquiv q_M J_g q_b m_tay q_D a n)
    (h1IdxAddrEmb q_M J_g q_b m_tay q_D a n)
    (h1IdxJRegEmb q_M J_g q_b m_tay q_D a n)
    (fun av y xs r => h1IdxSplitEquiv_jReg q_M J_g q_b m_tay q_D a n av y xs r)
    (finitePhase K_raw (2 ^ q_D))
    hD_ge_raw
    (fun ρ i => (hmain.2.2.2.2.2 i ρ).1)
    (fun ρ i => lem_finite_indexed_projective_phase_z kExp xExp hx1 C O hO_norm hO_zb
      (finitePhase K_raw (2 ^ q_D)) (finitePhase_close (by rw [hK_eq]; unfold peelingK; positivity)) i ρ)
    (fun i b_acc acc hacc flipOnReject =>

      evalCliffordTWord_compiledEffectWord
        (h1IdxSplitEquiv q_M J_g q_b m_tay q_D a n)
        (h1IdxJRegEmb q_M J_g q_b m_tay q_D a n)
        (h1IdxSplitEquiv_jReg q_M J_g q_b m_tay q_D a n)
        (w_at i) acc hacc flipOnReject)
    hasymp.1
    hasymp.2
    (fun b_acc c_acc hb acc hacc flipOnReject => by

      have hcoh := evalCliffordTWord_coherentIndexedEffectWord hqM
        (h1IdxSplitEquiv q_M J_g q_b m_tay q_D a n)
        (h1IdxAddrEmb q_M J_g q_b m_tay q_D a n)
        (h1IdxJRegEmb q_M J_g q_b m_tay q_D a n)
        (h1IdxSplitEquiv_jReg q_M J_g q_b m_tay q_D a n)
        (h1IdxSplitEquiv_xorAddr q_M J_g q_b m_tay q_D a n)
        (h1IdxSplitEquiv_addrZero q_M J_g q_b m_tay q_D a n)
        w_idx acc hacc flipOnReject
      have hbds := hcost b_acc c_acc hb
      refine ⟨?_, hbds.2, hcoh.2.2.1⟩
      apply le_trans (Nat.cast_le.mpr hcoh.1)
      refine le_trans (Nat.cast_le.mpr ?_) hbds.1
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left (by decide : 51 ≤ 96) _)) _)
    (h1Idx_wire_aligned q_M J_g q_b m_tay q_D a n)
    (h1IdxSplitEquiv_xorAddr q_M J_g q_b m_tay q_D a n)
    (h1IdxSplitEquiv_addrZero q_M J_g q_b m_tay q_D a n)
    (fun _ => rfl)

    (by
      have h0 := (hcost 0 0 (Nat.zero_le _)).1
      simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.cast_one, mul_one] at h0
      apply h0.trans
      have hL1 := paperLog_ge_one (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
      have hC : 0 ≤ max 1 fsk.constC := le_trans zero_le_one (le_max_left _ _)
      gcongr <;> norm_num)

  refine ⟨h.val,h.property.1,?_,?_⟩
  · refine h.property.2.1.trans ?_
    unfold finiteAccQD
    rw [← hK_eq]
  · rw [← hK_eq]
    exact phase_heq h.property.2.1 h.property.2.2

end WUP.GeneralTomography
end
