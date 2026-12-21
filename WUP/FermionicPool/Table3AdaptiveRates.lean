import WUP.FermionicPool.Table3AdaptiveController
import WUP.FermionicPool.Table3EmpiricalAssembly
import WUP.FermionicPool.Table3ScoreSamples

noncomputable section
namespace WUP.FermionicPool
open BigOperators Matrix WUP.Foundations
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator
set_option maxHeartbeats 1200000

theorem assemblyExecuted {n B M p : ℕ} {H : FermionicObjective n}
    {post : ℕ → ℕ} (Ni : Fin (2*n) → ℕ)
    (Si : (i : Fin (2*n)) → Table3Schedule H (Finset (Fin (2*n)) → EmpiricalScore (2*Ni i)) B)
    (hmono : Monotone post)
    (hb : ∀ i, (Si i).Executed p (Ni i) M (post (Ni i))) :
    (Table3Schedule.schedMap indexRows (16 * (2*n)^4)
      (Table3Schedule.schedSeqFin (resizedSchedules Ni Si))).Executed
        p (∑ i, Ni i) M (2*n*post (∑ i, Ni i)) := by
  have hi : ∀ i, (resizedSchedules Ni Si i).Executed p (Ni i) M (post (∑ i, Ni i)) := by
    intro i
    unfold resizedSchedules
    exact ((hb i).mapWire _ _).mono le_rfl le_rfl
      (hmono (Finset.single_le_sum (f := Ni) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))
  have hs := Table3Schedule.Executed.seqFinSum (resizedSchedules Ni Si) Ni
    (fun _ => post (∑ i, Ni i)) hi
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
  exact hs.mapWire _ _

def MatchingAdaptive {n : ℕ} (H : FermionicObjective n) (ε δ : ℝ) (matchPost : ℕ → ℕ) : Prop :=
    let L := H.lambdaH / ε
    ∃ (N : ℕ) (S : Table3Schedule H (Rows12Scores (2 * N) n) 1),
      (N : ℝ) ≤ 256 * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ) ∧
      (∀ p : ℕ, 1 ≤ p → S.Executed p N ((2 * n) ^ 3 + 1) (matchPost N)) ∧
      (∀ p : ℕ, 1 ≤ p → (Table3Schedule.schedLiftBatch (by omega : 1 ≤ 2) S).Executed
        p N ((2 * n) ^ 3 + 1) (matchPost N)) ∧
      ∀ ρ : MState (QubitVec n),
        probEvent (S.toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ∀ T : PreloadWord n,
            |scoreEstimate H true (AdaptiveBatchProtocol.transcriptOut t) T -
              gradVal H.mat ρ (majoranaWordHerm n T.val)| ≤ ε / 2) ≥ 1 - δ

def FixedAdaptive1 {n : ℕ} (H : FermionicObjective n) (fixedPost : ℕ → ℕ) : Prop :=
  ∀ (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    {η ξ : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hξ0 : 0 < ξ) (hξ1 : ξ < 1),
    let m : ℕ := Nat.ceil (16 / η ^ 2)
    ∃ (N : ℕ) (S : Table3Schedule H (Finset (Fin (2 * n)) → EmpiricalScore (2 * N)) 1),
      (N : ℝ) ≤ 200000 * (n : ℝ) ^ 2 * η ^ (-2 : ℤ) * paperLog ((m : ℝ) / ξ) ∧
      (∀ p : ℕ, 1 ≤ p → S.Executed p N ((2 * n) ^ 3 + 1) (fixedPost N)) ∧
      ∀ ρ : MState (QubitVec n),
        probEvent (S.toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ∀ T : Finset (Fin (2 * n)),
            (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
            |((AdaptiveBatchProtocol.transcriptOut t) T).mean - H.componentZ ρ i T| ≤ η) ≥ 1 - ξ

def FixedAdaptive2 {n : ℕ} (H : FermionicObjective n) (fixedPost : ℕ → ℕ) : Prop :=
  ∀ (i : Fin (2 * n)) (hi : 0 < H.commonWeight i)
    {η ξ : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hξ0 : 0 < ξ) (hξ1 : ξ < 1),
    ∃ (N : ℕ) (S : Table3Schedule H (Finset (Fin (2 * n)) → EmpiricalScore (2 * N)) 2),
      (N : ℝ) ≤ 2500 * η ^ (-4 : ℤ) * paperLog ((n : ℝ) / ξ) ∧
      (∀ p : ℕ, 1 ≤ p → S.Executed p N (2 * (2 * n) ^ 3 + 1) (fixedPost N)) ∧
      ∀ ρ : MState (QubitVec n),
        probEvent (S.toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ∀ T : Finset (Fin (2 * n)),
            (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
            |((AdaptiveBatchProtocol.transcriptOut t) T).mean - H.componentZ ρ i T| ≤ η) ≥ 1 - ξ

theorem row1FullListAdaptive_exists {n : ℕ} (hn : 2 ≤ n)
    (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (fixedPost matchPost : ℕ → ℕ) (hmono : Monotone fixedPost)
    (hfixed : FixedAdaptive1 H fixedPost) (hmatch : MatchingAdaptive H ε δ matchPost) :
    let L := H.lambdaH / ε
    let s := min (n : ℝ) L
    ∃ (N : ℕ) (mode : Bool) (S : Table3Schedule H (Rows12Scores (2*N) n) 1),
      (N : ℝ) ≤ 10 ^ 9 * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((2 + s) / δ) ∧
      (∀ p : ℕ, 1 ≤ p → S.Executed p N ((2 * n) ^ 3 + 1) (2*n*fixedPost N + matchPost N)) ∧
      ∀ ρ : MState (QubitVec n),
        probEvent (S.toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ∀ T : PreloadWord n,
            |scoreEstimate H mode (AdaptiveBatchProtocol.transcriptOut t) T -
              gradVal H.mat ρ (majoranaWordHerm n T.val)| ≤ ε / 2) ≥ 1 - δ := by
  intro L s
  have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  by_cases hLn : (n : ℝ) ≤ L
  · have hs : s = (n : ℝ) := min_eq_left hLn
    obtain ⟨N, S, hN, hBS, _, hprob⟩ := hmatch
    refine ⟨N, true, S, ?_, fun p hp => (hBS p hp).mono le_rfl le_rfl (Nat.le_add_left _ _), hprob⟩
    rw [hs]
    have hmono : paperLog ((n : ℝ) / δ) ≤ paperLog ((2 + (n : ℝ)) / δ) :=
      paperLog_mono (by positivity) (div_le_div_of_nonneg_right (by linarith) hδ0.le)
    have hpl := paperLog_pos ((2 + (n : ℝ)) / δ)
    have h1 := mul_le_mul_of_nonneg_left hmono (show 0 ≤ 256 * (n : ℝ) ^ 2 * L ^ 2 by positivity)
    have hnn : 0 ≤ (n : ℝ) ^ 2 * L ^ 2 * paperLog ((2 + (n : ℝ)) / δ) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hpl.le
    linarith [hN, h1,
      show 256 * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((2 + (n : ℝ)) / δ) =
        256 * ((n : ℝ) ^ 2 * L ^ 2 * paperLog ((2 + (n : ℝ)) / δ)) by ring,
      show (10 : ℝ) ^ 9 * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((2 + (n : ℝ)) / δ) =
        1000000000 * ((n : ℝ) ^ 2 * L ^ 2 * paperLog ((2 + (n : ℝ)) / δ)) by ring]
  · push Not at hLn
    have hs : s = L := min_eq_right hLn.le
    have hchoice : ∀ i : Fin (2 * n),
        ∃ (Ni : ℕ) (Si : Table3Schedule H (Finset (Fin (2 * n)) → EmpiricalScore (2*Ni)) 1),
          (Ni : ℝ) ≤ (if 0 < H.commonWeight i ∧ H.poolTol ε i < 1 then
            200000 * (n : ℝ) ^ 2 * (H.poolTol ε i) ^ (-2 : ℤ) *
              paperLog ((Nat.ceil (16 / (H.poolTol ε i) ^ 2) : ℝ) / H.poolFail δ i) else 0) ∧
          (∀ p : ℕ, 1 ≤ p → Si.Executed p Ni ((2 * n) ^ 3 + 1) (fixedPost Ni)) ∧
          ∀ ρ : MState (QubitVec n),
            probEvent (Si.toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
              (fun t => ∀ T : Finset (Fin (2 * n)),
                (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
                |((AdaptiveBatchProtocol.transcriptOut t) T).mean - H.componentZ ρ i T| ≤
                  if 0 < H.commonWeight i then H.poolTol ε i else 0) ≥
              1 - H.poolFail δ i := by
      intro i
      by_cases hact : 0 < H.commonWeight i ∧ H.poolTol ε i < 1
      · have hξ0 : 0 < H.poolFail δ i := by
          unfold FermionicObjective.poolFail; have := H.commonWeight_nonneg i; positivity
        have hξ1 : H.poolFail δ i < 1 := by
          unfold FermionicObjective.poolFail
          have hu_le := H.commonWeight_le_lambdaH i
          have h1 : δ / (4 * (n : ℝ)) ≤ δ / 8 := div_le_div_of_nonneg_left hδ0.le (by norm_num) (by linarith)
          have h2 : δ * H.commonWeight i / (8 * H.lambdaH) ≤ δ / 8 := by
            calc δ * H.commonWeight i / (8 * H.lambdaH) ≤ δ * H.lambdaH / (8 * H.lambdaH) := by gcongr
              _ = δ / 8 := by field_simp [hlam.ne']
          linarith
        have hη0 : 0 < H.poolTol ε i := by unfold FermionicObjective.poolTol; exact div_pos hε (by linarith [hact.1])
        obtain ⟨Ni, Si, hNi, hBi, hprob⟩ := hfixed i hact.1 hη0 hact.2 hξ0 hξ1
        refine ⟨Ni, Si, by simp only [hact, and_self, ↓reduceIte]; exact hNi, hBi, fun ρ => ?_⟩
        simpa [hact.1] using hprob ρ
      · refine ⟨0, .halt (fun _ => emptyScore) 0, by simp [hact], fun _ _ => .halt _ _, fun ρ => ?_⟩
        have hξ0 : 0 ≤ H.poolFail δ i := by
          unfold FermionicObjective.poolFail; have := H.commonWeight_nonneg i; positivity
        have hdet : ∀ T : Finset (Fin (2 * n)),
            (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
            |(0 : ℝ) - H.componentZ ρ i T| ≤ if 0 < H.commonWeight i then H.poolTol ε i else 0 := by
          intro T _
          by_cases hui : 0 < H.commonWeight i
          · simp only [hui, ↓reduceIte, zero_sub, abs_neg]
            have hge1 : 1 ≤ H.poolTol ε i := by by_contra hlt; push Not at hlt; exact hact ⟨hui, hlt⟩
            have hz_le1 : |H.componentZ ρ i T| ≤ 1 := by
              have h1 := H.componentZ_anticomm_sum_sq_le_one ρ i {T} (fun _ h1 _ h2 hne =>
                False.elim (hne ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm)))
              simp only [Finset.sum_singleton] at h1
              have hsq : |H.componentZ ρ i T| ^ 2 ≤ 1 ^ 2 := by rw [sq_abs]; linarith
              nlinarith [abs_nonneg (H.componentZ ρ i T)]
            exact hz_le1.trans hge1
          · have hu0 : H.commonWeight i = 0 := le_antisymm (not_lt.mp hui) (H.commonWeight_nonneg i)
            simp [FermionicObjective.componentZ, hu0]
        let E := fun est : Finset (Fin (2*n)) → EmpiricalScore (2*0) =>
          ∀ T : Finset (Fin (2 * n)), (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
            |(est T).mean - H.componentZ ρ i T| ≤ if 0 < H.commonWeight i then H.poolTol ε i else 0
        rw [ge_iff_le,
          probEvent_protocol_eq (show (Table3Schedule.halt (H := H) (B := 1)
              (fun _ : Finset (Fin (2 * n)) => (emptyScore : EmpiricalScore (2*0))) 0).toIdeal =
              AdaptiveBatchProtocol.halt (fun _ : Finset (Fin (2 * n)) => (emptyScore : EmpiricalScore (2*0))) from rfl) _ E,
          probEvent_halt (E := E)]
        have he : E (fun _ => emptyScore) := by simpa only [E, emptyScore_mean] using hdet
        rw [ite_eq_left he]
        linarith
    choose Ni Si hNi hBi hprob_i using hchoice
    let Scomb := Table3Schedule.schedMap indexRows (16 * (2 * n) ^ 4)
        (Table3Schedule.schedSeqFin (resizedSchedules Ni Si))
    refine ⟨∑ i : Fin (2 * n), Ni i, false, Scomb, ?_, ?_,
      assembleEmpiricalSchedules_prob_ge hn H hlam hε hδ0 Ni Si hprob_i (16 * (2 * n) ^ 4)⟩
    · rw [hs, Nat.cast_sum]
      have hlog_mi : ∀ i : Fin (2 * n), 0 < H.commonWeight i → H.poolTol ε i < 1 →
          paperLog ((Nat.ceil (16 / (H.poolTol ε i) ^ 2) : ℝ) / H.poolFail δ i) ≤
            15 * paperLog ((2 + L) / δ) := by
        intro i hui hηlt1
        have hη0 : 0 < H.poolTol ε i := by unfold FermionicObjective.poolTol; exact div_pos hε (by linarith)
        have hξ0 : 0 < H.poolFail δ i := by unfold FermionicObjective.poolFail; have := H.commonWeight_nonneg i; positivity
        have hξ1 : H.poolFail δ i < 1 := by
          unfold FermionicObjective.poolFail
          have hu_le := H.commonWeight_le_lambdaH i
          have h1 : δ / (4 * (n : ℝ)) ≤ δ / 8 := div_le_div_of_nonneg_left hδ0.le (by norm_num) (by linarith)
          have h2 : δ * H.commonWeight i / (8 * H.lambdaH) ≤ δ / 8 := by
            calc δ * H.commonWeight i / (8 * H.lambdaH) ≤ δ * H.lambdaH / (8 * H.lambdaH) := by gcongr
              _ = δ / 8 := by field_simp [hlam.ne']
          linarith
        have hprod := H.poolTol_mul_poolFail_ge hε hδ0 hlam i hui
        have hm_le : (Nat.ceil (16 / (H.poolTol ε i) ^ 2) : ℝ) ≤ 17 / (H.poolTol ε i) ^ 2 := by
          have hlt := Nat.ceil_lt_add_one (show 0 ≤ 16 / (H.poolTol ε i) ^ 2 by positivity)
          have h1 : 1 ≤ 1 / (H.poolTol ε i) ^ 2 := by
            rw [one_le_div (pow_pos hη0 2)]; exact pow_le_one₀ hη0.le hηlt1.le
          have hadd : 16 / (H.poolTol ε i) ^ 2 + 1 / (H.poolTol ε i) ^ 2 = 17 / (H.poolTol ε i) ^ 2 := by ring
          linarith
        have hratio : (Nat.ceil (16 / (H.poolTol ε i) ^ 2) : ℝ) / H.poolFail δ i ≤ 17 * (64 * L / δ) ^ 2 := by
          have hden : (δ / (64 * L)) ^ 2 ≤ (H.poolTol ε i) ^ 2 * H.poolFail δ i := by
            have h1 : (δ / (64 * L)) ^ 2 ≤ (H.poolTol ε i * H.poolFail δ i) ^ 2 := pow_le_pow_left₀ (by positivity) hprod 2
            have h2 : (H.poolFail δ i) ^ 2 ≤ H.poolFail δ i := by nlinarith
            rw [mul_pow] at h1; exact h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
          calc (Nat.ceil (16 / (H.poolTol ε i) ^ 2) : ℝ) / H.poolFail δ i
              ≤ (17 / (H.poolTol ε i) ^ 2) / H.poolFail δ i := div_le_div_of_nonneg_right hm_le hξ0.le
            _ = 17 / ((H.poolTol ε i) ^ 2 * H.poolFail δ i) := by rw [div_div]
            _ ≤ 17 / (δ / (64 * L)) ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
            _ = 17 * (64 * L / δ) ^ 2 := by
                have hLpos : 0 < L := by positivity
                field_simp [hδ0.ne', hLpos.ne']
        have hbase_ge3 : (3 : ℝ) ≤ (2 + L) / δ := by rw [le_div_iff₀ hδ0]; nlinarith
        have hpow15 : 17 * (64 * L / δ) ^ 2 ≤ ((2 + L) / δ) ^ 15 := by
          have hconst : (17 * 64 ^ 2 : ℝ) ≤ ((2 + L) / δ) ^ 13 :=
            (by norm_num : (17 * 64 ^ 2 : ℝ) ≤ 3 ^ 13).trans (pow_le_pow_left₀ (by norm_num) hbase_ge3 13)
          have hL2 : (L / δ) ^ 2 ≤ ((2 + L) / δ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by linarith) hδ0.le) 2
          calc 17 * (64 * L / δ) ^ 2 = (17 * 64 ^ 2) * (L / δ) ^ 2 := by ring
            _ ≤ ((2 + L) / δ) ^ 13 * ((2 + L) / δ) ^ 2 := mul_le_mul hconst hL2 (by positivity) (by positivity)
            _ = ((2 + L) / δ) ^ 15 := by ring
        have hpl_mono := paperLog_mono (by positivity) (hratio.trans hpow15)
        have hpl_pow : paperLog (((2 + L) / δ) ^ 15) ≤ 15 * paperLog ((2 + L) / δ) := by
          unfold paperLog
          refine max_le (by linarith [le_max_left 1 (Real.logb 2 ((2 + L) / δ))]) ?_
          rw [Real.logb_pow]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
        exact hpl_mono.trans hpl_pow
      have hterm : ∀ i : Fin (2 * n), (Ni i : ℝ) ≤
          200000 * 15 * 64 * (n : ℝ) ^ 2 * (H.commonWeight i / ε) ^ 2 * paperLog ((2 + L) / δ) := by
        intro i; refine (hNi i).trans ?_
        by_cases hact : 0 < H.commonWeight i ∧ H.poolTol ε i < 1
        · simp only [hact, and_self, ↓reduceIte]
          have hη2 : (H.poolTol ε i) ^ (-2 : ℤ) = 64 * (H.commonWeight i / ε) ^ 2 := by
            unfold FermionicObjective.poolTol; rw [_root_.zpow_neg, zpow_ofNat, div_pow, inv_div]
            field_simp [hε.ne']; ring
          rw [hη2]
          have hmul := mul_le_mul_of_nonneg_left (hlog_mi i hact.1 hact.2)
            (show 0 ≤ 200000 * (n : ℝ) ^ 2 * (64 * (H.commonWeight i / ε) ^ 2) by positivity)
          linarith
        · simp only [hact, ↓reduceIte]; have := paperLog_pos ((2 + L) / δ); positivity
      have hsum_u2 : ∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 2 ≤ 4 * L ^ 2 := by
        simp_rw [div_pow, ← Finset.sum_div]
        calc (∑ i : Fin (2 * n), (H.commonWeight i) ^ 2) / ε ^ 2 ≤ (4 * H.lambdaH ^ 2) / ε ^ 2 :=
              div_le_div_of_nonneg_right H.sum_commonWeight_sq_le (by positivity)
          _ = 4 * L ^ 2 := by dsimp [L]; rw [div_pow]; ring
      calc ∑ i : Fin (2 * n), (Ni i : ℝ)
          ≤ ∑ i : Fin (2 * n), 200000 * 15 * 64 * (n : ℝ) ^ 2 * (H.commonWeight i / ε) ^ 2 * paperLog ((2 + L) / δ) :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = 200000 * 15 * 64 * (n : ℝ) ^ 2 * paperLog ((2 + L) / δ) * ∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ 200000 * 15 * 64 * (n : ℝ) ^ 2 * paperLog ((2 + L) / δ) * (4 * L ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_u2 (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (paperLog_pos _).le)
        _ ≤ 10 ^ 9 * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((2 + L) / δ) := by
            have hnn : 0 ≤ (n : ℝ) ^ 2 * L ^ 2 * paperLog ((2 + L) / δ) :=
              mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (paperLog_pos _).le
            linarith [show 200000 * 15 * 64 * (n : ℝ) ^ 2 * paperLog ((2 + L) / δ) * (4 * L ^ 2) =
                768000000 * ((n : ℝ) ^ 2 * L ^ 2 * paperLog ((2 + L) / δ)) by ring,
              show (10 : ℝ) ^ 9 * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((2 + L) / δ) =
                1000000000 * ((n : ℝ) ^ 2 * L ^ 2 * paperLog ((2 + L) / δ)) by ring]
    · intro p hp
      exact (assemblyExecuted Ni Si hmono (fun i => hBi i p hp)).mono
        le_rfl le_rfl (Nat.le_add_right _ _)

theorem row2FullListAdaptive_exists {n : ℕ} (hn : 2 ≤ n)
    (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (fixedPost matchPost : ℕ → ℕ) (hmono : Monotone fixedPost)
    (hfixed : FixedAdaptive2 H fixedPost) (hmatch : MatchingAdaptive H ε δ matchPost) :
    let L := H.lambdaH / ε
    let s := min (n : ℝ) L
    ∃ (N : ℕ) (mode : Bool) (S : Table3Schedule H (Rows12Scores (2*N) n) 2),
      (N : ℝ) ≤ 3 * 10 ^ 8 * s ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ) ∧
      (∀ p : ℕ, 1 ≤ p → S.Executed p N (2 * (2 * n) ^ 3 + 1) (2*n*fixedPost N + matchPost N)) ∧
      ∀ ρ : MState (QubitVec n),
        probEvent (S.toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => ∀ T : PreloadWord n,
            |scoreEstimate H mode (AdaptiveBatchProtocol.transcriptOut t) T -
              gradVal H.mat ρ (majoranaWordHerm n T.val)| ≤ ε / 2) ≥ 1 - δ := by
  intro L s
  have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  by_cases hLn : (n : ℝ) ≤ L
  · have hs : s = (n : ℝ) := min_eq_left hLn
    obtain ⟨N, S₁, hN, _, hB₁, hprob⟩ := hmatch
    refine ⟨N, true, Table3Schedule.schedLiftBatch (by omega : 1 ≤ 2) S₁, ?_,
      fun p hp => (hB₁ p hp).mono le_rfl (by omega) (Nat.le_add_left _ _), fun ρ => ?_⟩
    · rw [hs]
      have hpl := paperLog_pos ((n : ℝ) / δ)
      have hnn : 0 ≤ (n : ℝ) ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ) :=
        mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hpl.le
      linarith [hN,
        show 256 * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ) =
          256 * ((n : ℝ) ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ)) by ring,
        show 3 * (10 : ℝ) ^ 8 * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ) =
          300000000 * ((n : ℝ) ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ)) by ring]
    · let E := fun est : Rows12Scores (2*N) n => ∀ T : PreloadWord n,
        |scoreEstimate H true est T - gradVal H.mat ρ (majoranaWordHerm n T.val)| ≤ ε / 2
      rw [probEvent_protocol_eq (Table3Schedule.schedLiftBatch_toIdeal (by omega) S₁) _ E,
        probEvent_protocolLiftBatch (E := E)]
      exact hprob ρ
  · push Not at hLn
    have hs : s = L := min_eq_right hLn.le
    have hn_pos : (0 : ℝ) < n := by positivity
    have hchoice : ∀ i : Fin (2 * n),
        ∃ (Ni : ℕ) (Si : Table3Schedule H (Finset (Fin (2 * n)) → EmpiricalScore (2*Ni)) 2),
          (Ni : ℝ) ≤ (if 0 < H.commonWeight i ∧ H.poolTol ε i < 1 then
            2500 * (H.poolTol ε i) ^ (-4 : ℤ) * paperLog ((n : ℝ) / H.poolFail δ i) else 0) ∧
          (∀ p : ℕ, 1 ≤ p → Si.Executed p Ni (2 * (2 * n) ^ 3 + 1) (fixedPost Ni)) ∧
          ∀ ρ : MState (QubitVec n),
            probEvent (Si.toIdeal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
              (fun t => ∀ T : Finset (Fin (2 * n)),
                (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
                |((AdaptiveBatchProtocol.transcriptOut t) T).mean - H.componentZ ρ i T| ≤
                  if 0 < H.commonWeight i then H.poolTol ε i else 0) ≥
              1 - H.poolFail δ i := by
      intro i
      by_cases hact : 0 < H.commonWeight i ∧ H.poolTol ε i < 1
      · have hξ0 : 0 < H.poolFail δ i := by
          unfold FermionicObjective.poolFail; have := H.commonWeight_nonneg i; positivity
        have hξ1 : H.poolFail δ i < 1 := by
          unfold FermionicObjective.poolFail
          have hu_le := H.commonWeight_le_lambdaH i
          have h1 : δ / (4 * (n : ℝ)) ≤ δ / 8 := div_le_div_of_nonneg_left hδ0.le (by norm_num) (by linarith)
          have h2 : δ * H.commonWeight i / (8 * H.lambdaH) ≤ δ / 8 := by
            calc δ * H.commonWeight i / (8 * H.lambdaH) ≤ δ * H.lambdaH / (8 * H.lambdaH) := by gcongr
              _ = δ / 8 := by field_simp [hlam.ne']
          linarith
        have hη0 : 0 < H.poolTol ε i := by unfold FermionicObjective.poolTol; exact div_pos hε (by linarith [hact.1])
        obtain ⟨Ni, Si, hNi, hBi, hprob⟩ := hfixed i hact.1 hη0 hact.2 hξ0 hξ1
        refine ⟨Ni, Si, by simp only [hact, and_self, ↓reduceIte]; exact hNi, hBi, fun ρ => ?_⟩
        simpa [hact.1] using hprob ρ
      · refine ⟨0, .halt (fun _ => emptyScore) 0, by simp [hact], fun _ _ => .halt _ _, fun ρ => ?_⟩
        have hξ0 : 0 ≤ H.poolFail δ i := by
          unfold FermionicObjective.poolFail; have := H.commonWeight_nonneg i; positivity
        have hdet : ∀ T : Finset (Fin (2 * n)),
            (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
            |(0 : ℝ) - H.componentZ ρ i T| ≤ if 0 < H.commonWeight i then H.poolTol ε i else 0 := by
          intro T _
          by_cases hui : 0 < H.commonWeight i
          · simp only [hui, ↓reduceIte, zero_sub, abs_neg]
            have hge1 : 1 ≤ H.poolTol ε i := by by_contra hlt; push Not at hlt; exact hact ⟨hui, hlt⟩
            have hz_le1 : |H.componentZ ρ i T| ≤ 1 := by
              have h1 := H.componentZ_anticomm_sum_sq_le_one ρ i {T} (fun _ h1 _ h2 hne =>
                False.elim (hne ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm)))
              simp only [Finset.sum_singleton] at h1
              have hsq : |H.componentZ ρ i T| ^ 2 ≤ 1 ^ 2 := by rw [sq_abs]; linarith
              nlinarith [abs_nonneg (H.componentZ ρ i T)]
            exact hz_le1.trans hge1
          · have hu0 : H.commonWeight i = 0 := le_antisymm (not_lt.mp hui) (H.commonWeight_nonneg i)
            simp [FermionicObjective.componentZ, hu0]
        let E := fun est : Finset (Fin (2*n)) → EmpiricalScore (2*0) =>
          ∀ T : Finset (Fin (2 * n)), (T ∈ singletonsAt n i ∨ ∃ e ∈ triplesAt n i, T = insert i e) →
            |(est T).mean - H.componentZ ρ i T| ≤ if 0 < H.commonWeight i then H.poolTol ε i else 0
        rw [ge_iff_le,
          probEvent_protocol_eq (show (Table3Schedule.halt (H := H) (B := 2)
              (fun _ : Finset (Fin (2 * n)) => (emptyScore : EmpiricalScore (2*0))) 0).toIdeal =
              AdaptiveBatchProtocol.halt (fun _ : Finset (Fin (2 * n)) => (emptyScore : EmpiricalScore (2*0))) from rfl) _ E,
          probEvent_halt (E := E)]
        have he : E (fun _ => emptyScore) := by simpa only [E, emptyScore_mean] using hdet
        rw [ite_eq_left he]
        linarith
    choose Ni Si hNi hBi hprob_i using hchoice
    let Scomb := Table3Schedule.schedMap indexRows (16 * (2 * n) ^ 4)
        (Table3Schedule.schedSeqFin (resizedSchedules Ni Si))
    refine ⟨∑ i : Fin (2 * n), Ni i, false, Scomb, ?_, ?_,
      assembleEmpiricalSchedules_prob_ge hn H hlam hε hδ0 Ni Si hprob_i (16 * (2 * n) ^ 4)⟩
    · rw [hs, Nat.cast_sum]
      have hlog_xi : ∀ i : Fin (2 * n), paperLog ((n : ℝ) / H.poolFail δ i) ≤ 5 * paperLog ((n : ℝ) / δ) := by
        intro i
        have hξ_ge : δ / (4 * (n : ℝ)) ≤ H.poolFail δ i := by
          unfold FermionicObjective.poolFail
          have : 0 ≤ δ * H.commonWeight i / (8 * H.lambdaH) := by have := H.commonWeight_nonneg i; positivity
          linarith
        have hdiv_le : (n : ℝ) / H.poolFail δ i ≤ 4 * (n : ℝ) ^ 2 / δ := by
          have h1 := div_le_div_of_nonneg_left hn_pos.le (by positivity) hξ_ge
          have heq : (n : ℝ) / (δ / (4 * (n : ℝ))) = 4 * (n : ℝ) ^ 2 / δ := by field_simp [hδ0.ne', hn_pos.ne']
          linarith
        have hnd : (2 : ℝ) ≤ (n : ℝ) / δ := by rw [le_div_iff₀ hδ0]; nlinarith
        have hpow5 : 4 * (n : ℝ) ^ 2 / δ ≤ ((n : ℝ) / δ) ^ 5 := by
          have h4 : (4 : ℝ) ≤ ((n : ℝ) / δ) ^ 3 :=
            (by norm_num : (4 : ℝ) ≤ 2 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hnd 3)
          have h2 : (n : ℝ) ^ 2 / δ ≤ ((n : ℝ) / δ) ^ 2 := by
            rw [div_pow]; apply div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hδ0); nlinarith
          calc 4 * (n : ℝ) ^ 2 / δ = 4 * ((n : ℝ) ^ 2 / δ) := by ring
            _ ≤ ((n : ℝ) / δ) ^ 3 * ((n : ℝ) / δ) ^ 2 := mul_le_mul h4 h2 (by positivity) (by positivity)
            _ = ((n : ℝ) / δ) ^ 5 := by ring
        have hpl_mono := paperLog_mono (by
          have : 0 < H.poolFail δ i := lt_of_lt_of_le (by positivity) hξ_ge
          exact div_pos hn_pos this) (hdiv_le.trans hpow5)
        have hpl_pow : paperLog (((n : ℝ) / δ) ^ 5) ≤ 5 * paperLog ((n : ℝ) / δ) := by
          unfold paperLog
          refine max_le (by linarith [le_max_left 1 (Real.logb 2 ((n : ℝ) / δ))]) ?_
          rw [Real.logb_pow]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
        exact hpl_mono.trans hpl_pow
      have hterm : ∀ i : Fin (2 * n), (Ni i : ℝ) ≤
          2500 * 5 * 4096 * (H.commonWeight i / ε) ^ 4 * paperLog ((n : ℝ) / δ) := by
        intro i; refine (hNi i).trans ?_
        by_cases hact : 0 < H.commonWeight i ∧ H.poolTol ε i < 1
        · simp only [hact, and_self, ↓reduceIte]
          have hη4 : (H.poolTol ε i) ^ (-4 : ℤ) = 4096 * (H.commonWeight i / ε) ^ 4 := by
            unfold FermionicObjective.poolTol; rw [_root_.zpow_neg, zpow_ofNat, div_pow, inv_div]
            field_simp [hε.ne']; ring
          rw [hη4]
          have hmul := mul_le_mul_of_nonneg_left (hlog_xi i)
            (show 0 ≤ 2500 * (4096 * (H.commonWeight i / ε) ^ 4) by positivity)
          linarith
        · simp only [hact, ↓reduceIte]; have := paperLog_pos ((n : ℝ) / δ); positivity
      have hsum_u4 : ∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 4 ≤ 4 * L ^ 4 := by
        have hper : ∀ i : Fin (2 * n), (H.commonWeight i / ε) ^ 4 ≤ L ^ 2 * (H.commonWeight i / ε) ^ 2 := by
          intro i
          have hle : H.commonWeight i / ε ≤ L := div_le_div_of_nonneg_right (H.commonWeight_le_lambdaH i) hε.le
          have hsq : (H.commonWeight i / ε) ^ 2 ≤ L ^ 2 :=
            pow_le_pow_left₀ (div_nonneg (H.commonWeight_nonneg i) hε.le) hle 2
          calc (H.commonWeight i / ε) ^ 4 = (H.commonWeight i / ε) ^ 2 * (H.commonWeight i / ε) ^ 2 := by ring
            _ ≤ L ^ 2 * (H.commonWeight i / ε) ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
        have hsum2 : ∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 2 ≤ 4 * L ^ 2 := by
          simp_rw [div_pow, ← Finset.sum_div]
          calc (∑ i : Fin (2 * n), (H.commonWeight i) ^ 2) / ε ^ 2 ≤ (4 * H.lambdaH ^ 2) / ε ^ 2 :=
                div_le_div_of_nonneg_right H.sum_commonWeight_sq_le (sq_nonneg ε)
            _ = 4 * L ^ 2 := by dsimp [L]; rw [div_pow]; ring
        calc ∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 4
            ≤ ∑ i : Fin (2 * n), L ^ 2 * (H.commonWeight i / ε) ^ 2 := Finset.sum_le_sum fun i _ => hper i
          _ = L ^ 2 * ∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 2 := (Finset.mul_sum _ _ _).symm
          _ ≤ L ^ 2 * (4 * L ^ 2) := mul_le_mul_of_nonneg_left hsum2 (sq_nonneg L)
          _ = 4 * L ^ 4 := by ring
      have hpl_nn : 0 ≤ paperLog ((n : ℝ) / δ) := (paperLog_pos _).le
      calc ∑ i : Fin (2 * n), (Ni i : ℝ)
          ≤ ∑ i : Fin (2 * n), 2500 * 5 * 4096 * (H.commonWeight i / ε) ^ 4 * paperLog ((n : ℝ) / δ) :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = 2500 * 5 * 4096 * paperLog ((n : ℝ) / δ) * ∑ i : Fin (2 * n), (H.commonWeight i / ε) ^ 4 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ 2500 * 5 * 4096 * paperLog ((n : ℝ) / δ) * (4 * L ^ 4) :=
            mul_le_mul_of_nonneg_left hsum_u4 (by positivity)
        _ ≤ 3 * 10 ^ 8 * L ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ) := by
            have hnn : 0 ≤ L ^ 4 * paperLog ((n : ℝ) / δ) := by positivity
            linarith [show 2500 * 5 * 4096 * paperLog ((n : ℝ) / δ) * (4 * L ^ 4) =
                204800000 * (L ^ 4 * paperLog ((n : ℝ) / δ)) by ring,
              show 3 * (10 : ℝ) ^ 8 * L ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ) =
                300000000 * (L ^ 4 * paperLog ((n : ℝ) / δ)) by ring]
    · intro p hp
      exact (assemblyExecuted Ni Si hmono (fun i => hBi i p hp)).mono
        le_rfl le_rfl (Nat.le_add_right _ _)

end WUP.FermionicPool
