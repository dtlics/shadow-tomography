import WUP.FermionicPool.Table3UniformWork
import WUP.GeneralTomography.StructuralRetainedTracedMain

/-! Tapes for retained Table 3. The fee pays for the cache and every
adaptive stage on every repetition, preserving the original protocol. -/
noncomputable section
namespace WUP.FermionicPool
open WUP.Foundations WUP.GeneralTomography WUP.ADAPTGradients
open WUP.GeneralTomography.SynthesisWork WUP.GeneralTomography.RetainedReplay
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def row3RetainedTraced (n : ℕ) : RetainedRow.RunPredicate n :=
  fun {M B} T η P fee =>
    let C := fun i => liftedMajoranaLocalCircuitDesc n (T i)
    let O := fun i => liftFlagHerm (negYFlagOp (majoranaWordHerm n (T i)))
    let src := fun i => majoranaSource n (T i)
    let R := h3Size M (n+1) (n+1) η
    ∃ (s : FiniteH3Samplers C O η) (stages : H3Stages (n+1) M B η),
      P = h3Protocol (ε:=η) stages ∧
      row3Retained n T η P (h3GenerationWork s + majoranaModel.machine.inputCost src 1 η) ∧
      (∀ j, IsFiniteSamplerWithZ j (s j) ∧ IsSourceSampler majoranaModel.machine src j (s j) ∧
        LevelCacheReady M (n+1) (n+1) 1 j ∧ LevelRuns C 1 j ∧ H3AcceptanceReady j (s j) ∧
        ∀ hist k σ, H3PhysicalStage σ (stages j hist k σ) ∧
          FiniteH3At j (s j) hist k.val σ (stages j hist k σ) ∧
          TracedAt (factor R) j (s j) hist k.val σ (stages j hist k σ)) ∧
      fee = h3GenerationWork s + extraWork s + majoranaModel.machine.inputCost src 1 η

def tracedRowBudget (p : Polynomial ℝ) :=
  p + Polynomial.C (upgrade_total.choose : ℝ) * (p^2 + 2)^upgrade_total.choose_spec.choose

lemma tracedRowBudget_le (p : Polynomial ℝ) (X : ℝ) :
    p.eval X ≤ (tracedRowBudget p).eval X := by
  simp only [tracedRowBudget, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_ofNat]
  exact le_add_of_nonneg_right (by positivity)

private theorem upgradeFee {n M a S : ℕ} {η : ℝ}
    {C : Fin M → LocalGateCircuitDesc a n S} {O : Fin M → HermitianMat (QubitVec n) ℂ}
    (s : FiniteH3Samplers C O η) (src N t : ℕ) {p : Polynomial ℝ} {X : ℝ}
    (h : (t:ℝ) + (N:ℝ) * ((h3GenerationWork s + src : ℕ) : ℝ) ≤ p.eval X) :
    (t:ℝ) + (N:ℝ) * ((h3GenerationWork s + extraWork s + src : ℕ) : ℝ) ≤
      (tracedRowBudget p).eval X := by
  have hb := upgrade_total.choose_spec.choose_spec s N (t + N*src)
  have hc := (Nat.cast_le (α:=ℝ)).mpr hb
  push_cast at h hc ⊢
  simp only [tracedRowBudget, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_ofNat]
  have hh : (t:ℝ) + N*src + N*h3GenerationWork s ≤ p.eval X := by linarith only [h]
  have hp : 0 ≤ p.eval X := le_trans (by positivity) hh
  rw [show (t:ℝ) + N*(h3GenerationWork s + (extraWork s:ℝ) + src) =
    (t:ℝ) + N*src + N*(h3GenerationWork s + (extraWork s:ℝ)) by ring]
  refine hc.trans (le_trans ?_ (le_add_of_nonneg_left hp))
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg (p.eval X - 1/2)]) _

theorem RetainedRow.Result.traced {n : ℕ} {isOcc : Fin n → Bool}
    {H : FermionicObjective n} {ε δ : ℝ} {p : Polynomial ℝ}
    (h : RetainedRow.Result (row3Retained n) p isOcc H ε δ) :
    RetainedRow.Result (row3RetainedTraced n) (tracedRowBudget p) isOcc H ε δ := by
  obtain ⟨words,M,e,B,A,c,P,hc,b,u,N,post,fee,best,
    h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22⟩ := h
  have hrun := h14
  obtain ⟨_,_,_,s,stages,heq,hs,hfee⟩ := h14
  subst fee
  let η := min (1 / (4 * (H.lambdaH / ε))) (1/2)
  let R := h3Size M (n+1) (n+1) η
  have hR : 2 ≤ R := by
    unfold R h3Size
    exact_mod_cast (le_max_left (2:ℝ) _).trans (Nat.le_ceil _)
  let src := fun i => majoranaSource n (e i).1
  let charge := majoranaModel.machine.inputCost src 1 η
  refine ⟨words,M,e,B,A,c,P,hc,b,u,N,post,h3GenerationWork s + extraWork s + charge,best,
    h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,⟨s,stages,heq,hrun,?_,rfl⟩,
    h15,h16,h17,h18,h19,h20,?_,h22⟩
  · intro j
    obtain ⟨hf,hm,hcache,hacc,hstage⟩ := hs j
    refine ⟨hf,hm,hcache,levelRuns _ 1 j,hacc,?_⟩
    intro hist k σ
    obtain ⟨hp,hf'⟩ := hstage hist k σ
    exact ⟨hp,hf',stage hR (factor_spec R).1 (factor_spec R).2 hf'⟩
  · intro t
    obtain ⟨ho,hn,hs',hw⟩ := h21 t
    exact ⟨ho,hn,hs',upgradeFee s charge _ _ hw⟩

theorem table3_uniform_work_traced :
    ∃ work : Polynomial ℝ, ∀ {n : ℕ}, 2 ≤ n → ∀ {isOcc : Fin n → Bool},
      (Finset.univ : Finset (ExcitationCandidate n isOcc)).Nonempty →
      ∀ H : FermionicObjective n, 0 < H.lambdaH → ∀ {ε δ : ℝ},
      0 < ε → 1 ≤ H.lambdaH / ε → 0 < δ → δ < 1 →
      let L := H.lambdaH / ε
      let s := min (n : ℝ) L
      let X := (n : ℝ) + Fintype.card H.ι + L + paperLog (1 / δ)
      BoundedControllers 1 isOcc H ε δ (work.eval X)
        ((32768 * 10 ^ 9) * (n : ℝ)^2 * L^2 * paperLog ((2 + s)/δ))
        (2 * 10 ^ 14 * (n : ℝ)^2 * L^2 * paperLog (1/δ)) ∧
      BoundedControllers 2 isOcc H ε δ (work.eval X)
        ((32768 * (3 * 10 ^ 8)) * s^2 * L^2 * paperLog ((n:ℝ)/δ))
        (10^15 * s^2 * L^2 * paperLog ((n:ℝ)/(s*δ))) ∧
      RetainedRow.Result (row3RetainedTraced n) work isOcc H ε δ := by
  obtain ⟨p,hp⟩ := table3_uniform_work
  refine ⟨tracedRowBudget p,?_⟩
  intro n hn isOcc hne H hlam ε δ hε hL hd hd' L s X
  obtain ⟨⟨P,Q,hpack,hP,hQ⟩,⟨U,V,hpack',hU,hV⟩,h3⟩ := hp hn hne H hlam hε hL hd hd'
  have hw := tracedRowBudget_le p X
  exact ⟨⟨P,Q,hpack,hP.relax hw,hQ.relax hw⟩,⟨U,V,hpack',hU.relax hw,hV.relax hw⟩,h3.traced⟩

end WUP.FermionicPool
