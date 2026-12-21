import WUP.ADAPTGradients.StructuralL1Branch
import WUP.ADAPTGradients.StructuralL1Signal

/-! Joint finite-output and query guarantee conditional on an amplified suffix identity. -/
namespace WUP.ADAPTGradients.L1
noncomputable section
open BigOperators Matrix WUP.Foundations
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

variable {n M B w a : ℕ} {inp : GradApproxOracleInput M B w} {P : Fin M → PauliString n}
  {fresh : Bool}

def Transfer (inp : GradApproxOracleInput M B w) (P : Fin M → PauliString n)
    (Δ : ℝ) (ρ : ℕ → MState (QubitVec (n+1))) (target : Fin B → ℝ) : Prop :=
  let t := Real.arcsin (Δ / inp.lam) / Real.pi
  (inp.A ≤ 1 → ∀ b, |(0 : ℝ) - target b| ≤ inp.eps) ∧
  (∀ u, 1 < inp.A → inp.A * u ≤ 1 / 4 → |u - t| ≤ 1 / (1024 * inp.A) →
    ∀ b, |(0 : ℝ) - target b| ≤ inp.eps) ∧
  (∀ (r y : ℕ) (f : ℝ) (raw : Fin M → ℝ) (out : Fin B → ℝ),
    0 < Δ → 1 / 2 ≤ Real.sin (Real.pi * ((2 * r + 1 : ℕ) : ℝ) * t) →
    inp.tau / 4 ≤ f → f ≤ 2 * inp.upperLam → f / inp.tau ≤ (y : ℝ) → 1 ≤ y →
    |f - inp.lam * calibRatio (2*r+1) t| ≤ inp.tau / 16 →
    (∀ j, |raw j - (ρ r).exp_val (liftFlagHerm (negYFlagOp (pauliHerm (P j))))| ≤ 1 / (8 * (y : ℝ))) →
    (∀ b, |out b - ∑ j : Fin M, inp.betaHat b j *
      (inp.T * f * max (-1 : ℝ) (min 1 (raw j)))| ≤ inp.eps / 8) →
    ∀ b, |out b - target b| ≤ inp.eps)

def stageRate (inp : GradApproxOracleInput M B w) (fresh : Bool) (x : ℝ) : ℝ :=
  36 * inp.beta * inp.L * (l1RawC * paperLog (M:ℝ)^l1RawLog * paperLog ((M:ℝ)/inp.delta)) *
    (6 * inp.beta) ^ (if fresh then 2 else 4 : ℕ) * x ^ (if fresh then 1 else 3 : ℕ)

def stageRankRate (inp : GradApproxOracleInput M B w) (fresh : Bool) (P : Fin M → PauliString n) (x : ℝ) : ℝ :=
  36 * inp.beta * inp.L * (l1RawC * (if fresh then paperLog (M:ℝ)^5 else paperLog (2 + (((pauliCommMatrix P).rank / 2 : ℕ) : ℝ))) * paperLog ((M:ℝ)/inp.delta)) *
    (6 * inp.beta) ^ (if fresh then 2 else 4 : ℕ) * x ^ (if fresh then 1 else 3 : ℕ)

def rankFactor (fresh : Bool) (P : Fin M → PauliString n) (sharp : Bool) : ℝ :=
  if sharp then (if fresh then paperLog (M:ℝ)^5 else paperLog (2 + (((pauliCommMatrix P).rank / 2 : ℕ) : ℝ)))
  else paperLog (M:ℝ)^l1RawLog

lemma rankFactor_nonneg (fresh : Bool) (P : Fin M → PauliString n) (sharp : Bool) :
    0 ≤ rankFactor fresh P sharp := by
  have hm := paperLog_ge_one (M:ℝ)
  have hr := paperLog_ge_one (2 + (((pauliCommMatrix P).rank / 2 : ℕ) : ℝ))
  unfold rankFactor
  split_ifs <;> positivity

lemma rankFactor_copies (d : Med inp) (R : Raw inp fresh P d) (s : R.p.Transcript)
    (sharp : Bool) :
    (R.p.transcriptCopies s : ℝ) ≤ l1RawC * rankFactor fresh P sharp *
      paperLog ((M:ℝ)/inp.delta) * (stageY inp d : ℝ) ^ (if fresh then 2 else 4 : ℕ) := by
  cases sharp
  · exact R.hcopies s
  · cases fresh
    · exact R.hcopiesPair rfl s
    · exact R.hcopies s

def stageRateFor (inp : GradApproxOracleInput M B w) (fresh : Bool) (P : Fin M → PauliString n) (sharp : Bool) (x : ℝ) : ℝ :=
  36 * inp.beta * inp.L * (l1RawC * rankFactor fresh P sharp * paperLog ((M:ℝ)/inp.delta)) *
    (6 * inp.beta) ^ (if fresh then 2 else 4 : ℕ) * x ^ (if fresh then 1 else 3 : ℕ)

def batchRate (inp : GradApproxOracleInput M B w) (x : ℝ) : ℝ :=
  l1RawC * paperLog (M:ℝ)^2 * (6 * inp.beta * x)^2

lemma nonneg_rates (hv : inp.Valid) (fresh : Bool) {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ stageRate inp fresh x ∧ 0 ≤ batchRate inp x := by
  have hL := hv.L_pos
  have hb := hv.beta_pos
  have hc := l1RawC_ge_one
  have hm := paperLog_ge_one (M:ℝ)
  have hd := paperLog_ge_one ((M:ℝ)/inp.delta)
  unfold stageRate batchRate
  constructor <;> positivity

lemma nonneg_ratesFor (hv : inp.Valid) (fresh : Bool) (P : Fin M → PauliString n)
    (sharp : Bool) {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ stageRateFor inp fresh P sharp x ∧ 0 ≤ batchRate inp x := by
  have hL := hv.L_pos
  have hb := hv.beta_pos
  have hc := l1RawC_ge_one
  have hm := rankFactor_nonneg fresh P sharp
  have hd := paperLog_ge_one ((M:ℝ)/inp.delta)
  unfold stageRateFor
  exact ⟨by positivity, (nonneg_rates hv fresh hx).2⟩

lemma rateFor (sharp : Bool) (hv : inp.Valid) {x : ℝ} (hx : 1 ≤ x) (d : Med inp)
    (R : Raw inp fresh P d)
    (hk : ((2 * sL1R inp d + 1 : ℕ) : ℝ) * x ≤ 12 * inp.beta * inp.L)
    (hy : (stageY inp d : ℝ) ≤ 6 * inp.beta * x) (s : R.p.Transcript) :
    (((6 * sL1R inp d + 3) * R.p.transcriptCopies s : ℕ) : ℝ) ≤ stageRateFor inp fresh P sharp x := by
  have hb := hv.beta_pos
  have hc := l1RawC_ge_one
  have hm := rankFactor_nonneg fresh P sharp
  have hd := paperLog_ge_one ((M:ℝ)/inp.delta)
  let C := l1RawC * rankFactor fresh P sharp * paperLog ((M:ℝ)/inp.delta)
  have hC : 0 ≤ C := by unfold C; positivity
  let e : ℕ := if fresh then 1 else 3
  have he : (if fresh then 2 else 4 : ℕ) = e + 1 := by cases fresh <;> rfl
  rw [Nat.cast_mul]
  calc
    _ ≤ ((6 * sL1R inp d + 3 : ℕ) : ℝ) * (C * (stageY inp d : ℝ) ^ (if fresh then 2 else 4 : ℕ)) :=
      mul_le_mul_of_nonneg_left (rankFactor_copies d R s sharp) (by positivity)
    _ ≤ ((6 * sL1R inp d + 3 : ℕ) : ℝ) * (C * (6 * inp.beta * x) ^ (if fresh then 2 else 4 : ℕ)) := by gcongr
    _ = 3 * (((2 * sL1R inp d + 1 : ℕ) : ℝ) * x) * C * (6 * inp.beta) ^ (e+1) * x ^ e := by
      rw [he, mul_pow, pow_succ x]; push_cast; ring
    _ ≤ 3 * (12 * inp.beta * inp.L) * C * (6 * inp.beta) ^ (e+1) * x ^ e := by gcongr
    _ = _ := by unfold stageRateFor; rw [he]; dsimp only [e,C]; ring

lemma rate (hv : inp.Valid) {x : ℝ} (hx : 1 ≤ x) (d : Med inp)
    (R : Raw inp fresh P d)
    (hk : ((2 * sL1R inp d + 1 : ℕ) : ℝ) * x ≤ 12 * inp.beta * inp.L)
    (hy : (stageY inp d : ℝ) ≤ 6 * inp.beta * x) (s : R.p.Transcript) :
    (((6 * sL1R inp d + 3) * R.p.transcriptCopies s : ℕ) : ℝ) ≤ stageRate inp fresh x :=
  rateFor false hv hx d R hk hy s

def Branch.Success (q : Branch n B) (inp : GradApproxOracleInput M B w) (fresh : Bool)
    (r : ℕ) (x : ℝ) (ρ : MState (QubitVec (n+1))) (target : Fin B → ℝ) : Prop :=
  1 - inp.delta / 4 ≤ probEvent (q.p.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
    (fun t =>
      (((6 * r + 3) * q.p.transcriptCopies t : ℕ) : ℝ) ≤ stageRate inp fresh x ∧
      (fresh = true → (q.batch : ℝ) ≤ batchRate inp x) ∧
      ∀ b, |q.p.transcriptOut t b - target b| ≤ inp.eps)

def Branch.SuccessFor (q : Branch n B) (inp : GradApproxOracleInput M B w) (fresh : Bool)
    (P : Fin M → PauliString n) (sharp : Bool) (r : ℕ) (x : ℝ) (ρ : MState (QubitVec (n+1))) (target : Fin B → ℝ) : Prop :=
  1 - inp.delta / 4 ≤ probEvent (q.p.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
    (fun t =>
      (((6 * r + 3) * q.p.transcriptCopies t : ℕ) : ℝ) ≤ stageRateFor inp fresh P sharp x ∧
      (fresh = true → (q.batch : ℝ) ≤ batchRate inp x) ∧
      ∀ b, |q.p.transcriptOut t b - target b| ≤ inp.eps)

lemma successFor (sharp : Bool) (hv : inp.Valid) (ha : 1 < inp.A) {Δ : ℝ}
    (hd : 0 ≤ Δ) (hd' : Δ ≤ inp.lam)
    {ρ : ℕ → MState (QubitVec (n+1))} {target : Fin B → ℝ}
    (transfer : Transfer inp P Δ ρ target)
    (d : Med inp) (R : Raw inp fresh P d)
    (hle : uMed inp d ≤ 1 / 2)
    (hg : |uMed inp d - Real.arcsin (Δ / inp.lam) / Real.pi| ≤ 1 / (1024 * inp.A)) :
    (branch d R).SuccessFor inp fresh P sharp (sL1R inp d) (max 1 (Δ * inp.T / inp.eps))
      (ρ (sL1R inp d)) target := by
  let x := max 1 (Δ * inp.T / inp.eps)
  have hx : 1 ≤ x := le_max_left _ _
  let m := sL1CalibBits (l1Finite inp)
  have hA := (l1Finite_fields inp hv).2.2.2.2.2.2.2.1
  have hst := ramCheckStage1Stop_val (l1Finite inp) (l1Finite_valid inp hv) m d
  rw [hA] at hst
  change stop inp d = decide (inp.A * uMed inp d ≤ 1 / 4) at hst
  unfold branch
  split
  · rename_i hs
    have hzero := transfer.2.1 _ ha (of_decide_eq_true (hst.symm.trans hs)) hg
    unfold Branch.SuccessFor
    rw [probEvent_eq_one_of_forall _ (fun t => ?_)]
    · linarith only [hv.delta_pos]
    · obtain ⟨hr,hb⟩ := nonneg_ratesFor hv fresh P sharp hx
      refine ⟨?_, fun _ => ?_, hzero⟩
      · change (((6 * sL1R inp d + 3) * 0 : ℕ) : ℝ) ≤ _
        simpa using hr
      · change ((0 : ℕ) : ℝ) ≤ _
        rw [Nat.cast_zero]; exact hb
  · rename_i hs
    have hbig : 1 / 4 < inp.A * uMed inp d :=
      lt_of_not_ge fun h => hs (hst.trans (decide_eq_true h))
    have hm : 8192 * inp.A ≤ (2 : ℝ) ^ m := by
      unfold m sL1CalibBits
      rw [hA]
      exact (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) _)
    obtain ⟨hΔ, hsin, hk, hscale, hy⟩ := active_scale inp hv ha hd hd' hm d hle hbig hg
    obtain ⟨hfd, hfn, hfeq, hf, hyeq, hypos, _⟩ := stage_spec hv ha d
    let f := (sL1ScaleY inp d).1
    let y := stageY inp d
    let r := sL1R inp d
    have hy' : (stageY inp d : ℝ) ≤ 6 * inp.beta * x := by rw [hyeq, hfeq]; exact hy
    have hsc : |ratWordToReal f - inp.lam * calibRatio (2*r+1)
        (Real.arcsin (Δ / inp.lam) / Real.pi)| ≤ inp.tau / 16 := by
      unfold f; rw [hfeq]; exact hscale
    let bad : R.p.Transcript → Prop := fun s => ∃ j, 1 / (8 * (y : ℝ)) <
      |(R.p.transcriptOut s j : ℝ) / R.D - (ρ r).exp_val (liftFlagHerm (negYFlagOp (pauliHerm (P j))))|
    let S := AdaptiveBatchProtocol.iidSupply (B := R.B) (ρ r)
    have hbad : probEvent (R.p.transcriptLaw S) bad ≤ inp.delta / 4 := R.hacc (ρ r)
    have hgood : 1 - inp.delta / 4 ≤ probEvent (R.p.transcriptLaw S) (fun s => ¬ bad s) := by
      linarith only [hbad, probEvent_compl (R.p.transcriptLaw S) bad]
    let post := l1Post inp f R.D
    let ops := l1PostBits inp (stageW inp d) R.D
    rw [← costedMap_transcriptLaw_probEvent post ops] at hgood
    unfold Branch.SuccessFor active
    dsimp only
    refine hgood.trans (probEvent_mono _ fun z hz => ?_)
    let s := (CostedBatchProtocol.costedBindTranscriptEquiv R.p
      (fun v => CostedBatchProtocol.halt (post v) ops 0) z).1
    have hs' : ¬ bad s := hz
    unfold bad at hs'
    push Not at hs'
    rw [costedMap_transcriptCopies_eq, costedMap_transcriptOut_eq]
    refine ⟨rateFor sharp hv hx d R hk hy' s, ?_, ?_⟩
    · intro h
      have hc := l1RawC_ge_one
      exact (R.hfresh h).trans (by unfold batchRate; gcongr)
    · refine transfer.2.2 r y (ratWordToReal f)
        (fun j => (R.p.transcriptOut s j : ℝ)/R.D) (post (R.p.transcriptOut s))
        hΔ hsin hf.1 hf.2 ?_ hypos hsc hs'
        (l1Post_spec inp hv f hfn.le hfd R.D R.hD _ (R.hnum s))
      unfold y
      rw [hyeq]
      exact Nat.le_ceil _

lemma success (hv : inp.Valid) (ha : 1 < inp.A) {Δ : ℝ}
    (hd : 0 ≤ Δ) (hd' : Δ ≤ inp.lam)
    {ρ : ℕ → MState (QubitVec (n+1))} {target : Fin B → ℝ}
    (transfer : Transfer inp P Δ ρ target)
    (d : Med inp) (R : Raw inp fresh P d)
    (hle : uMed inp d ≤ 1 / 2)
    (hg : |uMed inp d - Real.arcsin (Δ / inp.lam) / Real.pi| ≤ 1 / (1024 * inp.A)) :
    (branch d R).Success inp fresh (sL1R inp d) (max 1 (Δ * inp.T / inp.eps))
      (ρ (sL1R inp d)) target :=
  successFor false hv ha hd hd' transfer d R hle hg

end
end WUP.ADAPTGradients.L1
