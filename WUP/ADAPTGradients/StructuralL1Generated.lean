import WUP.ADAPTGradients.StructuralL1Generation
import WUP.ADAPTGradients.StructuralL1OracleAssembly

/-! # Generated L.1 execution, including the coefficient programs -/
noncomputable section
namespace WUP.ADAPTGradients.L1
open WUP.Foundations WUP.GeneralTomography WUP.PauliTomography.UniformPublic
open scoped Classical Matrix.Norms.L2Operator
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
variable {n M a B w : ℕ} {inp : GradApproxOracleInput M B w}

/-- Constants and input machine are fixed before any problem instance. -/
structure GenerationPlan where
  A : ℝ
  K : ℝ
  b : ℕ
  e : ℕ
  hA : 1 ≤ A
  hK : 0 < K
  charge : ∀ {n M : ℕ}, 1 ≤ n → 2 ≤ M → ∀ L : Fin M → PauliString n,
    ∀ {ε δ Z : ℝ}, 0 < ε → ε ≤ 1/2 → 0 < δ → δ < 1/2 →
    sizeReal n M ε δ ≤ Z → ∀ (fresh : Bool) {base prev : ℝ}, base ≤ prev →
      GenerationCharge fresh L ε δ base (prev + generationRate A K b e Z)

theorem generationPlan_exists :
    Nonempty GenerationPlan := by
  obtain ⟨A,K,b,e,ha,hk,hc⟩ := generation_charges
  exact ⟨⟨A,K,b,e,ha,hk,hc⟩⟩

private lemma stage_size (a n : ℕ) (hv : inp.Valid) (ha : 1 < inp.A) (d : Med inp) :
    let ε := 1 / (8 * (stageY inp d : ℝ))
    0 < ε ∧ ε ≤ 1/2 ∧ sizeReal (n+1) M ε (inp.delta/4) ≤ 512 * (64*sL1Base n a inp) := by
  obtain ⟨hy,hy'⟩ := (stage_spec hv ha d).2.2.2.2.2
  have hy1 : (1:ℝ) ≤ stageY inp d := by exact_mod_cast hy
  have hx := (Work.input_bounds n a inp hv d (stageY inp d) (stageW inp d) 0 hy'
    (sL1ScaleWidth_le n a inp hv d)).1
  have h4 := paperLog_four_mul_le (show 1 ≤ 1/inp.delta from
    (one_le_div hv.delta_pos).mpr (by linarith [hv.delta_lt_half]))
  rw [show 4 * (1 / inp.delta) = 1 / (inp.delta/4) by ring] at h4
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith), ?_⟩
  simp only [sizeReal, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Nat.cast_zero, add_zero,
    one_div, inv_inv] at hx h4 ⊢
  linarith [Nat.cast_nonneg (α:=ℝ) n, Nat.cast_nonneg (α:=ℝ) M,
    paperLog_ge_one inp.delta⁻¹]

private lemma transfer_output {u v : ℕ}
    {p : CostedBatchProtocol (QubitVec (n+1)) (Fin B → ℝ) u}
    {p' : CostedBatchProtocol (QubitVec (n+1)) (Fin B → ℝ) v}
    (hb : u = v) (he : HEq p p') (t : p.Transcript) :
    ∃ t' : p'.Transcript, p.transcriptOut t = p'.transcriptOut t' := by
  subst v
  have he' := eq_of_heq he
  subst p'
  exact ⟨t,rfl⟩

/-- Even a transcript of probability zero decodes a vector of integers produced
    by the tied output controller, or the all-zero vector on early exit. -/
theorem UsesController.output {fresh : Bool} {P : Fin M → PauliString n} {q : Proc n a B}
    (h : UsesController q inp fresh P) (τ : q.Transcript) :
    q.output τ = (fun _ => 0) ∨
    ∃ (d : Med inp) (R : Raw inp fresh P d) (t : R.p.Transcript),
      (∀ j, (R.p.transcriptOut t j).natAbs ≤ R.D) ∧
      ∀ b, q.output τ b =
        (l1PostInt inp (sL1ScaleY inp d).1 R.D (R.p.transcriptOut t) b : ℝ) /
          2 ^ (2 * tiedPostOutPrec inp) := by
  rcases h τ.1 with ⟨hb,he⟩ | ⟨d,R,_,_,hb,he,_⟩
  · obtain ⟨t,ht⟩ := transfer_output (p':=(halted n B).p) hb he τ.2
    exact Or.inl ht
  · obtain ⟨t,ht⟩ := transfer_output (p':=(active d R).p) hb he τ.2
    change q.output τ = (CostedBatchProtocol.costedMap (l1Post inp (sL1ScaleY inp d).1 R.D)
      (l1PostBits inp (stageW inp d) R.D) 0 R.p).transcriptOut t at ht
    have out := ht.trans (costedMap_transcriptOut_eq (l1Post inp (sL1ScaleY inp d).1 R.D)
      (l1PostBits inp (stageW inp d) R.D) R.p t)
    let z := (CostedBatchProtocol.costedBindTranscriptEquiv R.p
      (fun x => CostedBatchProtocol.halt (l1Post inp (sL1ScaleY inp d).1 R.D x)
        (l1PostBits inp (stageW inp d) R.D) 0) t).1
    exact Or.inr ⟨d,R,z,R.hnum z,fun b => congrFun out b⟩

theorem UsesController.dyadic {fresh : Bool} {P : Fin M → PauliString n} {q : Proc n a B}
    (h : UsesController q inp fresh P) (τ : q.Transcript) :
    ∃ z : Fin B → ℤ, ∀ b, q.output τ b = (z b : ℝ) / 2 ^ (2 * tiedPostOutPrec inp) := by
  rcases h.output τ with hz | ⟨d,R,t,_,ht⟩
  · exact ⟨fun _ => 0,by simp [hz]⟩
  · exact ⟨_,ht⟩

/-- Full SRAM overhead for every feedback synthesis, at the actual operand. -/
def calibrationGeneration (q : Proc n a B) (h : Histories q.m_bits q.k_med) : ℕ :=
  if q.runStage1 then
    ∑ i, ∑ j : Fin q.m_bits, WUP.PauliTomography.finiteSynthWork q.p_qft
      (feedbackPhaseDyadicMat j.val (h i j) (finiteEntryBits 1 q.p_qft))
  else 0

lemma calibrationGeneration_le (inp : GradApproxOracleInput M B w)
    (q : Proc n a B) (τ : q.Transcript) (h : Histories q.m_bits q.k_med) :
    calibrationGeneration q h ≤ skSramOverhead * executionWork inp q τ h := by
  have h₀ : initialExecution inp q τ.1 h ≤ executionWork inp q τ h :=
    (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  refine le_trans ?_ (Nat.mul_le_mul_left _ h₀)
  unfold calibrationGeneration initialExecution
  split
  · refine le_trans ?_ (Nat.mul_le_mul_left skSramOverhead (Nat.le_add_left _ _))
    refine le_trans ?_ (Nat.mul_le_mul_left skSramOverhead (Nat.le_add_left _ _))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold repetitionWork
    refine le_trans ?_ (Nat.mul_le_mul_left skSramOverhead (Nat.le_add_left _ _))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    unfold roundBits WUP.PauliTomography.finiteSynthWork
    exact Nat.mul_le_mul_left _
      ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))
  · exact Nat.zero_le _

def GeneratedRun (inp : GradApproxOracleInput M B w)
    (fresh : Bool) (P : Fin M → PauliString n) (q : Proc n a B)
    (τ : q.Transcript) (h : Histories q.m_bits q.k_med) (total : ℝ) : Prop :=
  let base := ((q.actualWork τ + calibrationGeneration q h : ℕ) : ℝ)
  (q.batchOf τ.1 = 0 ∧ HEq (q.stage2CostedOf τ.1) (halted n B).p ∧
    base ≤ total) ∨
  ∃ (d : Med inp) (R : Raw inp fresh P d),
    ¬ stop inp d = true ∧ q.rOf τ.1 = sL1R inp d ∧ q.batchOf τ.1 = R.B ∧
    HEq (q.stage2CostedOf τ.1) (active d R).p ∧
    (∃ (ops : ℕ) (Q : CostedBatchProtocol (QubitVec (n+1)) (Fin M → ℝ) R.B),
      RawOrigin fresh P (stageY inp d) inp.delta R.D ops Q ∧
      R.p = CostedBatchProtocol.costedMap (fun v j => signedNum R.D (v j)) ops 0 Q) ∧
    GenerationCharge fresh (fun i => Fin.cons Pauli1.Y (P i))
      (1 / (8 * (stageY inp d : ℝ))) (inp.delta/4) base total

theorem generated_run (g : GenerationPlan) (a : ℕ) (hv : inp.Valid) (hM : 2 ≤ M)
    (fresh app : Bool) (P : Fin M → PauliString n) (bits : ℕ) :
    let q := procedure a inp hv hM fresh app P bits
    let Z := 512 * (64*sL1Base n a inp)
    ∀ (τ : q.Transcript) (h : Histories q.m_bits q.k_med) {prev : ℝ}, (q.actualWork τ : ℝ) ≤ prev →
      GeneratedRun inp fresh P q τ h ((1 + (skSramOverhead : ℝ)) * prev + generationRate g.A g.K g.b g.e Z) := by
  have hz : 1 ≤ 512 * (64*sL1Base n a inp) := by linarith [(sL1Base_spec n a inp hv).1]
  have hnn := generationRate_nonneg g.b g.e g.hA g.hK hz
  have hbase (q : Proc n a B) (τ : q.Transcript) (h : Histories q.m_bits q.k_med)
      (he : executionWork inp q τ h ≤ q.actualWork τ) {prev : ℝ} (hp : (q.actualWork τ : ℝ) ≤ prev) :
      ((q.actualWork τ + calibrationGeneration q h : ℕ) : ℝ) ≤ (1 + (skSramOverhead : ℝ)) * prev := by
    have hc := (calibrationGeneration_le inp q τ h).trans (Nat.mul_le_mul_left _ he)
    rw [add_mul, one_mul, Nat.cast_add]
    refine add_le_add hp (le_trans (Nat.cast_le.mpr hc) ?_)
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
  intro q Z τ h prev hp'
  have hp := hbase q τ h (executionWork_le a hv hM fresh app P bits τ h).1 hp'
  by_cases ha : 1 < inp.A
  · rcases procedure_usesController a hv hM fresh app P bits τ.1 with ⟨hb,he⟩ |
      ⟨d,R,hs,hr,hb,he,ho⟩
    · exact Or.inl ⟨hb,he,hp.trans (le_add_of_nonneg_right hnn)⟩
    obtain ⟨he0,he1,hz'⟩ := stage_size a n hv ha d
    exact Or.inr ⟨d,R,hs,hr,hb,he,ho,g.charge (by omega) hM _ he0 he1
      (div_pos hv.delta_pos (by norm_num)) (by linarith [hv.delta_lt_half]) hz' fresh hp⟩
  · have halt : ∀ r : q.CalRuns,
        q.batchOf r = 0 ∧ HEq (q.stage2CostedOf r) (halted n B).p := by
      unfold q procedure
      rw [dite_eq_right ha]
      intro r
      exact ⟨rfl,HEq.rfl⟩
    exact Or.inl ⟨(halt τ.1).1,(halt τ.1).2,hp.trans (le_add_of_nonneg_right hnn)⟩

end WUP.ADAPTGradients.L1

namespace WUP.ADAPTGradients.L1Oracle.Sources
open BigOperators Matrix WUP.Foundations WUP.ADAPTGradients.L1
open scoped Classical ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
variable {n M B w a : ℕ} (s : Sources M B w)
  {lam : ℝ} {rows : Fin B → Fin M → ℝ}

/-- Worst-case accounting on each path, including early exit and bad calibration. -/
def Generated (g : GenerationPlan) (lam : ℝ) (rows : Fin B → Fin M → ℝ)
    (fresh : Bool) (P : Fin M → PauliString n) (q : Proc n a B) (bits : ℕ) : Prop :=
  let i := s.input lam rows
  let S := 64 * sL1Base n a i
  UniformExecution q i fresh P bits ∧ s.Charged lam rows q ∧
    ∀ (τ : q.Transcript) (h : Histories q.m_bits q.k_med), GeneratedRun i fresh P q τ h
      ((1 + (skSramOverhead : ℝ)) * (l1AllConst * (257 * S^2) ^ l1AllDeg +
        2 * (((s.maxSize + 3) * 64 : ℕ) : ℝ) * S^(s.degree+2)) +
        generationRate g.A g.K g.b g.e (512 * S))

theorem generated (g : GenerationPlan) (a : ℕ) (h : s.Represents lam rows) (hM : 2 ≤ M)
    (fresh app : Bool) (P : Fin M → PauliString n) (bits : ℕ)
    (hb : (bits : ℝ) ≤ 256 * (64 * sL1Base n a (s.input lam rows))^2) :
    s.Generated g lam rows fresh P
      (procedure a (s.input lam rows) (s.valid h) hM fresh app P bits) bits := by
  have hc := s.charged a h hM fresh app P bits hb
  exact ⟨procedure_uniformExecution a (s.valid h) hM fresh app P bits, hc,
    fun τ hist => generated_run g a (s.valid h) hM fresh app P bits τ hist (hc τ).2⟩

end WUP.ADAPTGradients.L1Oracle.Sources
