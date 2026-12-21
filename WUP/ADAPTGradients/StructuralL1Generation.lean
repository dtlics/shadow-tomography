import WUP.ADAPTGradients.StructuralL1PauliModel
import WUP.ADAPTGradients.StructuralL1Uniform
import WUP.PauliTomography.UniformMainTotal
import WUP.GeneralTomography.StructuralGateSpace

/-! # Uniform generation costs on the selected tomography branch of L.1

The reset realizations furnish the output laws. Costs for their uniform implementations
are charged separately, on every transcript of the paired controller and on every
level table of the unpadded fresh controller, including all median repetitions. -/

noncomputable section
namespace WUP.ADAPTGradients.L1

open WUP.Foundations WUP.GeneralTomography WUP.BlockEncoding WUP.PauliTomography
open UniformPublic Schedule FeedbackWords
open scoped Classical Matrix.Norms.L2Operator
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

variable {n M a B w : ℕ} {inp : GradApproxOracleInput M B w}

/-- The charge is relative to the work already accounted for by calibration,
    state preparation, tomography execution, and output postprocessing. -/
def GenerationCharge (fresh : Bool) (L : Fin M → PauliString n)
    (ε δ base total : ℝ) : Prop :=
  if fresh then
    let η := min ε (1/2)
    let E := fun i => pauliToLocalGateCircuit (L i)
    let O := fun i => pauliHerm (L i)
    let C := thm_probe_space_finite.choose
    let d := thm_probe_space_finite.choose_spec.choose
    let G := C * (((n:ℝ)+1)*M*n/η)^d
    let model := pauliGateModel
    let c := fun i => pauliSource (L i)
    model.Supplies (a:=fun _ => 0) c E η ∧
      ∀ s : (j : Fin (peelingLevels η)) → SpaceFiniteLevel (ε:=η) E O 1 j,
        (∀ j, SpaceFiniteTable j (s j)) →
        (∀ j, IsSourceSampler model.machine c j (s j)) ∧
        base + ((2*structuralAmpIndex M δ + 1 : ℕ):ℝ) *
          (16*G + ((sourceFreshTables s + model.machine.inputCost c 1 η : ℕ):ℝ)) ≤ total
  else
    let E := bitsFor ε
    let F := bitsFor δ
    let st := memory L E F
    let Q := algorithm L E F
    let den := wordDen n M st
    let r := (pauliCommMatrix L).rank / 2
    ∃ C G D : ℕ, ResetTreeCert Q C G (2*n) D ∧
      (C : ℝ) ≤ main_uniform_total.choose * ε⁻¹^4 * paperLog (2+(r:ℝ)) * paperLog ((M:ℝ)/δ) ∧
      0 < den ∧
      (∃ a : ControllerPaid (envelope L E F) (ofInput L E F) M st,
        RunAudit a.limits M st (runFromMemoryWords uniformFiniteSynth1_of_finiteSK n M st)) ∧
      (∀ t : Q.Transcript, ∀ i, ∃ z : ℤ, z.natAbs ≤ den ∧
        AdaptiveBatchProtocol.transcriptOut t i = (z:ℝ)/(den:ℝ)) ∧
      ∀ t : Q.Transcript, base + ((G + D + den + transcriptCost L E F t : ℕ):ℝ) ≤ total

def generationRate (A K : ℝ) (b e : ℕ) (Z : ℝ) : ℝ :=
  (11 * Z) * (A * (Z^4)^b) + K * Z^e

lemma generationRate_nonneg {A K Z : ℝ} (b e : ℕ) (ha : 1 ≤ A) (hk : 0 < K) (hz : 1 ≤ Z) :
    0 ≤ generationRate A K b e Z := by
  have ha0 := zero_lt_one.trans_le ha
  have hz0 := zero_lt_one.trans_le hz
  unfold generationRate
  positivity

theorem generation_charges :
    ∃ (A K : ℝ) (b e : ℕ), 1 ≤ A ∧ 0 < K ∧
    ∀ {n M : ℕ}, 1 ≤ n → 2 ≤ M → ∀ L : Fin M → PauliString n,
    ∀ {ε δ Z : ℝ}, 0 < ε → ε ≤ 1/2 → 0 < δ → δ < 1/2 →
    sizeReal n M ε δ ≤ Z → ∀ (fresh : Bool) {base prev : ℝ}, base ≤ prev →
      GenerationCharge fresh L ε δ base (prev + generationRate A K b e Z) := by
  have hC : 1 ≤ thm_probe_space_finite.choose := thm_probe_space_finite.choose_spec.choose_spec.1
  obtain ⟨A,b,hA,hf⟩ := thm_source_space_unpadded pauliGateModel hC thm_probe_space_finite.choose_spec.choose
  obtain ⟨K,e,_,hK,hp⟩ := main_uniform_total.choose_spec
  refine ⟨A,K,b,e,hA,hK,?_⟩
  intro n M hn hM L ε δ Z hε he hδ hd hZ fresh base prev hbase
  have hm : (2:ℝ) ≤ M := by exact_mod_cast hM
  have hl := paperLog_ge_one (1/δ)
  have hn' := Nat.cast_nonneg (α:=ℝ) n
  have hi : 0 < ε⁻¹ := by positivity
  have hZ' := hZ
  unfold sizeReal at hZ'
  have hz : 1 ≤ Z := by linarith
  have hA' := zero_lt_one.trans_le hA
  have hz0 := zero_lt_one.trans_le hz
  cases fresh
  · obtain ⟨C,G,D,cert,cc,den,audit,hcost,grid,_⟩ := hp hM L ε δ hε (by linarith) hδ hd
    refine ⟨C,G,D,cert,cc,den,audit,grid, fun t => add_le_add hbase ((hcost t).trans ?_)⟩
    unfold generationRate
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold sizeReal; linarith) hZ e) hK.le
  · let η := min ε (1/2)
    have hη : 0 < η := lt_min hε (by norm_num)
    have hη' : η ≤ 1/2 := min_le_right _ _
    let c := fun i => pauliSource (L i)
    have hc := pauliGateModel_supplies hn hM η hη hη' L
    refine ⟨hc,?_⟩
    intro s ht
    refine ⟨fun j => (ht j).1.1.fromSource (fun i => hc i),add_le_add hbase ?_⟩
    let X := ((n:ℝ)+1)*M*n/η
    have hx : X ≤ Z^4 := by
      have h1 : (n:ℝ)+1 ≤ Z := by linarith
      have h2 : (M:ℝ) ≤ Z := by linarith
      have h3 : (n:ℝ) ≤ Z := by linarith
      have h4 : η⁻¹ ≤ Z := by unfold η; rw [min_eq_left he]; linarith
      unfold X
      rw [div_eq_mul_inv, show Z^4 = Z*Z*Z*Z by ring]
      gcongr
    have hw := hf (show 1 ≤ M by omega) hn hη hη' (le_refl 1) (le_max_left 2 M)
      c (fun i => pauliToLocalGateCircuit (L i)) (fun i => pauliHerm (L i))
      (fun i => hc i) (fun i => pauliToLocalGateCircuit_zeroBlock (L i)) s ht _ le_rfl
    have hrep : ((2*structuralAmpIndex M δ + 1 : ℕ):ℝ) ≤ 11*Z := by
      have hlog := Real.logb_nonneg one_lt_two (show 1 ≤ 1/δ from (one_le_div hδ).mpr (by linarith))
      have hu := div_le_self (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hlog) (paperLog_ge_one (M:ℝ))
      have ht' := Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hlog)
        (paperLog_pos (M:ℝ)).le)
      unfold structuralAmpIndex
      push_cast
      linarith [logb_two_le_paperLog (1/δ)]
    unfold generationRate
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    exact le_trans (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _))
      (mul_le_mul hrep (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (by unfold X; positivity) hx b) (by linarith)) (by positivity) (by positivity))

end WUP.ADAPTGradients.L1
