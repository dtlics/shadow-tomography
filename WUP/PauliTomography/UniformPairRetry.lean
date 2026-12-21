import WUP.PauliTomography.UniformPairRetryCore
import WUP.PauliTomography.UniformPairPulse
import WUP.PauliTomography.UniformPairGuard
import WUP.PauliTomography.UniformPairRun

/-! # Cold-start and adaptive retry phases of a paired round -/
noncomputable section
namespace WUP.PauliTomography.UniformPair
open WUP.Foundations WUP.WeakMeasurement WUP.InfoGain
set_option maxHeartbeats 1500000

def roundRAM (tr : Transition)
    {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n)
    (R aExp : ℕ) (ha_le : (2 : ℝ) ^ (-(aExp : ℤ)) ≤ 1 / 8)
    (hm₀ : 1 ≤ m₀) (p_pos_rat : Fin m₀ → RatPair)
    (R_trot p_sk p_bits : ℕ) :
    AdaptiveBatchProtocol (QubitVec n) (DetPairRetryOut n m₀) 2 :=
  let ν := 2 ^ R
  let H := ν ^ 2
  let a := (2 : ℝ) ^ (-(aExp : ℤ))
  let C₀ := detPairColdStartCircuit P_pos H aExp
  let V_ν := pauliV a ν
  protoBind
    (protoRepeat V_ν (bellCompare C₀ R_trot p_sk p_bits))
    fun bellOuts =>
      let z₀ : Fin m₀ → RatPair := fun i => tally (le_max_left 1 _) (P_pos i) bellOuts
      let initActive : Finset (Fin m₀) := Finset.univ.filter fun i => initialPass (p_pos_rat i) (z₀ i) = true
      let initMiss : Finset (Fin m₀) := Finset.univ \ initActive
      let initState : DetPairRetryState n m₀ :=
        { active := initActive
          groups := [⟨m₀, C₀⟩]
          assign := fun i _ => ⟨⟨0, by simp⟩, i⟩
          zPrev := z₀ }
      protoMap (fun out : DetPairRetryOut n m₀ =>
        { passedState := out.passedState
          missed := initMiss ∪ out.missed
          voteSign := out.voteSign })
        (retryCore @tr P_pos R aExp ha_le hm₀ p_pos_rat R_trot p_sk p_bits R 0 true ν initState)


theorem tally_ext : @tally = @bellTallyRat := by
  funext n V hv P ys
  exact tally_eq hv P ys

theorem pass_ext : initialPass = detPairInitialPass := by
  funext p z
  exact initialPass_eq p z

theorem roundRAM_eq (tr : Transition) (htr : @tr = @detPairTransitionProto pulseSK)
    {n m₀ : ℕ} (P : Fin m₀ → PauliString n)
    (R aExp : ℕ) (ha : (2 : ℝ) ^ (-(aExp : ℤ)) ≤ 1 / 8)
    (hm : 1 ≤ m₀) (p : Fin m₀ → RatPair)
    (Rt sk bits : ℕ) :
    roundRAM @tr P R aExp ha hm p Rt sk bits =
      detPairRoundProto pulseSK P R aExp ha hm p Rt sk bits := by
  unfold roundRAM
  rw [tally_ext,pass_ext]
  simp only [detPairRoundProto,bellCompare_eq,
    retryCore_eq pulseSK @tr htr]

def family (tr : Transition) (n R e Rt sk bits : ℕ) (ha : 3 ≤ e) : E4RoundFamily n where
  Out := DetPairRetryOut n
  run := fun P hm q => roundRAM @tr P R e (strength_le ha) hm q Rt sk bits
  project := DetPairRetryOut.toIdeal

theorem family_eq (tr : Transition) (htr : @tr = @detPairTransitionProto pulseSK)
    (n R e Rt sk bits : ℕ) (ha : 3 ≤ e) :
    family @tr n R e Rt sk bits ha = roundFamily pulseSK n R e Rt sk bits ha := by
  simp only [family,roundFamily,roundRAM_eq @tr htr]

end WUP.PauliTomography.UniformPair


