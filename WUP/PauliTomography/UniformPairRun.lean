import WUP.PauliTomography.UniformPairSchedule
import WUP.PauliTomography.UniformPairPublic

/-! Paired voting from the packed list and the integer paired schedule. -/
noncomputable section
namespace WUP.PauliTomography.UniformPair
open WUP.Foundations WUP.InfoGain WUP.WeakMeasurement WUP.FeedbackInfo UniformPublic
set_option maxHeartbeats 3500000
variable {n M E F : ℕ} {P : Fin M → PauliString n} {m : ℕ → ℕ}

lemma strength_le {a : ℕ} (ha : 3 ≤ a) : (2:ℝ)^(-(a:ℤ)) ≤ 1/8 := by
  calc
    _ ≤ (2:ℝ)^(-(3:ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    _ = _ := by norm_num

def roundFamily (synth : UniformFiniteSynth1) (n R aExp R_trot p_sk p_bits : ℕ)
    (ha : 3 ≤ aExp) : E4RoundFamily n where
  Out := DetPairRetryOut n
  run := fun P hm q => detPairRoundProto synth P R aExp (strength_le ha) hm q R_trot p_sk p_bits
  project := DetPairRetryOut.toIdeal

def runOnRows (synth : UniformFiniteSynth1) {n M L : ℕ}
    (labels : Fin L → PauliString n) (mapBack : (Fin L → ℝ) → (Fin M → ℝ))
    (aExp R T R_trot p_sk p_bits K_dir V_J flag : ℕ) :
    AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) 2 :=
  if flag = 1 then
    protoMap (fun res : Fin L → Fin K_dir → Qubit =>
      mapBack fun l => (K_dir : ℝ)⁻¹ * ∑ s' : Fin K_dir, if res l s' = 0 then (1 : ℝ) else -1)
      (protoSeq L fun l => protoRepeat K_dir (pauliDirectStep (labels l)))
  else if hv : 3 ≤ aExp ∧ 0 < V_J then
      protoBind (protoRepeat V_J (bellPilotStep n)) fun pilotOuts =>
        let p_rat := fun l => bellTallyRat (show 0 < V_J from hv.2) (labels l) pilotOuts
        let activeMask := fun l => detPilotActive aExp (p_rat l)
        protoMap (fun roundVotes : Fin T → Fin L → Option Bool =>
          mapBack fun l =>
            if activeMask l = false then 0
            else
              let posVotes := (Finset.univ.filter fun t' : Fin T => roundVotes t' l = some true).card
              let negVotes := (Finset.univ.filter fun t' : Fin T => roundVotes t' l = some false).card
              let sgn : ℝ := if negVotes ≤ posVotes then 1 else -1
              let mag : ℝ := (RatPair.ofPow2Neg aExp).toReal * (((pilotMagNat aExp V_J (bellTallyInt (labels l) pilotOuts) : ℕ) : ℤ) : ℝ)
              sgn * mag)
          (detPairVotingLoopProto labels (roundFamily synth n R aExp R_trot p_sk p_bits hv.1)
            R p_bits p_rat activeMask T (fun _ => 0))
  else .halt (fun _ => 0)

def runFromMemory (synth : UniformFiniteSynth1) (n M : ℕ) (m : ℕ → ℕ) :
    AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) 2 :=
  let L := m (M*n)
  let z := fun i => m (schedAt n M + i)
  runOnRows synth (readLabels n M L m) (route n M L m)
    (z 0) (z 3) (z 14) (z 16) (z 17)
    (z 18) (z 21) (z 22) (z 19)


lemma runFromMemory_rows (synth : UniformFiniteSynth1)
    (hr : Ready P E F (Nat.ceil pairLambda) m) :
    let p := UniformPair.ofInput P E F
    runFromMemory synth n M m =
      runOnRows synth (labels P) (back P) p.a p.h (16*p.J/2^p.h) p.pairR p.pairSk
        p.pairBits (Schedule.direct p.a p.J) (Schedule.shots p.a p.J)
          (if p.M ≤ (2^p.a)^2 then 1 else 0) := by
  intro p
  dsimp only [runFromMemory]
  rw [hr.count,readLabels_eq hr.toUnique,route_eq hr.toUnique ]
  rw [show m (schedAt n M + 0) = UniformPair.output p 0 from hr.values 0]
  rw [show m (schedAt n M + 3) = UniformPair.output p 3 from hr.values 3]
  rw [show m (schedAt n M + 14) = UniformPair.output p 14 from hr.values 14]
  rw [show m (schedAt n M + 16) = UniformPair.output p 16 from hr.values 16]
  rw [show m (schedAt n M + 17) = UniformPair.output p 17 from hr.values 17]
  rw [show m (schedAt n M + 18) = UniformPair.output p 18 from hr.values 18]
  rw [show m (schedAt n M + 21) = UniformPair.output p 21 from hr.values 21]
  rw [show m (schedAt n M + 22) = UniformPair.output p 22 from hr.values 22]
  rw [show m (schedAt n M + 19) = UniformPair.output p 19 from hr.values 19]
  rfl

def repeatFromMemory (n M : ℕ) (m : ℕ → ℕ) := m (schedAt n M + 20)

lemma repeatFromMemory_eq (hr : Ready P E F (Nat.ceil pairLambda) m)
    {ε : ℝ} (prm : PairNoCapParams (max 2 (labelSet P).card) ((pauliCommMatrix P).rank/2) ε) :
    repeatFromMemory n M m =
      2 * (((1 + Nat.ceil (Real.logb 2 (1 / dy F))) / prm.J) / 2 + 1) + 1 :=
  (hr.values 20).trans (Schedule.repeats_eq (UniformPair.ofInput P E F) prm)


end WUP.PauliTomography.UniformPair
end

