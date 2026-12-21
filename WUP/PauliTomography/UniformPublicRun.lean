import WUP.PauliTomography.UniformPublicDyadic
import WUP.PauliTomography.UniformScheduleTransfer

/-! Load the direct and rank-sensitive branches from preprocessing registers. -/
noncomputable section
namespace WUP.PauliTomography.UniformPublic
open BigOperators WUP.Foundations WUP.InfoGain WUP.WeakMeasurement WUP.FeedbackInfo
open WUP.GeneralTomography
set_option maxHeartbeats 2500000
variable {n M E F : ℕ} {P : Fin M → PauliString n} {m : ℕ → ℕ}

def decodeDigit : ℕ → Pauli1
  | 1 => .X
  | 2 => .Y
  | 3 => .Z
  | _ => .I

def readLabels (n M L : ℕ) (m : ℕ → ℕ) (l : Fin L) : PauliString n :=
  fun j => decodeDigit (m (M*n+1+M+(l.val*n+j.val)))

def route (n M L : ℕ) (m : ℕ → ℕ) (est : Fin L → ℝ) (i : Fin M) :=
  let c := m (M*n+(1+i.val))
  if h : 0 < c ∧ c ≤ L then est ⟨c-1,by omega⟩ else 1

def back (P : Fin M → PauliString n) : (Fin (labelSet P).card → ℝ) → (Fin M → ℝ) :=
  fun est i =>
    if hId : P i = pauliId n then 1
    else
      have hmem : P i ∈ labelSet P := Finset.mem_erase.mpr ⟨hId, Finset.mem_image_of_mem P (Finset.mem_univ i)⟩
      est ((labelSet P).pauliLabelOrder ⟨P i, hmem⟩)

lemma readLabels_eq (h : Unique P m) : readLabels n M (labelSet P).card m = labels P := by
  funext i j
  unfold readLabels
  rw [h.label i j]
  cases labels P i j <;> rfl

lemma route_eq (h : Unique P m) : route n M (labelSet P).card m = back P := by
  funext est i
  unfold route back
  dsimp only
  by_cases hi : P i = pauliId n
  · rw [dite_eq_left hi, dite_eq_right (by rw [h.routeId i hi]; simp)]
  · rw [dite_eq_right hi]
    have hmem : P i ∈ labelSet P := Finset.mem_erase.mpr
      ⟨hi, Finset.mem_image_of_mem P (Finset.mem_univ i)⟩
    let a := (labelSet P).pauliLabelOrder ⟨P i,hmem⟩
    have he : labels P a = P i := by simp [a,labels]
    have hc := h.routeLabel i a he
    rw [dite_eq_left (by have := a.isLt; omega)]
    congr 1
    apply Fin.ext
    change m (M*n+(1+i.val))-1 = a.val
    omega

def runOnRows (synth : UniformFiniteSynth1) {n M L : ℕ}
    (labels : Fin L → PauliString n) (mapBack : (Fin L → ℝ) → (Fin M → ℝ))
    (aExp R k T R_trot p_sk p_bits K_dir V_J flag : ℕ) :
    AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) 2 :=
  if flag = 1 then
    protoMap (fun res : Fin L → Fin K_dir → Qubit =>
      mapBack fun l => (K_dir : ℝ)⁻¹ * ∑ s' : Fin K_dir, if res l s' = 0 then (1 : ℝ) else -1)
      (protoSeq L fun l => protoRepeat K_dir (pauliDirectStep (labels l)))
  else if 4 ≤ n ∧ 2 ≤ R then
    if hv : 1 ≤ k ∧ 0 < V_J then
      let a := dy aExp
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
              let mag : ℝ := a * (((pilotMagNat aExp V_J (bellTallyInt (labels l) pilotOuts) : ℕ) : ℤ) : ℝ)
              sgn * mag)
          (detPauliVotingLoopProto synth labels R aExp k hv.1 p_rat activeMask
            R_trot p_sk p_bits T (fun _ : Fin (max 2 L) => 0))

    else .halt (fun _ => 0)
  else .halt (fun _ => 0)

def runFromMemory (synth : UniformFiniteSynth1) (n M : ℕ) (m : ℕ → ℕ) :
    AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) 2 :=
  let L := m (M*n)
  let z := fun i => m (schedAt n M + i)
  runOnRows synth (readLabels n M L m) (route n M L m)
    (z 0) (z 3) (z 5) (z 14) (z 16) (z 17)
    (z 18) (z 21) (z 22) (z 19)


lemma runFromMemory_rows (synth : UniformFiniteSynth1)
    (hr : Ready P E F (Nat.ceil pauliLambda) m) :
    let p := Schedule.ofInput P E F
    runFromMemory synth n M m =
      runOnRows synth (labels P) (back P) p.a p.h p.k (16*p.J/2^p.h) p.R p.sk
        p.bits (Schedule.direct p.a p.J) (Schedule.shots p.a p.J)
          (if p.M ≤ (2^p.a)^2 then 1 else 0) := by
  intro p
  dsimp only [runFromMemory]
  rw [hr.count,readLabels_eq hr.toUnique,route_eq hr.toUnique ]
  rw [show m (schedAt n M + 0) = Schedule.output p 0 from hr.values 0]
  rw [show m (schedAt n M + 3) = Schedule.output p 3 from hr.values 3]
  rw [show m (schedAt n M + 5) = Schedule.output p 5 from hr.values 5]
  rw [show m (schedAt n M + 14) = Schedule.output p 14 from hr.values 14]
  rw [show m (schedAt n M + 16) = Schedule.output p 16 from hr.values 16]
  rw [show m (schedAt n M + 17) = Schedule.output p 17 from hr.values 17]
  rw [show m (schedAt n M + 18) = Schedule.output p 18 from hr.values 18]
  rw [show m (schedAt n M + 21) = Schedule.output p 21 from hr.values 21]
  rw [show m (schedAt n M + 22) = Schedule.output p 22 from hr.values 22]
  rw [show m (schedAt n M + 19) = Schedule.output p 19 from hr.values 19]
  rfl

def repeatFromMemory (n M : ℕ) (m : ℕ → ℕ) := m (schedAt n M + 20)

lemma repeatFromMemory_eq (hr : Ready P E F (Nat.ceil pauliLambda) m)
    {ε : ℝ} (prm : PairNoCapParams (max 2 (labelSet P).card) ((pauliCommMatrix P).rank/2) ε) :
    repeatFromMemory n M m =
      2 * (((1 + Nat.ceil (Real.logb 2 (1 / dy F))) / prm.J) / 2 + 1) + 1 :=
  (hr.values 20).trans (Schedule.repeats_eq (Schedule.ofInput P E F) prm)


theorem runFromMemory_eq (synth : UniformFiniteSynth1) (hM : 2 ≤ M)
    (he : 1 ≤ E) (h0 : 0 < dy E) (h1 : dy E < 1)
    (hr : Ready P E F (Nat.ceil pauliLambda) m) :
    runFromMemory synth n M m =
      detPauliRunProto synth hM P (dy E) h0 h1 (detRunR hM P (dy E) h0 h1)
        (detRunPSk hM P (dy E) h0 h1) := by
  let p := Schedule.ofInput P E F
  have hM' : 2 ≤ p.M := le_max_left 2 _
  let prm := Classical.choice (exists_pairNoCapParams hM' p.d
    (lt_min h0 (by norm_num : (0 : ℝ) < 1 / 2)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
  obtain ⟨ha,hh,hj,hν,hsmall⟩ := Schedule.canonical p he prm
  have hs := Schedule.schedule_exact_of p hM' (min_eq_left (Schedule.dyadic_le_half he)) prm
    Schedule.integerBatch
  simp only [Prod.mk.injEq] at hs
  obtain ⟨_,_,_,hK,hb,hV,_⟩ := hs
  have ht : detRunR hM P (dy E) h0 h1 = p.R ∧ detRunPSk hM P (dy E) h0 h1 = p.sk := by
    unfold detRunR detRunPSk dy
    rw [Schedule.detRunParams_eq hM P E F he h0 h1]
    exact ⟨rfl,rfl⟩
  rw [runFromMemory_rows synth hr, ht.1, ht.2]
  change runOnRows synth (labels P) (back P) p.a p.h p.k (16*p.J/2^p.h) p.R p.sk
    p.bits (Schedule.direct p.a p.J) (Schedule.shots p.a p.J)
    (if p.M ≤ (2^p.a)^2 then 1 else 0) = _
  simp only [← hsmall]
  rw [← hK, ← hb, ← hV, ha, hν, hh, hj]
  dsimp only [runOnRows,detPauliRunProto]
  by_cases h : (p.M : ℝ) ≤ prm.a⁻¹^2
  · erw [ite_eq_left h, ite_eq_left rfl, dite_eq_left h]; rfl
  · erw [ite_eq_right h, ite_eq_right (by decide : (0:ℕ) ≠ 1), dite_eq_right h]
    have hc := And.intro (det_large_n hM P h0 h1 h) prm.hhExp_ge2
    erw [ite_eq_left hc, dite_eq_left hc]
    have hk : p.k = (pauli_countsketch_width_le_two_n hc.1).choose_spec.choose := by
      change Schedule.bins n = _
      rw [Schedule.bins_eq, dite_eq_left hc.1]
    rw [hk]
    erw [dite_eq_left (And.intro (pauli_countsketch_width_le_two_n hc.1).choose_spec.choose_spec.2.1
      (show 0 < pauliV prm.a prm.J from le_max_left 1 _))]
    rw [show dy prm.aExp = prm.a from prm.ha_eq.symm]; rfl


/-- Execution from the packed list alone, simultaneously deriving the run and
median repetition count from the same SRAM output. -/
theorem compiled_run (synth : UniformFiniteSynth1) (hM : 2 ≤ M)
    (P : Fin M → PauliString n) (E F : ℕ) (he : 1 ≤ E)
    (h0 : 0 < dy E) (h1 : dy E < 1) (cs : ℕ → Bool) :
    let Λ := Nat.ceil pauliLambda
    let st := final P E F Λ cs
    let prm := Classical.choice (exists_pairNoCapParams
      (show 2 ≤ max 2 (labelSet P).card from le_max_left _ _) ((pauliCommMatrix P).rank/2)
      (lt_min h0 (by norm_num : (0 : ℝ) < 1 / 2)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
    runFromMemory synth n M st =
      detPauliRunProto synth hM P (dy E) h0 h1 (detRunR hM P (dy E) h0 h1)
        (detRunPSk hM P (dy E) h0 h1) ∧
    repeatFromMemory n M st =
      2 * (((1 + Nat.ceil (Real.logb 2 (1 / dy F))) / prm.J) / 2 + 1) + 1 ∧
    sramMaxCoins (compiled n M E F Λ) = 0 ∧
    NatExpr.syntaxNodes (compiled n M E F Λ) ≤ 7*work n M E F Λ + 1 ∧
    sramWorstBitOps (compiled n M E F Λ) ≤ work n M E F Λ *
      (40 * (sramAddrWidth (cells n M) + bits n M E F Λ + 1)^2) := by
  intro Λ st prm
  have h := compiled_spec P E F Λ cs
  exact ⟨runFromMemory_eq synth hM he h0 h1 h.1,repeatFromMemory_eq h.1 prm,h.2⟩

end WUP.PauliTomography.UniformPublic
