import WUP.PauliTomography.UniformRestore
import WUP.PauliTomography.UniformDirect
import WUP.PauliTomography.UniformVoteLoop
import WUP.PauliTomography.UniformPilotTyped

/-! Execute one run on public registers. Keep each answer encoded as a natural
word until the decoding map is applied, so that the median machine can
operate directly on the per-run outputs. -/
noncomputable section
namespace WUP.PauliTomography.UniformPublic
open WUP.Foundations WUP.InfoGain WUP.WeakMeasurement
open AdaptiveBatchProtocol
set_option maxHeartbeats 1500000

def wordDen (n M : ℕ) (m : ℕ → ℕ) : ℕ :=
  let z := fun i => m (schedAt n M + i)
  if z 19 = 1 then z 21 else 2 ^ z 0

def largeWords (synth : UniformFiniteSynth1) {n L : ℕ} (labels : Fin L → PauliString n)
    (e R k T Rt sk bits V : ℕ) (hk : 1 ≤ k) (hV : 0 < V) :
    AdaptiveBatchProtocol (QubitVec n) (Fin L → ℕ) 2 :=
  protoBind (protoRepeat V (bellPilotStep n)) fun outs =>
    protoMap (UniformPilot.answers labels outs e)
      (UniformRetry.drive synth labels R e k hk
        (UniformPilot.params labels outs hV) (UniformPilot.mask labels outs e)
        Rt sk bits T T (fun _ => 0))

theorem largeWords_bound (synth : UniformFiniteSynth1) {n L : ℕ}
    (labels : Fin L → PauliString n) (e R k T Rt sk bits V : ℕ) (hk : 1 ≤ k) (hV : 0 < V)
    (τ : (largeWords synth labels e R k T Rt sk bits V hk hV).Transcript) (i : Fin L) :
    transcriptOut τ i ≤ 2*2^e := by
  unfold largeWords at τ ⊢
  rw [protoBind_transcriptOut,protoMap_transcriptOut]
  exact (UniformPilot.answers_spec _ _ _ _ hV i).1

def runWordsOnRows (synth : UniformFiniteSynth1) {n L : ℕ} (M : ℕ) (m : ℕ → ℕ)
    (labels : Fin L → PauliString n) (e R k T Rt sk bits K V flag : ℕ) :
    AdaptiveBatchProtocol (QubitVec n) (Fin M → ℕ) 2 :=
  if flag = 1 then
    protoMap (restore n M L K m) (UniformDirect.direct labels K)
  else if 4 ≤ n ∧ 2 ≤ R then
    if hv : 1 ≤ k ∧ 0 < V then
      protoMap (restore n M L (2^e) m) (largeWords synth labels e R k T Rt sk bits V hv.1 hv.2)
    else .halt (fun _ => 2^e)
  else .halt (fun _ => 2^e)

def runFromMemoryWords (synth : UniformFiniteSynth1) (n M : ℕ) (m : ℕ → ℕ) :
    AdaptiveBatchProtocol (QubitVec n) (Fin M → ℕ) 2 :=
  let L := m (M*n)
  let z := fun i => m (schedAt n M + i)
  runWordsOnRows synth M m (readLabels n M L m)
    (z 0) (z 3) (z 5) (z 14) (z 16) (z 17) (z 18) (z 21) (z 22) (z 19)

private theorem zero_decodes (n M D : ℕ) :
    protoMap (decodeWords D) (AdaptiveBatchProtocol.halt (d := QubitVec n) (B := 2) (fun _ : Fin M => D)) =
      .halt (fun _ => 0) := by
  change AdaptiveBatchProtocol.halt _ = _
  congr 1
  funext i
  simp [decodeWords,min_eq_left (show D ≤ 2*D by omega)]

private theorem compose {n : ℕ} {α β γ : Type} (g : β → γ) (f : α → β)
    (p : AdaptiveBatchProtocol (QubitVec n) α 2) :
    protoMap g (protoMap f p) = protoMap (fun a => g (f a)) p := by
  unfold protoMap
  rw [UniformMedian.assoc]
  rfl

private theorem afterBind {n : ℕ} {α β γ : Type} (g : β → γ)
    (p : AdaptiveBatchProtocol (QubitVec n) α 2)
    (f : α → AdaptiveBatchProtocol (QubitVec n) β 2) :
    protoMap g (protoBind p f) = protoBind p (fun a => protoMap g (f a)) :=
  UniformMedian.assoc .. 

theorem runWordsOnRows_eq (synth : UniformFiniteSynth1) {n L : ℕ} (M : ℕ) (m : ℕ → ℕ)
    (labels : Fin L → PauliString n) (e R k T Rt sk bits K V flag : ℕ)
    (hK : flag = 1 → 0 < K) (hcodes : ∀ i : Fin M, m (M*n+(1+i.val)) ≤ L) :
    protoMap (decodeWords (if flag = 1 then K else 2^e))
      (runWordsOnRows synth M m labels e R k T Rt sk bits K V flag) =
    runOnRows synth labels (route n M L m) e R k T Rt sk bits K V flag := by
  unfold runWordsOnRows runOnRows
  by_cases hf : flag = 1
  · rw [ite_eq_left hf,ite_eq_left hf,ite_eq_left hf,
      map_restore _ hcodes (hK hf) (UniformDirect.direct_bound labels K),
      UniformDirect.direct_eq labels K (hK hf),compose]
  rw [ite_eq_right hf,ite_eq_right hf,ite_eq_right hf]
  by_cases hn : 4 ≤ n ∧ 2 ≤ R
  · rw [ite_eq_left hn,ite_eq_left hn]
    by_cases hv : 1 ≤ k ∧ 0 < V
    · rw [dite_eq_left hv,dite_eq_left hv,
        map_restore _ hcodes (by positivity)
          (largeWords_bound synth labels e R k T Rt sk bits V hv.1 hv.2)]
      unfold largeWords
      rw [afterBind,afterBind]
      congr 1
      funext outs
      rw [compose,compose,UniformPilot.params_spec labels outs hv.2,
        UniformPilot.mask_spec labels outs e hv.2,UniformRetry.drive_from_zero]
      congr 1
      funext votes
      exact congrArg (route n M L m) (funext fun i =>
        (UniformPilot.answers_spec labels outs e votes hv.2 i).2)
    · rw [dite_eq_right hv,dite_eq_right hv,zero_decodes]
  · rw [ite_eq_right hn,ite_eq_right hn,zero_decodes]

theorem runFromMemoryWords_eq (synth : UniformFiniteSynth1) (n M : ℕ) (m : ℕ → ℕ)
    (hK : m (schedAt n M + 19) = 1 → 0 < m (schedAt n M + 21))
    (hcodes : ∀ i : Fin M, m (M*n+(1+i.val)) ≤ m (M*n)) :
    protoMap (decodeWords (wordDen n M m)) (runFromMemoryWords synth n M m) =
      runFromMemory synth n M m :=
  runWordsOnRows_eq synth M m (readLabels n M (m (M*n)) m) _ _ _ _ _ _ _ _ _ _ hK hcodes

theorem route_codes {n M E F Λ : ℕ} {P : Fin M → PauliString n} {m : ℕ → ℕ}
    (hr : Ready P E F Λ m) (i : Fin M) : m (M*n+(1+i.val)) ≤ m (M*n) := by
  rw [hr.count]
  by_cases hi : P i = pauliId n
  · rw [hr.toUnique.routeId i hi]
    exact Nat.zero_le _
  · have hmem : P i ∈ labelSet P := Finset.mem_erase.mpr
      ⟨hi, Finset.mem_image_of_mem P (Finset.mem_univ i)⟩
    let a := (labelSet P).pauliLabelOrder ⟨P i,hmem⟩
    have he : labels P a = P i := by simp [a,labels]
    rw [hr.toUnique.routeLabel i a he]
    exact a.isLt

private theorem restored_bound {n M L D : ℕ} {m : ℕ → ℕ}
    (p : AdaptiveBatchProtocol (QubitVec n) (Fin L → ℕ) 2)
    (hcodes : ∀ i : Fin M, m (M*n+(1+i.val)) ≤ L)
    (hD : 0 < D) (ha : ∀ τ : p.Transcript, ∀ j, transcriptOut τ j ≤ 2*D)
    (τ : (protoMap (restore n M L D m) p).Transcript) (i : Fin M) :
    transcriptOut τ i ≤ 2*D := by
  rw [protoMap_transcriptOut]
  exact (restore_spec hcodes hD (ha _) i).1

theorem runWordsOnRows_bound (synth : UniformFiniteSynth1) {n L : ℕ} (M : ℕ) (m : ℕ → ℕ)
    (labels : Fin L → PauliString n) (e R k T Rt sk bits K V flag : ℕ)
    (hK : flag = 1 → 0 < K) (hcodes : ∀ i : Fin M, m (M*n+(1+i.val)) ≤ L) :
    ∀ τ : (runWordsOnRows synth M m labels e R k T Rt sk bits K V flag).Transcript,
      ∀ i : Fin M, transcriptOut τ i ≤ 2*(if flag = 1 then K else 2^e) := by
  unfold runWordsOnRows
  split
  next hf =>
    rw [ite_eq_left hf]
    exact restored_bound _ hcodes (hK hf) (UniformDirect.direct_bound labels K)
  next hf =>
    rw [ite_eq_right hf]
    by_cases hn : 4 ≤ n ∧ 2 ≤ R
    · rw [ite_eq_left hn]
      by_cases hv : 1 ≤ k ∧ 0 < V
      · rw [dite_eq_left hv]
        exact restored_bound _ hcodes (by positivity)
          (largeWords_bound synth labels e R k T Rt sk bits V hv.1 hv.2)
      · rw [dite_eq_right hv]
        intro τ i
        change 2^e ≤ 2*2^e
        omega
    · rw [ite_eq_right hn]
      intro τ i
      change 2^e ≤ 2*2^e
      omega

theorem runFromMemoryWords_bound (synth : UniformFiniteSynth1) (n M : ℕ) (m : ℕ → ℕ)
    (hK : m (schedAt n M + 19) = 1 → 0 < m (schedAt n M + 21))
    (hcodes : ∀ i : Fin M, m (M*n+(1+i.val)) ≤ m (M*n))
    (τ : (runFromMemoryWords synth n M m).Transcript) (i : Fin M) :
    transcriptOut τ i ≤ 2*wordDen n M m :=
  runWordsOnRows_bound synth M m (readLabels n M (m (M*n)) m)
    _ _ _ _ _ _ _ _ _ _ hK hcodes τ i

end WUP.PauliTomography.UniformPublic
