import WUP.GeneralTomography.StructuralFreshPhysicalFinite
import WUP.GeneralTomography.StructuralFiniteFreshLevelWork
import WUP.GeneralTomography.StructuralFreshSampler
import WUP.GeneralTomography.StructuralFreshRunCode

noncomputable section
namespace WUP.GeneralTomography
open BigOperators Matrix WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding SynthesisWork
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {n M a S k_q j l B : ℕ} {ε : ℝ}
    {C : Fin M → LocalGateCircuitDesc a n S}
    {O : Fin M → HermitianMat (QubitVec n) ℂ}
    (s : FreshLevelSampler (ε := ε) unconditionalFiniteSynthSpec C O k_q j l)
    (hK : peelingK M k_q j l ≤ B)
    (acc : Fin M → Fin (2^s.base.q_D) → ℕ)
    (P V L e : ℕ) (sg : Fin M → Bool) (d : Fin M → ℕ)

def publicStep : RealizedQuantumStep n B :=
  let b := s.base
  let A := b.w_anc + b.q_D + effExtraWidth (b.q_M + b.q_D) 0
  let p := 3*P+20
  let Bv := P+1+Nat.clog 2 (V+1)
  let qbit := h7QLen Bv
  let r := 8*M*L
  let m := 2*(P+8)
  let num := 2^b.q_M * bitWeightTotal (P+1) Bv
  let den := 2^(e+1+(P+1))
  let w := finiteFreshShotWord p (P+1) Bv (h7QLen_gt Bv).le s.hqM_le num den r m
    b.e_s s.e_coh_wire s.addrEmb b.yEmb b.w_idx (padAccTable M s.hqM_le acc) sg d
  ⟨peelingK M k_q j l,hK,M + h7AncCount m (sharedAncWidth A b.q_M qbit),w⟩

def publicShot : FreshTree n B (QubitVec (M * 1)) :=
  .measure (publicStep s hK acc P V L e sg d)
    (fun y => .halt (fun i => extractFreshProbeBits (peelingK M k_q j l) n M
      (h7AncCount (2*(P+8)) (sharedAncWidth (s.base.w_anc + s.base.q_D +
        effExtraWidth (s.base.q_M + s.base.q_D) 0) s.base.q_M (h7QLen (P+1+Nat.clog 2 (V+1)))))
      y (finCongr (Nat.mul_one M) i)))

def publicWork (M P V L e : ℕ) : ℕ :=
  let Bv := P+1+Nat.clog 2 (V+1)
  let num := 2^Nat.clog 2 M * bitWeightTotal (P+1) Bv
  let den := 2^(e+1+(P+1))
  finiteFreshWork (3*P+20) (h7QLen Bv) (P+1) Bv (2*(P+8)) num den (8*M*L)


theorem publicShot_spec (hM : 1 ≤ M)
    (E : Fin M → HermitianMat (Fin (peelingK M k_q j l) → QubitVec n) ℂ)
    (hE_norm : ∀ i, ‖(E i).mat‖ ≤ 1)
    (tests : Fin M → QuantumTest (Fin (peelingK M k_q j l) → QubitVec n))
    (hR : ∀ i, (tests i).R = (1 / 2 : ℝ) • E i)
    (hD : ∀ i, (tests i).D = (1 / 4 : ℝ) • E i)
    (hBE_coh : IsBlockEncoding
      (reindexMat (cohEffSplitEquiv (q_M := s.base.q_M) (b_acc := 0) s.base.e_s)
        (evalCliffordTWord (coherentIndexedEffectWord (b_acc := 0) s.addrEmb s.base.yEmb s.base.w_idx (padAccTable M s.hqM_le acc) true)))
      (paddedIndexedBlockDiag M s.hqM_le (fun i => (E i).mat) 0) 1 0)
    {u : ℝ} (he : u = (1 / 2 : ℝ)^e) (hu : 0 < u) (isZero : Bool) (cHat : Fin M → ℝ)

    {ξ : ℝ} (hP : 1 ≤ P) (hu1 : u ≤ 1) (hV : 1 ≤ (V : ℝ)) (hL : 1 ≤ (L : ℝ))
    (huV : u * (1 + V) ≤ L) (hξ : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hPow : (M : ℝ) * V * L / ξ ≤ (2 : ℝ) ^ P)
    (hv : ∀ i, |if isZero then (0 : ℝ) else 32 * u * (cHat i - 1 / 4)| ≤ V)
    (hs : sg = fun i => decide ((if isZero then (0 : ℝ) else 32 * u * (cHat i - 1 / 4)) < 0))
    (hd' : d = fun i => ⌊|if isZero then (0 : ℝ) else 32 * u * (cHat i - 1 / 4)| * 2 ^ (P+1)⌋₊) 
    {q X W : ℕ} (hw : FreshWorkOK M q X P L W)
    (i : ℕ) (hexp : e = WUP.FeedbackInfo.freshStepExp (X:ℝ) (1/(64*(q:ℝ))) 1 true i) :
    let b := s.base
    let K := peelingK M k_q j l
    let fsk := unconditionalFiniteSynthSpec
    let A := b.w_anc + b.q_D + effExtraWidth (b.q_M + b.q_D) 0
    let H := 2 * b.w_idx.length + 2 * b.q_M + 2 ^ b.q_M * 2 ^ b.q_D * (108 * (b.q_M + b.q_D) + 96)
    let Q := (K : ℝ) * n + M + 2000 * ((A : ℝ) + P)
    let F := if isZero then 0 else WUP.FeedbackInfo.feedbackFieldOp tests u 1 cHat
    let t := publicShot s hK acc P V L e sg d
    publicWork M P V L e ≤ W ∧
    t.BoundsR K (freshShotGateConst fsk * M * L * (P : ℝ) ^ (fsk.polyDeg + 3) *
      ((H : ℝ) + M + A)) Q Q ∧ ∀ ρ, tvDist (t.law ρ)
      ((weakMeas1CopyPOVM F (WUP.FeedbackInfo.repTestsR (N := 1) tests)
        (u / Real.sqrt (1 : ℕ))).measure (ρ ⊗ᴹ^ K)) ≤ ξ := by
  intro b K fsk A H Q F t
  have h := finiteTree_shot hM s.hqM_le b.hqM_eq hK b.e_s s.e_coh_wire s.hAlign
    s.addrEmb b.yEmb b.w_idx (padAccTable M s.hqM_le acc) E hE_norm tests hR hD hBE_coh e
    he hu isZero cHat hP hu1 hV hL huV hξ hξ1 hPow hv sg d hs hd'
  obtain ⟨hB,hp,hp',hB',hq',hr1,hr',hm,hle,tr,hmeas,hb,htv⟩ := h
  have heq : tr = t := hmeas
  constructor
  case right =>
    rw [← heq]
    exact ⟨hb,htv⟩
  let Bv := P+1+Nat.clog 2 (V+1)
  have hnum := hw (3*P+20) Bv (h7QLen Bv) (8*M*L) (2*(P+8)) i
    hp hp' hB' hB hq' hr1 hr' hm
  rw [hexp]
  unfold publicWork
  dsimp only at hnum ⊢
  rw [b.hqM_eq,hexp] at hle
  specialize hnum hle
  exact hnum

end WUP.GeneralTomography
