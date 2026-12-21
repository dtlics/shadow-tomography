import WUP.GeneralTomography.StructuralRetainedTraced
import WUP.GeneralTomography.StructuralFiniteRetainedPoly

open scoped BigOperators Matrix ComplexOrder Kronecker RealInnerProductSpace
open WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator
open WUP.Foundations.CostedBatchProtocol

namespace WUP.GeneralTomography
noncomputable section

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096



namespace RetainedReplay
open SynthesisWork

def PrepBound (T F : ℕ) : Prop :=
  ∀ {q p : ℕ} (w : QubitVec q → ℕ), 1 ≤ p → prepWork p w ≤ T →
    prepExtra p w ≤ prepWork p w * F

/-- A pulse reuses its compiled controlled plan and its Taylor preparation.
The full repeated word is still charged for loading in the old budget. -/
def Pulse (F : ℕ) {m a d : ℕ} (p r G B L : ℕ) (δ : ℝ) (V : ℕ)
    (word : List (CliffordTGate (h7Total m a d))) : Prop :=
  FinitePulseReady (m:=m) (a:=a) (d:=d) p r G B L δ V word ∧
  (word = [] ∨ ∃ (num den : ℕ) (plan : RetainedPlan B (h6Total (h7QLen m) m a d)),
    let w := taylorPrepWeight m num (den*r)
    word = finiteSim (m:=m) (a:=a) (d:=d) p num den r (plan.word p) ∧ valid p plan ∧
    (∀ (k : Fin (h7QLen m)) (j : Fin (2^k.val)), RotationRun p
      (branchEntry w (finiteEntryBits 2 p) k.val k.isLt (natToQubitVec k.val j.val))) ∧
    pulseTableCost V m + (plan.work p + prepWork p w) + pulseLoadCost V word + retainedCTSetup p +
      (extra p plan + prepExtra p w) ≤ finitePulseWorkCap V * (1+F))

lemma pulse {m a d p r G B L V F : ℕ} {δ : ℝ} {word : List (CliffordTGate (h7Total m a d))}
    (hp : 1 ≤ p) (hf : Tariff (finitePulseWorkCap V) F) (hb : PrepBound (finitePulseWorkCap V) F)
    (h : FinitePulseReady (m:=m) (a:=a) (d:=d) p r G B L δ V word) :
    Pulse (m:=m) (a:=a) (d:=d) F p r G B L δ V word := by
  refine ⟨h,?_⟩
  rcases h with hz | ⟨num,den,w,U,t,_,_,_,hw,htr,_,_,_,_,_,hc⟩
  · exact Or.inl hz
  have ht : t + prepWork p (taylorPrepWeight m num (den*r)) ≤ finitePulseWorkCap V :=
    (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hc))
  obtain ⟨plan,he,hc',hv,hx⟩ := replay hf htr ((Nat.le_add_right _ _).trans ht)
  refine Or.inr ⟨num,den,plan,by rw [he]; exact hw,hv,prepRuns _ hp,?_⟩
  rw [mul_add,mul_one]
  refine Nat.add_le_add (le_trans ?_ hc) (le_trans ?_ (Nat.mul_le_mul_right F ht))
  · exact Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.add_le_add_right hc' _) _) _) _
  · rw [add_mul]
    exact Nat.add_le_add hx (hb _ hp ((Nat.le_add_left _ _).trans ht))

/-- Each seed selects an actual physical bank measurement. For every pulse
its word is generated for the requested Hamiltonian, with a common upper
bound on synthesis, Taylor-table generation and gate emission. -/
def TracedBank (F : ℕ) {n K M B h T N : ℕ} (P p_bits m a p r G q w V : ℕ) (δ : ℝ)
    (Rbar : Fin M → HermitianMat (Fin h → Fin K → QubitVec n) ℂ)
    (b_star : ℝ)
    (Λ : Fin (2 ^ (T * p_bits)) → Fin T →
      POVM (Fin M → Fin (N + 1)) (Fin (B * h) → Fin K → QubitVec n)) : Prop :=
  ∀ c (j : Fin T), ∃ (words : Fin (j.val + 1) →
          List (CliffordTGate (h7Total m a (B*h*(K*n) + ((M+P)+(M+P))))))
          (phase : Fin (j.val + 1) → ℝ),
        (∀ i, (words i).length ≤ retainedSimGates unconditionalFiniteSynthSpec p r m a G) ∧
        (∀ i : Fin (j.val+1), FiniteRetainedGeneratedWith (m:=m) (a:=a)
          (KeepDuration.PulseOperands N q B h p_bits c j i.val) (retainedDataEquiv (retainedBatchEquiv B h K n) M P)
          (retainedPulse B P N Rbar b_star p_bits c j i)
          p r G w (w+r) δ (words i) ∧
          Pulse F (m:=m) (a:=a) (d:=h3CountWidth B h n K M P)
            p r G w (w+r) δ V (words i)) ∧
        Λ c j = pullbackPOVM_equiv (retainedDomEquiv B h (Fin K → QubitVec n))
          (ancillaUnitaryPullbackPOVM 1 (one_mem _) (zeroBankKet M P)
            (cleanTwoBankSeqPOVM (zeroBankKet M P) (j.val + 1)
              (retainedSimEval (retainedDataEquiv (retainedBatchEquiv B h K n) M P) words phase)
              (retainedSimEval_unitary _ _ _) (compBankReadoutPOVM M P N)))

/-- The pulse target is fixed by the acceptance table and the sampler.
The duration operands are bounded on the same history and branch. -/
inductive TracedStage (F : ℕ) {n M R K : ℕ} (σ : PeelingSigns M)
    (J size level q w V : ℕ) (A : Fin M → HermitianMat (Fin K → QubitVec n) ℂ) :
    CostedBatchProtocol (QubitVec n) (PeelingSigns M) R → Prop where
  | run (T p_bits N w_ram B h P W m a p r G : ℕ) (b_star δ : ℝ)
      (Λ : Fin (2 ^ (T * p_bits)) → Fin T →
        POVM (Fin M → Fin (N + 1)) (Fin (B * h) → Fin K → QubitVec n))
      (hB : B*h*K ≤ R)
      (sched : H3PublicSchedule M J size level T h B N P p_bits m r p)
      (bound : b_star = 32768)
      (bits : w_ram = sharpRamWordBits T p_bits N)
      (width : W = 54 + Nat.clog 2 M + m / 1024 + 2*w_ram)
      (ram : H3RamSpec M P N T p_bits w_ram W σ b_star)
      (hT : T ≤ V) (hw : w ≤ V)
      (hN : 0 < N) (hb : 0 < B) (hh : 0 < h)
      (hop : h3OperandBits T p_bits N q B h ≤ w)
      (arith : KeepDuration.DurationRAMReady T p_bits N q B h w)
      (charged : ∀ j : Fin T,
        (j.val+1) * (1200*(T+1)*WUP.PauliTomography.NatExpr.unitCost T w + finitePulseWorkCap V * (1+F)) ≤
          h3GenerationStageCap V * (1+F))
      (banks : TracedBank F (B:=B) (h:=h) P p_bits m a p r G q w V δ
        (fun i => avgRegisterOp h (A i)) b_star Λ) :
      TracedStage F σ J size level q w V A (costedLiftBlock K hB
        (structuralRetainedStageCore T p_bits N w_ram B h b_star σ Λ
          (T*retainedSimGates unconditionalFiniteSynthSpec p r m a G)
          (h3CompactDispatch T p_bits W + h3ResetWork m a M P B h K n T)
          (h3Post M P W) (h7Total m a (B*h*(K*n) + ((M+P)+(M+P))))))

def TracedAt (F : ℕ) {n M a S R : ℕ} {ε : ℝ}
    {C : Fin M → LocalGateCircuitDesc a n S} {O : Fin M → HermitianMat (QubitVec n) ℂ}
    (j : Fin (peelingLevels ε))
    (s : FreshLevelSampler (ε := ε) unconditionalFiniteSynthSpec C O 1 j.val (peelingLevels ε - 1 - j.val))
    (hist : Fin j.val → PeelingSigns M) (k : ℕ) (σ : PeelingSigns M)
    (Y : CostedBatchProtocol (QubitVec n) (PeelingSigns M) R) : Prop :=
  let l := peelingLevels ε - 1 - j.val
  let acc := stageAccTable s.base.z (peelingMidAt j.val hist) (peelingDelta M 1 j.val l) k σ
  TracedStage F σ (peelingLevels ε) (h3Size M n S ε) j.val s.base.q_M (h3WordBound (h3Size M n S ε))
    (h3PulseBound unconditionalFiniteSynthSpec (h3Size M n S ε))
    (fun i => (1/2 : ℝ) • compiledEffect (b:=0) s.base.V_real s.base.hV_u acc i) Y



theorem stage {n M R K F J size level q w V : ℕ} {σ : PeelingSigns M}
    {A : Fin M → HermitianMat (Fin K → QubitVec n) ℂ}
    {Y : CostedBatchProtocol (QubitVec n) (PeelingSigns M) R}
    (hs : 2 ≤ size) (hf : Tariff (finitePulseWorkCap V) F) (hb : PrepBound (finitePulseWorkCap V) F)
    (h : FiniteH3Stage σ J size level q w V A Y) : TracedStage F σ J size level q w V A Y := by
  cases h with
  | run T pb N wr B h P W m a p r G b δ Λ hB sched bound bits width ram hT hw hN hpos hh hop arith charged banks =>
    refine .run T pb N wr B h P W m a p r G b δ Λ hB sched bound bits width ram hT hw hN hpos hh hop arith ?_ ?_
    · intro j
      refine le_trans ?_ (Nat.mul_le_mul_right (1+F) (charged j))
      rw [mul_assoc (j.val+1),add_mul _ _ (1+F)]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (show 0 < 1+F by omega)) _)
    · have hp : 1 ≤ p := by
        obtain ⟨_,_,_,_,_,_,_,_,he⟩ := sched
        rw [he]
        exact Nat.mul_pos (by decide : 0 < 2^40) (Nat.clog_pos (by decide) hs)
      intro c j
      obtain ⟨words,phase,hl,hg,heq⟩ := banks c j
      exact ⟨words,phase,hl,fun i => ⟨(hg i).1, pulse hp hf hb (hg i).2⟩,heq⟩

end RetainedReplay
end
end WUP.GeneralTomography
