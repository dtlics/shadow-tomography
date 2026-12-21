import WUP.FermionicPool.Table3ShotsBase

namespace WUP.FermionicPool

open BigOperators Matrix WUP.Foundations
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator


open CostedBatchProtocol
set_option maxHeartbeats 1000000

/-! ### 2.4 Structural Pure-Clifford Realized Tree (`IsPureCliffordRealizedTree`) & Schedule Compiler -/

/-- **Structural Pure-Clifford Realized Tree Witness (`IsPureCliffordRealizedTree`):**
    Inductively certifies that EVERY quantum step along EVERY path of a `CostedBatchProtocol` is
    literally a `RealizedProtocol.toCosted` satisfying `isPureCliffordStatic` and
    `AllExecutedCircuitsPureClifford` (`q_anc = 0`, zero standalone `T`/`T†`, structurally derived
    gate counts `circuit.length`, live qubits `k * n ≤ B * n`, and Word-RAM `sramBitOps`). Terminal classical charges remain schedule annotations. -/
inductive IsPureCliffordRealizedTree {n B : ℕ} :
    {Out : Type} → CostedBatchProtocol (QubitVec n) Out B → Prop where
  | haltLeaf {Out : Type} (out : Out) (postBitOps : ℕ) :
      IsPureCliffordRealizedTree (.halt out postBitOps 0)
  | bindRealized {R M_mem W : ℕ} {Out : Type}
      (P : RealizedProtocol n B R M_mem W) (init : SRamState R M_mem W)
      (hStatic : isPureCliffordStatic P)
      (hDyn : AllExecutedCircuitsPureClifford P init)
      (next : SRamState R M_mem W → CostedBatchProtocol (QubitVec n) Out B)
      (hNext : ∀ st, IsPureCliffordRealizedTree (next st)) :
      IsPureCliffordRealizedTree (costedBind (P.toCosted init) next)

namespace Table3Schedule

noncomputable def shotSlack (n D p : ℕ) : ℝ :=
  (2 * (D : ℝ) + 4 * (n : ℝ) ^ 2) * (2 : ℝ) ^ (-(p : ℝ))

def ShotTreeSound {n B : ℕ} {Out : Type} (D p N M Post : ℕ)
    (P : CostedBatchProtocol (QubitVec n) Out B) (I : AdaptiveBatchProtocol (QubitVec n) Out B) : Prop :=
  IsPureCliffordRealizedTree P ∧
  (∀ τ : P.Transcript, P.transcriptCopies τ ≤ N) ∧
  (∀ τ : P.Transcript, P.transcriptPeakQubits τ ≤ B * n) ∧
  (∀ τ : P.Transcript, P.transcriptOracleCalls τ = 0) ∧
  (∀ τ : P.Transcript, P.transcriptWork τ ≤ N * realizedShotWorkCap n D M p + Post) ∧
  (∀ (ρ : MState (QubitVec n)) (E : Out → Prop) [DecidablePred E],
    |probEvent (P.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => E (CostedBatchProtocol.transcriptOut τ)) -
      probEvent (I.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => E (AdaptiveBatchProtocol.transcriptOut t))| ≤
      (N : ℝ) * (2 * (D : ℝ) + 4 * (n : ℝ) ^ 2) * (2 : ℝ) ^ (-(p : ℝ)))

lemma shotTreeSound_halt {n B D p N M Post b : ℕ} {Out : Type} (out : Out) (hb : b ≤ Post) :
    ShotTreeSound (n := n) (B := B) D p N M Post (.halt out b 0) (.halt out) := by
  refine ⟨.haltLeaf out b, fun _ => Nat.zero_le _, fun _ => Nat.zero_le _, fun _ => rfl,
    fun τ => ?_, fun ρ E _ => ?_⟩
  · change 0 + 0 + b ≤ _
    omega
  · change |probEvent (AdaptiveBatchProtocol.transcriptLaw
        (.halt out : AdaptiveBatchProtocol (QubitVec n) Out B) (AdaptiveBatchProtocol.iidSupply ρ))
        (fun t => E (AdaptiveBatchProtocol.transcriptOut t)) - _| ≤ _
    rw [sub_self, abs_zero]
    positivity

lemma shotTreeSound_step {n B D p N M Post k m M_mem W : ℕ} {Out : Type}
    (hk : k ≤ B) (hm : 0 < m) (Λ : POVM (Fin m) (Fin k → QubitVec n))
    (I : Fin m → AdaptiveBatchProtocol (QubitVec n) Out B)
    (Q : RealizedProtocol n B 24 M_mem W) (init : SRamState 24 M_mem W)
    (dec : SRamState 24 M_mem W → Fin m)
    (C : Fin m → CostedBatchProtocol (QubitVec n) Out B)
    (hstatic : isPureCliffordStatic Q) (hdyn : AllExecutedCircuitsPureClifford Q init)
    (hc : Q.worstCopies = k) (hq : Q.worstPeakQubits ≤ B * n)
    (hw : Q.worstGates + Q.worstBitOps ≤ realizedShotWorkCap n D M p)
    (htv : ∀ ρ : MState (QubitVec n),
      tvDist (probMap (fun τ => dec (CostedBatchProtocol.transcriptOut τ))
        ((Q.toCosted init).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)))
        (Λ.measure (ρ ⊗ᴹ^ k)) ≤ shotSlack n D p)
    (hk1 : 1 ≤ k) (hN : k ≤ N)
    (ih : ∀ y, ShotTreeSound D p (N - k) M Post (C y) (I y)) :
    ShotTreeSound D p N M Post (costedBind (Q.toCosted init) (fun st => C (dec st)))
      (.step k hk m hm Λ I) := by
  refine ⟨.bindRealized Q init hstatic hdyn _ (fun st => (ih (dec st)).1), ?_, ?_, ?_, ?_, ?_⟩
  · intro τ
    exact (costedBind_transcriptCopies_le _ _ (Q.toCosted_transcriptCopies_le init)
      (fun st => (ih (dec st)).2.1) τ).trans (by omega)
  · intro τ
    exact (costedBind_transcriptPeakQubits_le _ _ (Q.toCosted_transcriptPeakQubits_le init)
      (fun st => (ih (dec st)).2.2.1) τ).trans (max_le hq le_rfl)
  · intro τ
    exact Nat.eq_zero_of_le_zero (costedBind_transcriptOracleCalls_le _ _
      (fun t => (Q.toCosted_transcriptOracleCalls_eq_zero init t).le)
      (fun st t => ((ih (dec st)).2.2.2.1 t).le) τ)
  · intro τ
    let A := realizedShotWorkCap n D M p
    have hwQ : ∀ t : (Q.toCosted init).Transcript, transcriptWork t ≤ A := by
      intro t
      unfold transcriptWork
      rw [Q.toCosted_transcriptOracleCalls_eq_zero init t, add_zero]
      exact (Nat.add_le_add (Q.toCosted_transcriptGates_le init t)
        (Q.toCosted_transcriptBitOps_le init t)).trans hw
    refine (costedBind_transcriptWork_le _ _ hwQ (fun st => (ih (dec st)).2.2.2.2.1) τ).trans ?_
    change A + ((N - k) * A + Post) ≤ N * A + Post
    rw [← add_assoc, show A + (N - k) * A = (1 + (N - k)) * A by rw [add_mul, one_mul]]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right A (by omega)) _
  · intro ρ E _
    let μ := Λ.measure (ρ ⊗ᴹ^ k)
    let ν := probMap (fun τ => dec (CostedBatchProtocol.transcriptOut τ))
      ((Q.toCosted init).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
    let f : Fin m → ℝ := fun y => probEvent ((C y).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => E (CostedBatchProtocol.transcriptOut t))
    let g : Fin m → ℝ := fun y => probEvent ((I y).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
      (fun t => E (AdaptiveBatchProtocol.transcriptOut t))
    have hr : probEvent (AdaptiveBatchProtocol.transcriptLaw
          (.step k hk m hm Λ I) (AdaptiveBatchProtocol.iidSupply ρ))
          (fun t => E (AdaptiveBatchProtocol.transcriptOut t)) = probExpect μ g := by
      rw [probEvent_eq_expect, probExpect_step _ _ _ _ _ _ _ (fun out => if E out then (1 : ℝ) else 0)]
      exact congrArg (probExpect μ) (funext fun y => (probEvent_eq_expect _ _).symm)
    rw [costedBind_probEvent_out, hr]
    rw [← probExpect_map (fun τ => dec (CostedBatchProtocol.transcriptOut τ))
      ((Q.toCosted init).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) f]
    have htv' := (probExpect_sub_le_tvDist ν μ f (fun _ => probEvent_nonneg _ _)
      (fun _ => probEvent_le_one _ _)).trans (htv ρ)
    have hi : |probExpect μ f - probExpect μ g| ≤ ((N - k : ℕ) : ℝ) * shotSlack n D p := by
      rw [← probExpect_sub]
      unfold probExpect
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ y, (μ y : ℝ) * (((N - k : ℕ) : ℝ) * shotSlack n D p) := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [abs_mul, abs_of_nonneg (prob_nonneg μ y)]
          apply mul_le_mul_of_nonneg_left _ (prob_nonneg μ y)
          simpa only [shotSlack, mul_assoc] using (ih y).2.2.2.2.2 ρ E
        _ = _ := by rw [← Finset.sum_mul, μ.normalized, one_mul]
    refine (abs_sub_le (probExpect ν f) (probExpect μ f) (probExpect μ g)).trans
      ((add_le_add htv' hi).trans ?_)
    have hnk : (1 : ℝ) + ((N - k : ℕ) : ℝ) ≤ N := by exact_mod_cast (show 1 + (N - k) ≤ N by omega)
    have hs : 0 ≤ shotSlack n D p := by unfold shotSlack; positivity
    simpa only [shotSlack, add_mul, one_mul, mul_assoc] using mul_le_mul_of_nonneg_right hnk hs

end Table3Schedule
end WUP.FermionicPool
