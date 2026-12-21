import WUP.GeneralTomography.StructuralPeelingOutput
import WUP.GeneralTomography.StructuralSpaceH8Bind
import WUP.PauliTomography.StructuralPauliCompiler

/-! # A finite reset program for one complete peeling run -/
noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations WUP.PauliTomography CostedBatchProtocol

/-- Cost of the executed dispatch instructions and the output write, including address bits. -/
def peelingDispatchCost (M : ℕ) (J L : ℝ) : ℝ :=
  (4 + 10*L) * (J*M + (L+1))

lemma peelingDispatchCost_le {M J D : ℕ} {L : ℝ} (h : (D : ℝ) ≤ L) :
    let W := peelingRegWidth M J D
    ((sramAluCost W + D * resetTreeUnit D W : ℕ) : ℝ) ≤ peelingDispatchCost M J L := by
  intro W
  have hw : 1 ≤ W := by unfold W peelingRegWidth; omega
  have hd : D ≤ W := by unfold W peelingRegWidth; omega
  have ha : sramAddrWidth D ≤ W := max_le hw
    ((Nat.clog_le_iff_le_pow (by norm_num)).mpr (hd.trans Nat.lt_two_pow_self.le))
  have hcost : resetTreeUnit D W ≤ 10 * W := by
    unfold resetTreeUnit resetReadCost sramAluCost sramMemOpCost sramWordWidth
    rw [max_eq_right hw]
    omega
  have hn : sramAluCost W + D * resetTreeUnit D W ≤ (4+10*D)*W := by
    unfold sramAluCost sramWordWidth
    rw [max_eq_right hw]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left D hcost) _).trans (le_of_eq (by ring))
  refine (Nat.cast_le.mpr hn).trans ?_
  unfold W peelingRegWidth peelingDispatchCost
  push_cast
  have hl := (Nat.cast_nonneg _).trans h
  gcongr

theorem lower_peeling_run {n M J B : ℕ} {C L Q : ℝ}
    (T : ResetFreshTree n B (Fin J → PeelingSigns M)) (hT : T.BoundsR C L Q L) :
    let D := ⌊L⌋₊
    ∃ P : RealizedResetProtocol n B 1 D (peelingRegWidth M J D),
      (P.worstCopies : ℝ) ≤ C ∧ (P.worstGates : ℝ) ≤ L ∧ (P.worstPeakQubits : ℝ) ≤ Q ∧
      (P.worstBitOps : ℝ) ≤ peelingDispatchCost M J L ∧
      ∀ ρ : MState (QubitVec n), ∀ E : (Fin J → PeelingSigns M) → Prop, ∀ [DecidablePred E],
        probEvent ((peelingRun M J D P).protocolLaw ρ) E = probEvent (T.law ρ) E := by
  intro D
  have hW : 1 ≤ peelingRegWidth M J D := by unfold peelingRegWidth; omega
  have hD : D ≤ peelingRegWidth M J D := by unfold peelingRegWidth; omega
  obtain ⟨P,hc,hg,hq,hb,_,h⟩ := compileResetFreshTree (post := sramAluCost (peelingRegWidth M J D))
    (N := D) (lo := D) (hi := D) T hT.bounds (by decide : 1 ≤ 1) hW
    (hD.trans Nat.lt_two_pow_self.le) le_rfl le_rfl le_rfl
    (peelingWrite M J D) (peelingRead M J D) id (peelingWrite_spec M J D)
  exact ⟨P,(Nat.cast_le.mpr hc).trans (Nat.floor_le hT.copies),
    (Nat.cast_le.mpr hg).trans (Nat.floor_le hT.gates),
    (Nat.cast_le.mpr hq).trans (Nat.floor_le hT.width),
    (Nat.cast_le.mpr hb).trans (peelingDispatchCost_le (Nat.floor_le hT.depth)),
    fun ρ E _ => peelingRun_event P T h ρ E⟩

theorem amplify_peeling_run {n M J B : ℕ} {ε ε' δ C L Q : ℝ}
    (hM : 1 ≤ M) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hεle : ε' ≤ ε)
    (T : ResetFreshTree n B (Fin J → PeelingSigns M))
    (hT : T.BoundsR C L Q L)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hf : ∀ ρ : MState (QubitVec n), probEvent (T.law ρ)
      (fun traj => ∃ i : Fin M, ε' < |peelingMidAt J traj i - ρ.exp_val (O i)|) ≤ 1 / (5 * (M : ℝ)^2)) :
    let D := ⌊L⌋₊
    ∃ P : RealizedResetProtocol n B 1 D (peelingRegWidth M J D),
      StructuralAmpResult (peelingRun M J D P) O ε δ (11 * paperLog ((M : ℝ)/δ) / paperLog M * C)
        (11 * paperLog ((M : ℝ)/δ) * L)
        (11 * paperLog ((M : ℝ)/δ) * (L + peelingDispatchCost M J L) + structuralAmpPost M J δ) Q := by
  intro D
  obtain ⟨P,hc,hg,hq,hb,hlaw⟩ := lower_peeling_run T hT
  obtain ⟨hc',hg',hw',hq',ho⟩ := peelingRun_bounds (M := M) (J := J) (D := D) P
  refine ⟨P,structural_amplify hM hδ0 hδ1 hεle _ O
    (fun τ => (Nat.cast_le.mpr (hc' τ)).trans hc)
    (fun τ => (Nat.cast_le.mpr (hg' τ)).trans hg) ?_
    (fun τ => (Nat.cast_le.mpr (hq' τ)).trans hq) ho ?_⟩
  · intro τ
    refine (Nat.cast_le.mpr (hw' τ)).trans ?_
    rw [Nat.cast_add]
    exact add_le_add hg hb
  · intro ρ
    rw [hlaw]
    exact hf ρ

end WUP.GeneralTomography
