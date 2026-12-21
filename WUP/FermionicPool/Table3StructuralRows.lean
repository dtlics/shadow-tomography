import WUP.FermionicPool.Table3RetainedCore
import WUP.FermionicPool.Table3Rows12
import WUP.FermionicPool.Table3RetainedSource
import WUP.FermionicPool.Table3MajoranaSource

/-! # Table 3 upper bounds and the three-wire diagnostic

The last row uses the retained theorem with the actual local circuits and
the reverse-shift CDF, gate dispatch, structural median, bit-level layout
and signed-argmax program. The combined theorem preserves the first two
rows' separate selection guarantees as well as simultaneous signed output.
-/

noncomputable section
namespace WUP.FermionicPool
open WUP.Foundations WUP.GeneralTomography WUP.ADAPTGradients
set_option maxHeartbeats 1500000

/-- The fixed-shot resource and success claims, and the unrestricted row,
at the same parameters. The latter includes the D4 test inside the actual
list of words and the signed-list/selection event on one transcript. -/
def Table3Checks (R : (n : ℕ) → RetainedRow.RunPredicate n) : Prop :=
  ∃ work : Polynomial ℝ, ∀ {n : ℕ}, 2 ≤ n → ∀ {isOcc : Fin n → Bool},
    (Finset.univ : Finset (ExcitationCandidate n isOcc)).Nonempty →
    ∀ H : FermionicObjective n, 0 < H.lambdaH → ∀ {ε δ : ℝ},
    0 < ε → 1 ≤ H.lambdaH / ε → 0 < δ → δ < 1 →
    let L := H.lambdaH / ε
    let s := min (n : ℝ) L
    Rows12List pureShotLibrary 1 isOcc H ε δ
      ((1024 * 10 ^ 9) * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((2 + s) / δ)) ∧
    Rows12Selection 1 isOcc H ε δ
      ((4 * 10 ^ 14) * (n : ℝ) ^ 2 * L ^ 2 * paperLog (1 / δ)) ∧
    Rows12List pureShotLibrary 2 isOcc H ε δ
      ((1024 * (3 * 10 ^ 8)) * s ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ)) ∧
    Rows12Selection 2 isOcc H ε δ
      ((4 * 10 ^ 15) * s ^ 2 * L ^ 2 * paperLog (((n : ℝ) / s) / δ)) ∧
    RetainedRow.Result (R n) work isOcc H ε δ

theorem table3_checks_of_retained (fsk : FiniteSynthSpec)
    (R : (n : ℕ) → RetainedRow.RunPredicate n)
    {A d : ℕ} (hR : ∀ n, 2 ≤ n → RetainedRow.Interface n A d fsk (R n)) : Table3Checks R := by
  obtain ⟨work, hw⟩ := RetainedRow.all_sizes fsk R hR
  refine ⟨work, ?_⟩
  intro n hn isOcc hne H hlam ε δ hε hL hd hd'
  obtain ⟨h1,h1'⟩ := table3_row1_structural_compiled hn hne H hlam hε hL hd hd'
  obtain ⟨h2,h2'⟩ := table3_row2_structural_compiled hn hne H hlam hε hL hd hd'
  exact ⟨h1, h1', h2, h2', hw hn hne H hlam hε hL hd hd'⟩


/-- The input circuit, finite sampler, and generated stages refer to the same
indexed Majorana supports. The fee includes evaluating all source queries. -/
def row3Retained (n : ℕ) : RetainedRow.RunPredicate n :=
  fun T η P fee => RetainedRow.SourceRun majoranaModel
    (fun i => majoranaSource n (T i))
    (fun i => liftedMajoranaLocalCircuitDesc n (T i))
    (fun i => liftFlagHerm (negYFlagOp (majoranaWordHerm n (T i)))) η P fee

lemma row3_engine :
    ∃ A d : ℕ, ∀ n, 2 ≤ n →
      RetainedRow.Interface n A d unconditionalFiniteSynthSpec (row3Retained n) := by
  obtain ⟨A,d,hengine⟩ := RetainedRow.source_engine majoranaModel
  refine ⟨A,d,?_⟩
  intro n hn M η hM hη hη1 hratio T C O hC hO hnorm hzb
  have ce := funext hC
  have oe := funext hO
  subst C
  subst O
  exact hengine hM hη hη1 hratio _ _ _
    (majoranaModel_supplies T η hη hη1) hnorm hzb

/-- Table 3, last row. The polynomial is chosen before any problem inputs.
The two error events (full signed list and near-best candidate) are joint. -/
theorem table3_row3_structural_compiled :
    ∃ work : Polynomial ℝ, ∀ {n : ℕ}, 2 ≤ n → ∀ {isOcc : Fin n → Bool},
      (Finset.univ : Finset (ExcitationCandidate n isOcc)).Nonempty →
      ∀ H : FermionicObjective n, 0 < H.lambdaH → ∀ {ε δ : ℝ},
        0 < ε → 1 ≤ H.lambdaH / ε → 0 < δ → δ < 1 →
        RetainedRow.Result (row3Retained n) work isOcc H ε δ := by
  obtain ⟨A,d,h⟩ := row3_engine
  exact RetainedRow.all_sizes unconditionalFiniteSynthSpec row3Retained h

theorem regression_POOL_and_D4_all_checks : Table3Checks row3Retained := by
  obtain ⟨A,d,h⟩ := row3_engine
  exact table3_checks_of_retained unconditionalFiniteSynthSpec row3Retained h



/-- Execute the postprocessor directly from the bit strings produced by
median amplification. Both RAM inputs and outputs refer to this same run. -/
theorem RetainedRow.PostSpec.from_median
    {n M J charge : ℕ} {isOcc : Fin n → Bool} {allWords : Finset (Finset (Fin (2*n)))}
    {e : Fin M ≃ allWords} {lam : ℝ} {best : (Fin M → ℝ) → ExcitationCandidate n isOcc}
    (hs : RetainedRow.PostSpec e lam J best charge) :
    let C := Fintype.card (ExcitationCandidate n isOcc)
    let labels := (Fintype.equivFin (ExcitationCandidate n isOcc)).symm
    let W := RetainedRow.width C J
    ∃ (p : SRamProg 15 (42*C) W) (code : Fin (42*C) → RetainedRow.Cell M W),
      sramMaxCoins p = 0 ∧
      ∀ (k : ℕ) (runs : Fin (2*k+1) → Fin J → PeelingSigns M),
        let m := structuralMedian M J k runs
        let raw := structuralMedianOut M J k runs
        let load := RetainedRow.loadLayout
          (by unfold W RetainedRow.width; omega : 2*J+J+1 ≤ W) code m.val
        let st := sramFinalState p (fun _ => false) load.val
        m.steps + (load.steps + sramWorstBitOps p) ≤ structuralMedianCost M J k + charge ∧
        (∀ i, signedExcGradOfWords (RetainedRow.wordReal e lam raw) (labels i) =
          lam / (4 * (2 : ℝ) ^ (2 * J)) * (signedArgmaxOut st i : ℝ)) ∧
        ∃ h : (st.regs 0).val < C, best raw = labels ⟨_, h⟩ := by
  intro C labels W
  obtain ⟨p,hp,hcost,⟨code,hload⟩,hspec⟩ := hs
  refine ⟨p,code,hp,?_⟩
  intro k runs m raw load st
  obtain ⟨hstate, hsteps⟩ := hload m.val
  have hm : m.steps ≤ structuralMedianCost M J k := (structuralMedian_run M J k runs).2
  refine ⟨Nat.add_le_add hm ?_, ?_⟩
  · rw [← hcost, Nat.add_comm]
    exact Nat.add_le_add_left hsteps _
  · have hg : RetainedRow.Grid J raw (fun i => intWordToInt (m.val i)) := by
      intro i
      refine ⟨?_, rfl⟩
      have h := wordToNat_intAbsWord (2*J+J) (m.val i)
      rw [← Int.natCast_natAbs] at h
      rw [← Int.ofNat_inj.mp h]
      exact wordToNat_lt _
    unfold st load
    rw [hstate]
    exact hspec _ _ hg


/-- Dispatch on the actual CDF register, with the same dyadic law used in
the statistical pullback. The rank reduction is the identity on every run. -/
theorem Row3DrawRealizes.dispatch_word {α : Type} [Fintype α] {n p : ℕ}
    {q : ProbDistribution α} (h : Row3DrawRealizes q p)
    (word : α → List (CliffordTGate (n+1))) (hw : ∀ a, (word a).length ≤ 8*n+5) :
    let D := Fintype.card α
    let e := (Fintype.equivFin α).symm
    ∃ (hd : 0 < D) (init : SRamState 24 (2*D+1) (p+2*D+2)),
      let rank := fun s : SRamState 24 (2*D+1) (p+2*D+2) =>
        (⟨(s.regs reg7).val % D, Nat.mod_lt _ hd⟩ : Fin D)
      (∀ j : Fin D, (sramOutDistWith p (row3Draw D p) init rank j : ℝ) = (q (e j) : ℝ)) ∧
      ∀ coins,
        let s := sramFinalState (row3Draw D p) coins init
        let t := sramFinalState (RetainedRow.dispatch n D) coins
          (RetainedRow.dispatchInput (word ∘ e) (rank s))
        (rank s).val = (s.regs reg7).val ∧
        readGateBuf t 0 (t.regs reg11).val (n+1) = word (e (rank s)) := by
  intro D e
  obtain ⟨hd,init,_,hr,hlaw,_⟩ := h
  refine ⟨hd,init,hlaw,?_⟩
  intro coins s t
  exact ⟨Nat.mod_eq_of_lt (hr coins),
    (RetainedRow.dispatch_spec (word ∘ e) (fun i => hw (e i)) _ coins).2⟩

end WUP.FermionicPool

