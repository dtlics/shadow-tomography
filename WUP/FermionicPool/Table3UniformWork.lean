import WUP.FermionicPool.Table3ControllerRows
import WUP.FermionicPool.Table3WorkMajorant

/-! The three rows have one common work polynomial, using the same input
size everywhere. The polynomial is independent of the physical parameters,
the objective, the occupation data, and the transcript. -/
namespace WUP.FermionicPool
open WUP.Foundations
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

private theorem enlargeRetained {n : ℕ} {isOcc : Fin n → Bool}
    {H : FermionicObjective n} {ε δ : ℝ} {p q : Polynomial ℝ}
    (h : RetainedRow.Result (row3Retained n) p isOcc H ε δ)
    (hb : ∀ x, p.eval x ≤ q.eval x) :
    RetainedRow.Result (row3Retained n) q isOcc H ε δ := by
  obtain ⟨words,M,e,B,A,c,P,hc,b,u,N,post,fee,best,
    h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22⟩ := h
  refine ⟨words,M,e,B,A,c,P,hc,b,u,N,post,fee,best,
    h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,?_,h22⟩
  intro t
  obtain ⟨ho,hn,hs,hw⟩ := h21 t
  exact ⟨ho,hn,hs,hw.trans (hb _)⟩

def BoundedControllers {n : ℕ} (B : ℕ) (isOcc : Fin n → Bool) (H : FermionicObjective n)
    (ε δ work listCopies selectionCopies : ℝ) : Prop :=
  ∃ (P : Table3Controller n B (Rows12Answer isOcc))
    (Q : Table3Controller n B (ExcitationCandidate n isOcc)),
    PackedListController H ε listCopies P ∧
    ControllerGuarantee P listCopies work δ (Rows12Good H ε) ∧
    ControllerGuarantee Q selectionCopies work δ (Dedicated.winnerGood H ε)

theorem ControllerBounds.budget {n B : ℕ} {isOcc : Fin n → Bool} {H : FermionicObjective n}
    {ε δ work listCopies selectionCopies : ℝ}
    (h : ControllerBounds B isOcc H ε δ listCopies selectionCopies)
    (hl : listPoly n (Fintype.card H.ι) ⌈H.lambdaH/ε⌉₊ ⌈paperLog (1/δ)⌉₊ ≤ work)
    (hs : selectionPoly n (Fintype.card H.ι) ⌈H.lambdaH/ε⌉₊ ⌈paperLog (1/δ)⌉₊ ≤ work) :
    BoundedControllers B isOcc H ε δ work listCopies selectionCopies := by
  obtain ⟨P,Q,hpack,hP,hQ⟩ := h
  exact ⟨P,Q,hpack,hP.relax hl,hQ.relax hs⟩

theorem table3_uniform_work :
    ∃ work : Polynomial ℝ, ∀ {n : ℕ}, 2 ≤ n → ∀ {isOcc : Fin n → Bool},
      (Finset.univ : Finset (ExcitationCandidate n isOcc)).Nonempty →
      ∀ H : FermionicObjective n, 0 < H.lambdaH → ∀ {ε δ : ℝ},
      0 < ε → 1 ≤ H.lambdaH / ε → 0 < δ → δ < 1 →
      let L := H.lambdaH / ε
      let s := min (n : ℝ) L
      let X := (n : ℝ) + Fintype.card H.ι + L + paperLog (1 / δ)
      BoundedControllers 1 isOcc H ε δ (work.eval X)
        ((32768 * 10 ^ 9) * (n : ℝ)^2 * L^2 * paperLog ((2 + s)/δ))
        (2 * 10 ^ 14 * (n : ℝ)^2 * L^2 * paperLog (1/δ)) ∧
      BoundedControllers 2 isOcc H ε δ (work.eval X)
        ((32768 * (3 * 10 ^ 8)) * s^2 * L^2 * paperLog ((n:ℝ)/δ))
        (10^15 * s^2 * L^2 * paperLog ((n:ℝ)/(s*δ))) ∧
      RetainedRow.Result (row3Retained n) work isOcc H ε δ := by
  obtain ⟨p,hp⟩ := WorkBound.both
  obtain ⟨q,hq⟩ := table3_controller_rows
  let w := p^2 + q^2 + 1
  have hw : ∀ x, p.eval x ≤ w.eval x ∧ q.eval x ≤ w.eval x := by
    intro x
    simp only [w, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_one]
    constructor <;> nlinarith [sq_nonneg (p.eval x), sq_nonneg (q.eval x),
      sq_nonneg (p.eval x - 1/2), sq_nonneg (q.eval x - 1/2)]
  refine ⟨w, ?_⟩
  intro n hn isOcc hne H hlam ε δ hε hL hd hd' L s X
  obtain ⟨h1,h2,h3⟩ := hq hn hne H hlam hε hL hd hd'
  obtain ⟨hl,hs⟩ := hp n (Fintype.card H.ι) L (paperLog (1/δ)) (by linarith) (paperLog_pos _).le
  exact ⟨h1.budget (hl.trans (hw X).1) (hs.trans (hw X).1),
    h2.budget (hl.trans (hw X).1) (hs.trans (hw X).1),
    enlargeRetained h3 (fun x => (hw x).2)⟩

end WUP.FermionicPool
