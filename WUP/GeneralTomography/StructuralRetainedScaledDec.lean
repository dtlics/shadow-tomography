import WUP.GeneralTomography.StructuralFiniteRetainedBE
import WUP.GeneralTomography.StructuralRetainedScaledAction

noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations Matrix
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {M P N q B d Q : ℕ}

lemma finiteScaledRot_ctrl (p B : ℕ) (hp : 1 ≤ p) (hb : Q^2 < 2^B) (i : Fin d) (k : Fin (Q^2)) :
    FiniteRetainedCtrl p B (ctrlLocalGateCount unconditionalFiniteSynthSpec p) (2^(-(p:ℝ)))
      (retainedCondTop i (retainedRot k)) :=
  FiniteRetainedCtrl.localGate p B hp (.two _ _ (retainedHead_ne_tail i).symm
    (ctrl1Mat (mat1OfQubit (retainedRot k)))
    (ctrl1Mat_mem_unitary (mat1OfQubit_mem_unitary (retainedRot_unitary k)))
    (retainedScaledRotEntry Q (k.val+1)) (retainedScaledRotEntry_error Q k))
    (.scaled Q (k.val+1) hb k.isLt)

lemma finiteScaledMux_ctrl (p B : ℕ) (hp : 1 ≤ p) (hb : Q^2 < 2^B)
    (f : Fin (Q^2) → Fin d) (l : List (Fin (Q^2))) :
    FiniteRetainedCtrl p B ((l.length + 1) * ctrlLocalGateCount unconditionalFiniteSynthSpec p)
      (((l.length:ℝ)+1) * 2^(-(p:ℝ))) (retainedMux f l) := by
  induction l with
  | nil =>
    have hx := FiniteRetainedCtrl.localGate p B hp (.one (retainedHead d) _
      (mat1OfQubit_mem_unitary pauliX1Mat_mem_unitary) retainedXEntry retainedXEntry_error) .flip
    simp only [List.length_nil, Nat.cast_zero, zero_add, one_mul]
    exact hx
  | cons k l ih =>
    have h := (finiteScaledRot_ctrl p B hp hb (f k) k).mul ih
    rw [retainedMux, List.length_cons, Nat.cast_add, Nat.cast_one,
      Nat.add_mul, Nat.one_mul, Nat.add_comm ((l.length+1) * _),
      add_mul ((l.length:ℝ)+1), one_mul, add_comm (((l.length:ℝ)+1) * _)]
    exact h

private lemma retainedScaledDec_congr {p B a d G : ℕ} {δ : ℝ} {A C : Matrix (QubitVec d) (QubitVec d) ℂ}
    (h : FiniteRetainedBE p B a G δ A) (he : A = C) : FiniteRetainedBE p B a G δ C := he ▸ h

/-- Exact indexed lowering block, including the invalid and overflow sectors. -/
theorem retainedScaledCounterDec (p : ℕ) (hp : 1 ≤ p) (hN : 0 < N)
    (Q : ℕ) (hQ : N ≤ Q^2) (hb : Q^2 < 2^B)
    (hq : M ≤ 2 ^ q) (flag : RetainedFlag M P N q) :
    FiniteRetainedBE p B (retainedDecAnc M P N q) (retainedDecCost unconditionalFiniteSynthSpec p M P N q)
      (retainedDecErr p M P N q) (retainedScaledDecMat P N Q hq) := by
  obtain ⟨w₁,w₂,π,σ,h₁,h₂,he₁,he₂,hflag⟩ := flag
  have hp₁ := FiniteRetainedCtrl.of_word p B hp w₁ h₁
  have hp₂ := FiniteRetainedCtrl.of_word p B hp w₂ h₂
  rw [he₁] at hp₁
  rw [he₂] at hp₂
  let d := retainedFlagWidth M P N q
  let f := retainedScaledWire M P N q Q hN
  have hr := finiteScaledMux_ctrl p B hp hb f (retainedScaledList hQ)
  rw [retainedScaledList,List.length_map,List.length_finRange] at hr
  have hu := (hp₂.lift (retainedTail d)).mul (hr.mul (hp₁.lift (retainedTail d)))
  have hz := (((FiniteRetainedBE.of_ctrl hu).drop (b := 1) (d := d)).drop
    (b := retainedFlagWork M P N q) (d := N + (q + (M + P)))).drop
    (b := N) (d := q + (M + P))
  rw [show 0+1+retainedFlagWork M P N q+N = retainedDecAnc M P N q by
    unfold retainedDecAnc; omega] at hz
  apply retainedScaledDec_congr hz
  exact retainedScaledBlock hN hQ hq π σ hflag

end WUP.GeneralTomography



