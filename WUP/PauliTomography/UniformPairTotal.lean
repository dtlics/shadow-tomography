import WUP.PauliTomography.UniformPairMoveExact
import WUP.PauliTomography.UniformPairControllerWork
import WUP.PauliTomography.UniformPairAccuracy
import WUP.PauliTomography.UniformPairAccounting

noncomputable section
namespace WUP.PauliTomography.UniformPair
open WUP.Foundations WUP.InfoGain WUP.WeakMeasurement WUP.FeedbackInfo
  WUP.GeneralTomography AdaptiveBatchProtocol UniformPublic
variable {n M E F : ℕ} {P : Fin M → PauliString n} {m : ℕ → ℕ}
set_option maxHeartbeats 4000000

lemma shape (hM : 2 ≤ M) (hE : 1 ≤ E)
    (prm : PairNoCapParams (max 2 (labelSet P).card) ((pauliCommMatrix P).rank/2)
      (min (dy E) (1/2))) :
    PairFits (publicU n M E F) n M E F prm := by
  have h : (labelSet P).card ≤ M := by
    unfold labelSet
    exact (Finset.card_erase_le ..).trans (Finset.card_image_le.trans (by simp))
  exact pairFits prm hE (le_max_left _ _) (max_le hM h)
    ((Nat.div_le_self _ _).trans ((pauliCommMatrix_rank_le P).trans (min_le_right _ _)))

theorem Poly.real_bound {f : ℕ → ℕ} (hf : Poly f) :
    ∃ A : ℝ, ∃ d : ℕ, 0 < A ∧ ∀ (n M E F : ℕ) (ε δ : ℝ),
      0 < ε → ε < 1 → 0 < δ → δ < 1/2 → ε/2 < UniformPublic.dy E → δ/2 < UniformPublic.dy F →
      (f (publicU n M E F) : ℝ) ≤ A * ((n:ℝ) + M + ε⁻¹ + paperLog (1/δ))^d := by
  have hg : Poly (fun x => scaleCoeff * x^80) := (Poly.const _).mul (Poly.id.pow 80)
  obtain ⟨c,d,h⟩ := hf.comp hg
  refine ⟨((c:ℝ)+1)*5^d,d,by positivity,?_⟩
  intro n M E F ε δ hε _ hδ _ he hF
  have hh : (f (publicU n M E F) : ℝ) ≤ (c:ℝ)*((scaleX n M E F:ℝ)+1)^d := by
    unfold publicU
    exact_mod_cast h (scaleX n M E F)
  rw [mul_assoc, ← mul_pow]
  exact hh.trans (mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity)
    (scaleX_le n M E F ε δ hε hδ he hF) d) (by positivity) (by positivity))

theorem loaded_bound :
    ∃ A : ℝ, ∃ d : ℕ, 0 < A ∧
      ∀ (n M : ℕ) (_ : 2 ≤ M) (P : Fin M → PauliString n) (ε δ : ℝ),
      0 < ε → ε < 1 → 0 < δ → δ < 1/2 →
      let E := bitsFor ε
      let F := bitsFor δ
      let U := publicU n M E F
      LoadedSafe n M U (publicMemory P E F) ∧
      (controllerWork n M E F U (publicMemory P E F) : ℝ) ≤
        A * ((n:ℝ) + M + ε⁻¹ + paperLog (1/δ))^d := by
  obtain ⟨a,k,hw⟩ := algorithm_work
  have h : Poly (fun U => a*(U+1)^k) :=
    (Poly.const a).mul ((Poly.id.add (Poly.const 1)).pow k)
  obtain ⟨A,d,hA,hb⟩ := h.real_bound
  refine ⟨A,d,hA,?_⟩
  intro n M hM P ε δ hε hε' hδ hδ' E F U
  obtain ⟨he,he0,he1⟩ := dyadic_bounds hε hε'
  obtain ⟨_,hf0,_⟩ := dyadic_bounds hδ (by linarith)
  have h0 : 0 < dy E := by unfold E; linarith
  let prm := Classical.choice (exists_pairNoCapParams
    (show 2 ≤ max 2 (labelSet P).card from le_max_left _ _)
    ((pauliCommMatrix P).rank / 2)
    (lt_min h0 (by norm_num : (0 : ℝ) < 1 / 2)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
  obtain ⟨hs,hc⟩ := hw (P := P) (F := F) he prm (shape hM he prm)
  refine ⟨hs, ?_⟩
  exact (Nat.cast_le.mpr hc).trans
    (hb n M E F ε δ hε hε' hδ hδ' he0 hf0)

lemma combined_bound {A B ε δ : ℝ} {d e G D b den c : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hε : 0 < ε)
    (hb : (b : ℝ) ≤ 12*paperLog (1/δ))
    (hg : ((G+D+den : ℕ) : ℝ) ≤ A*((n:ℝ)+M+2*ε⁻¹)^d)
    (hc : (c : ℝ) ≤ B*((n:ℝ)+M+ε⁻¹+paperLog (1/δ))^e) :
    ((c+b*(G+D) : ℕ) : ℝ) ≤ (B+12*A*2^d) *
      ((n:ℝ)+M+ε⁻¹+paperLog (1/δ))^(max e (d+1)) := by
  let X := (n:ℝ)+M+ε⁻¹+paperLog (1/δ)
  have hlog := paperLog_ge_one (1/δ)
  have hi : 0 < ε⁻¹ := by positivity
  have hx : 1 ≤ X := by unfold X; linarith [Nat.cast_nonneg (α:=ℝ) n, Nat.cast_nonneg (α:=ℝ) M]
  have h0 : 0 ≤ X := by linarith
  have h1 : paperLog (1/δ) ≤ X := by unfold X; linarith [Nat.cast_nonneg (α:=ℝ) n, Nat.cast_nonneg (α:=ℝ) M]
  have h2 : (n:ℝ)+M+2*ε⁻¹ ≤ 2*X := by unfold X; linarith [Nat.cast_nonneg (α:=ℝ) n, Nat.cast_nonneg (α:=ℝ) M]
  have h3 : ((G+D : ℕ) : ℝ) ≤ A*(2*X)^d :=
    (Nat.cast_le.mpr (Nat.le_add_right _ den)).trans
      (hg.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 d) hA.le))
  rw [Nat.cast_add, Nat.cast_mul, add_mul]
  apply add_le_add
  · exact hc.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (le_max_left _ _)) hB.le)
  · calc
      _ ≤ 12*X*(A*(2*X)^d) :=
        mul_le_mul (hb.trans (mul_le_mul_of_nonneg_left h1 (by norm_num))) h3
          (by positivity) (by positivity)
      _ = 12*A*2^d*X^(d+1) := by rw [mul_pow, pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (le_max_right _ _))
        (by positivity)

/-- One two-copy adaptive estimator, with schedule and measurements selected
from public inputs. The controller bound accounts for preparation, retry
decisions, feedback and replay. The same tree certificate counts physical
gates and bounds the live qubits. -/
theorem prop_pair_uniform :
    ∃ K A : ℝ, ∃ d : ℕ, 0 < K ∧ 0 < A ∧
    ∀ (n M : ℕ) (_ : 2 ≤ M) (P : Fin M → PauliString n) (ε δ : ℝ),
      0 < ε → ε < 1 → 0 < δ → δ < 1/2 →
      let E := bitsFor ε
      let F := bitsFor δ
      let U := publicU n M E F
      let m := publicMemory P E F
      let Q := algorithm P E F
      let rank := (pauliCommMatrix P).rank / 2
      Ready P E F (Nat.ceil pairLambda) m ∧ LoadedSafe n M U m ∧
      0 < wordDen n M m ∧
      (∀ τ : (runFromMemoryWords n M m).Transcript, ∀ i,
        transcriptOut τ i ≤ 2 * wordDen n M m) ∧
      ∃ C G D : ℕ,
        ResetTreeCert Q C G (2*n+2*M) D ∧
        (C : ℝ) ≤ K*ε⁻¹^4*paperLog (2+(rank:ℝ))*paperLog ((M:ℝ)/δ) ∧
        ((controllerWork n M E F U m + G + D : ℕ) : ℝ) ≤
          A * ((n:ℝ)+M+ε⁻¹+paperLog (1/δ))^d ∧
        ∀ ρ, 1 - δ ≤ probEvent (Q.transcriptLaw (iidSupply ρ))
          (fun τ => ∀ i, |transcriptOut τ i - ρ.exp_val (pauliHerm (P i))| ≤ ε) := by
  obtain ⟨K,A,d,hK,hA,h⟩ := pairSelected
  obtain ⟨B,e,hB,hc⟩ := loaded_bound
  refine ⟨1664*K,B+12*A*2^d,max e (d+1),by positivity,by positivity,?_⟩
  intro n M hM P ε δ hε hε' hδ hδ' E F U m Q rank
  obtain ⟨hs,hcost⟩ := hc n M hM P ε δ hε hε' hδ hδ'
  have hr := memory_ready P E F
  obtain ⟨C,G,D,hcert,hcopy,hb,hd,hw,ha⟩ := fromPublic_real h hK hA hM hε hε' hδ hδ' hr
  let b := repeatFromMemory n M m
  refine ⟨hr,hs,hd,words_fit hr hd,C,b*G,b*D,?_⟩
  have heq : Q = fromPublic n M m := controller_eq hr hd
  rw [heq]
  refine ⟨hcert,hcopy,?_,ha⟩
  rw [Nat.add_assoc, ← Nat.mul_add]
  exact combined_bound hA hB hε hb hw hcost

end WUP.PauliTomography.UniformPair
end
