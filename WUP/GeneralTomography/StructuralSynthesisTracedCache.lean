import WUP.GeneralTomography.StructuralSynthesisTraced
import WUP.GeneralTomography.StructuralGateTraced
import WUP.GeneralTomography.StructuralSynthesisBudget

noncomputable section
namespace WUP.GeneralTomography.SynthesisWork
open WUP.Foundations WUP.Foundations.SKTrace WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

def invExtra (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | q+1 => (∑ _ : Fin q, rotationExtra p) + invExtra p q

lemma invExtra_le : ∃ A d : ℕ, ∀ {p q T : ℕ}, 1 ≤ p → invWork p q ≤ T →
    invExtra p q ≤ invWork p q * (A * (T+1)^d) := by
  obtain ⟨A,d,h⟩ := rotationExtra_le
  refine ⟨A,d,?_⟩
  intro p q T hp
  induction q with
  | zero => simp [invWork,invExtra]
  | succ q ih =>
    rw [invWork, invExtra, add_mul]
    intro ht
    exact Nat.add_le_add (sum_scale ((Nat.le_add_right _ _).trans ht)
      fun _ hk => h hp (synth_ge _ _) hk) (ih ((Nat.le_add_left _ _).trans ht))

def samplerExtra {M a n S : ℕ} (p J r m q u c : ℕ)
    (C : Fin M → LocalGateCircuitDesc a n S) : ℕ :=
  selectExtra p C + prepExtra p (taylorPrepWeight m (2^q) (J*r)) +
    prepExtra p (fejerPrepWeight u c q) + invExtra p q

private lemma scale_up {a b d e T x y : ℕ}
    (h : x ≤ y * (a * (T+1)^d)) (ha : a ≤ b) (hd : d ≤ e) :
    x ≤ y * (b * (T+1)^e) :=
  h.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul ha (Nat.pow_le_pow_right (by omega) hd)))

theorem cacheExtra_le : ∃ A d : ℕ, ∀ {M a n S p T : ℕ}
    (C : Fin M → LocalGateCircuitDesc a n S) (R B W J r m q u c : ℕ),
    1 ≤ p → cacheCost R B W p J r m q u c C ≤ T →
    samplerExtra p J r m q u c C ≤ cacheCost R B W p J r m q u c C * (A * (T+1)^d) := by
  obtain ⟨A,d,hs⟩ := selectExtra_le
  obtain ⟨B,e,hp⟩ := prepExtra_le
  obtain ⟨D,f,hi⟩ := invExtra_le
  refine ⟨A+B+D,d+e+f,?_⟩
  intro M a n S p T C R b W J r m q u c h ht
  unfold cacheCost at ht ⊢
  have hw := (Nat.le_add_left _ _).trans ht
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  unfold samplerWork at hw ⊢
  unfold samplerExtra
  rw [add_mul, add_mul, add_mul]
  have hw' := (Nat.le_add_right _ _).trans hw
  have hw'' := (Nat.le_add_right _ _).trans hw'
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_) ?_
  · exact scale_up (hs C h ((Nat.le_add_right _ _).trans hw'')) (by omega) (by omega)
  · exact scale_up (hp _ h ((Nat.le_add_left _ _).trans hw'')) (by omega) (by omega)
  · exact scale_up (hp _ h ((Nat.le_add_left _ _).trans hw')) (by omega) (by omega)
  · exact scale_up (hi h ((Nat.le_add_left _ _).trans hw)) (by omega) (by omega)

def levelExtra {M a n S : ℕ} {ε : ℝ} (C : Fin M → LocalGateCircuitDesc a n S)
    (k : ℕ) (j : Fin (peelingLevels ε)) : ℕ :=
  withLevelParams M S k j fun p J r m q u c => samplerExtra p J r m q u c C

theorem levelExtra_le : ∃ A d : ℕ, ∀ {M a n S : ℕ} {ε : ℝ}
    (C : Fin M → LocalGateCircuitDesc a n S) (k : ℕ) (j : Fin (peelingLevels ε)) {T : ℕ},
    levelCacheCost C k j ≤ T → levelExtra C k j ≤ levelCacheCost C k j * (A * (T+1)^d) := by
  obtain ⟨A,d,h⟩ := cacheExtra_le
  refine ⟨A,d,?_⟩
  intro M a n S ε C k j T ht
  unfold levelCacheCost withLevelParams at ht
  exact h C _ _ _ _ _ _ _ _ _ (le_max_left _ _) ht

end WUP.GeneralTomography.SynthesisWork
