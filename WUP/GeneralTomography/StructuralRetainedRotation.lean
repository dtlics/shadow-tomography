import WUP.GeneralTomography.StructuralRetainedSelector
import WUP.GeneralTomography.StructuralRetainedLCUCost
import WUP.GeneralTomography.StructuralRetainedBE

noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations Matrix
open scoped Matrix.Norms.L2Operator
variable {d : ℕ}

lemma retainedWord_ctrl (fsk : FiniteSynthSpec) (p : ℕ) (hp : 1 ≤ p)
    (w : List (CliffordTGate d)) {G : ℕ} (hw : w.length ≤ G) :
    RetainedCtrl (G * ctrlCTGateMaxLen fsk p) ((G : ℝ) * 2^(-(p:ℝ))) (evalCliffordTWord w) where
  unitary := evalCliffordTWord_mem_unitary w
  word := by
    intro N ctrl emb hd
    obtain ⟨hl, φ, he⟩ := evalCliffordTWord_compiledCtrlCliffordTWord fsk p hp ctrl emb hd w
    exact ⟨_, hl.trans (Nat.mul_le_mul_right _ hw), φ,
      he.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hw) (by positivity))⟩

lemma retainedLocal_ctrl (fsk : FiniteSynthSpec) (p : ℕ) (hp : 1 ≤ p) (g : LocalGate d) :
    RetainedCtrl (ctrlLocalGateCount fsk p) (2^(-(p:ℝ))) (evalLocalGate g) where
  unitary := evalLocalGate_mem_unitary g
  word := by
    intro N ctrl emb hd
    obtain ⟨hl, _, he⟩ := evalCliffordTWord_compiledCtrlLocalGate fsk p hp ctrl emb hd g
    exact ⟨_, hl, he⟩

lemma retainedTop_ctrl (fsk : FiniteSynthSpec) (p : ℕ) (hp : 1 ≤ p) (d : ℕ)
    {R : Matrix Qubit Qubit ℂ} (hR : R ∈ Matrix.unitaryGroup Qubit ℂ) :
    RetainedCtrl (ctrlLocalGateCount fsk p) (2^(-(p:ℝ))) (retainedTop d R) :=
  retainedLocal_ctrl fsk p hp (.one (retainedHead d) (mat1OfQubit R)
    (mat1OfQubit_mem_unitary hR) (fun b => roundNearestMat b _)
    (fun b => decodeDyadicMat_roundNearest_err b _))

def retainedCondTop (i : Fin d) (R : Matrix Qubit Qubit ℂ) :=
  liftSubsetMat (pairEmb (retainedTail d i) (retainedHead d) (retainedHead_ne_tail i).symm)
    (ctrl1Mat (mat1OfQubit R))

lemma retainedCondTop_ctrl (fsk : FiniteSynthSpec) (p : ℕ) (hp : 1 ≤ p) (i : Fin d)
    {R : Matrix Qubit Qubit ℂ} (hR : R ∈ Matrix.unitaryGroup Qubit ℂ) :
    RetainedCtrl (ctrlLocalGateCount fsk p) (2^(-(p:ℝ))) (retainedCondTop i R) :=
  retainedLocal_ctrl fsk p hp (.two _ _ (retainedHead_ne_tail i).symm (ctrl1Mat (mat1OfQubit R))
    (ctrl1Mat_mem_unitary (mat1OfQubit_mem_unitary hR)) (fun b => roundNearestMat b _)
    (fun b => decodeDyadicMat_roundNearest_err b _))

lemma retainedCondTop_apply (i : Fin d) (R : Matrix Qubit Qubit ℂ)
    (b c : Qubit) (x y : QubitVec d) :
    retainedCondTop i R (retainedCons d (b,x)) (retainedCons d (c,y)) =
      if x = y then (if y i = 1 then R else 1) b c else 0 := by
  unfold retainedCondTop
  set e := pairEmb (retainedTail d i) (retainedHead d) (retainedHead_ne_tail i).symm
  have he₀ : e 0 = retainedTail d i := rfl
  have he₁ : e 1 = retainedHead d := rfl
  have hi : (∀ j, j ∉ Set.range e →
      retainedCons d (b,x) j = retainedCons d (c,y) j) ↔ ∀ k, k ≠ i → x k = y k := by
    constructor
    · intro h k hk
      have hne : retainedTail d k ∉ Set.range e := by
        rintro ⟨r, hr⟩
        fin_cases r
        · exact hk ((retainedTail d).injective (he₀.symm.trans hr)).symm
        · exact retainedHead_ne_tail k (he₁.symm.trans hr)
      simpa using h _ hne
    · intro h j hj
      rcases retainedHead_or_tail j with rfl | ⟨k,rfl⟩
      · exact (hj ⟨1,rfl⟩).elim
      · simpa using h k (fun he => hj ⟨0, he₀.trans (congrArg _ he.symm)⟩)
  have heq : (fun j => retainedCons d (b,x) (e j)) =
      (fun j => retainedCons d (c,y) (e j)) ↔ x i = y i ∧ b = c := by
    constructor
    · intro h
      exact ⟨by simpa [he₀] using congrFun h 0, by simpa [he₁] using congrFun h 1⟩
    · rintro ⟨h, rfl⟩
      funext j
      fin_cases j
      · change retainedCons d (b,x) (retainedTail d i) = retainedCons d (b,y) (retainedTail d i)
        simpa using h
      · rfl
  simp only [liftSubsetMat, hi, ctrl1Mat, he₀, heq, mat1OfQubit,
    show (0 : Fin 1).succ = 1 from rfl, he₁, retainedCons_head, retainedCons_tail]
  by_cases h : x = y
  · subst x
    by_cases hy : y i = 1 <;> simp [hy, Matrix.one_apply]
  · by_cases hh : ∀ k, k ≠ i → x k = y k
    · have hn : x i ≠ y i := fun hk => h (funext fun j => by
        by_cases hj : j = i
        · simpa [hj] using hk
        · exact hh j hj)
      have hn' : ¬(x i = 1 ∧ y i = 1) := fun h' => hn (h'.1.trans h'.2.symm)
      simp [h, hn, hn']
    · simp [hh,h]

end WUP.GeneralTomography

