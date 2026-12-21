import WUP.ADAPTGradients.StructuralL1Traced

/-! The amplified fresh branch pays for every level cache on each repetition. -/
namespace WUP.ADAPTGradients.L1
open WUP.Foundations WUP.GeneralTomography WUP.BlockEncoding SynthesisWork
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

variable {n M : ℕ}

structure CacheTrace where
  extra : ∀ {n M : ℕ} {η : ℝ}, (Fin M → LocalGateCircuitDesc 0 n n) →
    Fin (peelingLevels η) → ℕ
  A : ℕ
  d : ℕ
  bound : ∀ {n M : ℕ} {η : ℝ} (C : Fin M → LocalGateCircuitDesc 0 n n)
    (j : Fin (peelingLevels η)) {T : ℕ}, levelCacheCost C 1 j ≤ T →
    extra C j ≤ levelCacheCost C 1 j * (A * (T+1)^d)

def CacheTrace.rate (c : CacheTrace) (t : ℝ) := t * ((c.A : ℝ) * (t+1)^c.d)

def FreshTrace (c : CacheTrace) (L : Fin M → PauliString n) (ε δ total : ℝ) : Prop :=
  let η := min ε (1/2)
  let E := fun i => pauliToLocalGateCircuit (L i)
  let O := fun i => pauliHerm (L i)
  ∀ s : (j : Fin (peelingLevels η)) → SpaceFiniteLevel (ε:=η) E O 1 j,
    (∀ j, SpaceFiniteTable j (s j)) →
    ((2*structuralAmpIndex M δ + 1 : ℕ):ℝ) *
      ((∑ j : Fin (peelingLevels η), c.extra E j : ℕ) : ℝ) ≤ c.rate total

lemma CacheTrace.amplify (c : CacheTrace) {η : ℝ} (E : Fin M → LocalGateCircuitDesc 0 n n)
    {O : Fin M → HermitianMat (QubitVec n) ℂ}
    (s : (j : Fin (peelingLevels η)) → SpaceFiniteLevel (ε:=η) E O 1 j)
    {r total : ℝ} (hr : 1 ≤ r) (hw : r * (sourceFreshTables s : ℝ) ≤ total) :
    r * ((∑ j : Fin (peelingLevels η), c.extra E j : ℕ) : ℝ) ≤ c.rate total := by
  let T := sourceFreshTables s
  have hs : (∑ j : Fin (peelingLevels η), levelCacheCost E 1 j) ≤ T :=
    Finset.sum_le_sum fun j _ => Nat.le_add_right _ _
  have hx : (∑ j : Fin (peelingLevels η), c.extra E j) ≤ T * (c.A * (T+1)^c.d) := by
    refine le_trans ?_ (Nat.mul_le_mul_right _ hs)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j hj => c.bound E j
      ((Finset.single_le_sum (f := fun i : Fin (peelingLevels η) => levelCacheCost E 1 i)
        (fun _ _ => Nat.zero_le _) hj).trans hs)
  have hr0 := zero_le_one.trans hr
  have ht : (T : ℝ) ≤ total := (le_mul_of_one_le_left (Nat.cast_nonneg _) hr).trans hw
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hx) hr0).trans ?_
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, ← mul_assoc]
  exact mul_le_mul hw (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (add_le_add_left ht _) _) (Nat.cast_nonneg _))
    (by positivity) ((Nat.cast_nonneg T).trans ht)

theorem GenerationCharge.fresh_trace (c : CacheTrace) {L : Fin M → PauliString n}
    {ε δ base total : ℝ} (h : GenerationCharge true L ε δ base total)
    (hb : 0 ≤ base) (he : 0 ≤ ε) : FreshTrace c L ε δ total := by
  intro s hs
  simp only [GenerationCharge, if_true] at h
  have hw := (h.2 s hs).2
  let r := ((2*structuralAmpIndex M δ + 1 : ℕ) : ℝ)
  have hr : 1 ≤ r := Nat.one_le_cast.mpr (by omega)
  refine c.amplify (fun i => pauliToLocalGateCircuit (L i)) s hr ?_
  refine le_trans ?_ ((le_add_of_nonneg_left hb).trans hw)
  refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hr)
  refine le_trans (Nat.cast_le.mpr (Nat.le_add_right _ _)) (le_add_of_nonneg_left ?_)
  have hC : 1 ≤ thm_probe_space_finite.choose :=
    thm_probe_space_finite.choose_spec.choose_spec.1
  have hη : 0 ≤ min ε (1/2) := le_min he (by norm_num)
  have hc := zero_le_one.trans hC
  positivity

end
end WUP.ADAPTGradients.L1
