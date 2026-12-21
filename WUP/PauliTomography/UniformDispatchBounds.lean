import WUP.PauliTomography.UniformDispatch

/-! Bounds on all dimensions used by nested stages of a voting run. -/
noncomputable section
namespace WUP.PauliTomography.Schedule
open WUP.Foundations WUP.InfoGain WUP.WeakMeasurement WUP.FeedbackInfo
open WUP.GeneralTomography UniformPublic
set_option maxHeartbeats 2000000
variable {n M E F U : ℕ}

lemma slots_le (p : Public) {x y : ℕ} (hx : x ≤ p.m) (hy : y ≤ x) (i : ℕ) :
    4^pauliSlotCountExp y p.k (pauliScheduleStrengthExp ((2^p.h)^2) x p.a i) ≤ p.L := by
  have h := Nat.clog_mono_right 2 (Nat.div_le_div_right (c := p.k)
    (Nat.sub_le_sub_right (Nat.add_le_add_right
      (Nat.mul_le_mul_right (2^6195) (hy.trans hx)) p.k) 1))
  have hg := pauliScheduleStrengthExp_ge_final ((2^p.h)^2) x p.a i
  unfold Public.L Public.ℓ pauliSlotCountExp slotExp
  apply Nat.pow_le_pow_right (by decide)
  split <;> omega

lemma strength_le (p : Public) {x : ℕ} (hx : x ≤ p.m) (i : ℕ) :
    pauliScheduleStrengthExp ((2^p.h)^2) x p.a i ≤ p.t := by
  have := Nat.clog_mono_right 2 hx
  unfold Public.t strength pauliScheduleStrengthExp pauliStartStrengthExp
  split <;> omega

lemma large_width (hM : 2 ≤ M) (P : Fin M → PauliString n) (E F : ℕ) (he : 1 ≤ E) :
    let p := ofInput P E F
    ¬ p.M ≤ (2^p.a)^2 → 4 ≤ p.n ∧ 2 ≤ p.h ∧ 4*p.k ≤ p.n := by
  intro p hs
  have hM' : 2 ≤ p.M := le_max_left 2 _
  have h0 : 0 < dy E := by unfold dy; positivity
  have h1 : dy E < 1 := lt_of_le_of_lt (dyadic_le_half he) (by norm_num)
  let prm := Classical.choice (exists_pairNoCapParams hM' p.d
    (lt_min h0 (by norm_num : (0 : ℝ) < 1 / 2)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
  obtain ⟨_,hh,_,_,hsmall⟩ := canonical p he prm
  have hn := det_large_n hM P h0 h1 (mt hsmall.mp hs)
  refine ⟨hn,hh.symm ▸ prm.hhExp_ge2,?_⟩
  change 4*bins n ≤ n
  rw [bins_eq,dite_eq_left hn]
  exact (pauli_countsketch_width_le_two_n hn).choose_spec.choose_spec.2.2.2.1

theorem dispatch_of_fields (hM : 2 ≤ M) (P : Fin M → PauliString n) (E F : ℕ)
    (he : 1 ≤ E) (hu : 400000 ≤ U) (hn : n ≤ U) (ha : 2^(E+2) ≤ U)
    (ho : ∀ i : Fin 24, output (ofInput P E F) i + 2 ≤ U) :
    Dispatch U (ofInput P E F) := by
  let p := ofInput P E F
  have hb (i : Fin 24) : output p i ≤ U := (Nat.le_add_right _ 2).trans (ho i)
  have ht : p.t ≤ U := hb 9
  have hL : p.L ≤ U := hb 8
  change Dispatch U p
  refine {
    big := hu
    hn := hn
    hm := hb 6
    ha := ha
    hJ := hb 2
    hnu := hb 4
    hH := ?_
    hT := hb 14
    hk := hb 5
    hkpos := bins_pos _
    hkpow := ?_
    hL := hL
    ht := ht
    hR := hb 16
    hsk := hb 17
    hbits := hb 18
    hRpos := le_max_left _ _
    hskpos := le_max_left _ _
    hV := ?_
    hVnu := ?_
    hr := ?_
    hs := ?_
    hB := ?_
    hN := ?_
    hdir := hb 21
    hreps := hb 20
    hlarge := large_width hM P E F he
    hVJwidth := ?_
    hVwidth := ?_
    hSlots := fun h1 h2 i => (slots_le p h1 h2 i).trans hL
    hStrength := fun h i => (strength_le p h i).trans ht }
  · unfold Public.t strength at ht
    omega
  · rw [Public.k,bins,Nat.clog_pow _ _ (by decide)]
  · rw [dy,shots_eq]; exact hb 22
  · rw [dy,shots_eq]; exact hb 23
  · rw [dy,radius_eq]; exact hb 10
  · rw [dy,steps_eq]; exact hb 11
  · rw [dy,integerBatch]; exact hb 12
  · rw [pauliN,dy,integerBatch,steps_eq]; exact hb 13
  · rw [dy,shots_eq]; exact ho 22
  · rw [dy,shots_eq]; exact ho 23

end WUP.PauliTomography.Schedule

