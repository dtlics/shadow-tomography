import WUP.GeneralTomography.StructuralFiniteFreshWork

/-! # Uniform synthesis work for fresh single-probe shots
The time denominator enters the Taylor preparation through its bit length. -/
noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations WUP.FeedbackInfo SynthesisWork
set_option maxHeartbeats 1400000

def FreshWorkOK (M q X P : ℕ) (L : ℝ) (W : ℕ) : Prop :=
  ∀ (p B qbit r m j : ℕ), 1 ≤ p → p ≤ 32*P → B ≤ 4*P →
    B+1 ≤ 2^qbit → 2^qbit ≤ 12*P → 1 ≤ r → (r:ℝ) ≤ 9*M*L → m ≤ 18*P →
    let e := freshStepExp (X:ℝ) (1/(64*(q:ℝ))) 1 true j
    let num : ℕ := 2^(Nat.clog 2 M) * bitWeightTotal (P+1) B
    let den : ℕ := 2^(e+1+(P+1))
    |((num:ℝ)/den)/r| ≤ 1/2 → finiteFreshWork p qbit (P+1) B m num den r ≤ W

private lemma stepExp_level_le {M k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ)/ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (j : Fin (peelingLevels ε)) (k : ℕ) :
    let q : ℕ := 2^k_q
    let l := peelingLevels ε - 1 - j.val
    let X := peelingX M l
    (freshStepExp (X:ℝ) (1/(64*(q:ℝ))) 1 true k : ℝ) ≤ 1024 * paperLog ((M:ℝ)/ε) := by
  intro q l X
  let L := paperLog ((M:ℝ)/ε)
  have hL : 1 ≤ L := paperLog_ge_one _
  have hq : 2 ≤ q := Nat.le_self_pow (by omega) 2
  let fp := freshParams (X : ℝ) (1 / (64 * (q : ℝ))) 1 true
  have ha : (peelingAExp M l : ℝ) ≤ 18 * L :=
    peelingAExp_le_18_paperLog_Meps hM hε0 hε1 hMeps2 j
  have hX : paperLog (X : ℝ) ≤ 18 * L := (peelingAExp_paperLog_bounds hM l).2.2.2.trans_le ha
  have hX2 : 2 ≤ X := le_trans (by norm_num : 2 ≤ 256) (peelingX_ge_bounds M l).2.1
  have hqX : q ≤ X := hkq_le.trans (max_le hX2 (peelingX_ge_bounds M l).2.2)
  have hqr : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hXr : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2
  have hlog : paperLog (max 2 ((q : ℝ) * X)) ≤ 36 * L := by
    rw [max_eq_right (hqr.trans (le_mul_of_one_le_right (by positivity) (by linarith : (1 : ℝ) ≤ X)))]
    have hqL : paperLog (q : ℝ) ≤ paperLog (X : ℝ) :=
      WUP.Foundations.paperLog_mono (by positivity) (by exact_mod_cast hqX)
    exact (paperLog_mul_le_add (by linarith : (1 : ℝ) ≤ q) (by linarith : (1 : ℝ) ≤ X)).trans (by linarith)
  obtain ⟨_, _, _, _, _, _, hg, _, _, _, haStar⟩ := freshParams_peeling_bounds hq hX2
  have he : freshStepExp (X:ℝ) (1/(64*(q:ℝ))) 1 true k ≤ fp.aStar + fp.g := by
    unfold freshStepExp
    change (if k = 0 then fp.aStar + fp.g else fp.aStar + (fp.g - 1 - (k-1)/fp.s)) ≤ _
    split
    · exact le_rfl
    · exact Nat.add_le_add_left ((Nat.sub_le _ _).trans (Nat.sub_le _ _)) _
  refine (Nat.cast_le.mpr he).trans ?_
  rw [Nat.cast_add]
  linarith only [haStar, hX, hg, hL, hlog]

theorem freshWorkOK_levels :
    ∃ D : ℕ, ∀ {M k_q : ℕ} {ε : ℝ}, 1 ≤ M → 0 < ε → ε ≤ 1 → 2 ≤ (M:ℝ)/ε →
      1 ≤ k_q → 2 ^ k_q ≤ max 2 M →
      ∃ W : ℕ, (W:ℝ) ≤ ((M:ℝ)/ε)^D ∧
        ∀ (j : Fin (peelingLevels ε)) (P:ℕ) (L:ℝ),
          let q : ℕ := 2^k_q
          let X := peelingX M (peelingLevels ε - 1 - j.val)
          let L_tot := paperLog (max 2 ((M:ℝ)*X*q/stageTVBudget M k_q ε j))
          1 ≤ P → (P:ℝ) ≤ 2048*L_tot → 1 ≤ L → L ≤ 2^140*L_tot → FreshWorkOK M q X P L W := by
  obtain ⟨D,hD⟩ := finiteFreshWork_le 1
  refine ⟨160 * D, ?_⟩
  intro M k_q ε hM hε0 hε1 hMeps2 hkq hkq_le
  let x := (M:ℝ)/ε
  have hx : 2 ≤ x := hMeps2
  have hx0 : 0 < x := by linarith
  have hlog := paperLog_le_self_of_ge_one (one_le_two.trans hx)
  let R := x^160
  have hbig : (2:ℝ)^150*x^2 ≤ R := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hx 150) (sq_nonneg _)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ (one_le_two.trans hx) (by decide)
  have hx2 : x ≤ x^2 := by nlinarith
  have hR : 1024 ≤ R := by linarith
  refine ⟨⌊R^D⌋₊, ?_, ?_⟩
  · rw [pow_mul]
    exact Nat.floor_le (by positivity)
  intro j P L q X L_tot _ hP _ hL p B qbit r m k hp hp' _ hB hq hr hr' hm e num den hle
  have ht : L_tot ≤ 50 * x := (stageLogArg_le_paperLog_Meps hM hε0 hε1 hMeps2 hkq hkq_le j).trans
    (mul_le_mul_of_nonneg_left hlog (by norm_num))
  have he : (e:ℝ) ≤ 1024 * x := (stepExp_level_le hM hε0 hε1 hMeps2 hkq hkq_le j k).trans
    (mul_le_mul_of_nonneg_left hlog (by norm_num))
  have hM' : (M:ℝ) ≤ x := le_div_self (by positivity) hε0 hε1
  have hL' := hL.trans (mul_le_mul_of_nonneg_left ht (by positivity))
  apply Nat.le_floor
  refine hD R hR hp ?_ ?_ ?_ hB ?_ ?_ ?_ (Nat.two_pow_pos _) hr hle
  · have h := (Nat.cast_le (α:=ℝ)).mpr hp'
    rw [pow_one]
    push_cast at h ⊢
    linarith
  · have h := (Nat.cast_le (α:=ℝ)).mpr hq
    rw [pow_one]
    push_cast at h ⊢
    linarith
  · rw [pow_one]
    push_cast
    linarith
  · have h := (Nat.cast_le (α:=ℝ)).mpr hm
    rw [pow_one]
    push_cast at h ⊢
    linarith
  · rw [pow_one]
    refine hr'.trans ?_
    calc
      _ ≤ 9*x*(2^140*(50*x)) := by gcongr
      _ ≤ R := by linarith [sq_nonneg x]
  · have h : Nat.clog 2 den ≤ e+1+(P+1) := Nat.clog_le_of_le_pow le_rfl
    have h' := (Nat.cast_le (α:=ℝ)).mpr h
    push_cast at h'
    rw [pow_one]
    linarith

end WUP.GeneralTomography
