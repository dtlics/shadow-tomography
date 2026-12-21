import WUP.GeneralTomography.StructuralFiniteRetainedSizes

namespace WUP.GeneralTomography
open WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-- Compute the ceiling of a nonnegative integral affine combination of a square root. -/
def h3CeilRoot (x : ℕ) := if x = 0 then 0 else Nat.sqrt (x-1) + 1

def h3Radical (a b x : ℕ) := a + h3CeilRoot (b^2*x)

def h3PublicDen (M J j : ℕ) :=
  40*M^2*J*peelingStages M 1 (J-1-j)

def h3PublicComp (M T H : ℕ) :=
  2 * (32 * 4096 * 32768 ^ 2 * M +
    Nat.clog 2 (max 2 (h3Radical (24*T*H) (24*T*2*32768*H) (4096*M))) + 16)

def h3PublicBits (M T N H : ℕ) :=
  let a := T + 3*T^2*(1+N)*H + 42*T^2*32768*(2*M*32768^2+2)*H
  let b := 42*T^2*32768*2*M*4*32768*H
  8*T + max 1 (Nat.clog 2 (h3Radical a b (4096*N)))

structure H3Schedule where
  steps : ℕ
  avg : ℕ
  blocks : ℕ
  counter : ℕ
  compression : ℕ
  gridBits : ℕ
  taylor : ℕ
  segments : ℕ
  precision : ℕ
  deriving DecidableEq

def h3Schedule (M J R j : ℕ) : H3Schedule :=
  let l := J-1-j
  let T := 10 + 3*peelingAExp M l
  let N := 64*4096*32768^2 + 16*T
  let H := h3PublicDen M J j
  let L := Nat.clog 2 (max 2 (M * peelingX M l * H))
  ⟨T, 20*128*T, 1+65536*T, N, h3PublicComp M T H, h3PublicBits M T N H,
    1024*L, 2^60*M*L, 2^40 * Nat.clog 2 R⟩

def H3PublicSchedule (M J R j T h_avg B_blk N_cnt P_comp p_bits m r p : ℕ) : Prop :=
  let s := h3Schedule M J R j
  T = s.steps ∧ h_avg = s.avg ∧ B_blk = s.blocks ∧ N_cnt = s.counter ∧
  P_comp = s.compression ∧ p_bits = s.gridBits ∧ m = s.taylor ∧ r = s.segments ∧ p = s.precision

private lemma h3CeilRoot_eq (x : ℕ) : ⌈Real.sqrt (x:ℝ)⌉₊ = h3CeilRoot x := by
  by_cases hx : x = 0
  · simp [hx,h3CeilRoot]
  have h (z : ℕ) : ⌈Real.sqrt (x:ℝ)⌉₊ ≤ z ↔ h3CeilRoot x ≤ z := by
    rw [Nat.ceil_le, Real.sqrt_le_iff, and_iff_right (Nat.cast_nonneg _)]
    have hs : (x : ℝ) ≤ (z:ℝ)^2 ↔ x ≤ z*z := by rw [sq]; norm_cast
    rw [hs, h3CeilRoot, ite_eq_right hx]
    have hl : z ≤ Nat.sqrt (x-1) ↔ z*z ≤ x-1 := Nat.le_sqrt
    omega
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

private lemma h3Radical_eq (a b x : ℕ) :
    ⌈(a:ℝ) + b * Real.sqrt (x:ℝ)⌉₊ = h3Radical a b x := by
  unfold h3Radical
  rw [← h3CeilRoot_eq, Nat.cast_mul, Nat.cast_pow, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)]
  let y := (b:ℝ) * Real.sqrt (x:ℝ)
  change ⌈(a:ℝ) + y⌉₊ = a + ⌈y⌉₊
  have hy : 0 ≤ y := by unfold y; positivity
  refine le_antisymm (Nat.ceil_le.mpr ?_) ?_
  · rw [Nat.cast_add]; exact add_le_add_right (Nat.le_ceil _) _
  · have h := Nat.ceil_lt_add_one hy
    have hh := Nat.le_ceil ((a:ℝ) + y)
    have hn : a + ⌈y⌉₊ < ⌈(a:ℝ) + y⌉₊ + 1 := by
      rw [← Nat.cast_lt (α := ℝ), Nat.cast_add, Nat.cast_add, Nat.cast_one]
      linarith
    omega

private lemma h3PublicLog {x : ℝ} (hx : 2 ≤ x) :
    ⌈paperLog x⌉₊ = Nat.clog 2 ⌈x⌉₊ := by
  rw [paperLog_eq_logb hx]
  have h (z : ℕ) : ⌈Real.logb 2 x⌉₊ ≤ z ↔ Nat.clog 2 ⌈x⌉₊ ≤ z := by
    rw [Nat.ceil_le, Real.logb_le_iff_le_rpow one_lt_two (by linarith), Real.rpow_natCast,
      Nat.clog_le_iff_le_pow one_lt_two, Nat.ceil_le, Nat.cast_pow, Nat.cast_ofNat]
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

private lemma h3PublicComp_eq (M T H : ℕ) {ξ : ℝ} (hξ : ξ⁻¹ = H) :
    sharpCompCutoff M T ξ = h3PublicComp M T H := by
  unfold sharpCompCutoff sharpCompCutoffHalf h3PublicComp
  rw [div_eq_mul_inv, hξ, ← h3Radical_eq]
  have he : 24 * (T:ℝ) * (1 + 2 * 32768 * Real.sqrt (4096 * (M:ℝ))) * H =
      ((24*T*H:ℕ):ℝ) + ((24*T*2*32768*H:ℕ):ℝ) * Real.sqrt ((4096*M:ℕ):ℝ) := by
    push_cast; ring
  rw [he]

private lemma h3PublicBits_eq (M T N H : ℕ) {ξ b : ℝ} (hξ : ξ⁻¹ = H) (hb : b = 32768) :
    let α_max : ℝ := 2 * (M : ℝ) * (4 * b * Real.sqrt ((4096 : ℝ) * (N : ℝ)) + b ^ 2) + 2
    let K_p : ℝ := (T : ℝ) + 3 * (T : ℝ) ^ 2 * ((1 + N : ℕ) : ℝ) / ξ +
      42 * (T : ℝ) ^ 2 * b * α_max / ξ
    8*T + max 1 (Nat.clog 2 (Nat.ceil K_p)) = h3PublicBits M T N H := by
  dsimp only [h3PublicBits]
  rw [← h3Radical_eq]
  congr 4
  simp only [hb, div_eq_mul_inv, hξ]
  push_cast
  ring

theorem h3PublicSchedule_spec {n M S : ℕ} {ε : ℝ} (hM : 1 ≤ M) (j : Fin (peelingLevels ε)) :
  let l := peelingLevels ε - 1 - j.val
  let X := peelingX M l
  let ξ_stage := stageTVBudget M 1 ε j / 2
  let η : ℝ := 1 / (64 * ((2 : ℕ) : ℝ))
  let T := keepSteps (X : ℝ)
  let h_avg := Nat.ceil (20 * (T : ℝ) / η)
  let B_blk := Nat.ceil (1 + 65536 * (T : ℝ))
  let b_star := min (4 * Real.sqrt 4096 / η) (2 * Real.sqrt 4096 * (M : ℝ) * (X : ℝ))
  let N_cnt := keepCounterCutoff T b_star
  let P_comp := sharpCompCutoff M T ξ_stage
  let α_max : ℝ := 2 * (M : ℝ) * (4 * b_star * Real.sqrt ((4096 : ℝ) * (N_cnt : ℝ)) + b_star ^ 2) + 2
  let K_p : ℝ := (T : ℝ) + 3 * (T : ℝ) ^ 2 * ((1 + N_cnt : ℕ) : ℝ) / ξ_stage +
    42 * (T : ℝ) ^ 2 * b_star * α_max / ξ_stage
  let p_extra : ℕ := max 1 (Nat.clog 2 (Nat.ceil K_p))
  let p_bits : ℕ := 8 * T + p_extra
  let Lξ : ℝ := paperLog (max 2 ((M : ℝ) * (X : ℝ) / ξ_stage))
  H3PublicSchedule M (peelingLevels ε) (h3Size M n S ε) j.val T h_avg B_blk N_cnt P_comp p_bits
    (h3Taylor Lξ) (h3Seg M Lξ) (h3Prec (h3GateLog n M S ε)) := by
  intro l X ξ η T h B b N P α K pe bits L
  let H := h3PublicDen M (peelingLevels ε) j.val
  have hξ : ξ⁻¹ = H := by
    dsimp only [ξ, stageTVBudget, H, h3PublicDen]
    rw [div_eq_mul_inv, mul_inv, inv_inv, one_div, inv_inv]
    push_cast
    ring
  have hX : 256 ≤ X := (peelingX_ge_bounds M l).2.1
  have hb : b = 32768 := by
    have hprod : 256 ≤ (M:ℝ) * X := by exact_mod_cast hX.trans (Nat.le_mul_of_pos_left X hM)
    have hs : Real.sqrt 4096 = 64 := by
      rw [show (4096:ℝ) = 64^2 by norm_num, Real.sqrt_sq (by norm_num)]
    dsimp only [b, η]
    rw [hs, min_eq_left (by push_cast; linarith)]
    norm_num
  have hT : T = 10 + 3 * peelingAExp M l := by
    dsimp only [T,keepSteps,X,peelingX]
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
    rw [show 3 * (peelingAExp M l:ℝ) = ((3*peelingAExp M l:ℕ):ℝ) by push_cast; rfl,
      Nat.ceil_natCast]
  have hN : N = 64*4096*32768^2+16*T := by
    dsimp only [N,keepCounterCutoff]
    rw [hb, show (64:ℝ)*4096*32768^2 = ((64*4096*32768^2:ℕ):ℝ) by norm_num,
      Nat.ceil_natCast]
  have hL : ⌈L⌉₊ = Nat.clog 2 (max 2 (M * X * H)) := by
    dsimp only [L]
    rw [h3PublicLog (le_max_left _ _), div_eq_mul_inv, hξ,
      show max 2 ((M:ℝ)*X*H) = ((max 2 (M*X*H):ℕ):ℝ) by push_cast; rfl, Nat.ceil_natCast]
  dsimp only [H3PublicSchedule,h3Schedule]
  refine ⟨hT, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hT]
    dsimp only [h,η]
    rw [show 20 * (T:ℝ) / (1 / (64 * ((2:ℕ):ℝ))) = ((20*128*T:ℕ):ℝ) by push_cast; ring,
      Nat.ceil_natCast]
  · rw [← hT]
    dsimp only [B]
    rw [show 1 + 65536*(T:ℝ) = ((1+65536*T:ℕ):ℝ) by push_cast; rfl, Nat.ceil_natCast]
  · rw [← hT]; exact hN
  · rw [← hT]; exact h3PublicComp_eq M T H hξ
  · rw [← hT, ← hN]; exact h3PublicBits_eq M T N H hξ hb
  · unfold h3Taylor; rw [hL]
  · unfold h3Seg; rw [hL]
  · unfold h3Prec h3GateLog h3Size
    rw [h3PublicLog (le_max_left _ _)]

end WUP.GeneralTomography
