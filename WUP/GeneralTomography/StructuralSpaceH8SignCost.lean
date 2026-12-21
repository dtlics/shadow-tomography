import WUP.GeneralTomography.StructuralSpaceH8Sign

/-! Public polynomial cost of the exact terminal RAM computation. -/
noncomputable section
namespace WUP.GeneralTomography.SpaceSign
open WUP.Foundations WUP.InfoGain WUP.FeedbackInfo
open FreshExpr (FullHistory bitPoly memCells tallyCost prodCost numCost geoCost timeCap)
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

private lemma addPow {R a b i j : ℕ} (h : 2 ≤ R) (ha : a ≤ R^i) (hb : b ≤ R^j) :
    a + b ≤ R^(max i j+1) := by
  rw [pow_succ]
  have hx := ha.trans (Nat.pow_le_pow_right (by omega : 0 < R) (le_max_left i j))
  have hy := hb.trans (Nat.pow_le_pow_right (by omega : 0 < R) (le_max_right i j))
  have hz := Nat.mul_le_mul_left (R ^ max i j) h
  omega

private lemma mulPow {R a b i j : ℕ} (ha : a ≤ R^i) (hb : b ≤ R^j) :
    a*b ≤ R^(i+j) := by rw [pow_add]; exact Nat.mul_le_mul ha hb

private lemma powBase {R a : ℕ} (ha : a ≤ R) : a ≤ R^(1:ℕ) := by simpa

private lemma finish {R a i j : ℕ} (h : 2 ≤ R) (ha : a ≤ R^i) (hij : i ≤ j) :
    a ≤ R^j := ha.trans (Nat.pow_le_pow_right (by omega) hij)

lemma bit_bound {r g s B M a R : ℕ} (hR : 2^200 ≤ R)
    (hr : r ≤ R^6) (hg : g ≤ R^6) (hs : s ≤ R^6)
    (hb : B ≤ R^6) (hm : M ≤ R) (ha : a ≤ R^6) :
    bitPoly (frame g s B M) (reportCost r g s B M a) M ≤ R^2048 := by
  have h : 2 ≤ R := by omega
  have h1 : stride M ≤ R^3 :=
    mulPow (powBase hm) (mulPow (powBase (le_trans (by decide : 2^56 ≤ 2^200) hR)) (powBase hm))
  have one := powBase (by omega : 1 ≤ R)
  have two := powBase h
  have three := powBase (by omega : 3 ≤ R)
  have h2 : timeCap g s ≤ R^13 := addPow h (mulPow hg hs) one
  have h3 : memCells g s B (stride M) ≤ R^22 := mulPow (mulPow h2 hb) h1
  have h4 : geoCost r s ≤ R^9 := mulPow (powBase (by omega : 256 ≤ R))
    (addPow h (addPow h hr hs) one)
  have h5 : tallyCost g s B (stride M) ≤ R^34 :=
    addPow h (mulPow hb (addPow h (mulPow h1 (addPow h h3 one)) three)) two
  have h6 : prodCost r g s ≤ R^24 := addPow h (mulPow h2 (addPow h h4 one)) two
  have h7 : numCost r g s B (stride M) ≤ R^52 :=
    addPow h (mulPow h2 (addPow h (addPow h (addPow h (mulPow two h4) (mulPow two h5)) h6)
      (powBase (by omega : 5 ≤ R)))) two
  have h8 : flipCost r g s B M a ≤ R^60 :=
    finish h (mulPow (powBase (by omega : 24 ≤ R))
      (addPow h (addPow h (addPow h (addPow h (addPow h hr hb) h6) h7) ha)
        (powBase (by omega : 32768 ≤ R)))) (by decide)
  have h10 : frame g s B M ≤ R^23 := addPow h h3 (powBase hm)
  have h9 : reportCost r g s B M a ≤ R^63 :=
    addPow h (mulPow two (addPow h h10 h8)) (powBase (by omega : 8 ≤ R))
  unfold bitPoly
  rw [sq]
  exact finish h (mulPow (addPow h h10 (mulPow (powBase hm) h9))
    (addPow h (addPow h (addPow h h10 one) (mulPow (powBase (by omega : 10 ≤ R)) h9))
      (mulPow (powBase (by omega : 16 ≤ R)) (mulPow h9 h9)))) (by decide)

variable {n K M q X : ℕ} {W R : ℝ}

lemma envelope (hM : 1 ≤ M) (hq : 2 ≤ q) (hX : 2 ^ 12 * M ^ 3 ≤ X)
    (hW0 : 0 ≤ W) (hWM : W ≤ M)
    (hR : (2:ℝ)^200 ≤ R) (hM' : (M:ℝ) ≤ R) (hq' : (q:ℝ) ≤ R) (hX' : (X:ℝ) ≤ R) :
    let p := mkHashedParams n K M q X W
    let a := slots n K M q X W
    let L := reportCost p.r p.g p.s p.B M a
    let m := frame p.g p.s p.B M
    (bitPoly m L M : ℝ) ≤ R^2048 := by
  intro p a L m
  let T := ⌊R⌋₊
  have hT : 2^200 ≤ T := Nat.le_floor (by exact_mod_cast hR)
  have h : 2 ≤ T := by omega
  have hm : M ≤ T := Nat.le_floor hM'
  have hu : q ≤ T := Nat.le_floor hq'
  have hv : X ≤ T := Nat.le_floor hX'
  have ht := hashedTotalShots_bounds (n:=n) (K:=K) (W:=W) hM hq hX
  have ht1 : 1 ≤ (p.g+1)*p.s*p.B := ht.1
  have ht2 : (p.g+1)*p.s*p.B ≤ 2^185*q^2*X^3 := by exact_mod_cast ht.2.2
  have ht3 : (p.g+1)*p.s*p.B ≤ T^6 := by
    refine ht2.trans ?_
    rw [sq, pow_succ X, sq]
    exact mulPow (mulPow (powBase (le_trans (by decide : 2^185 ≤ 2^200) hT))
      (mulPow (powBase hu) (powBase hu))) (mulPow (mulPow (powBase hv) (powBase hv)) (powBase hv))
  have hs : 1 ≤ p.s := by
    by_contra! hc
    rw [show p.s = 0 by omega, mul_zero, zero_mul] at ht1
    omega
  have hb : 1 ≤ p.B := by
    by_contra! hc
    rw [show p.B = 0 by omega, mul_zero] at ht1
    omega
  have hg : p.g ≤ T^2 := by
    change Nat.clog 2 (X^2) ≤ T^2
    exact le_trans ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
      (Nat.lt_two_pow_self (n:=X^2)).le) (Nat.pow_le_pow_left hv _)
  have hr : p.r ≤ T^6 := by
    change 18*2^20*q*p.g ≤ T^6
    exact finish h (mulPow (mulPow (mulPow (powBase (by omega : 18 ≤ T))
      (powBase (le_trans (by decide : 2^20 ≤ 2^200) hT))) (powBase hu)) hg) (by decide)
  have ha : a ≤ T^6 := by
    have hb' : a ≤ 2^56 * M := by
      unfold a slots
      exact_mod_cast hashedStepSlots_le (n:=n) (K:=K) hM hq hX hW0 hWM (p.g*p.s+1)
    refine hb'.trans ?_
    exact finish h (mulPow (powBase (le_trans (by decide : 2^56 ≤ 2^200) hT)) (powBase hm)) (by decide)
  have hg' : p.g ≤ T^6 := finish h hg (by decide)
  have hs' := (Nat.le_mul_of_pos_left p.s (Nat.succ_pos p.g)).trans
    ((Nat.le_mul_of_pos_right _ hb).trans ht3)
  have hb' := (Nat.le_mul_of_pos_left p.B (Nat.mul_pos (Nat.succ_pos p.g) hs)).trans ht3
  have he := bit_bound hT hr hg' hs' hb' hm ha
  have he' : (bitPoly m L M : ℝ) ≤ (T:ℝ)^2048 := by exact_mod_cast he
  exact he'.trans (pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity)) _)


theorem hashed_terminal (hM : 1 ≤ M) (hq : 2 ≤ q) (hX : 2 ^ 12 * M ^ 3 ≤ X)
    (hW0 : 0 ≤ W) (hWM : W ≤ M)
    (R' D' : Fin M → HermitianMat (Fin K → QubitVec n) ℂ)
    (hD : ∀ i, R' i ^ 2 ≤ D' i) (σ : PeelingSigns M)
    (hR : (2:ℝ)^200 ≤ R) (hM' : (M:ℝ) ≤ R) (hq' : (q:ℝ) ≤ R) (hX' : (X:ℝ) ≤ R) :
    let S := hashedFeedbackSpec (W:=W) hM hq hX R' D' hD
    let a := slots n K M q X W
    (∀ h : FullHistory S, sramMaxCoins (terminal S a σ h) = 0 ∧
      (sramWorstBitOps (terminal S a σ h) : ℝ) ≤ R^2048) ∧
    run S a σ = nextPeelingSigns σ ∘ S.hHat (hashedUStar n K M q X W) := by
  intro S a
  have hs := hashed_exact hM hq hX hW0 hWM R' D' hD σ
  have he := envelope (n:=n) (K:=K) hM hq hX hW0 hWM hR hM' hq' hX'
  exact ⟨fun h => ⟨(hs h).1, (Nat.cast_le.mpr (hs h).2.1).trans he⟩,
    funext fun h => (hs h).2.2⟩

end WUP.GeneralTomography.SpaceSign




