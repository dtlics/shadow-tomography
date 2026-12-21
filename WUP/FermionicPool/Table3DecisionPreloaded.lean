import WUP.FermionicPool.Table3DecisionController
import WUP.FermionicPool.Table3Rows12

/-! # Shortlisting on the normalized signed decoder's integer output

The signed output cells determine both the reported real list and the
shortlist input. No comparison of real scores is used by the RAM program.
-/
namespace WUP.FermionicPool
open WUP.Foundations
noncomputable section

variable {n : ℕ} {isOcc : Fin n → Bool}

def preloadedScale (H : FermionicObjective n) (ε : ℝ) :=
  H.lambdaH / (4 * (2:ℝ)^normBits (H.lambdaH/ε))

def preloadedWidth (H : FermionicObjective n) (ε : ℝ) (isOcc : Fin n → Bool) :=
  normWidth (Fintype.card (ExcitationCandidate n isOcc)) (H.lambdaH/ε)

theorem IsPreloadedArgmax.stableShortlist
    {H : FermionicObjective n} {ε : ℝ} {b : ℕ}
    {g : Rows12Words n → Rows12Answer isOcc}
    (hg : IsPreloadedArgmax H ε b g) (hl : 0 < H.lambdaH)
    (S : Finset (ExcitationCandidate n isOcc)) {r : ℝ} (hr : 0 ≤ r)
    (hcut : decisionCut r (preloadedScale H ε) ≤ 2^preloadedWidth H ε isOcc) :
    let C := Fintype.card (ExcitationCandidate n isOcc)
    let W := preloadedWidth H ε isOcc
    let K := S.toList.length
    let U := decisionWidth K W
    ∃ (e : Fin C ≃ ExcitationCandidate n isOcc)
      (f : Fin (42*C) → Option (PreloadWord n)) (p : SRamProg 15 (42*C) W)
      (q : SRamProg 11 (3*K) U),
      IsPackedWordList f ∧ sramMaxCoins p = 0 ∧ sramMaxCoins q = 0 ∧
      sramWorstBitOps p + sramWorstBitOps q ≤ b + decisionWork K U ∧
      ∀ w : Rows12Words n,
        let st := sramFinalState p (fun _ => false) (signedRecordInit W f (normInput H ε w))
        let z := fun c => signedArgmaxOut st (e.symm c)
        let t := sramFinalState q (fun _ => false) (decisionState U S z)
        (∀ c, (g w).1 c = preloadedScale H ε * (z c : ℝ)) ∧
        decisionActive S t = S.filter (fun c => r < |(g w).1 c|) ∧
        ∀ k, decisionTop S k t = keepTopK S (fun c => |(g w).1 c|) k := by
  intro C W K U
  obtain ⟨e,f,p,hf,hp,_,_,_,_,_,hb,hout⟩ := hg
  have hs : 0 < preloadedScale H ε := by unfold preloadedScale; positivity
  obtain ⟨hm,hw,hfit⟩ := decisionWidth_spec K W
  have hcut' : decisionCut r (preloadedScale H ε) < 2^U := by
    refine lt_of_le_of_lt hcut (lt_of_le_of_lt ?_ hfit)
    exact Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨q,hq,hcost,hqout⟩ := decisionController S hm hw hcut'
  refine ⟨e,f,p,q,hf,hp,hq,Nat.add_le_add ?_ hcost,?_⟩
  · exact (realizedDetRAM_spec n 1 p hp).2.2.2.2.2.1.ge.trans hb
  intro w st z t
  obtain ⟨hidx,heg⟩ := (hout w).2
  have he (c) : (g w).1 c = preloadedScale H ε * (z c : ℝ) := by
    rw [heg]
    change H.lambdaH * ((z c : ℝ) / (4 * (2:ℝ)^normBits (H.lambdaH/ε))) = _
    unfold preloadedScale
    ring
  have hz (c) (_ : c ∈ S) : 32*(z c).natAbs < 2^U := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) hfit
    unfold z signedArgmaxOut sramSignedVal
    split <;> simp only [Int.natAbs_neg, Int.natAbs_natCast] <;> exact (Fin.isLt _).le
  refine ⟨he, (hqout z hz (fun _ => false) _ (decisionState_spec U S z)).exact hr hs _ ?_⟩
  intro c _
  rw [he, abs_mul, abs_of_pos hs, ← Int.cast_abs, Int.abs_eq_natAbs]
  simp


/-- The same packed signed list decoder works for both measurement families. -/
theorem table3_rows12_preloaded (hn : 2 ≤ n) {isOcc : Fin n → Bool}
    (hne : (Finset.univ : Finset (ExcitationCandidate n isOcc)).Nonempty)
    (H : FermionicObjective n) (hl : 0 < H.lambdaH)
    {ε δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε) (hd : 0 < δ) (hd' : δ < 1) :
    let L := H.lambdaH / ε
    let s := min (n : ℝ) L
    ∃ (b : ℕ) (g : Rows12Words n → Rows12Answer isOcc),
      (b : ℝ) ≤ 7 * normalizedArgmaxWork n L ∧ IsPreloadedArgmax H ε b g ∧
      Rows12Decoded pureShotLibrary 1 H ε δ
        ((1024 * 10 ^ 9) * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((2+s) / δ)) b g ∧
      Rows12Decoded pureShotLibrary 2 H ε δ
        ((1024 * (3 * 10 ^ 8)) * s ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ)) b g := by
  obtain ⟨b,g,hb,hg,hacc⟩ := normalizedArgmax_exists hn hne H hl hε hL
  obtain ⟨b',hb',hg'⟩ := hg.preload_poly hL hb
  exact ⟨b',g,hb',hg',
    row1DecodedWith pureShotLibrary hn H hl hε hL hd hd' b' g hacc,
    row2DecodedWith pureShotLibrary hn H hl hε hL hd hd' b' g hacc⟩

end
end WUP.FermionicPool
