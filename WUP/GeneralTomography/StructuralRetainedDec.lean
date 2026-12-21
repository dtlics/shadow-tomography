import WUP.GeneralTomography.StructuralRetainedMux

noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations Matrix
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {M P N q : ℕ}

def retainedFlagWire (M P N q : ℕ) (k : Fin N) : Fin (retainedFlagWidth M P N q) :=
  Fin.natAdd (retainedFlagWork M P N q) (Fin.castAdd (q + (M + P)) k)

lemma retainedFlagWire_eval (g : QubitVec (retainedFlagWork M P N q)) (f : QubitVec N)
    (a : Fin (2^q)) (b : BankBits M P) (k : Fin N) :
    retainedFlagPack M P N q g f a b (retainedFlagWire M P N q k) = f k := by
  rw [retainedFlagPack, retainedFlagWire, retained_split_right, retained_split_left]

def retainedLabel (M P q : ℕ) : (Fin (2^q) × BankBits M P) ≃ QubitVec (q + (M + P)) :=
  (Equiv.prodCongr (qubitVecEquivFin q).symm (retainedBankEquiv M P)).trans
    (splitAddEquiv q (M+P))

lemma retainedAmp_eq (k : Fin N) :
    (retainedAmp k : ℂ) = ((Real.sqrt (4096 * (N : ℝ)))⁻¹ : ℝ) *
      (Real.sqrt (4096 * ((k.val + 1 : ℕ) : ℝ)) : ℂ) := by
  unfold retainedAmp
  norm_cast
  push_cast
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num)]
  have hs : Real.sqrt 4096 ≠ 0 := by positivity
  have hn : (0:ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt k.isLt
  field_simp

abbrev retainedDecMat (P N : ℕ) (hq : M ≤ 2 ^ q) :=
  retainedIndexed q (retainedBankEquiv M P) hq
    (fun i => ((Real.sqrt (4096 * (N : ℝ)))⁻¹ : ℝ) • compAnnih M P N 4096 i)

lemma retainedDec_entry (hq : M ≤ 2^q) (a a' : Fin (2^q)) (b b' : BankBits M P) :
    retainedDecMat P N hq (retainedLabel M P q (a',b')) (retainedLabel M P q (a,b)) =
      match retainedDecr M P N q a b with
      | some (c,m) => if a' = a ∧ b' = c then
          (((Real.sqrt (4096 * (N : ℝ)))⁻¹ : ℝ) : ℂ) * (Real.sqrt (4096 * (m : ℝ)) : ℂ)
          else 0
      | none => 0 := by
  simp only [retainedDecMat, retainedIndexed, reindexMat, retainedLabel, Equiv.trans_apply,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply,
    paddedIndexedBlockDiag, retainedDecr]
  by_cases h : a' = a
  · subst a'
    by_cases ha : a.val < M
    · simp only [ha, ↓reduceDIte, ↓reduceIte, Matrix.smul_apply, Complex.real_smul,
        compAnnih, Matrix.of_apply]
      cases runDecrement M P N b ⟨a.val,ha⟩ with
      | none => simp
      | some v => obtain ⟨c,m⟩ := v; by_cases hc : b' = c <;> simp [hc]
    · simp [ha]
  · simp only [h, ↓reduceIte]
    split <;> simp


lemma retainedFlagPack_zero_inj (a a' : Fin (2^q)) (b b' : BankBits M P) :
    retainedFlagPack M P N q 0 0 a b = retainedFlagPack M P N q 0 0 a' b' ↔
      a = a' ∧ b = b' := by
  simp [retainedFlagPack]

private lemma retainedDec_congr {a d G : ℕ} {δ : ℝ} {A B : Matrix (QubitVec d) (QubitVec d) ℂ}
    (h : RetainedBE a G δ A) (he : A = B) : RetainedBE a G δ B := he ▸ h

/-- Exact indexed lowering block, including the invalid and overflow sectors. -/
theorem retainedCounterDec (fsk : FiniteSynthSpec) (p : ℕ) (hp : 1 ≤ p)
    (hq : M ≤ 2 ^ q) (flag : RetainedFlag M P N q) :
    RetainedBE (retainedDecAnc M P N q) (retainedDecCost fsk p M P N q)
      (retainedDecErr p M P N q) (retainedDecMat P N hq) := by
  obtain ⟨w₁,w₂,π,σ,h₁,h₂,he₁,he₂,hflag⟩ := flag
  have hp₁ := retainedWord_ctrl fsk p hp w₁ h₁
  have hp₂ := retainedWord_ctrl fsk p hp w₂ h₂
  rw [he₁] at hp₁
  rw [he₂] at hp₂
  let d := retainedFlagWidth M P N q
  let f := retainedFlagWire M P N q
  have hr := retainedMux_ctrl fsk p hp f (List.finRange N)
  rw [List.length_finRange] at hr
  have hu := (hp₂.lift (retainedTail d)).mul (hr.mul (hp₁.lift (retainedTail d)))
  have hz := (((RetainedBE.of_ctrl hu).drop (b := 1) (d := d)).drop
    (b := retainedFlagWork M P N q) (d := N + (q + (M + P)))).drop
    (b := N) (d := q + (M + P))
  rw [show 0+1+retainedFlagWork M P N q+N = retainedDecAnc M P N q by
    unfold retainedDecAnc; omega] at hz
  apply retainedDec_congr hz
  ext x y
  obtain ⟨⟨a',b'⟩,rfl⟩ := (retainedLabel M P q).surjective x
  obtain ⟨⟨a,b⟩,rfl⟩ := (retainedLabel M P q).surjective y
  change (liftSubsetMat (retainedTail d) (permMat σ) *
    (retainedMux f (List.finRange N) * liftSubsetMat (retainedTail d) (permMat π)))
    (retainedCons d (0,retainedFlagPack M P N q 0 0 a' b'))
    (retainedCons d (0,retainedFlagPack M P N q 0 0 a b)) = _
  rw [retainedMux_first, retainedDec_entry]
  obtain ⟨g,flags,hπ,hcase⟩ := hflag a b
  rw [hπ]
  rcases hcase with ⟨hn,rfl⟩ | ⟨c,k,hs,rfl,hσ⟩
  · rw [hn, retainedMux_zero f _ _ (fun j _ => retainedFlagWire_eval g 0 a b j)]
    simp [pauliX1Mat]
  · rw [hs, hσ, retainedMux_one f _ _ k
      (fun j => retainedFlagWire_eval g (fun r => if r = k then 1 else 0) a b j) (List.nodup_finRange N) (List.mem_finRange k)]
    simp only [retainedRot_amp, retainedAmp_eq]
    have hi := retainedFlagPack_zero_inj (N := N) a' a b' c
    by_cases he : a' = a ∧ b' = c
    · rw [ite_eq_left (hi.mpr he), ite_eq_left he]
    · rw [ite_eq_right (mt hi.mp he), ite_eq_right he]

end WUP.GeneralTomography





