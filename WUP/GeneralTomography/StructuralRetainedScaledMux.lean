import WUP.GeneralTomography.StructuralRetainedRatio

noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations Matrix
variable {M P N q Q : ℕ}

/-- Integer-ratio synthesis for an inverse rotation at a fixed length. -/
lemma retainedScaledRotEntry_error (Q : ℕ) (k : Fin (Q^2)) (b : ℕ) (x y : QubitVec 2) :
    ‖decodeDyadicMat b (retainedScaledRotEntry Q (k.val+1) b) x y -
      ctrl1Mat (mat1OfQubit (retainedRot k)) x y‖ ≤ (2:ℝ)^(-(b:ℝ)) := by
  apply decodeDyadicMat_ctrl1_err (by positivity) _ x y
  intro i j
  let m := k.val+1
  have hm : m ≤ Q^2 := k.isLt
  have he := retainedInEntry_error (Q^2-m) m (by unfold m; omega) b j i
  have hr : 1 - retainedRatio (Q^2-m) m = ((k.val : ℝ)+1) / ((Q^2:ℕ):ℝ) := by
    rw [retainedRatio_compl _ _ (by unfold m; omega), retainedRatio,
      Nat.add_comm m, Nat.sub_add_cancel hm, show m = k.val+1 by rfl, Nat.cast_add, Nat.cast_one]
  rw [hr, show retainedRatio (Q^2-m) m = 1 - (((k.val : ℝ)+1) / ((Q^2:ℕ):ℝ)) by linarith] at he
  rw [retainedRot, retainedAmp, retainedTranspose_entry]
  exact he

def retainedScaledWire (M P N q Q : ℕ) (hN : 0 < N) (k : Fin (Q^2)) :
    Fin (retainedFlagWidth M P N q) :=
  retainedFlagWire M P N q (if h : k.val < N then ⟨k.val,h⟩ else ⟨0,hN⟩)

def retainedScaledList (hQ : N ≤ Q^2) : List (Fin (Q^2)) :=
  (List.finRange N).map (Fin.castLE hQ)

lemma retainedScaledWire_apply (hN : 0 < N) (hQ : N ≤ Q^2)
    (g : QubitVec (retainedFlagWork M P N q)) (flags : QubitVec N)
    (a : Fin (2^q)) (b : BankBits M P) (k : Fin N) :
    retainedFlagPack M P N q g flags a b
      (retainedScaledWire M P N q Q hN (Fin.castLE hQ k)) = flags k := by
  simp [retainedScaledWire, retainedFlagWire_eval, k.isLt]

lemma retainedScaledMux_zero (hN : 0 < N) (hQ : N ≤ Q^2)
    (g : QubitVec (retainedFlagWork M P N q)) (a : Fin (2^q)) (b : BankBits M P) :
    retainedMuxAt (retainedScaledWire M P N q Q hN) (retainedFlagPack M P N q g 0 a b)
      (retainedScaledList hQ) = pauliX1Mat := by
  apply retainedMux_zero
  intro j hj
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hj
  exact retainedScaledWire_apply hN hQ g 0 a b k

lemma retainedScaledMux_one (hN : 0 < N) (hQ : N ≤ Q^2)
    (g : QubitVec (retainedFlagWork M P N q)) (a : Fin (2^q)) (b : BankBits M P)
    (k : Fin N) :
    retainedMuxAt (retainedScaledWire M P N q Q hN)
      (retainedFlagPack M P N q g (fun j => if j = k then 1 else 0) a b)
      (retainedScaledList hQ) = retainedRot (Fin.castLE hQ k) * pauliX1Mat := by
  let f := retainedScaledWire M P N q Q hN
  let y := retainedFlagPack M P N q g (fun j => if j = k then 1 else 0) a b
  have hy (j : Fin N) : y (f (Fin.castLE hQ j)) = if j = k then 1 else 0 :=
    retainedScaledWire_apply hN hQ g (fun j => if j = k then 1 else 0) a b j
  suffices ∀ l : List (Fin N), l.Nodup → k ∈ l →
      retainedMuxAt f y (l.map (Fin.castLE hQ)) = retainedRot (Fin.castLE hQ k) * pauliX1Mat from
    this _ (List.nodup_finRange N) (List.mem_finRange k)
  intro l
  induction l with
  | nil => simp
  | cons j l ih =>
    intro hn hk
    obtain ⟨hn,hl⟩ := List.nodup_cons.mp hn
    rw [List.map_cons, retainedMuxAt, hy]
    by_cases he : j = k
    · subst j
      rw [retainedMux_zero f _ y (by
        intro r hr
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
        have hne : t ≠ k := fun h => hn (h ▸ ht)
        simp [hy,hne])]
      simp
    · rw [ih hl ((List.mem_cons.mp hk).resolve_left (Ne.symm he))]
      simp [he]

lemma retainedScaledAmp_eq (k : Fin (Q^2)) :
    (retainedAmp k : ℂ) = ((64 * (Q:ℝ))⁻¹ : ℝ) *
      (Real.sqrt (4096 * ((k.val + 1 : ℕ) : ℝ)) : ℂ) := by
  rw [retainedAmp_eq, Nat.cast_pow, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4096),
    Real.sqrt_sq (Nat.cast_nonneg Q), show Real.sqrt 4096 = 64 by
      rw [show (4096:ℝ) = 64^2 by norm_num, Real.sqrt_sq (by norm_num)]]

end WUP.GeneralTomography

