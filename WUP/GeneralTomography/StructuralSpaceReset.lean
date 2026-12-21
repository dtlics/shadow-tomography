import WUP.GeneralTomography.StructuralSpaceH8Core
import WUP.Foundations.StructuralResetCoins
import WUP.GeneralTomography.StructuralSpaceCoins

/-! Sequential Clifford+T realisation of compressed slot measurements. -/
noncomputable section
namespace WUP.GeneralTomography
open BigOperators Matrix WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding
open scoped Classical
set_option maxHeartbeats 1600000

private def histBlock {E D : Type} [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D]
    {L : ℕ} (S : Fin L → Matrix (E × D) D ℂ) (h : Fin L → E) : Matrix D D ℂ :=
  Matrix.of fun x y => seqIso L S (h, x) y

private lemma resetHist {Y E : Type} [Fintype Y] [Fintype E] [DecidableEq E] [Zero E]
    {d a w G Q B C : ℕ}
    (pack : QubitVec d × E ≃ QubitVec w) (eA : E ≃ QubitVec a)
    (hz : eA 0 = 0) (hi : ResetLayout (Equiv.refl _) eA pack) (hw : w ≤ Q)
    (L : ℕ) (S : Fin L → Matrix (E × QubitVec d) (QubitVec d) ℂ)
    (word : Fin L → List (CliffordTGate w)) (hg : ∀ t, (word t).length ≤ G)
    (hs : ∀ t o x y, S t (o,x) y = resetKraus pack pack (word t) o x y)
    (P : (Fin L → E) → Y → Matrix (QubitVec d) (QubitVec d) ℂ)
    (hp : ∀ h, ResetEffects (Equiv.refl _) (P h) B Q C) :
    ResetEffects (Equiv.refl _) (fun y =>
      ∑ h, (histBlock S h)ᴴ * P h y * histBlock S h) (L * G + B) Q (L * a + C) := by
  induction L generalizing B C with
  | zero =>
    have he : ∀ h, histBlock S h = 1 := by
      intro h
      ext x y
      simp [histBlock, seqIso, Matrix.one_apply]
    simp only [Fintype.sum_unique, he, conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
      Nat.zero_mul, Nat.zero_add]
    exact hp _

  | succ L ih =>
    let T := fun t : Fin L => S t.castSucc
    let K := resetKraus pack pack (word (Fin.last L))
    let R := fun (h : Fin L → E) (y : Y) =>
      ∑ o, (K o)ᴴ * P (Fin.snoc h o) y * K o
    have hr : ∀ h, ResetEffects (Equiv.refl _) (R h) (G + B) Q (a + C) := by
      intro h
      exact (ResetEffects.pullback pack pack eA eA hz hi hi (word (Fin.last L))
        (fun o => P (Fin.snoc h o)) (fun o => hp _) (fun _ => rfl)).mono
          (Nat.add_le_add_right (hg _) _) (max_le hw le_rfl) le_rfl
    have hrec := ih T (fun t => word t.castSucc) (fun t => hg _) (fun t => hs _) R hr
    let eHist : (Fin L → E) × E ≃ (Fin (L + 1) → E) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun h => (Fin.init h, h (Fin.last L))
        left_inv := fun ⟨p, e⟩ => by ext <;> simp [Fin.init, Fin.snoc]
        right_inv := fun h => by
          funext i; refine Fin.lastCases ?_ ?_ i <;> simp [Fin.snoc, Fin.init] }
    have hsnoc : ∀ h o, histBlock S (eHist (h,o)) = K o * histBlock T h := by
      intro h o
      ext x y
      simp only [histBlock, seqIso, Matrix.of_apply, eHist, Equiv.coe_fn_mk,
        Fin.snoc_last, Fin.init_snoc, Matrix.mul_apply, hs, T, K]
    rw [Nat.succ_mul, Nat.succ_mul, Nat.add_assoc, Nat.add_assoc (L * a)]
    convert hrec using 1
    funext y
    rw [← Equiv.sum_comp eHist, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [R, Matrix.mul_sum, Matrix.sum_mul, hsnoc, conjTranspose_mul, Matrix.mul_assoc]
    rfl

private lemma resetBinMat {W P D : Type} [Fintype W] [DecidableEq W]
    [Fintype P] [DecidableEq P] [Fintype D] [DecidableEq D] {L : ℕ}
    (S : Fin L → Matrix ((W × P) × D) D ℂ) (hS : ∀ t, (S t)ᴴ * S t = 1)
    (o : Fin L → P) :
    ((isoPullbackPOVM (seqIso L S) (seqIso_isometry L S hS)
      (projBinHistPOVM (W := W) (P := P) (d := D) L)).mats o).mat =
    ∑ h, (histBlock S h)ᴴ * (if (fun t => (h t).2) = o then 1 else 0) * histBlock S h := by
  change (seqIso L S)ᴴ * Matrix.diagonal (fun p : (Fin L → W × P) × D =>
    if (fun t => (p.1 t).2) = o then (1 : ℂ) else 0) * seqIso L S = _
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases ho : (fun t => (h t).2) = o <;>
    simp [ho, histBlock, Matrix.mul_apply, Matrix.diagonal_apply]

private def slotPack (q k d : ℕ) :=
  (Equiv.prodComm _ _).trans (slotLayoutEquiv q k d)

private lemma slotPack_layout (q k d : ℕ) :
    ResetLayout (Equiv.refl _) (splitAddEquiv q (4*k)) (slotPack q k d) := by
  let σ : Fin d ⊕ Fin (q + 4*k) ≃ Fin (q + (4*k + d)) :=
    (Equiv.sumComm _ _).trans (finSumFinEquiv.trans (finCongr (Nat.add_assoc _ _ _)))
  refine ⟨σ, ?_, ?_⟩
  · intro x z i
    have h : (σ (.inl i)).val = q + 4*k + i.val := rfl
    simp only [slotPack, slotLayoutEquiv, Equiv.trans_apply, Equiv.prodComm_apply,
      Equiv.prodAssoc_apply, Equiv.prodCongr_apply, Equiv.refl_apply, splitAddEquiv,
      Equiv.coe_fn_mk]
    rw [dite_eq_right (by omega)]
    change (if hh : (σ (.inl i)).val - q < 4*k then z.2 ⟨_, hh⟩
      else x ⟨(σ (.inl i)).val - q - 4*k, _⟩) = x i
    rw [dite_eq_right (by omega)]
    congr 1
    apply Fin.ext
    simp
    omega
  · intro x z i
    have h : (σ (.inr i)).val = i.val := rfl
    simp only [slotPack, slotLayoutEquiv, Equiv.trans_apply, Equiv.prodComm_apply,
      Equiv.prodAssoc_apply, Equiv.prodCongr_apply, splitAddEquiv,
      Equiv.coe_fn_mk]
    by_cases hi : i.val < q
    · rw [dite_eq_left (by omega), dite_eq_left hi]; rfl
    · rw [dite_eq_right (by omega), dite_eq_right hi]
      change (if hh : (σ (.inr i)).val - q < 4*k then z.2 ⟨_, hh⟩
        else x ⟨(σ (.inr i)).val - q - 4*k, _⟩) = _
      rw [dite_eq_left (by omega)]
      rfl


private lemma resetLastCoin {Y A B Z : Type} [Fintype Y] [Fintype Z]
    [DecidableEq Z] [DecidableEq A] [DecidableEq B] {c d Q : ℕ} (hd : d ≤ Q)
    (e : Y ≃ A × B × Z) (a : A) (b : B) (ν : B → ProbDistribution Z)
    (hf : ∀ x, ∃ f : BitWord c → Z, probMap f (ramUnifBitWordDist c) = ν x) :
    ResetEffects (Equiv.refl (QubitVec d)) (fun y =>
      if a = (e y).1 then (ν (e y).2.1 (e y).2.2 : ℝ) •
        (if b = (e y).2.1 then 1 else 0) else 0) 0 Q (c + d) := by
  let P := fun (z : Z) (y : Y) =>
    if (a,b,z) = e y then (1 : Matrix (QubitVec d) (QubitVec d) ℂ) else 0
  have h : ∀ z, ResetEffects (Equiv.refl _) (P z) 0 Q d := by
    intro z
    refine (ResetEffects.readout _ _ (fun _ => e.symm (a,b,z)) ?_).mono le_rfl hd le_rfl
    intro y x u
    by_cases he : (a,b,z) = e y <;> simp [P, he, Equiv.symm_apply_eq, Matrix.one_apply]
  convert ResetEffects.convex (ν b) (hf b) P h using 1
  funext y
  dsimp only [P]
  obtain ⟨a',b',z'⟩ := e y
  by_cases ha : a = a'
  · by_cases hb : b = b'
    · simp [ha, hb, smul_ite]
    · simp [ha, hb]
  · simp [ha]


private lemma resetSlotMix {Y A W P Z : Type} [Fintype Y] [Fintype A] [DecidableEq A]
    [Fintype W] [DecidableEq W] [Zero W] [Fintype P] [DecidableEq P] [Zero P]
    [Fintype Z] [DecidableEq Z] {d a w G Q c r L : ℕ}
    (e : Y ≃ A × (Fin L → P) × Z)
    (μ : ProbDistribution A) (hf : ∃ f : BitWord c → A, probMap f (ramUnifBitWordDist c) = μ)
    (ν : A → (Fin L → P) → ProbDistribution Z)
    (hn : ∀ x o, ∃ f : BitWord r → Z, probMap f (ramUnifBitWordDist r) = ν x o)
    (pack : QubitVec d × (W × P) ≃ QubitVec w) (eA : W × P ≃ QubitVec a)
    (hz : eA 0 = 0) (hi : ResetLayout (Equiv.refl _) eA pack) (hw : w ≤ Q) (hd : d ≤ Q)
    (S : A → Fin L → Matrix ((W × P) × QubitVec d) (QubitVec d) ℂ)
    (hS : ∀ x t, (S x t)ᴴ * S x t = 1)
    (word : A → Fin L → List (CliffordTGate w)) (hg : ∀ x t, (word x t).length ≤ G)
    (hs : ∀ u t o x y, S u t (o,x) y = resetKraus pack pack (word u t) o x y) :
    let Λ := fun u => isoPullbackPOVM (seqIso L (S u)) (seqIso_isometry L _ (hS u))
      (projBinHistPOVM (W := W) (P := P) (d := QubitVec d) L)
    ResetCert (Equiv.refl _) (CostedBatchProtocol.reindexPOVM e (mixPostPOVM μ Λ ν))
      (L * G) Q (c + (L * a + (r + d))) := by
  intro Λ
  let R := fun (u : A) (y : Y) =>
    if u = (e y).1 then (ν u (e y).2.1 (e y).2.2 : ℝ) • ((Λ u).mats (e y).2.1).mat else 0
  have hr : ∀ u, ResetEffects (Equiv.refl _) (R u) (L * G) Q (L * a + (r + d)) := by
    intro u
    have hh := resetHist pack eA hz hi hw L (S u) (word u) (hg u) (hs u) _
      (fun h => resetLastCoin hd e u (fun t => (h t).2) (ν u) (hn u))
    rw [Nat.add_zero] at hh
    convert hh using 1
    funext y
    by_cases he : u = (e y).1
    · simp only [R, he, ↓reduceIte, Matrix.mul_smul, Matrix.smul_mul]
      rw [← Finset.smul_sum]
      exact congrArg (fun m => (ν (e y).1 (e y).2.1 (e y).2.2 : ℝ) • m)
        (resetBinMat (S (e y).1) (hS _) (e y).2.1)
    · simp [R, he]
  unfold ResetCert
  convert ResetEffects.convex μ hf R hr using 1
  funext y
  change (((μ (e y).1 : ℝ) * (ν (e y).1 (e y).2.1 (e y).2.2 : ℝ)) •
    (Λ (e y).1).mats (e y).2.1).mat = _
  rw [HermitianMat.mat_smul, mul_smul]
  simp [R, smul_ite]


/-- Exact recycled implementation of the finite compiled slot law. The quantum
workspace consists of one simulation register and one bank of bins. The two
classical random choices charge hash/sign bits and conditional coin bits. -/
theorem compMultiSlotPOVM_reset {M k L d q_work G : ℕ}
    (hk : 1 ≤ k) (hpow : k = 2 ^ Nat.clog 2 k) (p_coin : ℕ)
    (w_slot : (Fin M → Fin (4*k)) → QubitVec M →
      List (CliffordTGate (q_work + (4*k + d))))
    (hG : ∀ b g, (slotWrapCliffordTWord (w_slot b g)).length ≤ G) :
    let e_sim : QubitVec q_work × (QubitVec (4*k) × QubitVec d) ≃ QubitVec (q_work + (4*k + d)) :=
      (Equiv.prodCongr (Equiv.refl _) (splitAddEquiv (4*k) d)).trans (splitAddEquiv q_work (4*k + d))
    let V_slot := fun b g => reindexMat e_sim (evalCliffordTWord (w_slot b g))
    have hV_slot : ∀ b g, V_slot b g ∈ Matrix.unitaryGroup (QubitVec q_work × (QubitVec (4*k) × QubitVec d)) ℂ :=
      fun _ _ => reindexMat_mem_unitary _ (evalCliffordTWord_mem_unitary _)
    ResetCert (Equiv.refl _) (compMultiSlotPOVM (L := L) hk p_coin V_slot hV_slot)
      (L * G) (d + q_work + 4*k) (L * (q_work + 4*k) + L*M*(Nat.clog 2 k + 3 + p_coin) + d) := by
  intro e_sim V_slot hV_slot
  rw [show L * (q_work + 4*k) + L*M*(Nat.clog 2 k + 3 + p_coin) + d =
    L*M*(Nat.clog 2 k + 3) + (L * (q_work + 4*k) + (L*M*p_coin + d)) by ring]
  refine resetSlotMix (slotTrajEquiv M k L) (unifHashDist M k L hk) (unifHashDist_bits hk hpow)
    (fun bg => roundExtraCoinDist M k L p_coin (fun t => (bg t).1))
    (fun bg => roundExtraCoinDist_bits M k L p_coin (fun t => (bg t).1))
    (slotPack q_work k d) (splitAddEquiv q_work (4*k)) ?_ (slotPack_layout _ _ _)
    (by omega) (by omega)
    (fun bg t => compSlotIso k (V_slot (bg t).1 (bg t).2))
    (fun bg t => compSlotIso_isometry k _ (hV_slot (bg t).1 (bg t).2))
    (fun bg t => slotWrapCliffordTWord (w_slot (bg t).1 (bg t).2))
    (fun bg t => hG _ _) ?_
  · funext i
    simp [splitAddEquiv]
  · intro bg t o x y
    exact congrArg (fun m => m (o,x) y)
      (slotWrapCliffordTWord_iso_eq_compSlotIso (w_slot (bg t).1 (bg t).2)).symm

end WUP.GeneralTomography
