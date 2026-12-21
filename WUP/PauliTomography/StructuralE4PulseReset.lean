import WUP.PauliTomography.StructuralE4Pulse
import WUP.PauliTomography.StructuralPauliReset
import WUP.ADAPTGradients.CompiledStage1

/-! Exact hardware layouts for the one-probe-per-position paired protocol. -/
noncomputable section
namespace WUP.PauliTomography
open WUP.Foundations WUP.WeakMeasurement WUP.InfoGain WUP.FeedbackInfo WUP.GeneralTomography
open scoped Matrix ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator
set_option maxHeartbeats 1800000

section WeakReset
variable {d : Type} [Fintype d] [DecidableEq d] {k m q : ℕ}
  {e : d ≃ QubitVec k} {r : (QubitVec m × d) ≃ QubitVec q}

private def e4Empty {D : Type} (v : D ≃ QubitVec q) :
    D × QubitVec 0 ≃ QubitVec q where
  toFun p := v p.1
  invFun z := (v.symm z, 0)
  left_inv _p := Prod.ext (v.symm_apply_apply _) (Subsingleton.elim _ _)
  right_inv z := v.apply_symm_apply z

private lemma e4Empty_layout {D : Type} (v : D ≃ QubitVec q) :
    ResetLayout v (Equiv.refl _) (e4Empty v) :=
  ⟨finSumFinEquiv, fun _ _ _ => rfl, fun _ _ i => Fin.elim0 i⟩

private def e4Swap (r : (QubitVec m × d) ≃ QubitVec q) := (Equiv.prodComm d (QubitVec m)).trans r

omit [Fintype d] in
open WUP.ADAPTGradients in
private lemma e4Embed (hr : ResetLayout e (Equiv.refl _) (e4Swap r))
    (w : List (CliffordTGate m)) :
    ∃ v : List (CliffordTGate q), v.length = w.length ∧
      (evalCliffordTWord v).submatrix r r =
        evalCliffordTWord w ⊗ₖ (1 : Matrix d d ℂ) := by
  obtain ⟨σ,hx,hz⟩ := hr
  let f : Fin m ↪ Fin q := ⟨fun i => σ (.inr i), fun _ _ h => Sum.inr.inj (σ.injective h)⟩
  refine ⟨embedCliffordTWord f w, embedCliffordTWord_length f w, ?_⟩
  rw [evalCliffordTWord_embed]
  ext ⟨a,x⟩ ⟨b,y⟩
  have ha : (fun i => r (a,x) (f i)) = a := funext (hz x a)
  have hb : (fun i => r (b,y) (f i)) = b := funext (hz y b)
  have hh : (∀ j : Fin q, j ∉ Set.range f → r (a,x) j = r (b,y) j) ↔ x = y := by
    constructor
    · intro h
      apply e.injective
      funext i
      rw [← hx x a i, ← hx y b i]
      exact h _ (by rintro ⟨i',hi⟩; cases σ.injective hi)
    · rintro rfl j hj
      obtain ⟨i,rfl⟩ := σ.surjective j
      cases i with
      | inl i => exact (hx x a i).trans (hx x b i).symm
      | inr i => exact False.elim (hj ⟨i,rfl⟩)
  simp only [Matrix.submatrix_apply, embedMat, ha, hb, hh, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  split <;> simp

private def e4J (d : Type) [DecidableEq d] (m : ℕ) :
    Matrix (QubitVec m × d) d ℂ :=
  Matrix.of fun x y => (ketPlusAll m).vec x.1 * (if x.2 = y then 1 else 0)

private lemma e4J_mul (A : Matrix (QubitVec m × d) (QubitVec m × d) ℂ) (x y : d) :
    ((e4J d m)ᴴ * A * e4J d m) x y =
      ∑ a : QubitVec m, ∑ b : QubitVec m,
        star ((ketPlusAll m).vec a) * A (a,x) (b,y) * (ketPlusAll m).vec b := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, e4J, Matrix.of_apply,
    Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, apply_ite star, star_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]

private def e4Out (d : Type) [Fintype d] [DecidableEq d] (y : QubitVec m) :=
  ((stdBasisPOVM (QubitVec m)).mats y).mat ⊗ₖ (1 : Matrix d d ℂ)

private lemma e4Readout (r : (QubitVec m × d) ≃ QubitVec q) :
    ResetEffects r (e4Out d) 0 q q := by
  refine ResetEffects.readout r _ Prod.fst ?_
  rintro y ⟨a,x⟩ ⟨b,z⟩
  simp only [e4Out, Matrix.kroneckerMap_apply, stdBasisPOVM, MState.mat_M, MState.pure_apply,
    stdBasisKet_apply, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all
  grind

private lemma e4Out_mul (y : QubitVec m) :
    let V := evalCliffordTWord (probeYReadoutWord m) ⊗ₖ (1 : Matrix d d ℂ)
    ((probeYPOVM m d).mats y).mat = Vᴴ * e4Out d y * V := by
  intro V
  rw [← probeYCliffordTPOVM_eq_probeYPOVM]
  unfold V e4Out
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
  rfl

omit [DecidableEq d] in
private lemma e4SMul {a b : Type} (A : Matrix (QubitVec q) (QubitVec q) ℂ)
    (B : Matrix (QubitVec q) (QubitVec q) ℂ) (i : a → QubitVec q) (j : b → QubitVec q) :
    (A * B).submatrix i j = A.submatrix i r * B.submatrix r j := by
  ext x y
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp r (fun z => A (i x) z * B z (j y))).symm

omit [Fintype d] in
private lemma e4Prep (w : List (CliffordTGate q))
    (hw : (evalCliffordTWord w).submatrix r r =
      evalCliffordTWord (probePlusPrepWord m) ⊗ₖ (1 : Matrix d d ℂ)) :
    (evalCliffordTWord w).submatrix r (fun x => r (0,x)) = e4J d m := by
  ext ⟨a,x⟩ y
  change ((evalCliffordTWord w).submatrix r r) (a,x) (0,y) = _
  have h := congrFun (evalCliffordTWord_probePlusPrepWord_mulVec m) a
  simp [Matrix.mulVec, dotProduct, stdBasisKet] at h
  rw [hw, Matrix.kroneckerMap_apply, Matrix.one_apply]
  exact congrArg (fun c => c * if x = y then 1 else 0) h

private theorem compiledWeakMeasPOVM_resetCert (hr : ResetLayout e (Equiv.refl _) (e4Swap r))
    (w : List (CliffordTGate q)) :
    ResetCert e (compiledWeakMeasPOVM r w) (w.length + 4*m) q q := by
  obtain ⟨wp,hp,hp'⟩ := e4Embed hr (probePlusPrepWord m)
  obtain ⟨wr,ha,ha'⟩ := e4Embed hr (probeYReadoutWord m)
  rw [probePlusPrepWord_length] at hp
  rw [probeYReadoutWord_length] at ha
  let v := wr ++ (w ++ wp)
  let U := (evalCliffordTWord w).submatrix r r
  let V := evalCliffordTWord (probeYReadoutWord m) ⊗ₖ (1 : Matrix d d ℂ)
  have hv : ∀ z : QubitVec 0, resetKraus (e4Swap r) (e4Empty r) v z =
      V * (U * e4J d m) := by
    intro z
    change (evalCliffordTWord v).submatrix r (fun x => r (0,x)) = _
    unfold v
    rw [evalCliffordTWord_append, evalCliffordTWord_append, e4SMul (r := r),
      e4SMul (r := r) (evalCliffordTWord w), ha', e4Prep wp hp']
  have hlen : v.length = w.length + 4*m := by simp only [v, List.length_append]; omega
  rw [← hlen]
  refine ResetEffects.mono (ResetEffects.pullback (e4Swap r) (e4Empty r)
    (Equiv.refl _) (Equiv.refl _) rfl hr (e4Empty_layout r) v
    (fun _ => e4Out d) (fun _ => e4Readout r) ?_) (by omega) (by omega) (by omega)
  intro y
  rw [Fintype.sum_unique, hv]
  have hE : ((compiledWeakMeasPOVM r w).mats y).mat =
      (e4J d m)ᴴ * (Uᴴ * ((probeYPOVM m d).mats y).mat * U) * e4J d m := by
    ext x z
    rw [e4J_mul]
    rfl
  rw [hE, e4Out_mul]
  simp only [V, Matrix.conjTranspose_mul, Matrix.mul_assoc]

private lemma e4singleLayout (n m : ℕ) :
    ResetLayout (Equiv.refl (QubitVec n)) (Equiv.refl _) (e4Swap (singleVerifRegEquiv n m)) := by
  refine ⟨finSumFinEquiv, ?_, ?_⟩
  · intro x z i
    change (if h : i.val < n then x ⟨i.val,h⟩ else z ⟨i.val-n,by omega⟩) = x i
    rw [dite_eq_left i.isLt]
  · intro x z i
    change (if h : n+i.val < n then x ⟨n+i.val,h⟩ else z ⟨n+i.val-n,by omega⟩) = z i
    rw [dite_eq_right (by omega)]
    congr 1; ext; simp

private lemma e4doubleLayout (n m : ℕ) :
    ResetLayout (bellRegEquiv n) (Equiv.refl _) (e4Swap (pairTrainRegEquiv n m)) := by
  let eq : n+n+m = 2*n+m := by omega
  refine ⟨finSumFinEquiv.trans (finCongr eq), ?_, ?_⟩
  · intro x z i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · change pairTrainRegEquiv n m (z,x) ⟨j.val,by omega⟩ = Fin.append x.1 x.2 (Fin.castAdd n j)
      simp [pairTrainRegEquiv]
    · change pairTrainRegEquiv n m (z,x) ⟨n+j.val,by omega⟩ = Fin.append x.1 x.2 (Fin.natAdd n j)
      rw [Fin.append_right]
      simp [pairTrainRegEquiv, show n+j.val < 2*n by omega]
  · intro x z i
    change pairTrainRegEquiv n m (z,x) ⟨n+n+i.val,by omega⟩ = z i
    simp [pairTrainRegEquiv, show ¬ n+n+i.val < n by omega, two_mul]

end WeakReset

theorem DetPairVerifCircuit.detWeights_bits {n m : ℕ} (C : DetPairVerifCircuit n m) (b : ℕ) :
    ∃ f : BitWord b → Fin C.L_mix, probMap f (ramUnifBitWordDist _) = C.detWeights b := by
  unfold detWeights
  split_ifs with h
  · have h1 : C.L_mix = 1 := by simp [L_mix,h]
    let : Subsingleton (Fin C.L_mix) := h1.symm ▸ (inferInstance : Subsingleton (Fin 1))
    refine ⟨fun _ => ⟨0,C.hL_pos⟩, ?_⟩
    ext x
    have hval (p : ProbDistribution (Fin C.L_mix)) : (p x : ℝ) = 1 := by
      have hu : (Finset.univ : Finset (Fin C.L_mix)) = {x} := by
        ext y; simp [Subsingleton.elim y x]
      simpa only [hu, Finset.sum_singleton] using p.normalized
    rw [hval,hval]
  · have h2 : C.L_mix = 256*C.rRot := by simp [L_mix,h]
    rw [← detWVDist_eq_ramSample]
    generalize (fun u : BitWord b => _) = f
    refine ⟨Fin.cast h2.symm ∘ f, ?_⟩
    ext x
    rw [probMap_apply, probMap_apply]
    simp_rw [probMap_apply, Finset.sum_filter]
    symm
    trans ∑ y : Fin (256*C.rRot), ∑ a : BitWord b,
        if Fin.cast h2.symm y = x ∧ f a = y then (ramUnifBitWordDist b a : ℝ) else 0
    · refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : Fin.cast h2.symm y = x <;> simp [hy]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single (f a)]
      · simp
      · intro y _ hy; simp [Ne.symm hy]
      · simp


private theorem pairBindRand_cert {n m Q k C G D : ℕ} {Y : Type} {hm : 0 < m}
    {μ : ProbDistribution (Fin m)} {f : Fin m → AdaptiveBatchProtocol (QubitVec n) Y 2}
    (he : ∃ read : BitWord k → Fin m, probMap read (ramUnifBitWordDist k) = μ)
    (hf : ∀ i, ResetTreeCert (f i) C G Q D) :
    ResetTreeCert (protoBind (protoConstRand hm μ) f) C G Q (k+D) := by
  obtain ⟨read,he⟩ := he
  simpa only [Nat.zero_add] using
    (protoConstRand_bits_cert hm μ read he).bind hf


theorem DetPairTrainCircuit.detWeights_bits {n m : ℕ} (C : DetPairTrainCircuit n m) (b : ℕ) :
    ∃ f : BitWord b → Fin C.L_mix, probMap f (ramUnifBitWordDist _) = C.detWeights b :=
  ⟨_, detWPiDist_eq_ramSample C.rRot C.hrRot b⟩

theorem detPairTrainPOVM_cert (synth : UniformFiniteSynth1) {n m : ℕ}
    (P_pos : Fin m → PauliString n) (uExp : ℕ) (cHat : Fin m → RatPair)
    (R p : ℕ) (hR : 1 ≤ R) (hp : 1 ≤ p) :
    ResetTreeCert (twoCopyStep (detPairTrainPOVM synth P_pos uExp cHat R p))
      2 (R*(6*m)*(8*(2*n+m)+synth.gateCount p)+4*m) (2*n+m) (m+(2*n+m)) := by
  refine twoCopyStep_resetTreeCert _ ?_ (by simp [QubitVec, Qubit])
  exact ResetEffects.mono
    (compiledWeakMeasPOVM_resetCert (e4doubleLayout n m)
      (detPauliPulseWord synth (pairTrainPulsePauli P_pos) (detPairTrainCoeff uExp cHat) R p))
    (Nat.add_le_add_right (detPauliPulseWord_length_le synth _ _ R p hR hp) _) le_rfl le_rfl

theorem DetPairTrainCircuit.detPairTrainReadoutProto_cert (synth : UniformFiniteSynth1) {n m : ℕ}
    (C : DetPairTrainCircuit n m) (R p b : ℕ) (hR : 1 ≤ R) (hp : 1 ≤ p) :
    ResetTreeCert (C.detPairTrainReadoutProto synth R p b)
      2 (R*(6*m)*(8*(2*n+m)+synth.gateCount p)+4*m) (2*n+m) (b+(m+(2*n+m))) := by
  unfold detPairTrainReadoutProto
  exact pairBindRand_cert (C.detWeights_bits b) (fun j =>
    detPairTrainPOVM_cert synth C.P_pos C.uExp (C.cHat j) R p hR hp)

theorem detPairVerifPOVM_cert (synth : UniformFiniteSynth1) {n m : ℕ}
    (P_pos : Fin m → PauliString n) (uExp : ℕ) (cF : Fin m → RatPair)
    (R p : ℕ) (hR : 1 ≤ R) (hp : 1 ≤ p) :
    ResetTreeCert (singleCopyStep (detPairVerifPOVM synth P_pos uExp cF R p))
      1 (R*(2*m)*(8*(n+m)+synth.gateCount p)+4*m) (n+m) (m+(n+m)) := by
  refine singleCopyStep_resetTreeCert _ ?_ (by simp [QubitVec, Qubit])
  exact ResetEffects.mono
    (compiledWeakMeasPOVM_resetCert (e4singleLayout n m)
      (detPauliPulseWord synth (singleVerifPulsePauli P_pos) (detPairVerifCoeff uExp cF) R p))
    (Nat.add_le_add_right (detPauliPulseWord_length_le synth _ _ R p hR hp) _) le_rfl le_rfl

theorem DetPairVerifCircuit.detPairVerifReadoutProto_cert (synth : UniformFiniteSynth1) {n m : ℕ}
    (C : DetPairVerifCircuit n m) (R p b : ℕ) (hR : 1 ≤ R) (hp : 1 ≤ p) :
    ResetTreeCert (C.detPairVerifReadoutProto synth R p b)
      1 (R*(2*m)*(8*(n+m)+synth.gateCount p)+4*m) (n+m) (b+(m+(n+m))) := by
  unfold detPairVerifReadoutProto
  exact pairBindRand_cert (C.detWeights_bits b) (fun j =>
    detPairVerifPOVM_cert synth C.P_pos C.uExp (C.cF j) R p hR hp)

theorem DetPairVerifCircuit.detPairBellCompareProto_cert (synth : UniformFiniteSynth1) {n m : ℕ}
    (C : DetPairVerifCircuit n m) (R p b : ℕ) (hR : 1 ≤ R) (hp : 1 ≤ p) :
    ResetTreeCert (C.detPairBellCompareProto synth R p b)
      2 (R*m*(8*n+synth.gateCount p)+2*n) (2*n) (b+(m+b+(2*n+2*n))) := by
  unfold detPairBellCompareProto
  refine pairBindRand_cert (C.detWeights_bits b) (fun j => ?_)
  simpa only [List.length_nil, zero_add, one_mul] using
    detLeftSlotReplayProto_cert synth C.P_pos (C.cF j) (RatPair.ofPow2Neg C.uExp) R p b 0 [] hR hp

end WUP.PauliTomography

