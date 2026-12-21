import WUP.PauliTomography.StructuralMain1Bridge
import WUP.Foundations.StructuralResetModel
import WUP.FermionicPool.Table3CliffordCore
import WUP.Foundations.StructuralResetCoins
import WUP.GeneralTomography.StructuralSpaceCoins
import WUP.PauliTomography.StructuralResetSteps
import WUP.PauliTomography.StructuralOffsetCert

/-! Physical certificates for deterministic Pauli shots. -/
noncomputable section
namespace WUP.PauliTomography
open BigOperators WUP.Foundations WUP.WeakMeasurement WUP.InfoGain
open WUP.FeedbackInfo WUP.GeneralTomography
open scoped Matrix ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator

private def pauliPack (n a : ℕ) : QubitVec n × QubitVec a ≃ QubitVec (n+a) where
  toFun x := Fin.append x.1 x.2
  invFun z := (fun i => z (Fin.castAdd a i), fun j => z (Fin.natAdd n j))
  left_inv x := by simp
  right_inv z := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

private lemma pauliPack_layout (n a : ℕ) :
    ResetLayout (Equiv.refl _) (Equiv.refl _) (pauliPack n a) := by
  refine ⟨finSumFinEquiv, ?_, ?_⟩ <;> intros <;> simp [pauliPack]

private def emptyPack {d : Type} {q : ℕ} (e : d ≃ QubitVec q) :
    d × QubitVec 0 ≃ QubitVec q where
  toFun p := e p.1
  invFun z := (e.symm z, 0)
  left_inv _p := Prod.ext (e.symm_apply_apply _) (Subsingleton.elim _ _)
  right_inv z := e.apply_symm_apply z

private lemma emptyPack_layout {d : Type} {q : ℕ} (e : d ≃ QubitVec q) :
    ResetLayout e (Equiv.refl _) (emptyPack e) :=
  ⟨finSumFinEquiv, fun _ _ _ => rfl, fun _ _ i => Fin.elim0 i⟩

private lemma certUnitary {d Y : Type} [Fintype d] [DecidableEq d] [Fintype Y]
    {q G Q D : ℕ} {e : d ≃ QubitVec q} {P M : Y → Matrix d d ℂ}
    (w : List (CliffordTGate q)) (hM : ResetEffects e M G Q D)
    (he : ∀ y, P y = ((evalCliffordTWord w).submatrix e e)ᴴ *
      M y * (evalCliffordTWord w).submatrix e e) :
    ResetEffects e P (w.length + G) (max q Q) D := by
  have h := ResetEffects.pullback (P := P) (emptyPack e) (emptyPack e)
    (Equiv.refl _) (Equiv.refl _) rfl (emptyPack_layout e) (emptyPack_layout e)
    w (fun _ => M) (fun _ => hM) (by
      intro y
      rw [Fintype.sum_unique]
      exact he y)
  simpa using h

open WUP.FermionicPool in
private lemma leftWord_exists {n : ℕ} (w : List (CliffordTGate n)) :
    ∃ v : List (CliffordTGate (n+n)), v.length = w.length ∧
      (evalCliffordTWord v).submatrix (bellRegEquiv n) (bellRegEquiv n) =
      evalCliffordTWord w ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ) := by
  have aux : ∀ (q : ℕ) (h : 2*n = q),
      ∃ v : List (CliffordTGate q), v.length = w.length ∧
      ∀ x y : QubitVec q, evalCliffordTWord v x y =
        evalCliffordTWord w (fun i => x ⟨i.val, by omega⟩) (fun i => y ⟨i.val, by omega⟩) *
        (1 : Matrix (QubitVec n) (QubitVec n) ℂ)
          (fun i => x ⟨n+i.val, by omega⟩) (fun i => y ⟨n+i.val, by omega⟩) := by
    rintro _ rfl
    refine ⟨leftCliffordTWord w, by simp [leftCliffordTWord, embedCliffordTWord], ?_⟩
    intro x y
    have ht := tensorCliffordTWord_apply w [] x y
    simp only [rightCliffordTWord, embedCliffordTWord, List.map_nil, List.append_nil,
      evalCliffordTWord] at ht
    exact ht
  obtain ⟨v,hv,he⟩ := aux _ (two_mul n)
  refine ⟨v,hv,?_⟩
  ext x y
  rw [Matrix.submatrix_apply, he]
  change evalCliffordTWord w ((bellRegEquiv n).symm (bellRegEquiv n x)).1
    ((bellRegEquiv n).symm (bellRegEquiv n y)).1 *
    (1 : Matrix (QubitVec n) (QubitVec n) ℂ) ((bellRegEquiv n).symm (bellRegEquiv n x)).2
      ((bellRegEquiv n).symm (bellRegEquiv n y)).2 = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

theorem bellPOVM_resetCert (n : ℕ) :
    ResetCert (bellRegEquiv n) (bellPOVM n) (2*n) (2*n) (2*n) := by
  classical
  let e := bellRegEquiv n
  let g := fun x => bellOutEquiv n (e x)
  let D := fun y => ((stdBasisPOVM (QubitVec (n+n))).mats ((bellOutEquiv n).symm y)).mat
  have hd : ResetEffects e (fun y => (D y).submatrix e e) 0 (n+n) (n+n) := by
    refine .readout _ _ g ?_
    intro y x z
    change (MState.pure (stdBasisKet _ ((bellOutEquiv n).symm y))).m (e x) (e z) = _
    have hg : ∀ t, e t = (bellOutEquiv n).symm y ↔ g t = y :=
      fun t => (bellOutEquiv n).eq_symm_apply
    by_cases hx : g x = y
    · by_cases hz : g z = y
      · have h := e.injective (((hg x).mpr hx).trans ((hg z).mpr hz).symm)
        subst z
        simp [MState.pure_apply, stdBasisKet_apply, (hg x).mpr hx, hx]
      · have h : x ≠ z := by rintro rfl; contradiction
        simp [MState.pure_apply, stdBasisKet_apply, h, hg, hz]
    · simp [MState.pure_apply, stdBasisKet_apply, hg, hx]
  rw [← bellMeasCliffordTPOVM_eq_bellPOVM]

  have hu := certUnitary (P := fun y => ((bellMeasCliffordTPOVM n).mats y).mat)
    (bellMeasWord n) hd (by
      intro y
      let U := evalCliffordTWord (bellMeasWord n)
      change (Uᴴ * D y * U).submatrix e e = _
      have hm (A B : Matrix (QubitVec (n+n)) (QubitVec (n+n)) ℂ) :
          (A * B).submatrix e e = A.submatrix e e * B.submatrix e e := by
        ext i j
        rw [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp e]
        rfl
      rw [hm, hm]
      rfl)
  simpa only [bellMeasWord_length, Nat.add_zero, max_self, two_mul] using hu

theorem detBellPullback_resetCert {n : ℕ} (w : List (CliffordTGate n)) :
    ResetCert (bellRegEquiv n)
      (unitaryPullbackPOVM (evalCliffordTWord w ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))
        (kronecker_mem_unitary (evalCliffordTWord_mem_unitary w) (Submonoid.one_mem _))
        (bellPOVM n)) (w.length + 2*n) (2*n) (2*n) := by
  obtain ⟨v,hv,he⟩ := leftWord_exists w
  rw [← hv]
  refine ResetEffects.mono (certUnitary v (bellPOVM_resetCert n) ?_) le_rfl (by omega) le_rfl
  intro y
  rw [he]
  rfl


private def slotCoinLaw {m k : ℕ} (b : Fin m → Fin (4*k)) (o : QubitVec (4*k)) (p : ℕ) :
    ProbDistribution (QubitVec m) :=
  ProbDistribution.mk' (compiledExtraCoinProb k b o p)
    (compiledExtraCoinProb_nonneg k b o p) (compiledExtraCoinProb_sum k b o p)

private lemma slotCoin_bits {m k : ℕ} (b : Fin m → Fin (4*k)) (o : QubitVec (4*k)) (p : ℕ) :
    ∃ f : BitWord (m*(p+1)) → QubitVec m,
      probMap f (ramUnifBitWordDist _) = slotCoinLaw b o p := by
  apply bits_of_counts
  intro x
  have hc : ∀ i, ∃ z : ℤ,
      compiledExtraCoinProb1 k (b i) (oddCountersOfOutcome k o) p (x i) * 2 ^ (p+1) = z := by
    intro i
    rw [← detExtraCoinProb1_eq_compiled]
    unfold detExtraCoinProb1
    split
    · let T := psiCoinCumTableNat k (oddCountersOfOutcome k o) p
      refine ⟨((T (x i).succ - T (x i).castSucc : ℕ) : ℤ) * 2, ?_⟩
      dsimp only
      rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
      push_cast
      rfl
    · exact ⟨2 ^ p, by rw [pow_succ]; push_cast; ring⟩
  choose z hz using hc
  refine ⟨∏ i, z i, ?_⟩
  change compiledExtraCoinProb k b o p x * _ = _
  rw [Int.cast_prod]
  simp_rw [← hz, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← pow_mul, mul_comm (p+1) m]
  rfl


private lemma resetPrefix {A d : Type} [Fintype A] [DecidableEq A]
    [Fintype d] [DecidableEq d] {q G Q D L : ℕ} {e : d ≃ QubitVec q}
    {P : (Fin L → A) → Matrix d d ℂ} (a : A) (h : ResetEffects e P G Q D) :
    ResetEffects e (fun x : Fin (L+1) → A => if x 0 = a then P (Fin.tail x) else 0) G Q D := by
  induction h with
  | readout e P g he =>
    refine .readout _ _ (fun x => Fin.cons a (g x)) ?_
    intro y x z
    have hy : Fin.cons a (g x) = y ↔ y 0 = a ∧ g x = Fin.tail y := by
      constructor
      · rintro rfl; simp
      · rintro ⟨ha,hg⟩
        rw [hg, ← ha, Fin.cons_self_tail]
    split <;> simp [*]
  | mono _ hg hq hd ih => exact ih.mono hg hq hd
  | coin child _ he ih =>
    refine .coin _ ih ?_
    intro y
    split <;> simp [*]
  | pullback input output ea ea' hz hi ho w child _ he ih =>
    refine .pullback input output ea ea' hz hi ho w _ ih ?_
    intro y
    split <;> simp [*]

private lemma unif_bits {A : Type} [Fintype A] [Nonempty A] [DecidableEq A]
    {c : ℕ} (hc : Fintype.card A = 2^c) :
    ∃ f : BitWord c → A, probMap f (ramUnifBitWordDist _) = unifProb := by
  apply bits_of_counts
  intro a
  refine ⟨1, ?_⟩
  change (Fintype.card A : ℝ)⁻¹ * _ = _
  rw [hc]
  push_cast
  exact inv_mul_cancel₀ (by positivity)


private abbrev HashPair (m k : ℕ) := (Fin m → Fin (4*k)) × QubitVec m

private lemma hash_card {m k : ℕ} (hpow : k = 2 ^ Nat.clog 2 k) :
    Fintype.card (HashPair m k) = 2^(m*(Nat.clog 2 k + 3)) := by
  simp only [HashPair, QubitVec, Qubit, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  rw [← mul_pow, mul_comm m, pow_mul, pow_add, ← hpow]
  ring

private lemma hash_weight {m k : ℕ} :
    (Fintype.card (HashPair m k) : ℝ)⁻¹ = ((4*k : ℝ)^m)⁻¹ * ((2:ℝ)^m)⁻¹ := by
  simp [HashPair, QubitVec, Qubit, mul_comm]

set_option maxHeartbeats 1600000 in
theorem detMultiSlotPOVM_resetCert (synth : UniformFiniteSynth1) {n m k : ℕ}
    (hk : 1 ≤ k) (P : Fin m → PauliString n) (cF : Fin m → RatPair)
    (lam : RatPair) (R p b L : ℕ) (hR : 1 ≤ R) (hp : 1 ≤ p)
    (hpow : k = 2 ^ Nat.clog 2 k) :
    ResetCert (Equiv.refl _) (detMultiSlotPOVM synth hk P cF P lam R p b L)
      (L*(16*k + R*(m+m)*(8*(4*k+n)+synth.gateCount p))) (n+4*k)
      (L*(m*(Nat.clog 2 k+3)+4*k+m*(b+1))+n) := by
  classical
  let : Nonempty (Fin (4*k)) := ⟨⟨0, by omega⟩⟩
  let W := detSlotWord (k := k) synth P cF P lam R p
  let V := detPhysicalSlotWord (k := k) synth P cF P lam R p
  let G := 16*k + R*(m+m)*(8*(4*k+n)+synth.gateCount p)
  let D := m*(Nat.clog 2 k+3)+4*k+m*(b+1)
  induction L with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_add]
    refine ResetEffects.mono (ResetEffects.readout _ _ (fun _ => Fin.elim0) ?_) le_rfl (by omega) le_rfl
    intro y x z
    have hy : (Fin.elim0 : Fin 0 → SlotOutcome m k) = y := Subsingleton.elim _ _
    change ((compiledTrajWeight b y : ℂ) • ((wordTrajKraus W 0 y)ᴴ * wordTrajKraus W 0 y)) x z = _
    simp [compiledTrajWeight, wordTrajKraus, Matrix.one_apply, hy]
  | succ L ih =>
    let M := fun t => ((detMultiSlotPOVM synth hk P cF P lam R p b L).mats t).mat
    let K := fun (a : HashPair m k) (o : QubitVec (4*k)) =>
      generalSlotKraus (unsplitUnitary (evalCliffordTWord (W a.1 a.2))) o
    let T := Fin (L+1) → SlotOutcome m k
    let head := fun (a : HashPair m k) (o : QubitVec (4*k)) (ξ : QubitVec m) =>
      ((a.1,a.2,o,ξ) : SlotOutcome m k)
    let child := fun (a : HashPair m k) (o : QubitVec (4*k)) (y : T) =>
      ∑ ξ, (slotCoinLaw a.1 o b ξ : ℝ) • (if y 0 = head a o ξ then M (Fin.tail y) else 0)
    have hc (a : HashPair m k) (o : QubitVec (4*k)) :
        ResetEffects (Equiv.refl _) (child a o) (L*G) (n+4*k) (m*(b+1)+(L*D+n)) :=
      ResetEffects.convex _ (slotCoin_bits a.1 o b) _ (fun ξ => resetPrefix (head a o ξ) ih)
    let branch := fun (a : HashPair m k) (y : T) =>
      ∑ o, (K a o)ᴴ * child a o y * K a o
    have hb (a : HashPair m k) :
        ResetEffects (Equiv.refl _) (branch a) (G+L*G) (n+4*k)
          (4*k+(m*(b+1)+(L*D+n))) := by
      have hlen : (V a.1 a.2).length ≤ G :=
        detPhysicalSlotWord_length_le synth P cF P lam R p hR hp a.1 a.2
      refine ResetEffects.mono (.pullback (pauliPack n (4*k)) (pauliPack n (4*k))
        (Equiv.refl _) (Equiv.refl _) rfl (pauliPack_layout _ _) (pauliPack_layout _ _)
        (V a.1 a.2) (child a) (hc a) ?_) (Nat.add_le_add_right hlen _) (max_le le_rfl le_rfl) le_rfl
      intro y
      refine Finset.sum_congr rfl fun o _ => ?_
      have he : resetKraus (pauliPack n (4*k)) (pauliPack n (4*k)) (V a.1 a.2) o = K a o :=
        detPhysicalSlotKraus_eq_generalSlotKraus synth P cF P lam R p a.1 a.2 o
      rw [he]
    have hall := ResetEffects.convex unifProb (unif_bits (hash_card (m := m) hpow)) branch hb
    have he : (fun y => ((detMultiSlotPOVM synth hk P cF P lam R p b (L+1)).mats y).mat) =
        fun y => ∑ a, (unifProb a : ℝ) • branch a y := by
      funext y
      obtain ⟨s,t,rfl⟩ : ∃ s : SlotOutcome m k, ∃ t : Fin L → SlotOutcome m k, y = Fin.cons s t :=
        ⟨_,_,(Fin.cons_self_tail y).symm⟩
      rcases s with ⟨h,g,o,ξ⟩
      have hchild (a : HashPair m k) (u : QubitVec (4*k)) :
          child a u (Fin.cons (h,g,o,ξ) t) =
            if (h,g) = a ∧ o = u then
              (compiledExtraCoinProb k h o b ξ : ℂ) • M t else 0 := by
        rcases a with ⟨h',g'⟩
        by_cases ha : h = h' <;> by_cases hg : g = g' <;> by_cases ho : o = u <;>
          simp [child, head, ha, hg, ho, smul_ite]
        subst h'; subst g'; subst u
        ext i j
        simp [Complex.real_smul, slotCoinLaw]
        exact Or.inl rfl
      rw [Finset.sum_eq_single (h,g)]
      · dsimp only [branch]
        simp_rw [hchild]
        simp only [true_and, mul_ite, ite_mul, mul_zero, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        let s : SlotOutcome m k := (h,g,o,ξ)
        change (compiledTrajWeight b (Fin.cons s t) : ℂ) •
          ((wordTrajKraus W (L+1) (Fin.cons s t))ᴴ * wordTrajKraus W (L+1) (Fin.cons s t)) =
            (Fintype.card (HashPair m k) : ℝ)⁻¹ • _
        have hw : compiledTrajWeight b (Fin.cons s t) =
            (((4*k : ℝ)^m)⁻¹ * ((2:ℝ)^m)⁻¹ * compiledExtraCoinProb k h o b ξ) * compiledTrajWeight b t := by
          unfold compiledTrajWeight
          rw [Fin.prod_univ_succ]
          rfl
        rw [hw, hash_weight, wordTrajKraus_cons, Matrix.conjTranspose_mul,
          ← Complex.coe_smul]
        have hm : M t = (compiledTrajWeight b t : ℂ) • ((wordTrajKraus W L t)ᴴ * wordTrajKraus W L t) := rfl
        simp only [hm, Complex.ofReal_mul,
          Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc, mul_assoc]
        rfl
      · intro a _ ha
        simp [branch, hchild, Ne.symm ha]
      · simp
    unfold ResetCert
    rw [he]
    exact hall.mono (by change G+L*G ≤ (L+1)*G; rw [add_mul,one_mul,add_comm]) le_rfl
      (by change _ ≤ (L+1)*D+n; rw [add_mul,one_mul]; unfold D; omega)


theorem DetPauliSavedCircuit.detWeights_bits {n m : ℕ} (C : DetPauliSavedCircuit n m) (b : ℕ) :
    ∃ f : BitWord b → Fin C.nMix, probMap f (ramUnifBitWordDist _) = C.detWeights b := by
  unfold detWeights
  split_ifs with h
  · have h1 : C.nMix = 1 := by simp [nMix,h]
    let : Subsingleton (Fin C.nMix) := h1.symm ▸ (inferInstance : Subsingleton (Fin 1))
    refine ⟨fun _ => ⟨0,C.hnMix⟩, ?_⟩
    ext x
    have hval (p : ProbDistribution (Fin C.nMix)) : (p x : ℝ) = 1 := by
      have hu : (Finset.univ : Finset (Fin C.nMix)) = {x} := by
        ext y; simp [Subsingleton.elim y x]
      simpa only [hu, Finset.sum_singleton] using p.normalized
    rw [hval,hval]
  · have h2 : C.nMix = 256*C.rRot := by simp [nMix,h]
    obtain ⟨f,hf⟩ : ∃ f : BitWord b → Fin (256*C.rRot),
        probMap f (ramUnifBitWordDist b) = detWPiDist C.rRot C.hrRot b :=
      ⟨_,detWPiDist_eq_ramSample C.rRot C.hrRot b⟩
    rw [← hf]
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


theorem detMultiSlotStep_cert (synth : UniformFiniteSynth1) {n m k : ℕ}
    (hk : 1 ≤ k) (P : Fin m → PauliString n) (cF : Fin m → RatPair)
    (lam : RatPair) (R p b L : ℕ) (hR : 1 ≤ R) (hp : 1 ≤ p)
    (hpow : k = 2 ^ Nat.clog 2 k) :
    let : Nonempty (Fin (4*k)) := ⟨⟨0, by omega⟩⟩
    ResetTreeCert (singleCopyStep (detMultiSlotPOVM synth hk P cF P lam R p b L))
      1 (L*(16*k + R*(m+m)*(8*(4*k+n)+synth.gateCount p))) (n+4*k)
      (L*(m*(Nat.clog 2 k+3)+4*k+m)+(L*(m*(Nat.clog 2 k+3)+4*k+m*(b+1))+n)) := by
  let : Nonempty (Fin (4*k)) := ⟨⟨0, by omega⟩⟩
  apply singleCopyStep_resetTreeCert _ (detMultiSlotPOVM_resetCert synth hk P cF lam R p b L hR hp hpow)
  have hc := hash_card (m := m) hpow
  simp only [HashPair, SlotOutcome, QubitVec, Qubit, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin] at hc ⊢
  rw [mul_comm L, pow_mul 2 _ L, pow_add, pow_add, ← hc]
  exact le_of_eq (by ring)


private theorem bindRand_cert {n m Q k C G D : ℕ} {Y : Type} {hm : 0 < m}
    {μ : ProbDistribution (Fin m)} {f : Fin m → AdaptiveBatchProtocol (QubitVec n) Y 2}
    (he : ∃ read : BitWord k → Fin m, probMap read (ramUnifBitWordDist k) = μ)
    (hf : ∀ i, ResetTreeCert (f i) C G Q D) :
    ResetTreeCert (protoBind (protoConstRand hm μ) f) C G Q (k+D) := by
  obtain ⟨read,he⟩ := he
  simpa only [Nat.zero_add] using
    (protoConstRand_bits_cert hm μ read he).bind hf

theorem DetPauliSavedCircuit.detReadoutProto_cert (synth : UniformFiniteSynth1) {n m : ℕ}
    (C : DetPauliSavedCircuit n m) (R p b : ℕ) (hR : 1 ≤ R) (hp : 1 ≤ p)
    (hk : C.k = 2 ^ Nat.clog 2 C.k) :
    ResetTreeCert (C.detReadoutProto synth R p b)
      1 (C.L*(16*C.k + R*(m+m)*(8*(4*C.k+n)+synth.gateCount p))) (n+4*C.k)
      (b+(C.L*(m*(Nat.clog 2 C.k+3)+4*C.k+m)+(C.L*(m*(Nat.clog 2 C.k+3)+4*C.k+m*(b+1))+n))) := by
  unfold detReadoutProto
  refine bindRand_cert (C.detWeights_bits b) (fun j => ?_)
  exact detMultiSlotStep_cert synth C.hk C.P_pos (C.fieldCoeffsRat j)
    (pauliTwoLamRat C.uExp C.slotExp) R p b C.L hR hp hk

theorem detLeftSlotReplayProto_cert (synth : UniformFiniteSynth1) {n m : ℕ}
    (P : Fin m → PauliString n) (cF : Fin m → RatPair)
    (lam : RatPair) (R p b t : ℕ) (w : List (CliffordTGate n))
    (hR : 1 ≤ R) (hp : 1 ≤ p) :
    ResetTreeCert (detLeftSlotReplayProto synth P cF lam R p b t w)
      2 (w.length + (t+1)*(R*m*(8*n+synth.gateCount p))+2*n) (2*n)
      ((t+1)*m+b+(2*n+2*n)) := by
  let G := R*m*(8*n+synth.gateCount p)
  have hz : Fintype.card (Fin (Fintype.card (QubitVec m))) = 2^m := by
    simp [QubitVec, Qubit]
  have hw (z : QubitVec m) (τ : RatPair) :
      (detBranchWord synth P cF lam z τ R p).length ≤ G :=
    detPauliPulseWord_length_le synth P (detBranchCoeffRat cF lam z τ) R p hR hp
  induction t generalizing w with
  | zero =>
    rw [detLeftSlotReplayProto]
    let : Nonempty (Fin (Fintype.card (QubitVec m))) := ⟨⟨0,Fintype.card_pos⟩⟩
    let : Nonempty (Fin (2^b)) := ⟨⟨0,by positivity⟩⟩
    rw [zero_add, one_mul, one_mul, add_assoc m b]
    refine bindRand_cert (unif_bits hz) (fun i => ?_)
    refine bindRand_cert (unif_bits (Fintype.card_fin (2^b))) (fun j => ?_)
    let z := (Fintype.equivFin (QubitVec m)).symm i
    let v := detBranchWord synth P cF lam z (midpointRat b j) R p
    refine ResetTreeCert.mono (twoCopyStep_resetTreeCert _ (detBellPullback_resetCert (v ++ w))
      (bits := 2*n) ?_) le_rfl ?_ le_rfl le_rfl
    · simp only [Qubit, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, pow_mul]
      norm_num
    · rw [List.length_append]
      have hv : v.length ≤ G := hw _ _
      unfold G at hv
      omega
  | succ t ih =>
    rw [detLeftSlotReplayProto]
    let : Nonempty (Fin (Fintype.card (QubitVec m))) := ⟨⟨0,Fintype.card_pos⟩⟩
    rw [show (t+1+1)*m+b+(2*n+2*n) = m+((t+1)*m+b+(2*n+2*n)) by ring]
    refine bindRand_cert (unif_bits hz) (fun i => ?_)
    let z := (Fintype.equivFin (QubitVec m)).symm i
    let v := detBranchWord synth P cF lam z (RatPair.ofNat 1) R p
    refine (ih (v ++ w)).mono le_rfl ?_ le_rfl le_rfl
    rw [List.length_append, add_mul (t+1), one_mul]
    have hv : v.length ≤ G := hw _ _
    unfold G at hv
    omega

theorem DetPauliSavedCircuit.detBellCompareProto_cert (synth : UniformFiniteSynth1) {n m : ℕ}
    (C : DetPauliSavedCircuit n m) (R p b : ℕ) (hR : 1 ≤ R) (hp : 1 ≤ p) :
    ResetTreeCert (C.detBellCompareProto synth R p b)
      2 (C.L*(R*m*(8*n+synth.gateCount p))+2*n) (2*n)
      (b+(2*C.slotExp+(C.L*m+b+(2*n+2*n)))) := by
  unfold detBellCompareProto
  let : Nonempty (Fin C.L) := ⟨⟨0,C.hL⟩⟩
  have ht : Fintype.card (Fin C.L) = 2^(2*C.slotExp) := by
    rw [Fintype.card_fin, pow_mul]; rfl
  refine bindRand_cert (C.detWeights_bits b) (fun j => ?_)
  refine bindRand_cert (unif_bits ht) (fun t => ?_)
  refine (detLeftSlotReplayProto_cert synth C.P_pos (C.fieldCoeffsRat j)
    (pauliTwoLamRat C.uExp C.slotExp) R p b t.val [] hR hp).mono le_rfl ?_ le_rfl ?_
  · rw [List.length_nil, zero_add]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ t.isLt) _
  · exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ t.isLt) _) _

end WUP.PauliTomography



