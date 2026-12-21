import WUP.StructuralMedian
import WUP.ADAPTGradients.StructuralL1UniformPair
import WUP.ADAPTGradients.StructuralL1UniformFresh
import WUP.ADAPTGradients.StructuralL1Transport

/-! Integer-valued raw tomography for the two-stage gradient procedure. -/
namespace WUP.ADAPTGradients
noncomputable section
open BigOperators Matrix WUP.Foundations WUP.BlockEncoding WUP.GeneralTomography WUP.PauliTomography
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator
namespace L1
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

/-- Both branches select their costs and protocol from the same theorem. -/
private def rawPairC : ℝ := uniformPair.choose
private def rawPairA : ℝ := uniformPair.choose_spec.choose
private def rawPairDeg : ℕ := uniformPair.choose_spec.choose_spec.choose
private def rawFreshC : ℝ := uniformFresh.choose
private def rawFreshA : ℝ := uniformFresh.choose_spec.choose
private def rawFreshDeg : ℕ := uniformFresh.choose_spec.choose_spec.choose

/-- One serial median pass per coordinate. The memory contains the shifted
    integer midpoints, so no real-to-word conversion is needed. -/
def rawMedianWidth (J k : ℕ) := (2*k+1) + 2*J + 2

def rawMedianProg (J k : ℕ) : SRamProg 8 (2*k+1) (rawMedianWidth J k) :=
  sramMedianRows k 1 0 le_rfl

def rawMedianOps (M J k : ℕ) := M * sramWorstBitOps (rawMedianProg J k)

lemma rawMedian_exact {M J k : ℕ} (xs : Fin (2*k+1) → Fin J → PeelingSigns M)
    (j : Fin M) :
    let D : ℕ := 2^(2*J)
    let W := rawMedianWidth J k
    let mem := fun r : Fin (2*k+1) =>
      (⟨(peelingMidInt J (xs r) j + D).toNat % 2^W,
        Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2^W))
    let st := sramInitState 8 (2*k+1) W mem
    ∀ coins, let out := sramFinalState (rawMedianProg J k) coins st
    ((out.readMemNat 0).val : ℤ) - (D:ℤ) = peelingMedianInt J k xs j := by
  intro D W mem st coins out
  have hw : 2*k+1 < 2^W := lt_of_le_of_lt (by unfold W rawMedianWidth; omega) Nat.lt_two_pow_self
  have hd : 2*D < 2^W := by
    unfold D
    rw [← pow_succ']
    exact Nat.pow_lt_pow_right (by decide) (by unfold W rawMedianWidth; omega)
  let f := fun v : Fin (2^W) => ((v.val:ℝ) - D) / D
  have hd0 : 0 < (D:ℝ) := by unfold D; positivity
  have hf : StrictMono f := fun _ _ h =>
    div_lt_div_of_pos_right (sub_lt_sub_right (Nat.cast_lt.mpr h) _) hd0
  have hr := sramMedianRows_correct (M:=1) (base:=0) (k:=k) (le_refl 8)
    (by simp : 0 + (2*k+1)*1 ≤ 2*k+1) hw.le hw coins st f hf (0 : Fin 1)
  have hrow (r : Fin (2*k+1)) : f (st.readMemNat (0 + r.val * 1 + (0 : Fin 1).val)) =
      peelingMidAt J (xs r) j := by
    obtain ⟨he,hb⟩ := peelingMidAt_eq_div_pow J (xs r) j
    have hb' : |peelingMidInt J (xs r) j| ≤ (D:ℤ) := by unfold D; exact_mod_cast hb
    obtain ⟨hl,hu⟩ := abs_le.mp hb'
    have hmod : (peelingMidInt J (xs r) j + D).toNat < 2^W := by omega
    simp only [f, st, SRamState.readMemNat, sramInitState, mem, Nat.zero_add, mul_one,
      Fin.val_zero, Nat.add_zero, dite_eq_left (Nat.succ_pos _), Nat.mod_eq_of_lt r.isLt,
      Nat.mod_eq_of_lt hmod]
    rw [he, ← Int.cast_natCast (R:=ℝ) (peelingMidInt J (xs r) j + D).toNat]
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ peelingMidInt J (xs r) j + D)]
    unfold D
    push_cast
    ring
  simp_rw [hrow] at hr
  change ((↑(out.readMemNat 0).val : ℝ) - D) / D = _ at hr
  have hm := (peelingMedianInt_spec J k xs j).1
  have hm' : (peelingMedianInt J k xs j : ℝ) / D = realMedian (fun r => peelingMidAt J (xs r) j) := by
    unfold D; push_cast; exact hm
  exact_mod_cast (div_left_inj' hd0.ne').mp (hr.trans hm'.symm)

lemma rawMedianOps_le {M J k : ℕ} {X : ℝ}
    (hX : 1 ≤ X) (hM : (M:ℝ) ≤ X) (hJ : (J:ℝ) ≤ 25*X)
    (hk : (k:ℝ) ≤ 13*X) :
    (rawMedianOps M J k : ℝ) ≤ 100000000 * X^4 := by
  have hw : sramMemOpCost (2*k+1) (rawMedianWidth J k) ≤ 2 * rawMedianWidth J k := by
    have hcl : Nat.clog 2 (2*k+1) ≤ 2*k+1 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    unfold sramMemOpCost sramWordWidth sramAddrWidth rawMedianWidth
    omega
  have hc := sramMedianRows_cost (N:=2*k+1) (W:=rawMedianWidth J k) (k:=k)
    (M:=1) (base:=0) (le_refl 8)
  have h1 := Nat.mul_le_mul_left M (hc.trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 64 hw)))
  refine (Nat.cast_le.mpr h1).trans ?_
  unfold rawMedianWidth
  push_cast
  have h0 : 0 ≤ X := by linarith
  calc
    _ ≤ X * (1 * (27*X)^2 * (64 * (2 * (80*X)))) := by gcongr <;> linarith
    _ ≤ _ := by
      ring_nf
      gcongr
      norm_num

def l1RawC : ℝ := max 1 (max (192 * rawFreshC) (24576 * rawPairC))
def l1RawLog : ℕ := 5
def l1RawDeg : ℕ := max 10 (max rawPairDeg rawFreshDeg)
private def rawWorkBase : ℝ :=
  max 1 (max rawPairA rawFreshA) * 16 ^ l1RawDeg + l1RawC + max 1 (max rawPairA rawFreshA) * 16 ^ l1RawDeg

def l1RawWorkC : ℝ := rawWorkBase + 100000000

lemma l1RawC_ge_one : 1 ≤ l1RawC := le_max_left _ _
lemma l1RawWorkC_ge_one : 1 ≤ l1RawWorkC := by
  have h := mul_nonneg (zero_le_one.trans (le_max_left (1 : ℝ) (max rawPairA rawFreshA))) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 16) l1RawDeg)
  unfold l1RawWorkC rawWorkBase
  linarith [l1RawC_ge_one]

/-- Output relabeling only. The numerator already exists in the finite output grid. -/
def signedNum (D : ℕ) (x : ℝ) : ℤ :=
  -Function.invFun (fun z : ℤ => (z : ℝ) / (D : ℝ)) x


/-- The retained witness identifies the selected source and every postprocessing step. -/
def RawOrigin {n M B : ℕ} (fresh : Bool) (P : Fin M → PauliString n)
    (y : ℕ) (δ : ℝ) (D ops : ℕ)
    (q : CostedBatchProtocol (QubitVec (n+1)) (Fin M → ℝ) B) : Prop :=
  let L := fun j => Fin.cons Pauli1.Y (P j)
  let ε : ℝ := 1 / (8 * (y:ℝ))
  let J := peelingLevels (min ε (1/2))
  let k := structuralAmpIndex M (δ/4)
  if fresh then
    ∃ p : CostedBatchProtocol (QubitVec (n+1)) (Fin J → PeelingSigns M) B,
      UniformFreshSource L ε (δ/4) B p ∧ D = 2^(2*J) ∧ ops = rawMedianOps M J k ∧
      q = costedMedianAmp k p (structuralMedianCost M J k)
  else
    ∃ p : CostedBatchProtocol (QubitVec (n+1)) (Fin M → ℝ) 2,
      UniformPairSource L ε (δ/4) D p ∧ B = 2 ∧ ops = 0 ∧ HEq q p

structure L1Raw (n M : ℕ) (fresh : Bool) (P : Fin M → PauliString n) (y : ℕ) (δ : ℝ) where
  B : ℕ
  D : ℕ
  hD : 0 < D
  p : CostedBatchProtocol (QubitVec (n+1)) (Fin M → ℤ) B
  origin : ∃ (ops : ℕ) (q : CostedBatchProtocol (QubitVec (n+1)) (Fin M → ℝ) B),
    RawOrigin fresh P y δ D ops q ∧
    p = CostedBatchProtocol.costedMap (fun v j => signedNum D (v j)) ops 0 q
  hnum : ∀ τ j, (p.transcriptOut τ j).natAbs ≤ D
  hzero : ∀ τ, p.transcriptOracleCalls τ = 0
  hpeak : fresh = false → ∀ τ, p.transcriptPeakQubits τ ≤ 2*(n+1)
  hpair : fresh = false → B ≤ 2
  hfresh : fresh = true → (B:ℝ) ≤ l1RawC * paperLog (M:ℝ) ^ 2 * (y:ℝ)^2
  hcopies : ∀ τ, (p.transcriptCopies τ : ℝ) ≤ l1RawC * paperLog (M:ℝ)^l1RawLog *
    paperLog ((M:ℝ)/δ) * (y:ℝ)^(if fresh then 2 else 4 : ℕ)
  hcopiesPair : fresh = false → ∀ τ, (p.transcriptCopies τ : ℝ) ≤
    l1RawC * paperLog (2 + (((pauliCommMatrix P).rank / 2 : ℕ) : ℝ)) * paperLog ((M:ℝ)/δ) * (y:ℝ)^4
  hwork : ∀ τ, ((p.transcriptWork τ + p.transcriptCopies τ + Nat.clog 2 D:ℕ):ℝ) ≤
    l1RawWorkC * (((n + M + y + 10 : ℕ):ℝ) + paperLog (1/δ))^l1RawDeg
  hacc : ∀ ρ, probEvent (p.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
    (fun τ => ∃ j, 1 / (8 * (y:ℝ)) < |(p.transcriptOut τ j:ℝ)/(D:ℝ) -
      ρ.exp_val (liftFlagHerm (negYFlagOp (pauliHerm (P j))))|) ≤ δ/4


private def rawSize (n M y : ℕ) (δ : ℝ) := ((n + M + y + 10 : ℕ):ℝ) + paperLog (1/δ)

private lemma rawSize_bounds {n M y : ℕ} {δ : ℝ}
    (hM : 2 ≤ M) (hδ0 : 0 < δ) (hδ1 : δ < 1/2) :
    let X := rawSize n M y δ
    1 ≤ X ∧ paperLog M ≤ X ∧ paperLog ((M:ℝ)/δ) ≤ X ∧ (y:ℝ) ≤ X ∧
    (((n+1+1:ℕ):ℝ) + (M:ℝ) + ((n+1:ℕ):ℝ) + (1 / (8 * (y:ℝ)))⁻¹ +
      paperLog (1 / (δ/4))) ≤ 16 * X := by
  have hm : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have hd : 1 ≤ 1 / δ := (le_div_iff₀ hδ0).mpr (by linarith)
  have hm' := paperLog_le_self hm
  have hd' := paperLog_ge_one (1 / δ)
  have hmd := paperLog_mul_le hm hd
  rw [show (M:ℝ) * (1 / δ) = M / δ by ring] at hmd
  have h4 := paperLog_four_mul_le hd
  rw [show 4 * (1 / δ) = 1 / (δ/4) by ring] at h4
  simp only [rawSize, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, one_div, inv_inv] at *
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) y]

private lemma rawWork_bound {n M y : ℕ} {δ : ℝ}
    (hM : 2 ≤ M) (hδ0 : 0 < δ) (hδ1 : δ < 1/2)
    {fresh : Bool} {c w D : ℕ}
    (hc : (c : ℝ) ≤ l1RawC * paperLog (M:ℝ)^l1RawLog *
      paperLog ((M:ℝ)/δ) * (y:ℝ)^(if fresh then 2 else 4 : ℕ))
    (hw : (w : ℝ) ≤ max 1 (max rawPairA rawFreshA) *
      (16 * rawSize n M y δ) ^ l1RawDeg)
    (hd : (Nat.clog 2 D : ℝ) ≤ max 1 (max rawPairA rawFreshA) * (16 * rawSize n M y δ) ^ l1RawDeg) :
    ((w + c + Nat.clog 2 D : ℕ):ℝ) ≤ rawWorkBase * (rawSize n M y δ)^l1RawDeg := by
  obtain ⟨hX,hL,hLδ,hy,_⟩ := rawSize_bounds (n:=n) (y:=y) hM hδ0 hδ1
  let X := rawSize n M y δ
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  have hC := zero_lt_one.trans_le l1RawC_ge_one
  have hcp : (c : ℝ) ≤ l1RawC * X ^ l1RawDeg := by
    apply hc.trans
    calc
      _ ≤ l1RawC * X ^ l1RawLog * X * X ^ (if fresh then 2 else 4 : ℕ) := by
        have := paperLog_pos (M:ℝ)
        have := paperLog_pos ((M:ℝ)/δ)
        gcongr
      _ = l1RawC * X ^ (l1RawLog + 1 + (if fresh then 2 else 4 : ℕ)) := by
        rw [pow_add, pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX (by
          unfold l1RawLog l1RawDeg; split <;> omega)) hC.le
  rw [mul_pow] at hd hw
  rw [Nat.cast_add, Nat.cast_add, rawWorkBase, add_mul, add_mul, mul_assoc]
  exact add_le_add (add_le_add hw hcp) hd

private lemma signedNum_spec {D : ℕ} (hD : 0 < D) {x : ℝ}
    (hx : ∃ z : ℤ, z.natAbs ≤ D ∧ x = (z : ℝ) / (D : ℝ)) :
    (signedNum D x).natAbs ≤ D ∧ (signedNum D x : ℝ) / D = -x := by
  obtain ⟨z,hz,rfl⟩ := hx
  have hi : Function.Injective (fun z : ℤ => (z : ℝ) / (D : ℝ)) := by
    intro a b hab
    exact_mod_cast ((div_left_inj' (by positivity : (D : ℝ) ≠ 0)).mp hab)
  unfold signedNum
  rw [Function.leftInverse_invFun hi z]
  simp [hz, neg_div]

/-- On the fresh output grid the representation change is exactly integer negation. -/
lemma signedNum_peelingMedianInt {M J k : ℕ} (xs : Fin (2*k+1) → Fin J → PeelingSigns M)
    (j : Fin M) :
    signedNum (2^(2*J)) (realMedian (fun r => peelingMidAt J (xs r) j)) =
      -peelingMedianInt J k xs j := by
  let D : ℕ := 2^(2*J)
  have hD : 0 < D := Nat.two_pow_pos _
  have he : realMedian (fun r => peelingMidAt J (xs r) j) =
      (peelingMedianInt J k xs j : ℝ) / (D:ℝ) := by
    unfold D
    push_cast
    exact (peelingMedianInt_spec J k xs j).1.symm
  have hi : Function.Injective (fun z : ℤ => (z : ℝ) / (D : ℝ)) := by
    intro a b hab
    exact_mod_cast (div_left_inj' (by positivity : (D : ℝ) ≠ 0)).mp hab
  rw [he]
  exact congrArg Neg.neg (Function.leftInverse_invFun hi _)

/-- For the pair branch the sign change is subtraction of the clipped
    memory word from the common denominator. -/
lemma signedNum_readPauliEstimate {M N W base D : ℕ} (hD : 0 < D)
    (st : SRamState 8 N W) (j : Fin M) :
    signedNum D (readPauliEstimate M base D st j) =
      (D : ℤ) - (min (st.readMemNat (base+j.val)).val (2*D) : ℕ) := by
  have hi : Function.Injective (fun z : ℤ => (z : ℝ) / (D : ℝ)) := by
    intro a b hab
    exact_mod_cast (div_left_inj' (by positivity : (D : ℝ) ≠ 0)).mp hab
  let v := min (st.readMemNat (base+j.val)).val (2*D)
  have he : readPauliEstimate M base D st j = (((v : ℤ) - D : ℤ) : ℝ) / D := by
    unfold readPauliEstimate v
    push_cast
    rfl
  rw [he]
  change signedNum D _ = (D:ℤ) - (v:ℤ)
  rw [← neg_sub (v:ℤ)]
  exact congrArg Neg.neg (Function.leftInverse_invFun hi _)

private lemma rawOfReal {n M y B D : ℕ} {δ : ℝ} {fresh : Bool}
    (P : Fin M → PauliString n) (hM : 2 ≤ M) (hδ0 : 0 < δ) (hδ1 : δ < 1/2)
    (hD : 0 < D) (ops : ℕ)
    (hops : (ops:ℝ) ≤ 100000000 * (rawSize n M y δ)^4)
    (q : CostedBatchProtocol (QubitVec (n+1)) (Fin M → ℝ) B)
    (horigin : RawOrigin fresh P y δ D ops q)
    (hnum : ∀ τ j, ∃ z : ℤ, z.natAbs ≤ D ∧ q.transcriptOut τ j = (z : ℝ) / D)
    (hzero : ∀ τ, q.transcriptOracleCalls τ = 0)
    (hpeak : fresh = false → ∀ τ, q.transcriptPeakQubits τ ≤ 2*(n+1))
    (hpair : fresh = false → B ≤ 2)
    (hfresh : fresh = true → (B:ℝ) ≤ l1RawC * paperLog (M:ℝ) ^ 2 * (y:ℝ)^2)
    (hcopies : ∀ τ, (q.transcriptCopies τ : ℝ) ≤ l1RawC * paperLog (M:ℝ)^l1RawLog *
      paperLog ((M:ℝ)/δ) * (y:ℝ)^(if fresh then 2 else 4 : ℕ))
    (hcopiesPair : fresh = false → ∀ τ, (q.transcriptCopies τ : ℝ) ≤
      l1RawC * paperLog (2 + (((pauliCommMatrix P).rank / 2 : ℕ) : ℝ)) * paperLog ((M:ℝ)/δ) * (y:ℝ)^4)
    (hwork : ∀ τ, (q.transcriptWork τ : ℝ) ≤ max 1 (max rawPairA rawFreshA) *
      (16 * rawSize n M y δ) ^ l1RawDeg)
    (hd : (Nat.clog 2 D : ℝ) ≤ max 1 (max rawPairA rawFreshA) * (16 * rawSize n M y δ) ^ l1RawDeg)
    (hacc : ∀ ρ, probEvent (q.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
      (fun τ => ∃ j, 1 / (8 * (y:ℝ)) < |q.transcriptOut τ j -
        ρ.exp_val (pauliHerm (Fin.cons Pauli1.Y (P j)))|) ≤ δ/4) :
    Nonempty (L1Raw n M fresh P y δ) := by
  let f := fun (v : Fin M → ℝ) j => signedNum D (v j)
  refine ⟨⟨B, D, hD, CostedBatchProtocol.costedMap f ops 0 q, ⟨ops,q,horigin,rfl⟩, ?_, ?_, ?_, hpair, hfresh, ?_, ?_, ?_, ?_⟩⟩
  · intro τ j
    rw [costedMap_transcriptOut_eq]
    exact (signedNum_spec hD (hnum _ j)).1
  · intro τ
    rw [costedMap_transcriptOracleCalls_eq]
    exact hzero _
  · intro h τ
    rw [costedMap_transcriptPeakQubits_eq]
    exact hpeak h _
  · intro τ
    rw [costedMap_transcriptCopies_eq]
    exact hcopies _
  · intro h τ
    rw [costedMap_transcriptCopies_eq]
    exact hcopiesPair h _
  · intro τ
    rw [costedMap_transcriptCopies_eq, costedMap_transcriptWork_eq]
    let x := (CostedBatchProtocol.costedBindTranscriptEquiv q
      (fun a => CostedBatchProtocol.halt (f a) ops 0) τ).1
    have hb := rawWork_bound (fresh:=fresh) hM hδ0 hδ1 (hcopies x) (hwork x) hd
    have hX := (rawSize_bounds (n:=n) (y:=y) hM hδ0 hδ1).1
    have hp := hops.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX
      (show 4 ≤ l1RawDeg by unfold l1RawDeg; omega)) (by norm_num))
    rw [l1RawWorkC,add_mul]
    refine le_trans ?_ (add_le_add hb hp)
    dsimp only [x]
    push_cast
    exact le_of_eq (by ring)
  · intro ρ
    have h := hacc ρ
    rw [← costedMap_transcriptLaw_probEvent f ops] at h
    refine (probEvent_mono _ ?_).trans h
    rintro τ ⟨j,hj⟩
    refine ⟨j, ?_⟩
    rw [costedMap_transcriptOut_eq, liftFlagHerm_negY_pauli] at hj
    dsimp only [f] at hj
    rw [(signedNum_spec hD (hnum _ j)).2, MState.exp_val, inner_neg_right,
        neg_sub_neg, abs_sub_comm] at hj
    exact hj


private lemma rawWork_mono {c z X : ℝ} {d : ℕ}
    (hc : c ≤ max rawPairA rawFreshA)
    (hz : 0 ≤ z) (hz' : z ≤ 16 * X) (hX : 1 ≤ X)
    (hd : d ≤ l1RawDeg) :
    c * z ^ d ≤ max 1 (max rawPairA rawFreshA) *
      (16 * X) ^ l1RawDeg := by
  exact mul_le_mul (hc.trans (le_max_right _ _))
    ((pow_le_pow_left₀ hz hz' _).trans (pow_le_pow_right₀ (by linarith) hd))
    (pow_nonneg hz _) (zero_le_one.trans (le_max_left _ _))

private lemma rawLog_bound {M : ℕ} {δ : ℝ} (hM : 2 ≤ M) (hδ0 : 0 < δ) (hδ1 : δ < 1/2) :
    paperLog ((M:ℝ)/(δ/4)) ≤ 3 * paperLog ((M:ℝ)/δ) := by
  have hm : (2:ℝ) ≤ M := by exact_mod_cast hM
  rw [show (M:ℝ)/(δ/4) = 4 * (M/δ) by ring]
  exact paperLog_four_mul_le ((le_div_iff₀ hδ0).mpr (by linarith))

private lemma rawPairRank {n M : ℕ} (P : Fin M → PauliString n) (hM : 2 ≤ M) :
    paperLog (2 + (((pauliCommMatrix P).rank / 2 : ℕ) : ℝ)) ≤ 2 * paperLog (M:ℝ)^5 := by
  have hrank : (pauliCommMatrix P).rank ≤ M := by
    unfold Matrix.rank; exact (Submodule.finrank_le _).trans (by rw [Module.finrank_fin_fun])
  have hr : (((pauliCommMatrix P).rank / 2 : ℕ) : ℝ) ≤ M := by
    exact_mod_cast (Nat.div_le_self _ 2).trans hrank
  have hm : (2:ℝ) ≤ M := by exact_mod_cast hM
  refine (WUP.Foundations.paperLog_mono (by positivity) (show 2 + (((pauliCommMatrix P).rank / 2 : ℕ) : ℝ)
    ≤ (M:ℝ) * M by nlinarith)).trans ?_
  have hm' : (1:ℝ) ≤ M := by linarith
  have hp := pow_le_pow_right₀ (paperLog_ge_one (M:ℝ)) (show 1 ≤ 5 by omega)
  rw [pow_one] at hp
  linarith [paperLog_mul_le hm' hm']


private lemma rawFreshNum {n M J B : ℕ} (k ops : ℕ)
    (p : CostedBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B)
    (τ : (costedMedianAmp k p ops).Transcript) (j : Fin M) :
    ∃ z : ℤ, z.natAbs ≤ 2^(2*J) ∧
      (costedMedianAmp k p ops).transcriptOut τ j = (z : ℝ) / ((2^(2*J):ℕ) : ℝ) := by
  unfold costedMedianAmp at *
  rw [costedMap_transcriptOut_eq]
  set xs := CostedBatchProtocol.transcriptOut (CostedBatchProtocol.costedBindTranscriptEquiv _ _ τ).1
  have h := peelingMedianInt_spec J k xs j
  refine ⟨_, h.2, ?_⟩
  push_cast
  exact h.1.symm

theorem l1Raw_nonempty {n M y : ℕ} {δ : ℝ} (fresh : Bool) (P : Fin M → PauliString n)
    (hM : 2 ≤ M) (hy : 1 ≤ y) (hδ0 : 0 < δ) (hδ1 : δ < 1/2) :
    Nonempty (L1Raw n M fresh P y δ) := by
  let L : Fin M → PauliString (n+1) := fun j => Fin.cons Pauli1.Y (P j)
  let ε : ℝ := 1 / (8 * (y:ℝ))
  have hy' : (1:ℝ) ≤ y := by exact_mod_cast hy
  have hε : 0 < ε := by unfold ε; positivity
  have hε' : ε ≤ 1 / 2 := by unfold ε; gcongr; linarith
  have he : ε < 1 := by linarith
  have hi : ε⁻¹ = 8 * (y:ℝ) := by simp [ε]
  have hd : 0 < δ / 4 := by positivity
  have hd' : δ / 4 < 1/2 := by linarith
  let X := rawSize n M y δ
  obtain ⟨hX,_,_,hyX,hZ⟩ := rawSize_bounds (n:=n) (y:=y) hM hδ0 hδ1
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  have hlog := rawLog_bound hM hδ0 hδ1
  have hL := paperLog_pos (M:ℝ)
  have hLδ := paperLog_pos ((M:ℝ)/δ)
  have hL4 := paperLog_pos ((M:ℝ)/(δ/4))
  have hLd := paperLog_pos (1/(δ/4))
  cases fresh
  · obtain ⟨D,q,hsrc,hD,hnum,hz,hpk,hcopies,hwork,hden,hacc⟩ :=
      uniformPair.choose_spec.choose_spec.choose_spec.2.2 (Nat.succ_pos n) hM L hε he hd hd'
    refine rawOfReal P hM hδ0 hδ1 hD 0 (by push_cast; positivity) q
      (by simp only [RawOrigin, Bool.false_eq_true, ↓reduceIte]; exact ⟨q,hsrc,True.intro,True.intro,HEq.rfl⟩) hnum hz (fun _ => hpk) (fun _ => le_rfl) (by simp) ?_ ?_ ?_ ?_ ?_
    · intro τ
      have hc := hcopies τ
      rw [show uniformPair.choose = rawPairC from rfl, hi] at hc
      have hp : 0 < rawPairC := uniformPair.choose_spec.choose_spec.choose_spec.1
      have hr := paperLog_pos (2 + (((pauliCommMatrix L).rank / 2 : ℕ) : ℝ))
      apply hc.trans
      calc
        _ ≤ rawPairC * (8 * (y:ℝ))^4 * (2 * paperLog (M:ℝ)^5) *
            (3 * paperLog ((M:ℝ)/δ)) := by gcongr; exact rawPairRank L hM
        _ = (24576 * rawPairC) * paperLog (M:ℝ)^5 * paperLog ((M:ℝ)/δ) * (y:ℝ)^4 := by ring
        _ ≤ _ := by
          simp only [Bool.false_eq_true, ↓reduceIte, l1RawLog]
          gcongr
          exact (le_max_right _ _).trans (le_max_right _ _)
    · intro _ τ
      have hcomm : pauliCommMatrix L = pauliCommMatrix P :=
        (pauli_product_comm_rank_le P P 1 (fun a => by simp [Matrix.one_apply])).2.2.1 Pauli1.Y
      have hc := hcopies τ
      rw [show uniformPair.choose = rawPairC from rfl, hi, hcomm] at hc
      have hp : 0 < rawPairC := uniformPair.choose_spec.choose_spec.choose_spec.1
      have hr := paperLog_pos (2 + (((pauliCommMatrix P).rank / 2 : ℕ) : ℝ))
      have hcoef : 24576 * rawPairC ≤ l1RawC := (le_max_right _ _).trans (le_max_right _ _)
      apply hc.trans
      calc
        _ ≤ rawPairC * (8 * (y:ℝ))^4 * paperLog (2 + (((pauliCommMatrix P).rank / 2 : ℕ) : ℝ)) *
            (3 * paperLog ((M:ℝ)/δ)) := by gcongr
        _ = (12288 * rawPairC) * paperLog (2 + (((pauliCommMatrix P).rank / 2 : ℕ) : ℝ)) *
            paperLog ((M:ℝ)/δ) * (y:ℝ)^4 := by ring
        _ ≤ _ := by gcongr; linarith only [hp,hcoef]
    · intro τ
      refine (hwork τ).trans
        (rawWork_mono (le_max_left _ _) (by positivity) ?_ hX
          ((le_max_left _ _).trans (le_max_right _ _)))
      apply le_trans _ hZ
      change ((n+1:ℕ):ℝ) + (M:ℝ) + ε⁻¹ + paperLog (1 / (δ/4)) ≤
        ((n+1+1:ℕ):ℝ) + (M:ℝ) + ((n+1:ℕ):ℝ) + ε⁻¹ + paperLog (1 / (δ/4))
      push_cast
      linarith [Nat.cast_nonneg (α:=ℝ) n]
    · refine hden.trans (rawWork_mono (le_max_left _ _) (by positivity) ?_ hX
          ((le_max_left _ _).trans (le_max_right _ _)))
      apply le_trans _ hZ
      change ((n+1:ℕ):ℝ) + (M:ℝ) + ε⁻¹ + paperLog (1 / (δ/4)) ≤
        ((n+1+1:ℕ):ℝ) + (M:ℝ) + ((n+1:ℕ):ℝ) + ε⁻¹ + paperLog (1 / (δ/4))
      push_cast
      linarith [Nat.cast_nonneg (α:=ℝ) n]
    · intro ρ
      have ha := hacc ρ
      have hc := probEvent_compl (q.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => ∀ j, |q.transcriptOut τ j - ρ.exp_val (pauliHerm (L j))| ≤ ε)
      have hb := hc.trans_le (sub_le_comm.mp ha)
      refine (probEvent_mono _ ?_).trans hb
      rintro τ ⟨j,hj⟩ h
      exact not_lt_of_ge (h j) hj

  · have hn : 1 ≤ n+1 := by omega
    have hT := uniformFresh.choose_spec.choose_spec.choose_spec.2.2 hn hM L hε hε' hd hd'
    obtain ⟨B,p,hsrc,hz,hb,hc,hw,hacc⟩ := hT
    rw [show uniformFresh.choose = rawFreshC from rfl] at hb hc
    let J := peelingLevels (min ε (1/2))
    let k := Nat.ceil (4 * Real.logb 2 (1 / (δ/4)) / paperLog (M:ℝ))
    let ops := structuralMedianCost M J k
    have hgen : 0 ≤ rawFreshC := uniformFresh.choose_spec.choose_spec.choose_spec.1.le
    have hgenC : 192 * rawFreshC ≤ l1RawC :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hJ : (J:ℝ) ≤ 25 * X := by
      unfold J
      rw [min_eq_left hε']
      refine (peelingLevels_le_log hε he.le).trans ?_
      rw [one_div, hi]
      have hlog' := (logb_two_le_paperLog (8 * (y:ℝ))).trans (paperLog_le_self (by linarith))
      linarith
    have hk : (k:ℝ) ≤ 13 * X := by
      have h1 : 1 ≤ 1 / (δ/4) := (le_div_iff₀ hd).mpr (by linarith)
      have h2 : 0 ≤ Real.logb 2 (1 / (δ/4)) := Real.logb_nonneg one_lt_two h1
      refine (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (by norm_num) h2) hL.le)).le.trans ?_
      have h3 := div_le_self (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) h2) (paperLog_ge_one (M:ℝ))
      have h4 := paperLog_four_mul_le (show 1 ≤ 1 / δ from (le_div_iff₀ hδ0).mpr (by linarith))
      rw [show 4 * (1 / δ) = 1 / (δ/4) by ring] at h4
      have h5 : paperLog (1 / δ) ≤ X := le_add_of_nonneg_left (Nat.cast_nonneg _)
      linarith [logb_two_le_paperLog (1 / (δ/4))]
    have hm : (M:ℝ) ≤ X := by
      unfold X rawSize
      push_cast
      linarith [Nat.cast_nonneg (α:=ℝ) n, paperLog_ge_one (1/δ)]
    refine rawOfReal P hM hδ0 hδ1 (Nat.two_pow_pos (2*J))
      (rawMedianOps M J k) (rawMedianOps_le hX hm hJ hk)
      (costedMedianAmp k p ops)
      (by simp only [RawOrigin, ↓reduceIte]; exact ⟨p,hsrc,rfl,rfl,rfl⟩)
      (rawFreshNum k ops p) hz (by simp) (by simp) ?_ ?_ (by simp) ?_ ?_ ?_
    · intro _
      rw [div_eq_mul_inv, ← inv_pow, hi] at hb
      apply hb.trans
      calc
        _ = (64 * rawFreshC) * paperLog (M:ℝ)^2 * (y:ℝ)^2 := by ring
        _ ≤ _ := by gcongr; linarith only [hgen,hgenC]
    · intro τ
      have ht := hc τ
      conv_rhs at ht => rw [div_eq_mul_inv, ← inv_pow, hi]
      apply ht.trans
      calc
        _ ≤ rawFreshC * paperLog (M:ℝ)^5 *
            (3 * paperLog ((M:ℝ)/δ)) * (8 * (y:ℝ))^2 := by gcongr
        _ = (192 * rawFreshC) * paperLog (M:ℝ)^5 *
            paperLog ((M:ℝ)/δ) * (y:ℝ)^2 := by ring
        _ ≤ _ := by simp only [l1RawLog, ↓reduceIte]; gcongr
    · intro τ
      refine (hw τ).trans (rawWork_mono (le_max_right _ _) (by positivity) ?_ hX
        ((le_max_right _ _).trans (le_max_right _ _)))
      apply le_trans _ hZ
      change ((n+1:ℕ):ℝ) + (M:ℝ) + ε⁻¹ + paperLog (1 / (δ/4)) ≤
        ((n+1+1:ℕ):ℝ) + (M:ℝ) + ((n+1:ℕ):ℝ) + ε⁻¹ + paperLog (1 / (δ/4))
      push_cast
      linarith [Nat.cast_nonneg (α:=ℝ) n]
    · have hj : (J:ℝ) ≤ 3 * (8 * (y:ℝ)) + 1 := by
        unfold J
        rw [min_eq_left hε']
        refine (peelingLevels_le_log hε he.le).trans ?_
        rw [one_div, hi]
        have hlog' := (logb_two_le_paperLog (8 * (y:ℝ))).trans (paperLog_le_self (by linarith))
        linarith
      refine (Nat.cast_le.mpr (Nat.clog_le_of_le_pow le_rfl)).trans ?_
      push_cast
      have hx2 := pow_le_pow_right₀ (show 1 ≤ 16 * X by linarith)
        (show 2 ≤ l1RawDeg by unfold l1RawDeg; omega)
      refine le_trans ?_ (le_mul_of_one_le_left (pow_nonneg (by positivity) _) (le_max_left _ _))
      refine le_trans ?_ hx2
      nlinarith [show 1 ≤ X from hX]
    · intro ρ
      let q := costedMedianAmp k p ops
      have hcomp := probEvent_compl (q.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => ∀ j, |q.transcriptOut τ j - ρ.exp_val (pauliHerm (L j))| ≤ ε)
      have hb' := hcomp.trans_le (sub_le_comm.mp (hacc ρ))
      refine (probEvent_mono _ ?_).trans hb'
      rintro τ ⟨j,hj⟩ h
      exact not_lt_of_ge (h j) hj

end L1
end
end WUP.ADAPTGradients
