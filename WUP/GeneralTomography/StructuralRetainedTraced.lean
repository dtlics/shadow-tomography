import WUP.GeneralTomography.StructuralFiniteRetainedRun
import WUP.GeneralTomography.StructuralSynthesisTraced

/-! Bit tariffs on the controlled calls of the retained block encoding. -/
noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations WUP.BlockEncoding SKTrace
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

namespace RetainedReplay
private lemma hadamard1Mat_mem_unitary_sh : hadamard1Mat ∈ Matrix.unitaryGroup Qubit ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have h2 : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = 1 / 2 := by
    have hr : (Real.sqrt 2 : ℝ)⁻¹ * (Real.sqrt 2 : ℝ)⁻¹ = 1 / 2 := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
    have hc := congrArg (fun r : ℝ => (r : ℂ)) hr
    simpa [Complex.ofReal_mul, Complex.ofReal_inv] using hc
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, hadamard1Mat, Fin.sum_univ_two] <;>
    linear_combination 2 * h2

private lemma tGate1Mat_mem_unitary_sh : tGate1Mat ∈ Matrix.unitaryGroup Qubit ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext a b
  have hexp : starRingEnd ℂ (Complex.exp (Complex.I * Real.pi / 4)) * Complex.exp (Complex.I * Real.pi / 4) = 1 := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    have hconj : starRingEnd ℂ (Complex.I * ↑Real.pi / 4) = -(Complex.I * ↑Real.pi / 4) := by
      simp [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat, neg_div]
    rw [hconj, neg_add_cancel, Complex.exp_zero]
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, tGate1Mat, Fin.sum_univ_two, hexp]

private lemma tDagGate1Mat_mem_unitary_sh : tDagGate1Mat ∈ Matrix.unitaryGroup Qubit ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext a b
  have hexp : starRingEnd ℂ (Complex.exp (-(Complex.I * Real.pi) / 4)) * Complex.exp (-(Complex.I * Real.pi) / 4) = 1 := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    have hconj : starRingEnd ℂ (-(Complex.I * ↑Real.pi) / 4) = -(-(Complex.I * ↑Real.pi) / 4) := by
      simp [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat, neg_div]
    rw [hconj, neg_add_cancel, Complex.exp_zero]
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, tDagGate1Mat, Fin.sum_univ_two, hexp]

variable {p B n d k T : ℕ}

lemma control_two (b : ℕ) (V : DyadicMat 2) :
    controlledFiniteEntryMat 1 2 b V = ctrl1DyadicMat b V := by
  apply Matrix.ext
  intro x y
  have he : x = y ↔ x 0 = y 0 ∧ ∀ i : Fin 2, x i.succ = y i.succ := by
    constructor
    · rintro rfl
      exact ⟨rfl,fun _ => rfl⟩
    · intro h
      funext i
      exact Fin.cases h.1 h.2 i
  simp only [controlledFiniteEntryMat, Matrix.of_apply, ctrl1DyadicMat, Fin.forall_fin_one,
    show ∀ j : Fin 2, Fin.natAdd 1 j = j.succ by intro j; fin_cases j <;> rfl,
    he, fpcOne, fpOne, Nat.cast_pow, Nat.cast_ofNat]
  change (if x 0 = y 0 then if x 0 = 1 then V (fun j => x j.succ) (fun j => y j.succ)
    else if ∀ i : Fin 2, x i.succ = y i.succ then ((2:ℤ)^b,0) else fpcZero else fpcZero) = _
  split_ifs <;> first | rfl | grind

def wireVol (b : ℕ) := kControlled 1 2 * (b+1)
def cost (q p : ℕ) := 8192 * (wireVol (finiteEntryBits q p) + 16)^3 + bitCap q p

def wired (b : ℕ) : {k : ℕ} → DyadicMat k → Prop
  | 1, u => (tControlledFiniteEntryMat 1 1 b u).raw.val = ctrl1DyadicMat b u
  | 2, u => (tControlledFiniteEntryMat 1 2 b u).raw.val = ctrl1DyadicMat b u
  | _, _ => False

/-- The target witness is for the controlled matrix itself. The circuit depends
only on the integer entries, and works for all compatible targets. -/
def Checked (p : ℕ) {k : ℕ} (u : DyadicMat k) : Prop :=
  let b := finiteEntryBits (k+1) p
  let z := ctrl1DyadicMat b u
  (∃ U : RetainedMat k, U ∈ Matrix.unitaryGroup _ ℂ ∧
    ∀ x y, ‖decodeDyadicMat b z x y - ctrl1Mat U x y‖ ≤ (2:ℝ)^(-(b:ℝ))) ∧
  wired b u ∧ Executed (wireVol b) (tControlledFiniteEntryMat 1 k b u) ∧
  Certified (k+1) p z ∧
  (tFiniteSynthComp (k+1) p z).raw.val = unconditionalFiniteSynthSpec.synth (k+1) p z

lemma checked (hp : 1 ≤ p) (hk : k = 1 ∨ k = 2) {U : RetainedMat k} (hu : U ∈ Matrix.unitaryGroup _ ℂ)
    {u : DyadicMat k}
    (he : ∀ x y, ‖decodeDyadicMat (finiteEntryBits (k+1) p) u x y - U x y‖ ≤
      (2:ℝ)^(-(finiteEntryBits (k+1) p:ℝ))) : Checked p u := by
  have h := decodeDyadicMat_ctrl1_err (by positivity) he
  have hw : wired (finiteEntryBits (k+1) p) u := by
    rcases hk with rfl | rfl
    · exact SynthesisWork.control_eq _ _
    · exact control_two _ _
  have hm := he
  rw [← decodeFiniteMat_eq_decodeDyadicMat] at hm
  have hx := (tControlledFiniteEntryMat_bound (c:=1) (MFit.of_unitary hu hm)).1
  have hv : kControlled 1 k ≤ kControlled 1 2 := by rcases hk with rfl | rfl <;> decide
  refine ⟨⟨U,hu,h⟩,hw,Calc.execute (hx.trans (Nat.mul_le_mul_right _ hv)),certify_of_approx hp (ctrl1Mat_mem_unitary hu) ?_,?_⟩
  · rw [decodeFiniteMat_eq_decodeDyadicMat]
    exact h
  · rw [tFiniteSynthComp_raw]
    rfl

def ctChecked (p : ℕ) : CliffordTGate d → Prop
  | .H _ => Checked p (retainedHadamardEntry (finiteEntryBits 2 p))
  | .T _ => Checked p (retainedPhaseEntry false (finiteEntryBits 2 p))
  | .Tdag _ => Checked p (retainedPhaseEntry true (finiteEntryBits 2 p))
  | .CNOT _ _ _ => True

lemma checkCT (hp : 1 ≤ p) (g : CliffordTGate d) : ctChecked p g := by
  cases g with
  | H i =>
    rw [ctChecked, ← retainedHadamardEntry_eq]
    exact checked hp (Or.inl rfl) (mat1OfQubit_mem_unitary hadamard1Mat_mem_unitary_sh)
      (decodeDyadicMat_roundNearest_err _ _)
  | T i =>
    rw [ctChecked, ← (retainedPhaseEntry_eq _).1]
    exact checked hp (Or.inl rfl) (mat1OfQubit_mem_unitary tGate1Mat_mem_unitary_sh)
      (decodeDyadicMat_roundNearest_err _ _)
  | Tdag i =>
    rw [ctChecked, ← (retainedPhaseEntry_eq _).2]
    exact checked hp (Or.inl rfl) (mat1OfQubit_mem_unitary tDagGate1Mat_mem_unitary_sh)
      (decodeDyadicMat_roundNearest_err _ _)
  | CNOT => trivial

def valid (p : ℕ) : RetainedPlan B n → Prop
  | .exactCT _ => True
  | .controlled _ _ _ w => ∀ g ∈ w, ctChecked p g
  | .request (k:=k) _ r => Checked p (r.entries (finiteEntryBits (k+1) p))
  | .compose x y => valid p x ∧ valid p y
  | .adjoint x => valid p x

def ctExtra (p : ℕ) : CliffordTGate d → ℕ
  | .CNOT _ _ _ => 0
  | _ => cost 2 p

def extra (p : ℕ) : RetainedPlan B n → ℕ
  | .exactCT _ => 0
  | .controlled _ _ _ w => (w.map (ctExtra p)).sum
  | .request (k:=k) _ _ => cost (k+1) p
  | .compose x y => extra p x + extra p y
  | .adjoint x => extra p x

lemma prec_le (q p : ℕ) : p ≤ structuralSKBitOps q p := by
  have hw : p ≤ finiteWorkBits q p + 16 := by unfold finiteWorkBits finiteGatePrecBits; omega
  have h := hw.trans (Nat.le_mul_of_pos_left _ (show 0 < 32 * (2 ^ q)^2 by positivity))
  unfold structuralSKBitOps skSramOverhead finiteBitOps
  dsimp only
  omega

def Tariff (T F : ℕ) : Prop := ∀ q p, q ≤ 4 → p ≤ T → cost q p ≤ F

theorem tariff : ∃ A e : ℕ, ∀ T, Tariff T (A*(T+1)^e) := by
  obtain ⟨A,e,h⟩ := bitCap_uniform 4
  let K := kControlled 1 2 * 65
  refine ⟨8192*(K+16)^3+A,3+e,?_⟩
  intro T q p hq hp
  have hv : wireVol (finiteEntryBits q p) ≤ K * (T+1)^1 := by
    unfold wireVol K finiteEntryBits
    rw [pow_one, mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [add_mul]
  exact Nat.add_le_add ((bound_cubic hv).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))))
    ((h q p hq).trans (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (show p+1 ≤ T+1 by omega) _).trans
        (Nat.pow_le_pow_right (by omega) (by omega)))))

variable {F : ℕ}
lemma ct_le (hp : 1 ≤ p) (hf : Tariff T F)
    (w : List (CliffordTGate d)) (ht : retainedCTWork p w ≤ T) :
    (w.map (ctExtra p)).sum ≤ retainedCTWork p w * F := by
  induction w with
  | nil => simp
  | cons g w ih =>
    change retainedCTGateWork p g + retainedCTWork p w ≤ T at ht
    change ctExtra p g + (w.map (ctExtra p)).sum ≤
      (retainedCTGateWork p g + retainedCTWork p w) * F
    rw [add_mul]
    refine Nat.add_le_add ?_ (ih (by omega))
    have h : structuralSKBitOps 2 p ≤ T → cost 2 p ≤ structuralSKBitOps 2 p * F :=
      fun hb => (hf 2 p (by decide) ((prec_le _ _).trans hb)).trans
        (Nat.le_mul_of_pos_left _ (hp.trans (prec_le _ _)))
    cases g <;> simp only [ctExtra, retainedCTGateWork] at * <;> first | exact Nat.zero_le _ | exact h (by omega)

theorem leaf (hf : Tariff T F) (ht : retainedUnitCap p B ≤ T) (hp : 1 ≤ p) (c : Fin n) (e : Fin d ↪ Fin n) (hd : ∀ i, c ≠ e i)
    {g : LocalGate d} (hg : RetainedLeaf B g) :
    ∃ r : RetainedPlan B n, r.word p =
      compiledCtrlLocalGateWord unconditionalFiniteSynthSpec p c e hd g ∧
      r.work p ≤ retainedUnitCap p B ∧ valid p r ∧ extra p r ≤ retainedUnitCap p B * F := by
  have hs := (prec_le 2 p).trans (RetainedSynth.skCap_le (by decide : 2 ≤ 4) hp le_rfl)
  have hpu : p ≤ retainedUnitCap p B := by unfold retainedUnitCap; omega
  have hb (q : ℕ) (hq : q ≤ 4) : cost q p ≤ retainedUnitCap p B * F :=
    (hf q p hq (hpu.trans ht)).trans (Nat.le_mul_of_pos_left _ (hp.trans hpu))
  cases hg with
  | @ratio u v h i U hu he =>
    exact ⟨.request (pairEmb c (e i) (hd i)) (.ratio u v h), by
        simp only [RetainedPlan.word, RetainedRequest.entries, compiledCtrlLocalGateWord],
      RetainedRequest.cost _ hp _, by rw [valid, RetainedRequest.entries]; exact checked hp (Or.inl rfl) hu (he _), hb 2 (by decide)⟩
  | @out u v z₀ z₁ h i U hu he =>
    exact ⟨.request (pairEmb c (e i) (hd i)) (.out u v z₀ z₁ h), by
        simp only [RetainedPlan.word, RetainedRequest.entries, compiledCtrlLocalGateWord],
      RetainedRequest.cost _ hp _, by rw [valid, RetainedRequest.entries]; exact checked hp (Or.inl rfl) hu (he _), hb 2 (by decide)⟩
  | @flip i U hu he =>
    exact ⟨.request (pairEmb c (e i) (hd i)) .flip, by
        simp only [RetainedPlan.word, RetainedRequest.entries, compiledCtrlLocalGateWord],
      RetainedRequest.cost _ hp _, by rw [valid, RetainedRequest.entries]; exact checked hp (Or.inl rfl) hu (he _), hb 2 (by decide)⟩
  | @scaled Q m h hm i j hij U hu he =>
    exact ⟨.request (tripleEmb c (e i) (e j) (hd i) (hd j) (e.injective.ne hij)) (.scaled Q m h hm), by
        simp only [RetainedPlan.word, RetainedRequest.entries, compiledCtrlLocalGateWord],
      RetainedRequest.cost _ hp _, by rw [valid, RetainedRequest.entries]; exact checked hp (Or.inr rfl) hu (he _), hb 3 (by decide)⟩

variable {G t : ℕ} {δ : ℝ} {U : RetainedMat d} {w : List (CliffordTGate d)}

theorem replay (hf : Tariff T F) (h : FiniteTrace p B G δ U w t) (ht : t ≤ T) :
    ∃ r : RetainedPlan B d, r.word p = w ∧ r.work p ≤ t ∧ valid p r ∧ extra p r ≤ t*F := by
  induction h with
  | exactCT he => exact ⟨.exactCT _,rfl,le_rfl,True.intro,Nat.zero_le _⟩
  | compiledCT hp c e hd v =>
    have hs := retainedCTRun_spec p hp c e hd v (fun _ => false)
      (sramInitState 3 0 _ Fin.elim0)
    exact ⟨.controlled c e hd v,hs.1,hs.2.1,fun g _ => checkCT hp g,ct_le hp hf v ht⟩
  | localGate hp c e hd g hg => exact leaf hf ht hp c e hd hg
  | mul _ _ _ ih ik =>
    obtain ⟨x,hx,hxc,hxv,hxe⟩ := ih (by omega)
    obtain ⟨y,hy,hyc,hyv,hye⟩ := ik (by omega)
    exact ⟨.compose x y,by rw [RetainedPlan.word,hx,hy],Nat.add_le_add hxc hyc,
      ⟨hxv,hyv⟩,by rw [extra,add_mul]; exact Nat.add_le_add hxe hye⟩
  | adjoint _ ih =>
    obtain ⟨x,hx,hxc,hxv,hxe⟩ := ih ht
    exact ⟨.adjoint x,by rw [RetainedPlan.word,hx],hxc,hxv,hxe⟩
  | mono _ _ _ ih => exact ih ht

end RetainedReplay
end WUP.GeneralTomography

