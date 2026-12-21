import WUP.GeneralTomography.StructuralRetainedBE
import WUP.GeneralTomography.StructuralRetainedRatio
import WUP.GeneralTomography.StructuralFiniteRetainedCTCost

/-! Finite synthesis derivations for controlled retained block encodings. -/
noncomputable section
namespace WUP.GeneralTomography
open BigOperators Matrix WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1000000

/-- Only the prescribed integer entry generators are admitted at rotation leaves. -/
inductive RetainedLeaf (B : ℕ) {d : ℕ} : LocalGate d → Prop where
  | ratio (u v : ℕ) (h : u+v < 2^B) {i U hu he} :
      RetainedLeaf B (.one i U hu (fun b => rySqrtRatioEntryMat b u v) he)
  | out (u v : ℕ) (z₀ z₁ : RetainedPhase) (h : u+v < 2^B) {i U hu he} :
      RetainedLeaf B (.one i U hu (retainedOutEntry u v z₀ z₁) he)
  | flip {i U hu he} : RetainedLeaf B (.one i U hu retainedXEntry he)
  | scaled (Q m : ℕ) (h : Q^2 < 2^B) (hm : m ≤ Q^2) {i j hij U hu he} :
      RetainedLeaf B (.two i j hij U hu (retainedScaledRotEntry Q m) he)

def retainedUnitCap (p B : ℕ) :=
  1 + RetainedSynth.skCap p + 128 * 300 * (2*(p+64)+B+40)^2

abbrev RetainedMat (n : ℕ) := Matrix (QubitVec n) (QubitVec n) ℂ
def RApprox {n : ℕ} (U : RetainedMat n) (w : List (CliffordTGate n)) (δ : ℝ) :=
  ∃ φ : ℝ, ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w - U‖ ≤ δ

/-- The last index accumulates synthesis work along the actual compiler derivation.
Exact leaves require an exact phase identity, including on dirty inputs. -/
inductive FiniteTrace (p B : ℕ) : ℕ → ℝ → {n : ℕ} → RetainedMat n →
    List (CliffordTGate n) → ℕ → Prop where
  | exactCT {n} {U : RetainedMat n} {w} (h : RApprox U w 0) :
      FiniteTrace p B w.length 0 U w w.length
  | compiledCT {n d} (hp : 1 ≤ p) (c : Fin n) (e : Fin d ↪ Fin n) (hd : ∀ i, c ≠ e i)
      (v : List (CliffordTGate d)) :
      FiniteTrace p B (v.length * ctrlCTGateMaxLen unconditionalFiniteSynthSpec p)
        (v.length * 2^(-(p:ℝ))) (ctrlEmbeddedMat c e (evalCliffordTWord v))
        (compiledCtrlCliffordTWord unconditionalFiniteSynthSpec p c e hd v) (retainedCTWork p v)
  | localGate {n d} (hp : 1 ≤ p) (c : Fin n) (e : Fin d ↪ Fin n) (hd : ∀ i, c ≠ e i)
      (g : LocalGate d) (hg : RetainedLeaf B g) :
      FiniteTrace p B (ctrlLocalGateCount unconditionalFiniteSynthSpec p) (2^(-(p:ℝ)))
        (ctrlEmbeddedMat c e (evalLocalGate g))
        (compiledCtrlLocalGateWord unconditionalFiniteSynthSpec p c e hd g) (retainedUnitCap p B)
  | mul {n G H δ ε t s} {U V : RetainedMat n} {w v}
      (h : FiniteTrace p B G δ U w t) (k : FiniteTrace p B H ε V v s)
      (hv : V ∈ Matrix.unitaryGroup _ ℂ) :
      FiniteTrace p B (G+H) (δ+ε) (U*V) (w++v) (t+s)
  | adjoint {n G δ t} {U : RetainedMat n} {w} (h : FiniteTrace p B G δ U w t) :
      FiniteTrace p B G δ Uᴴ (adjointCliffordTWord w) t
  | mono {n G H δ ε t} {U : RetainedMat n} {w} (h : FiniteTrace p B G δ U w t)
      (hg : G ≤ H) (he : δ ≤ ε) : FiniteTrace p B H ε U w t

def GeneratedCtrl (p B G : ℕ) (δ : ℝ) {n : ℕ} (U : RetainedMat n)
    (w : List (CliffordTGate n)) : Prop := ∃ t, FiniteTrace p B G δ U w t

structure FiniteRetainedCtrl {d : ℕ} (p B G : ℕ) (δ : ℝ) (U : RetainedMat d) : Prop where
  unitary : U ∈ Matrix.unitaryGroup (QubitVec d) ℂ
  word : ∀ {N : ℕ} (ctrl : Fin N) (emb : Fin d ↪ Fin N) (_hd : ∀ i, ctrl ≠ emb i),
    ∃ w : List (CliffordTGate N), GeneratedCtrl p B G δ (ctrlEmbeddedMat ctrl emb U) w

def FiniteRetainedBE {d : ℕ} (p B a G : ℕ) (δ : ℝ) (A : RetainedMat d) : Prop :=
  ∃ U : RetainedMat (a + d), FiniteRetainedCtrl p B G δ U ∧
    ∀ x y, U (splitAddEquiv a d (0, x)) (splitAddEquiv a d (0, y)) = A x y

variable {p B G H a b d D : ℕ} {δ ε : ℝ} {U V : RetainedMat d}
  {w v : List (CliffordTGate d)}

theorem FiniteTrace.spec {t : ℕ} (h : FiniteTrace p B G δ U w t) :
    w.length ≤ G ∧ RApprox U w δ ∧ t ≤ G * retainedUnitCap p B := by
  induction h with
  | exactCT he =>
    exact ⟨le_rfl,he,Nat.le_mul_of_pos_right _ (by unfold retainedUnitCap; omega)⟩
  | compiledCT hp c e hd v =>
    obtain ⟨hl,he⟩ := evalCliffordTWord_compiledCtrlCliffordTWord
      unconditionalFiniteSynthSpec p hp c e hd v
    exact ⟨hl,he,(retainedCTWork_le p hp v).trans (Nat.mul_le_mul_left _ (Nat.le_add_right ..))⟩
  | localGate hp c e hd g hg =>
    obtain ⟨hl,_,he⟩ := evalCliffordTWord_compiledCtrlLocalGate
      unconditionalFiniteSynthSpec p hp c e hd g
    refine ⟨hl,he,Nat.le_mul_of_pos_left _ ?_⟩
    apply lt_of_lt_of_le _ (le_max_left _ _)
    change 0 < finiteGateCount 2 p
    unfold finiteGateCount
    positivity
  | mul _ _ hv ih ik =>
    obtain ⟨hl,⟨φ,he⟩,hc⟩ := ih
    obtain ⟨hl',⟨ψ,he'⟩,hc'⟩ := ik
    refine ⟨by rw [List.length_append]; exact Nat.add_le_add hl hl',
      ⟨φ+ψ,(phase_word_mul_sub_le _ _ φ ψ hv).trans (add_le_add he he')⟩,?_⟩
    rw [Nat.add_mul]; exact Nat.add_le_add hc hc'
  | adjoint _ ih =>
    obtain ⟨hl,⟨φ,he⟩,hc⟩ := ih
    refine ⟨by rwa [adjointCliffordTWord_length],⟨-φ,?_⟩,hc⟩
    rwa [phase_word_adjoint_sub_le]
  | mono _ hg he ih =>
    obtain ⟨hl,⟨φ,ha⟩,hc⟩ := ih
    exact ⟨hl.trans hg,⟨φ,ha.trans he⟩,hc.trans (Nat.mul_le_mul_right _ hg)⟩

namespace GeneratedCtrl
theorem sound (h : GeneratedCtrl p B G δ U w) :
    w.length ≤ G ∧ ∃ φ : ℝ, ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w - U‖ ≤ δ :=
  let s := h.choose_spec.spec
  ⟨s.1,s.2.1⟩

theorem work (h : GeneratedCtrl p B G δ U w) :
    ∃ t, FiniteTrace p B G δ U w t ∧ t ≤ G * retainedUnitCap p B :=
  ⟨_,h.choose_spec,h.choose_spec.spec.2.2⟩

theorem mono (h : GeneratedCtrl p B G δ U w) (hg : G ≤ H) (he : δ ≤ ε) :
    GeneratedCtrl p B H ε U w := ⟨_,h.choose_spec.mono hg he⟩

theorem of_exact (hl : w.length ≤ G) (he : RApprox U w 0) :
    GeneratedCtrl p B G 0 U w := ⟨_,(FiniteTrace.exactCT he).mono hl le_rfl⟩

theorem literal (p B : ℕ) (w : List (CliffordTGate d)) :
    GeneratedCtrl p B w.length 0 (evalCliffordTWord w) w :=
  of_exact le_rfl ⟨0, by simp⟩

theorem mul (h : GeneratedCtrl p B G δ U w) (k : GeneratedCtrl p B H ε V v)
    (hv : V ∈ Matrix.unitaryGroup _ ℂ) : GeneratedCtrl p B (G+H) (δ+ε) (U*V) (w++v) :=
  ⟨_,h.choose_spec.mul k.choose_spec hv⟩

theorem adjoint (h : GeneratedCtrl p B G δ U w) :
    GeneratedCtrl p B G δ Uᴴ (adjointCliffordTWord w) := ⟨_,h.choose_spec.adjoint⟩
end GeneratedCtrl

theorem FiniteRetainedCtrl.toRetainedCtrl (h : FiniteRetainedCtrl p B G δ U) :
    RetainedCtrl G δ U where
  unitary := h.unitary
  word := by
    intro N c e hd
    obtain ⟨w,hw⟩ := h.word c e hd
    exact ⟨w,hw.sound⟩

theorem FiniteRetainedCtrl.of_exact (h : RetainedCtrl G 0 U) :
    FiniteRetainedCtrl p B G 0 U where
  unitary := h.unitary
  word := by
    intro N c e hd
    obtain ⟨w,hl,he⟩ := h.word c e hd
    exact ⟨w,GeneratedCtrl.of_exact hl he⟩

theorem FiniteRetainedCtrl.mono (h : FiniteRetainedCtrl p B G δ U) (hg : G ≤ H) (he : δ ≤ ε) :
    FiniteRetainedCtrl p B H ε U where
  unitary := h.unitary
  word := by
    intro N c e hd
    obtain ⟨w,hw⟩ := h.word c e hd
    exact ⟨w,hw.mono hg he⟩

theorem FiniteRetainedCtrl.of_word (p B : ℕ) (hp : 1 ≤ p) (w : List (CliffordTGate d))
    {G : ℕ} (hw : w.length ≤ G) :
    FiniteRetainedCtrl p B (G * ctrlCTGateMaxLen unconditionalFiniteSynthSpec p)
      ((G:ℝ) * 2^(-(p:ℝ))) (evalCliffordTWord w) where
  unitary := evalCliffordTWord_mem_unitary w
  word := by
    intro N c e hd
    exact ⟨_,_,(FiniteTrace.compiledCT hp c e hd w).mono (Nat.mul_le_mul_right _ hw)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hw) (by positivity))⟩

theorem FiniteRetainedCtrl.localGate (p B : ℕ) (hp : 1 ≤ p) (g : LocalGate d)
    (hg : RetainedLeaf B g) :
    FiniteRetainedCtrl p B (ctrlLocalGateCount unconditionalFiniteSynthSpec p)
      (2^(-(p:ℝ))) (evalLocalGate g) where
  unitary := evalLocalGate_mem_unitary g
  word := by
    intro N c e hd
    exact ⟨_,_,FiniteTrace.localGate hp c e hd g hg⟩

theorem FiniteRetainedBE.toRetainedBE (h : FiniteRetainedBE p B a G δ U) :
    RetainedBE a G δ U := by
  obtain ⟨W,hW,hz⟩ := h
  exact ⟨W,hW.toRetainedCtrl,hz⟩

theorem FiniteRetainedBE.of_exact (h : RetainedBE a G 0 U) :
    FiniteRetainedBE p B a G 0 U := by
  obtain ⟨W,hW,hz⟩ := h
  exact ⟨W,.of_exact hW,hz⟩

theorem FiniteRetainedBE.mono (h : FiniteRetainedBE p B a G δ U) (hg : G ≤ H) (he : δ ≤ ε) :
    FiniteRetainedBE p B a H ε U := by
  obtain ⟨W,hW,hz⟩ := h
  exact ⟨W,hW.mono hg he,hz⟩

theorem FiniteRetainedCtrl.mul (h : FiniteRetainedCtrl p B G δ U)
    (k : FiniteRetainedCtrl p B H ε V) :
    FiniteRetainedCtrl p B (G+H) (δ+ε) (U*V) where
  unitary := Submonoid.mul_mem _ h.unitary k.unitary
  word := by
    intro N c e hd
    obtain ⟨w,hw⟩ := h.word c e hd
    obtain ⟨v,hv⟩ := k.word c e hd
    rw [ctrlEmbeddedMat_mul c e hd]
    exact ⟨_,hw.mul hv (ctrlEmbeddedMat_mem_unitary c e hd k.unitary)⟩

lemma FiniteRetainedCtrl.lift (hU : FiniteRetainedCtrl p B G δ U) (f : Fin d ↪ Fin D) :
    FiniteRetainedCtrl p B G δ (liftSubsetMat f U) where
  unitary := liftSubsetMat_mem_unitary f hU.unitary
  word := by
    intro N ctrl emb hd
    have he : ctrlEmbeddedMat ctrl (f.trans emb) U =
        ctrlEmbeddedMat ctrl emb (liftSubsetMat f U) := by
      ext y x
      simp only [ctrlEmbeddedMat, liftSubsetMat]
      have hiff : (∀ j, j ∉ Set.range (f.trans emb) → y j = x j) ↔
            ((∀ j, j ∉ Set.range emb → y j = x j) ∧
             (∀ i, i ∉ Set.range f → y (emb i) = x (emb i))) := by
          constructor
          · intro h
            refine ⟨fun j hj => h j (fun ⟨r, hr⟩ => hj ⟨f r, hr⟩),
              fun i hi => h (emb i) (fun ⟨r, hr⟩ => hi ⟨r, emb.injective hr⟩)⟩
          · rintro ⟨h_out, h_in⟩ j hj
            by_cases hj' : j ∈ Set.range emb
            · obtain ⟨i, rfl⟩ := hj'
              exact h_in i (fun ⟨r, hr⟩ => hj ⟨r, by simpa using congrArg emb hr⟩)
            · exact h_out j hj'
  

      simp only [hiff, ite_and]
      rfl
    rw [← he]
    exact hU.word ctrl (f.trans emb) (fun i => hd (f i))

lemma FiniteRetainedCtrl.adjoint (h : FiniteRetainedCtrl p B G δ U) : FiniteRetainedCtrl p B G δ Uᴴ where
  unitary := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp h.unitary
  word := by
    intro N c e hd
    obtain ⟨w, hw⟩ := h.word c e hd
    have he : ctrlEmbeddedMat c e Uᴴ = (ctrlEmbeddedMat c e U)ᴴ := by
      ext x y
      simp only [ctrlEmbeddedMat, ← liftSubsetMat_conjTranspose, Matrix.conjTranspose_apply]
      simp [and_comm, eq_comm, apply_ite (starRingEnd ℂ)]
    rw [he]
    exact ⟨_,hw.adjoint⟩

lemma FiniteRetainedBE.adjoint (h : FiniteRetainedBE p B a G δ U) : FiniteRetainedBE p B a G δ Uᴴ := by
  obtain ⟨W,hW,hz⟩ := h
  exact ⟨Wᴴ,hW.adjoint, fun x y => congrArg star (hz y x)⟩


lemma FiniteRetainedCtrl.cast (h : FiniteRetainedCtrl p B G δ U) (he : D = d) :
    FiniteRetainedCtrl p B G δ (fun x y : QubitVec D =>
      U (fun i => x (Fin.cast he.symm i)) (fun i => y (Fin.cast he.symm i))) := by
  subst D
  exact h

lemma FiniteRetainedBE.of_ctrl (h : FiniteRetainedCtrl p B G δ U) : FiniteRetainedBE p B 0 G δ U := by
  refine ⟨_,h.cast (Nat.zero_add d), ?_⟩
  intro x y
  have he (v : QubitVec d) :
      (fun i => splitAddEquiv 0 d (0,v) (Fin.cast (Nat.zero_add d).symm i)) = v := by
    funext i
    simp [splitAddEquiv]
  rw [he, he]

lemma FiniteRetainedBE.drop {A : Matrix (QubitVec (b+d)) (QubitVec (b+d)) ℂ}
    (h : FiniteRetainedBE p B a G δ A) :
    FiniteRetainedBE p B (a+b) G δ (fun x y : QubitVec d =>
      A (splitAddEquiv b d (0,x)) (splitAddEquiv b d (0,y))) := by
  obtain ⟨W,hW,hz⟩ := h
  refine ⟨_,hW.cast (Nat.add_assoc a b d), ?_⟩
  intro x y
  have he (v : QubitVec d) :
      (fun i => splitAddEquiv (a+b) d (0,v) (Fin.cast (Nat.add_assoc a b d).symm i)) =
        splitAddEquiv a (b+d) (0,splitAddEquiv b d (0,v)) := by
    funext i
    simp only [splitAddEquiv, Equiv.coe_fn_mk, Fin.val_cast, Pi.zero_apply]
    split_ifs <;> first | rfl | omega | congr 1; apply Fin.ext; simp; omega
  rw [he,he,hz]


lemma FiniteRetainedBE.lift (h : FiniteRetainedBE p B a G δ U) (f : Fin d ↪ Fin D) :
    FiniteRetainedBE p B a G δ (liftSubsetMat f U) := by
  obtain ⟨W,hW,hz⟩ := h
  refine ⟨_,hW.lift (retainedSumEmb (Function.Embedding.refl _) f), ?_⟩
  intro x y
  simp only [liftSubsetMat, retained_split_restrict]
  apply if_congr
  · exact (retainedOut_sum (Function.Embedding.refl (Fin a)) f 0 0 x y).trans (and_iff_right (retainedOut_refl _ _))
  · exact hz _ _
  · rfl


lemma FiniteRetainedBE.mul (h : FiniteRetainedBE p B a G δ U) (k : FiniteRetainedBE p B b H ε V) :
    FiniteRetainedBE p B (a+b) (G+H) (δ+ε) (U * V) := by
  obtain ⟨W,hW,hz⟩ := h
  obtain ⟨T,hT,ht⟩ := k
  refine ⟨_, (hW.lift (retainedSumEmb (retainedLeft a b) (Function.Embedding.refl _))).mul
    (hT.lift (retainedSumEmb (retainedRight a b) (Function.Embedding.refl _))), ?_⟩
  intro x y
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp (splitAddEquiv (a+b) d),
    Fintype.sum_prod_type, ← Equiv.sum_comp (splitAddEquiv a b), Fintype.sum_prod_type,
    ← retained_split_zero a b]
  simp only [liftSubsetMat, retainedOut_iff, retainedOut_sum, retainedOut_left,
    retainedOut_right, retainedOut_refl, and_true, retained_split_restrict, retained_left_comp,
    retained_right_comp, retained_refl_comp]
  simp [ite_mul, mul_ite, hz, ht]










