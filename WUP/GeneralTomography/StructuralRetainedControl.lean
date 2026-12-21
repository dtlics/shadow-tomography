import WUP.GeneralTomography.StructuralRetainedBE
import WUP.GeneralTomography.StructuralRetainedHead

/-! Controlled zero blocks using one flag. The outer control is required only
on the two CNOTs, since the other gates cancel for any initial flag value. -/
noncomputable section
namespace WUP.GeneralTomography
open BigOperators Matrix WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator

-- Local versions of the private conjugation and Toffoli lemmas in
-- CompiledEffectsPeeling and PaperClaimsClosureSweep.
private lemma ctl_neg {α : Type} {p : Prop} [Decidable p] (h : ¬p) (a b : α) :
    (if p then a else b) = b := by
  split_ifs; rfl
private lemma liftSubsetMat_conj_ctrlEmbeddedMat {d N : ℕ}
    (ctrl : Fin N) (emb : Fin d ↪ Fin N) (hctrl : ∀ r, ctrl ≠ emb r)
    {P : Matrix (QubitVec d) (QubitVec d) ℂ} (hP : P ∈ Matrix.unitaryGroup (QubitVec d) ℂ)
    (M : Matrix (QubitVec d) (QubitVec d) ℂ) :
    (liftSubsetMat emb P)ᴴ * ctrlEmbeddedMat ctrl emb M * liftSubsetMat emb P =
      ctrlEmbeddedMat ctrl emb (Pᴴ * M * P) := by
  have hP_comm : ∀ (y x : QubitVec N), y ctrl ≠ x ctrl → liftSubsetMat emb P y x = 0 := fun y x hne => by
    simp only [liftSubsetMat]
    rw [ctl_neg (fun h => hne (h ctrl (fun ⟨r, hr⟩ => hctrl r hr.symm)))]
  have hP_adj_comm : ∀ (y x : QubitVec N), y ctrl ≠ x ctrl → (liftSubsetMat emb P)ᴴ y x = 0 := fun y x hne => by
    rw [Matrix.conjTranspose_apply, hP_comm x y (Ne.symm hne), star_zero]
  have hPu : (liftSubsetMat emb P)ᴴ * liftSubsetMat emb P = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (liftSubsetMat_mem_unitary emb hP)
  ext y x
  rw [Matrix.mul_apply]
  by_cases h1 : y ctrl = 1 ∧ x ctrl = 1
  · simp only [ctrlEmbeddedMat, h1, and_self, ↓reduceIte]
    rw [← liftSubsetMat_mul, ← liftSubsetMat_mul, ← liftSubsetMat_conjTranspose, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : z ctrl = 1
    · congr 1
      simp only [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hw : w ctrl = 1
      · simp [ctrlEmbeddedMat, hw, hz]
      · rw [hP_adj_comm y w (by rw [h1.1]; exact Ne.symm hw), zero_mul, zero_mul]
    · rw [hP_comm z x (by rw [h1.2]; exact hz), mul_zero, mul_zero]
  · simp only [ctrlEmbeddedMat, h1, ↓reduceIte]
    by_cases hx1 : x ctrl = 1
    · have hy0 : y ctrl ≠ 1 := fun hy1 => h1 ⟨hy1, hx1⟩
      have hne : y ≠ x := fun h => hy0 (h ▸ hx1)
      rw [ctl_neg hne]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hz : z ctrl = 1
      · rw [Matrix.mul_apply, Finset.sum_eq_zero (fun w _ => ?_), zero_mul]
        by_cases hw : w ctrl = 1
        · rw [hP_adj_comm y w (by rw [hw]; exact hy0), zero_mul]
        · have hne_wz : w ≠ z := fun h => hw (h ▸ hz)
          simp [ctrlEmbeddedMat, hw, hne_wz]
      · rw [hP_comm z x (by rw [hx1]; exact hz), mul_zero]
    · have heq_id : ∑ z : QubitVec N,
          ((liftSubsetMat emb P)ᴴ * ctrlEmbeddedMat ctrl emb M) y z * liftSubsetMat emb P z x =
          ((liftSubsetMat emb P)ᴴ * liftSubsetMat emb P) y x := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hz : z ctrl = 1
        · rw [hP_comm z x (fun h => hx1 (h ▸ hz)), mul_zero, mul_zero]
        · congr 1
          rw [Matrix.mul_apply, Finset.sum_eq_single z]
          · simp [ctrlEmbeddedMat, hz]
          · intro w _ hwz; simp [ctrlEmbeddedMat, hz, hwz]
          · simp
      rw [heq_id, hPu, Matrix.one_apply]
private lemma toffoli_eq_ctrlEmbedded_cnot {d N : ℕ} (ctrl : Fin N) (emb : Fin d ↪ Fin N)
    (hctrl : ∀ r, ctrl ≠ emb r) (i j : Fin d) (hne : i ≠ j) :
    evalCliffordTWord (toffoliWord ctrl (emb i) (emb j) (hctrl i) (hctrl j) (emb.injective.ne hne)) =
      ctrlEmbeddedMat ctrl emb (cnotQubitGate i j) := by
  rw [evalCliffordTWord_toffoli]
  ext x y
  have htof : toffoliEquiv ctrl (emb i) (emb j) (hctrl j) (emb.injective.ne hne) y =
      Function.update y (emb j) (if y ctrl = 1 ∧ y (emb i) = 1 then 1 - y (emb j) else y (emb j)) := by
    funext u; unfold toffoliEquiv; by_cases hu : u = emb j <;> simp [hu]
  unfold permMat ctrlEmbeddedMat
  unfold liftSubsetMat cnotQubitGate
  rw [htof]
  dsimp only
  by_cases h1 : x ctrl = 1 ∧ y ctrl = 1
  · rw [ite_eq_left h1]
    have hiff : x = Function.update y (emb j) (if y ctrl = 1 ∧ y (emb i) = 1 then 1 - y (emb j) else y (emb j)) ↔
        ((∀ u : Fin N, u ∉ Set.range emb → x u = y u) ∧
          (∀ r : Fin d, r ≠ j → x (emb r) = y (emb r)) ∧
          x (emb j) = if y (emb i) = 1 then 1 - y (emb j) else y (emb j)) := by
      constructor
      · intro hx; subst hx
        refine ⟨fun u hu => Function.update_of_ne (fun h => hu ⟨j, h.symm⟩) _ _,
          fun r hr => Function.update_of_ne (emb.injective.ne hr) _ _, ?_⟩
        simp [h1.2]
      · rintro ⟨ho, hr, hj⟩
        funext u
        by_cases huj : u = emb j
        · subst huj; simp [h1.2, hj]
        · rw [Function.update_of_ne huj]
          by_cases hue : u ∈ Set.range emb
          · obtain ⟨r, rfl⟩ := hue; exact hr r (fun h => huj (congrArg emb h))
          · exact ho u hue
    by_cases hx : x = Function.update y (emb j) (if y ctrl = 1 ∧ y (emb i) = 1 then 1 - y (emb j) else y (emb j))
    · have hp := hiff.mp hx
      rw [ite_eq_left hx, ite_eq_left hp.1, ite_eq_left ⟨hp.2.1, hp.2.2⟩]
    · rw [ite_eq_right hx]
      by_cases hoe : ∀ u : Fin N, u ∉ Set.range emb → x u = y u
      · rw [ite_eq_left hoe]
        have hnot : ¬ ((∀ r : Fin d, r ≠ j → x (emb r) = y (emb r)) ∧
            x (emb j) = if y (emb i) = 1 then 1 - y (emb j) else y (emb j)) :=
          fun h => hx (hiff.mpr ⟨hoe, h⟩)
        rw [ite_eq_right hnot]
      · rw [ite_eq_right hoe]
  · rw [ite_eq_right h1]
    by_cases hy1 : y ctrl = 1
    · have hx0 : x ctrl ≠ 1 := fun hx1 => h1 ⟨hx1, hy1⟩
      have hne1 : x ≠ y := fun h => hx0 (h ▸ hy1)
      have hne2 : x ≠ Function.update y (emb j) (if y ctrl = 1 ∧ y (emb i) = 1 then 1 - y (emb j) else y (emb j)) := by
        intro h; apply hx0
        have := congrFun h ctrl; rw [Function.update_of_ne (hctrl j), hy1] at this; exact this
      rw [ite_eq_right hne2, ite_eq_right hne1]
    · have hupd : Function.update y (emb j) (if y ctrl = 1 ∧ y (emb i) = 1 then 1 - y (emb j) else y (emb j)) = y := by
        rw [ite_eq_right (fun h => hy1 h.1)]; exact Function.update_eq_self _ _
      rw [hupd]

variable {a d n N G : ℕ} {δ : ℝ} {A : Matrix (QubitVec d) (QubitVec d) ℂ}

private lemma ctl_lift (f : Fin n) (e : Fin d ↪ Fin n) (E : Fin n ↪ Fin N) :
    liftSubsetMat E (ctrlEmbeddedMat f e A) = ctrlEmbeddedMat (E f) (e.trans E) A := by
  ext x y
  have ho : (∀ j, j ∉ Set.range (e.trans E) → x j = y j) ↔
      ((∀ j, j ∉ Set.range E → x j = y j) ∧
       (∀ i, i ∉ Set.range e → x (E i) = y (E i))) := by
    constructor
    · intro h
      exact ⟨fun j hj => h j (fun ⟨r, hr⟩ => hj ⟨e r, hr⟩),
        fun i hi => h (E i) (fun ⟨r, hr⟩ => hi ⟨r, E.injective hr⟩)⟩
    · rintro ⟨h₁,h₂⟩ j hj
      by_cases hj' : j ∈ Set.range E
      · obtain ⟨i, rfl⟩ := hj'
        exact h₂ i (fun ⟨r, hr⟩ => hj ⟨r, congrArg E hr⟩)
      · exact h₁ j hj'
  by_cases h : x (E f) = 1 ∧ y (E f) = 1
  · simp only [ctrlEmbeddedMat, liftSubsetMat, h, and_self, ↓reduceIte, ho, ite_and]
    rfl
  · have he := congrFun (congrFun (liftSubsetMat_one E) x) y
    simpa only [liftSubsetMat, Matrix.one_apply, ctrlEmbeddedMat, h, ↓reduceIte] using
      (show liftSubsetMat E (1 : Matrix (QubitVec n) (QubitVec n) ℂ) x y = (1 : Matrix (QubitVec N) (QubitVec N) ℂ) x y from he)

private lemma ctl_cnot (c f : Fin n) (hne : c ≠ f) :
    RetainedCtrl 15 0 (cnotQubitGate c f) where
  unitary := by
    rw [cnotQubitGate_eq_permMat c f hne, Matrix.mem_unitaryGroup_iff',
      Matrix.star_eq_conjTranspose, permMat_conjTranspose, permMat_mul,
      Equiv.self_trans_symm, permMat_one]
  word := by
    intro N k E hd
    refine ⟨toffoliWord k (E c) (E f) (hd c) (hd f) (E.injective.ne hne),
      (toffoliWord_length ..).le, 0, ?_⟩
    rw [toffoli_eq_ctrlEmbedded_cnot k E hd c f hne]
    simp

private lemma ctl_conjugate (h : RetainedCtrl G δ A) (f c : Fin n)
    (e : Fin d ↪ Fin n) (hf : ∀ i, f ≠ e i) (hne : c ≠ f) :
    let P := ctrlEmbeddedMat f e A
    RetainedCtrl (2*G+15) (2*δ) (Pᴴ * cnotQubitGate c f * P) := by
  intro P
  have hu := ctrlEmbeddedMat_mem_unitary f e hf h.unitary
  have hc := ctl_cnot c f hne
  have ha : Pᴴ ∈ Matrix.unitaryGroup (QubitVec n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hu
  refine ⟨Submonoid.mul_mem _ (Submonoid.mul_mem _ ha hc.unitary) hu, ?_⟩
  intro N k E hd
  obtain ⟨w,hw,φ,hp⟩ := h.word (E f) (e.trans E) (fun i => E.injective.ne (hf i))
  obtain ⟨v,hv,ψ,hq⟩ := hc.word k E hd
  refine ⟨adjointCliffordTWord w ++ v ++ w, by
    rw [List.length_append, List.length_append, adjointCliffordTWord_length]
    omega, -φ + ψ + φ, ?_⟩
  rw [← liftSubsetMat_conj_ctrlEmbeddedMat k E hd hu]
  rw [← ctl_lift] at hp
  refine (phase_word_mul_sub_le _ _ _ _ (liftSubsetMat_mem_unitary E hu)).trans ?_
  rw [two_mul]
  refine add_le_add ?_ hp
  refine (phase_word_mul_sub_le _ _ _ _
    (ctrlEmbeddedMat_mem_unitary k E hd hc.unitary)).trans ?_
  rw [phase_word_adjoint_sub_le]
  simpa using add_le_add hp hq



private lemma ctl_eval (f c : Fin n) (e : Fin d ↪ Fin n) (hne : c ≠ f)
    (U : Matrix (QubitVec d) (QubitVec d) ℂ) (x y : QubitVec n) (hy : y f = 0) :
    let P := ctrlEmbeddedMat f e U
    let C := cnotQubitGate c f
    let π := cnotEquiv c f hne
    (C * (Pᴴ * C * P)) x y = star (P (π y) (π x)) := by
  intro P C π
  have hcol (z : QubitVec n) : P z y = if z = y then 1 else 0 := by
    simp [P, ctrlEmbeddedMat, hy]
  rw [← Matrix.mul_assoc, Matrix.mul_apply]
  simp only [hcol, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  have he : C = permMat π := cnotQubitGate_eq_permMat _ _ hne
  have hs : C = (permMat π)ᴴ := by rw [permMat_conjTranspose]; exact he
  rw [← Matrix.mul_assoc]
  have hπ := permMat_conj_apply π Pᴴ x y
  rw [← hs, ← he] at hπ
  exact hπ

private lemma ctl_out {m : ℕ} (b c : Qubit) (x y : QubitVec m) :
    retainedOut (retainedTail m) (retainedCons m (b,x)) (retainedCons m (c,y)) ↔ b = c := by
  constructor
  · intro h
    exact h (retainedHead m) (fun ⟨i,hi⟩ => retainedHead_ne_tail i hi.symm)
  · intro h j hj
    rcases retainedHead_or_tail j with rfl | ⟨i,rfl⟩
    · exact h
    · exact (hj ⟨i,rfl⟩).elim

private lemma ctl_tail {m : ℕ} (b : Qubit) (x : QubitVec m) :
    retainedCons m (b,x) ∘ retainedTail m = x := funext (retainedCons_tail b x)

private def ctlState (a d : ℕ) (t b : Qubit) (x : QubitVec d) :=
  splitAddEquiv (1+a) (1+d) (retainedCons a (t,0), retainedCons d (b,x))

private def ctlFlag (a d : ℕ) := Fin.castAdd (1+d) (retainedHead a)
private def ctlData (a d : ℕ) := Fin.natAdd (1+a) (retainedHead d)

private lemma ctlFlag_ne : ctlData a d ≠ ctlFlag a d := by
  simp [ctlData, ctlFlag, retainedHead, Fin.ext_iff]

private lemma ctlFlag_out (i : Fin (a+d)) :
    ctlFlag a d ≠ retainedSumEmb (retainedTail a) (retainedTail d) i := by
  cases i using Fin.addCases with
  | left j =>
    have e : retainedSumEmb (retainedTail a) (retainedTail d) (Fin.castAdd d j) =
        Fin.castAdd (1+d) (retainedTail a j) := by simp [retainedSumEmb_apply]
    rw [e]
    intro h
    exact retainedHead_ne_tail j (Fin.ext (congrArg (fun i : Fin ((1+a)+(1+d)) => i.val) h))
  | right j =>
    have e : retainedSumEmb (retainedTail a) (retainedTail d) (Fin.natAdd a j) =
        Fin.natAdd (1+a) (retainedTail d j) := by simp [retainedSumEmb_apply]
    rw [e]
    intro h
    have hh := congrArg Fin.val h
    change 0 = 1 + a + (retainedTail d j).val at hh
    omega

private lemma ctlState_flag (t b : Qubit) (x : QubitVec d) :
    ctlState a d t b x (ctlFlag a d) = t := by
  simp [ctlState, ctlFlag, retained_split_left]

private lemma ctl_flip (b : Qubit) (x : QubitVec d) :
    cnotEquiv (ctlData a d) (ctlFlag a d) ctlFlag_ne (ctlState a d 0 b x) =
      ctlState a d b b x := by
  have hc : ctlState a d 0 b x (ctlData a d) = b := by
    simp [ctlState, ctlData, retained_split_right]
  funext i
  by_cases hi : i = ctlFlag a d
  · subst i
    simp only [cnotEquiv, Equiv.coe_fn_mk, ↓reduceIte, hc, ctlState_flag]
    fin_cases b <;> simp
  · simp only [cnotEquiv, Equiv.coe_fn_mk, hi, ↓reduceIte]
    cases i using Fin.addCases with
    | left j =>
      rcases retainedHead_or_tail j with rfl | ⟨k,rfl⟩
      · exact (hi rfl).elim
      · simp [ctlState, retained_split_left]
    | right j => simp [ctlState, retained_split_right]



private lemma ctl_block {U : Matrix (QubitVec (a+d)) (QubitVec (a+d)) ℂ}
    (hz : ∀ x y, U (splitAddEquiv a d (0,x)) (splitAddEquiv a d (0,y)) = Aᴴ x y)
    (b c : Qubit) (x y : QubitVec d) :
    star (ctrlEmbeddedMat (ctlFlag a d) (retainedSumEmb (retainedTail a) (retainedTail d)) U
      (ctlState a d c c y) (ctlState a d b b x)) =
      ctrlEmbeddedMat (retainedHead d) (retainedTail d) A
        (retainedCons d (b,x)) (retainedCons d (c,y)) := by
  rw [retainedCons_ctrl]
  simp only [ctrlEmbeddedMat, ctlState_flag]
  by_cases h : b = c
  · subst c
    by_cases hb : b = 1
    · simp only [hb, and_self, ↓reduceIte, ctlState, liftSubsetMat, retainedOut_iff,
        retainedOut_sum, ctl_out, retained_split_restrict, ctl_tail, hz,
        Matrix.conjTranspose_apply, star_star]
    · simp [hb, ctlState, Matrix.one_apply, eq_comm]
  · have hn : ¬ (c = 1 ∧ b = 1) := fun hc => h (hc.2.trans hc.1.symm)
    have he : ctlState a d c c y ≠ ctlState a d b b x :=
      fun e => h (by simpa only [ctlState_flag] using congrFun e.symm (ctlFlag a d))
    simp [he, h, hn]

/-- Add an active-high control with one private flag. -/
lemma RetainedBE.control (h : RetainedBE a G δ A) :
    RetainedBE (1+a) (2*G + 100) (2*δ)
      (ctrlEmbeddedMat (retainedHead d) (retainedTail d) A) := by
  obtain ⟨U,hu,hz⟩ := h.adjoint
  have hP := ctl_conjugate hu (ctlFlag a d) (ctlData a d)
    (retainedSumEmb (retainedTail a) (retainedTail d)) ctlFlag_out ctlFlag_ne
  have hw := (ctl_cnot _ _ ctlFlag_ne).mul hP
  rw [zero_add] at hw
  refine ⟨_, ⟨hw.unitary, ?_⟩, ?_⟩
  · intro N k E hd
    obtain ⟨w,hl,hφ⟩ := hw.word k E hd
    exact ⟨w, by omega, hφ⟩
  · intro u v
    obtain ⟨⟨b,x⟩,rfl⟩ := (retainedCons d).surjective u
    obtain ⟨⟨c,y⟩,rfl⟩ := (retainedCons d).surjective v
    have hzero : (0 : QubitVec (1+a)) = retainedCons a (0,0) :=
      (retained_split_zero 1 a).symm
    rw [hzero]
    refine (ctl_eval (ctlFlag a d) (ctlData a d) _ ctlFlag_ne U
      (ctlState a d 0 b x) (ctlState a d 0 c y) (ctlState_flag ..)).trans ?_
    simp only [ctl_flip]
    exact ctl_block hz b c x y

end WUP.GeneralTomography



