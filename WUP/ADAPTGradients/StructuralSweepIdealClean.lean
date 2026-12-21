import WUP.ADAPTGradients.PaperClaimsClosureSweep


open BigOperators Complex Matrix WUP.Foundations WUP.BlockEncoding WUP.WeakMeasurement WUP.GeneralTomography
open WUP.PauliTomography
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator

namespace WUP.ADAPTGradients

noncomputable section

set_option maxHeartbeats 1800000

def LayerMatrixImplements {n a_w : ℕ} (w : Matrix (QubitVec (n + a_w)) (QubitVec (n + a_w)) ℂ)
    (G_mat : Matrix (QubitVec n) (QubitVec n) ℂ) : Prop :=
  ∀ (x : QubitVec (n + a_w)) (y : QubitVec n),
    w x (joinDataWork y 0) =
      if (∀ j : Fin a_w, x ⟨n + j.val, by omega⟩ = 0) then G_mat (fun q => x ⟨q.val, by omega⟩) y else 0

private lemma ideal_clean_mul {m n a_w : ℕ}
    (A B : Matrix (QubitVec (sweepTotalQubits m n a_w)) (QubitVec (sweepTotalQubits m n a_w)) ℂ)
    (lbl : QubitVec (Nat.clog 2 m)) (flag : Qubit)
    (fA fB : QubitVec n → QubitVec n → ℂ)
    (hA : ∀ (x : QubitVec (sweepTotalQubits m n a_w)) (d : QubitVec n),
      A x (sweepPackClean m n a_w lbl flag d) =
        if ∃ d', x = sweepPackClean m n a_w lbl flag d' then
          fA (fun q => x (sweepDataEmb m n a_w q)) d
        else 0)
    (hB : ∀ (x : QubitVec (sweepTotalQubits m n a_w)) (d : QubitVec n),
      B x (sweepPackClean m n a_w lbl flag d) =
        if ∃ d', x = sweepPackClean m n a_w lbl flag d' then
          fB (fun q => x (sweepDataEmb m n a_w q)) d
        else 0) :
    ∀ (x : QubitVec (sweepTotalQubits m n a_w)) (d : QubitVec n),
      (A * B) x (sweepPackClean m n a_w lbl flag d) =
        if ∃ d', x = sweepPackClean m n a_w lbl flag d' then
          ∑ d_mid : QubitVec n, fA (fun q => x (sweepDataEmb m n a_w q)) d_mid * fB d_mid d
        else 0 := by
  intro x d
  rw [Matrix.mul_apply]
  let pack : QubitVec n → QubitVec (sweepTotalQubits m n a_w) := sweepPackClean m n a_w lbl flag
  have hpack_inj : Function.Injective pack := fun d₁ d₂ h => (sweepPackClean_inj m n a_w h).2.2
  have hsupp : ∀ z : QubitVec (sweepTotalQubits m n a_w),
      A x z * B z (pack d) =
        if z ∈ Finset.univ.image pack then A x z * B z (pack d) else 0 := fun z => by
    by_cases hz : z ∈ Finset.univ.image pack
    · simp [hz]
    · simp only [hz, ↓reduceIte]
      have hnex : ¬ ∃ d', z = pack d' := fun ⟨d', hd'⟩ => hz (Finset.mem_image.mpr ⟨d', Finset.mem_univ _, hd'.symm⟩)
      rw [hB z d, ite_eq_right hnex, mul_zero]
  rw [Finset.sum_congr rfl fun z _ => hsupp z]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image pack))]
  · rw [Finset.sum_image (fun d₁ _ d₂ _ h => hpack_inj h)]
    have hterm : ∀ d_mid : QubitVec n,
        (if pack d_mid ∈ Finset.univ.image pack then A x (pack d_mid) * B (pack d_mid) (pack d) else 0) =
          A x (pack d_mid) * fB d_mid d := fun d_mid => by
      rw [ite_eq_left (Finset.mem_image_of_mem pack (Finset.mem_univ d_mid))]
      rw [hB (pack d_mid) d, ite_eq_left ⟨d_mid, rfl⟩]
      have hdm : ∀ q : Fin n, pack d_mid (sweepDataEmb m n a_w q) = d_mid q := fun q =>
        (sweepPackClean_wires m n a_w lbl flag d_mid).2.2.2.2.1 q
      simp_rw [hdm]
    simp_rw [hterm]
    by_cases hex : ∃ d', x = pack d'
    · rw [ite_eq_left hex]
      refine Finset.sum_congr rfl fun d_mid _ => ?_
      rw [hA x d_mid, ite_eq_left hex]
    · rw [ite_eq_right hex]
      refine Finset.sum_eq_zero fun d_mid _ => ?_
      rw [hA x d_mid, ite_eq_right hex, zero_mul]
  · intro z _ hz; simp [hz]
private lemma ideal_embed_clean {m n a_w : ℕ}
    (w : Matrix (QubitVec (n + a_w)) (QubitVec (n + a_w)) ℂ) (G : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hG : LayerMatrixImplements w G)
    (lbl : QubitVec (Nat.clog 2 m)) (flag : Qubit)
    (x : QubitVec (sweepTotalQubits m n a_w)) (d : QubitVec n) :
    liftSubsetMat (sweepDataWorkEmb m n a_w) w x (sweepPackClean m n a_w lbl flag d) =
      if ∃ d', x = sweepPackClean m n a_w lbl flag d' then G (fun q => x (sweepDataEmb m n a_w q)) d else 0 := by
  unfold liftSubsetMat
  set y := sweepPackClean m n a_w lbl flag d
  have hyw := sweepPackClean_wires m n a_w lbl flag d
  have hy_dw : (fun r : Fin (n + a_w) => y (sweepDataWorkEmb m n a_w r)) = joinDataWork d (0 : QubitVec a_w) := by
    funext r
    unfold joinDataWork
    by_cases hr : r.val < n
    · rw [dite_eq_left hr]
      have h1 : sweepDataWorkEmb m n a_w r = sweepDataEmb m n a_w ⟨r.val, hr⟩ := by
        apply Fin.ext; rfl
      rw [h1]; exact hyw.2.2.2.2.1 ⟨r.val, hr⟩
    · rw [dite_eq_right hr]
      have h1 : sweepDataWorkEmb m n a_w r = sweepWorkWire m n a_w ⟨r.val - n, by have := r.isLt; omega⟩ := by
        apply Fin.ext; change Nat.clog 2 m + Nat.clog 2 m + 1 + 1 + r.val = Nat.clog 2 m + Nat.clog 2 m + 1 + 1 + n + (r.val - n)
        omega
      rw [h1]; exact hyw.2.2.2.2.2 ⟨r.val - n, by have := r.isLt; omega⟩
  rw [hy_dw, hG]
  have hclean_iff : ((∀ u : Fin (sweepTotalQubits m n a_w), u ∉ Set.range (sweepDataWorkEmb m n a_w) → x u = y u) ∧
      (∀ w_i : Fin a_w, x (sweepDataWorkEmb m n a_w ⟨n + w_i.val, by omega⟩) = 0)) ↔
      ∃ d' : QubitVec n, x = sweepPackClean m n a_w lbl flag d' := by
    constructor
    · rintro ⟨hout, hwk⟩
      refine ⟨fun q => x (sweepDataEmb m n a_w q), funext fun u => ?_⟩
      by_cases hu : u ∈ Set.range (sweepDataWorkEmb m n a_w)
      · rcases hu with ⟨r, rfl⟩
        by_cases hr : r.val < n
        · have h1 : sweepDataWorkEmb m n a_w r = sweepDataEmb m n a_w ⟨r.val, hr⟩ := Fin.ext rfl
          rw [h1, (sweepPackClean_wires m n a_w lbl flag _).2.2.2.2.1 ⟨r.val, hr⟩]
        · have h1 : sweepDataWorkEmb m n a_w r = sweepWorkWire m n a_w ⟨r.val - n, by have := r.isLt; omega⟩ := by
            apply Fin.ext; change Nat.clog 2 m + Nat.clog 2 m + 1 + 1 + r.val = Nat.clog 2 m + Nat.clog 2 m + 1 + 1 + n + (r.val - n)
            omega
          have h2 : r = ⟨n + (r.val - n), by have := r.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
          rw [h1, (sweepPackClean_wires m n a_w lbl flag _).2.2.2.2.2 ⟨r.val - n, by have := r.isLt; omega⟩]
          rw [← h1, h2]; exact hwk ⟨r.val - n, by have := r.isLt; omega⟩
      · rw [hout u hu]
        have hu_lt : u.val < Nat.clog 2 m + Nat.clog 2 m + 1 + 1 := by
          by_contra hge
          apply hu
          refine ⟨⟨u.val - (Nat.clog 2 m + Nat.clog 2 m + 1 + 1), by have := u.isLt; unfold sweepTotalQubits at this; omega⟩, ?_⟩
          apply Fin.ext; change Nat.clog 2 m + Nat.clog 2 m + 1 + 1 + (u.val - (Nat.clog 2 m + Nat.clog 2 m + 1 + 1)) = u.val; omega
        unfold y sweepPackClean; dsimp only
        by_cases h1 : u.val < Nat.clog 2 m
        · simp [h1]
        · by_cases h2 : u.val < Nat.clog 2 m + Nat.clog 2 m
          · simp [h1, h2]
          · by_cases h3 : u.val = Nat.clog 2 m + Nat.clog 2 m
            · simp [h3]
            · simp [show u.val = Nat.clog 2 m + Nat.clog 2 m + 1 by omega]
    · rintro ⟨d', rfl⟩
      refine ⟨fun u hu => ?_, fun w_i => ?_⟩
      · have hu_lt : u.val < Nat.clog 2 m + Nat.clog 2 m + 1 + 1 := by
          by_contra hge; apply hu
          refine ⟨⟨u.val - (Nat.clog 2 m + Nat.clog 2 m + 1 + 1), by have := u.isLt; unfold sweepTotalQubits at this; omega⟩, ?_⟩
          apply Fin.ext; change Nat.clog 2 m + Nat.clog 2 m + 1 + 1 + (u.val - (Nat.clog 2 m + Nat.clog 2 m + 1 + 1)) = u.val; omega
        unfold y sweepPackClean; dsimp only
        by_cases h1 : u.val < Nat.clog 2 m
        · simp [h1]
        · by_cases h2 : u.val < Nat.clog 2 m + Nat.clog 2 m
          · simp [h1, h2]
          · by_cases h3 : u.val = Nat.clog 2 m + Nat.clog 2 m
            · simp [h3]
            · simp [show u.val = Nat.clog 2 m + Nat.clog 2 m + 1 by omega]
      · have h1 : sweepDataWorkEmb m n a_w ⟨n + w_i.val, by omega⟩ = sweepWorkWire m n a_w w_i := by
          apply Fin.ext; change Nat.clog 2 m + Nat.clog 2 m + 1 + 1 + (n + w_i.val) = Nat.clog 2 m + Nat.clog 2 m + 1 + 1 + n + w_i.val; omega
        rw [h1]; exact (sweepPackClean_wires m n a_w lbl flag d').2.2.2.2.2 w_i
  by_cases hex : ∃ d' : QubitVec n, x = sweepPackClean m n a_w lbl flag d'
  · have ⟨hout, hwk⟩ := hclean_iff.mpr hex
    rw [ite_eq_left hout, ite_eq_left hwk, ite_eq_left hex]
    rfl
  · rw [ite_eq_right hex]
    by_cases hout : ∀ u : Fin (sweepTotalQubits m n a_w), u ∉ Set.range (sweepDataWorkEmb m n a_w) → x u = y u
    · have hnotw : ¬ ∀ w_i : Fin a_w, x (sweepDataWorkEmb m n a_w ⟨n + w_i.val, by omega⟩) = 0 :=
        fun hw => hex (hclean_iff.mp ⟨hout, hw⟩)
      rw [ite_eq_left hout, ite_eq_right hnotw]
    · rw [ite_eq_right hout]


def idealSweepMatrix {R m n a_w : ℕ}
    (A : Fin R → Matrix (QubitVec (n + a_w)) (QubitVec (n + a_w)) ℂ)
    (gap : Fin m → Fin R) (Q : Fin m → PauliString n) : Matrix (QubitVec (sweepTotalQubits m n a_w)) (QubitVec (sweepTotalQubits m n a_w)) ℂ :=
  let emb := sweepDataWorkEmb m n a_w
  evalCliffordTWord (negYWord (sweepFlagWire m n a_w)) *
    ((List.ofFn fun r => evalCliffordTWord (gapInsertWord (a_w := a_w) gap Q r) *
      liftSubsetMat emb (A r)).prod *
     (List.ofFn fun r => liftSubsetMat emb (A r)).prodᴴ)

private theorem privateIdealValid {R m n a_w : ℕ}
    (A : Fin R → Matrix (QubitVec (n + a_w)) (QubitVec (n + a_w)) ℂ)
    (hA : ∀ r, A r ∈ Matrix.unitaryGroup _ ℂ)
    (G_mat : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hG_u : ∀ r : Fin R, G_mat r ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (hG_impl : ∀ r : Fin R, LayerMatrixImplements (A r) (G_mat r))
    (gap : Fin m → Fin R) (Q : Fin m → PauliString n)
    (l : Fin m) (flag : Qubit) (data : QubitVec n)
    (x : QubitVec (sweepTotalQubits m n a_w)) :
    let k := Nat.clog 2 m
    let lbl := WUP.GeneralTomography.natToQubitVec k l.val
    let W : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ := fun r => ((List.ofFn G_mat).take r.val).prod
    idealSweepMatrix A gap Q x (sweepPackClean m n a_w lbl flag data) =
      if ∃ (f' : Qubit) (d' : QubitVec n), x = sweepPackClean m n a_w lbl f' d' then
        (-(pauli1Mat .Y)) (x (sweepFlagWire m n a_w)) flag *
          (W (gap l) * pauliMat (Q l) * (W (gap l))ᴴ) (fun q => x (sweepDataEmb m n a_w q)) data
      else 0 := by
  intro k lbl W
  have hm_lt : l.val < 2 ^ k := lt_of_lt_of_le l.isLt (Nat.le_pow_clog one_lt_two m)
  have hlbl_eq : ∀ l' : Fin m, lbl = WUP.GeneralTomography.natToQubitVec k l'.val ↔ l = l' := fun l' => by
    constructor
    · intro h
      have h1 := congrArg WUP.GeneralTomography.qubitVecToNat h
      have hl'_lt : l'.val < 2 ^ k := lt_of_lt_of_le l'.isLt (Nat.le_pow_clog one_lt_two m)
      rw [WUP.GeneralTomography.qubitVecToNat_natToQubitVec,
        WUP.GeneralTomography.qubitVecToNat_natToQubitVec,
        Nat.mod_eq_of_lt hm_lt, Nat.mod_eq_of_lt hl'_lt] at h1
      exact Fin.ext h1
    · intro h; subst h; rfl
  -- Step 1: Clean action of `gapInsertWord gap Q r` on label `lbl`: equals `Q l` if `gap l = r`, else `1`!
  have hgap_act : ∀ (r : Fin R) (f : Qubit) (u : QubitVec (sweepTotalQubits m n a_w)) (d : QubitVec n),
      evalCliffordTWord (gapInsertWord (a_w := a_w) gap Q r) u (sweepPackClean m n a_w lbl f d) =
        if ∃ d' : QubitVec n, u = sweepPackClean m n a_w lbl f d' then
          (if gap l = r then pauliMat (Q l) else 1) (fun q => u (sweepDataEmb m n a_w q)) d
        else 0 := by
    intro r f
    have hlist : ∀ (L : List (Fin m)), L.Nodup →
        ∀ (u : QubitVec (sweepTotalQubits m n a_w)) (d : QubitVec n),
          evalCliffordTWord ((L.map fun l' => labelInsertWord (a_w := a_w) (Q l') l').flatten)
              u (sweepPackClean m n a_w lbl f d) =
            if ∃ d' : QubitVec n, u = sweepPackClean m n a_w lbl f d' then
              (if l ∈ L then pauliMat (Q l) else 1) (fun q => u (sweepDataEmb m n a_w q)) d
            else 0 := by
      intro L hnd
      induction L with
      | nil =>
        intro u d
        simp only [List.map_nil, List.flatten_nil, evalCliffordTWord, List.not_mem_nil, ↓reduceIte,
          Matrix.one_apply]
        by_cases hex : ∃ d' : QubitVec n, u = sweepPackClean m n a_w lbl f d'
        · rw [ite_eq_left hex]; rcases hex with ⟨d', rfl⟩
          simp_rw [(sweepPackClean_wires m n a_w lbl f d').2.2.2.2.1]
          have hiff : sweepPackClean m n a_w lbl f d' = sweepPackClean m n a_w lbl f d ↔ d' = d :=
            ⟨fun h => (sweepPackClean_inj m n a_w h).2.2, fun h => by rw [h]⟩
          by_cases hdd : d' = d <;> simp [hiff, hdd]
        · rw [ite_eq_right hex]
          have hne : u ≠ sweepPackClean m n a_w lbl f d := fun h => hex ⟨d, h⟩
          simp [hne]
      | cons a rest ih =>
        rw [List.nodup_cons] at hnd
        rcases hnd with ⟨ha_not, hrest_nd⟩
        simp only [List.map_cons, List.flatten_cons, evalCliffordTWord_append]
        intro u d
        have hstep := ideal_clean_mul
          (evalCliffordTWord (labelInsertWord (a_w := a_w) (Q a) a))
          (evalCliffordTWord ((rest.map fun l' => labelInsertWord (a_w := a_w) (Q l') l').flatten))
          lbl f
          (fun d₁ d₂ => (if l = a then pauliMat (Q a) else 1) d₁ d₂)
          (fun d₁ d₂ => (if l ∈ rest then pauliMat (Q l) else 1) d₁ d₂)
          (fun u' d' => by
            rw [evalCliffordTWord_labelInsert_clean (a_w := a_w) (Q a) a lbl f d' u']
            by_cases hex : ∃ d₀, u' = sweepPackClean m n a_w lbl f d₀
            · rw [ite_eq_left hex, ite_eq_left hex]
              by_cases hla : l = a
              · rw [ite_eq_left ((hlbl_eq a).mpr hla), ite_eq_left hla]
              · rw [ite_eq_right (fun h => hla ((hlbl_eq a).mp h)), ite_eq_right hla]; rfl
            · rw [ite_eq_right hex, ite_eq_right hex])
          (ih hrest_nd) u d
        rw [hstep]
        by_cases hex : ∃ d' : QubitVec n, u = sweepPackClean m n a_w lbl f d'
        · rw [ite_eq_left hex, ite_eq_left hex]
          have hprod : ∑ d_mid : QubitVec n,
              (if l = a then pauliMat (Q a) else 1) (fun q => u (sweepDataEmb m n a_w q)) d_mid *
              (if l ∈ rest then pauliMat (Q l) else 1) d_mid d =
              ((if l = a then pauliMat (Q a) else 1) * (if l ∈ rest then pauliMat (Q l) else 1))
                (fun q => u (sweepDataEmb m n a_w q)) d := rfl
          rw [hprod]
          by_cases hla : l = a
          · subst hla
            simp [ha_not]
          · simp [hla]
        · rw [ite_eq_right hex, ite_eq_right hex]
    have hnd : ((List.finRange m).filter (fun l' => decide (gap l' = r))).Nodup :=
      (List.nodup_finRange m).filter _
    have hmem : l ∈ (List.finRange m).filter (fun l' => decide (gap l' = r)) ↔ gap l = r := by
      simp
    intro u d
    unfold gapInsertWord
    rw [hlist _ hnd u d]
    by_cases hg : gap l = r
    · simp [hmem.mpr hg, hg]
    · simp [hg]
  -- Step 2: Clean action of `fwdPass` on `(lbl, f)`: `((List.ofFn fun r => (if gap l = r then Q l else 1) * G_mat r)).prod`!
  let emb := sweepDataWorkEmb m n a_w
  let F_mat : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ :=
    fun r => (if gap l = r then pauliMat (Q l) else 1) * G_mat r
  have hstep_r : ∀ (r : Fin R) (f : Qubit) (u : QubitVec (sweepTotalQubits m n a_w)) (d : QubitVec n),
      (evalCliffordTWord (gapInsertWord (a_w := a_w) gap Q r) * liftSubsetMat emb (A r))
          u (sweepPackClean m n a_w lbl f d) =
        if ∃ d' : QubitVec n, u = sweepPackClean m n a_w lbl f d' then
          F_mat r (fun q => u (sweepDataEmb m n a_w q)) d
        else 0 := fun r f u d => by
    exact ideal_clean_mul _ _ lbl f _ _ (hgap_act r f)
      (ideal_embed_clean (A r) (G_mat r) (hG_impl r) lbl f) u d
  have hlist_prod_clean : ∀ (L : List (Matrix (QubitVec (sweepTotalQubits m n a_w)) (QubitVec (sweepTotalQubits m n a_w)) ℂ × Matrix (QubitVec n) (QubitVec n) ℂ))
      (f : Qubit),
      (∀ p ∈ L, ∀ u d, p.1 u (sweepPackClean m n a_w lbl f d) =
        if ∃ d' : QubitVec n, u = sweepPackClean m n a_w lbl f d' then
          p.2 (fun q => u (sweepDataEmb m n a_w q)) d
        else 0) →
      ∀ u d, (L.map Prod.fst).prod u (sweepPackClean m n a_w lbl f d) =
        if ∃ d' : QubitVec n, u = sweepPackClean m n a_w lbl f d' then
          (L.map Prod.snd).prod (fun q => u (sweepDataEmb m n a_w q)) d
        else 0 := by
    intro L f hL
    induction L with
    | nil =>
      intro u d
      simp only [List.map_nil, List.prod_nil, Matrix.one_apply]
      by_cases hex : ∃ d' : QubitVec n, u = sweepPackClean m n a_w lbl f d'
      · rw [ite_eq_left hex]; rcases hex with ⟨d', rfl⟩
        simp_rw [(sweepPackClean_wires m n a_w lbl f d').2.2.2.2.1]
        have hiff : sweepPackClean m n a_w lbl f d' = sweepPackClean m n a_w lbl f d ↔ d' = d :=
          ⟨fun h => (sweepPackClean_inj m n a_w h).2.2, fun h => by rw [h]⟩
        by_cases hdd : d' = d <;> simp [hiff, hdd]
      · rw [ite_eq_right hex]
        have hne : u ≠ sweepPackClean m n a_w lbl f d := fun h => hex ⟨d, h⟩
        simp [hne]
    | cons p rest ih =>
      simp only [List.map_cons, List.prod_cons]
      intro u d
      exact ideal_clean_mul _ _ lbl f p.2 (rest.map Prod.snd).prod
        (hL p List.mem_cons_self) (ih fun q hq => hL q (List.mem_cons_of_mem p hq)) u d
  have hfwd_act : ∀ (f : Qubit) (u : QubitVec (sweepTotalQubits m n a_w)) (d : QubitVec n),
      ((List.ofFn fun r : Fin R =>
        evalCliffordTWord (gapInsertWord (a_w := a_w) gap Q r) * liftSubsetMat emb (A r)).prod)
          u (sweepPackClean m n a_w lbl f d) =
        if ∃ d' : QubitVec n, u = sweepPackClean m n a_w lbl f d' then
          (List.ofFn F_mat).prod (fun q => u (sweepDataEmb m n a_w q)) d
        else 0 := fun f u d => by
    let pairs := List.ofFn fun r : Fin R =>
      (evalCliffordTWord (gapInsertWord (a_w := a_w) gap Q r) * liftSubsetMat emb (A r), F_mat r)
    have h1 : (pairs.map Prod.fst) = List.ofFn fun r : Fin R =>
        evalCliffordTWord (gapInsertWord (a_w := a_w) gap Q r) * liftSubsetMat emb (A r) := by
      simp [pairs, List.map_ofFn, Function.comp_def]
    have h2 : (pairs.map Prod.snd) = List.ofFn F_mat := by
      simp [pairs, List.map_ofFn, Function.comp_def]
    rw [← h1, ← h2]
    exact hlist_prod_clean pairs f (fun p hp => by
      rcases List.mem_ofFn.mp hp with ⟨r, rfl⟩
      exact hstep_r r f) u d
  let G_prod : Matrix (QubitVec n) (QubitVec n) ℂ := (List.ofFn G_mat).prod
  have hGprod_u : G_prod ∈ Matrix.unitaryGroup (QubitVec n) ℂ := by
    have hmem : ∀ M ∈ List.ofFn G_mat, M ∈ Matrix.unitaryGroup (QubitVec n) ℂ := by
      intro M hM; rcases List.mem_ofFn.mp hM with ⟨r, rfl⟩; exact hG_u r
    dsimp only [G_prod]; generalize List.ofFn G_mat = Ls at hmem ⊢
    induction Ls with
    | nil => exact Submonoid.one_mem _
    | cons A rest ih =>
        rw [List.prod_cons]
        exact Submonoid.mul_mem _ (hmem A List.mem_cons_self) (ih fun M hM => hmem M (List.mem_cons_of_mem A hM))
  let rawPass := (List.ofFn fun r : Fin R => liftSubsetMat emb (A r)).prod
  have hraw : ∀ (f : Qubit) (u : QubitVec (sweepTotalQubits m n a_w)) (d : QubitVec n),
      rawPass u (sweepPackClean m n a_w lbl f d) =
        if ∃ d' : QubitVec n, u = sweepPackClean m n a_w lbl f d' then
          G_prod (fun q => u (sweepDataEmb m n a_w q)) d
        else 0 := fun f => by
    let L := List.ofFn fun r : Fin R => (liftSubsetMat emb (A r), G_mat r)
    have h1 : (L.map Prod.fst).prod = rawPass := by simp [L, rawPass, List.map_ofFn, Function.comp_def]
    have h2 : (L.map Prod.snd).prod = G_prod := by simp [L, G_prod, List.map_ofFn, Function.comp_def]
    rw [← h1, ← h2]
    refine hlist_prod_clean L f fun p hp u d => ?_
    rcases List.mem_ofFn.mp hp with ⟨r, rfl⟩
    exact ideal_embed_clean (A r) (G_mat r) (hG_impl r) lbl f u d
  -- Adjoint `rawPass†` acts as `G_prodᴴ` on the clean subspace!
  have hundo : ∀ (f : Qubit) (u : QubitVec (sweepTotalQubits m n a_w)) (d : QubitVec n),
      rawPassᴴ u (sweepPackClean m n a_w lbl f d) =
        if ∃ d' : QubitVec n, u = sweepPackClean m n a_w lbl f d' then
          G_prodᴴ (fun q => u (sweepDataEmb m n a_w q)) d
        else 0 := fun f u d => by
    have hunit_col : ∑ y : QubitVec (sweepTotalQubits m n a_w),
        ‖(rawPass)ᴴ y (sweepPackClean m n a_w lbl f d)‖ ^ 2 = 1 := by
      have hu : rawPass ∈ Matrix.unitaryGroup _ ℂ := by
          apply list_prod_mem_unitary
          intro M hM
          rcases List.mem_ofFn.mp hM with ⟨r,rfl⟩
          exact liftSubsetMat_mem_unitary _ (hA r)
      have hHu : (rawPass)ᴴ ∈ Matrix.unitaryGroup _ ℂ := by
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
        exact (Matrix.mem_unitaryGroup_iff').mp hu
      have h1 := congrFun₂ ((Matrix.mem_unitaryGroup_iff').mp hHu)
        (sweepPackClean m n a_w lbl f d) (sweepPackClean m n a_w lbl f d)
      rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply_eq] at h1
      have hre := congrArg Complex.re h1
      simp only [Complex.one_re, Matrix.conjTranspose_apply, Complex.re_sum] at hre
      rw [← hre]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      rfl
    have hsub_col : ∑ d' : QubitVec n,
        ‖(rawPass)ᴴ (sweepPackClean m n a_w lbl f d') (sweepPackClean m n a_w lbl f d)‖ ^ 2 = 1 := by
      have h1 : ∀ d' : QubitVec n,
          (rawPass)ᴴ (sweepPackClean m n a_w lbl f d') (sweepPackClean m n a_w lbl f d) =
            G_prodᴴ d' d := fun d' => by
        rw [Matrix.conjTranspose_apply, hraw f]
        have hex : ∃ d₀, sweepPackClean m n a_w lbl f d = sweepPackClean m n a_w lbl f d₀ := ⟨d, rfl⟩
        simp only [hex, ↓reduceIte]
        have hdata : (fun q => sweepPackClean m n a_w lbl f d (sweepDataEmb m n a_w q)) = d :=
          funext fun q => (sweepPackClean_wires m n a_w lbl f d).2.2.2.2.1 q
        rw [hdata]; rfl
      simp_rw [h1]
      have hGu : G_prod * G_prodᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff).mp hGprod_u
      have h2 := congrFun₂ hGu d d
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at h2
      have hre := congrArg Complex.re h2
      simp only [Complex.one_re, Complex.re_sum] at hre
      rw [← hre]
      refine Finset.sum_congr rfl fun d' _ => ?_
      have hstar : G_prod d d' = star (G_prodᴴ d' d) := by simp [Matrix.conjTranspose_apply]
      rw [hstar, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    by_cases hex : ∃ d' : QubitVec n, u = sweepPackClean m n a_w lbl f d'
    · simp only [hex, ↓reduceIte]; rcases hex with ⟨d', rfl⟩
      rw [Matrix.conjTranspose_apply, hraw f]
      have hex2 : ∃ d₀, sweepPackClean m n a_w lbl f d = sweepPackClean m n a_w lbl f d₀ := ⟨d, rfl⟩
      simp only [hex2, ↓reduceIte]
      have hdata1 : (fun q => sweepPackClean m n a_w lbl f d (sweepDataEmb m n a_w q)) = d :=
        funext fun q => (sweepPackClean_wires m n a_w lbl f d).2.2.2.2.1 q
      have hdata2 : (fun q => sweepPackClean m n a_w lbl f d' (sweepDataEmb m n a_w q)) = d' :=
        funext fun q => (sweepPackClean_wires m n a_w lbl f d').2.2.2.2.1 q
      rw [hdata1, hdata2]; rfl
    · simp only [hex, ↓reduceIte]
      let S := Finset.image (fun d' : QubitVec n => sweepPackClean m n a_w lbl f d') Finset.univ
      have hu_not : u ∉ S := by
        intro hm; rcases Finset.mem_image.mp hm with ⟨d', _, hd'⟩; exact hex ⟨d', hd'.symm⟩
      have hS_sum : ∑ y ∈ S, ‖(rawPass)ᴴ y (sweepPackClean m n a_w lbl f d)‖ ^ 2 = 1 := by
        rw [Finset.sum_image (fun d₁ _ d₂ _ h => (sweepPackClean_inj m n a_w h).2.2)]
        exact hsub_col
      have hcomp_zero : ∑ y ∈ Finset.univ \ S,
          ‖(rawPass)ᴴ y (sweepPackClean m n a_w lbl f d)‖ ^ 2 = 0 := by
        have hadd := Finset.sum_sdiff (Finset.subset_univ S)
          (f := fun y => ‖(rawPass)ᴴ y (sweepPackClean m n a_w lbl f d)‖ ^ 2)
        linarith [hunit_col, hS_sum]
      have hu_sq : ‖(rawPass)ᴴ u (sweepPackClean m n a_w lbl f d)‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hcomp_zero u
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu_not⟩)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hu_sq)
  have hcancel : (List.ofFn F_mat).prod * (List.ofFn G_mat).prodᴴ =
      W (gap l) * pauliMat (Q l) * (W (gap l))ᴴ := by
    have hss := (single_sweep_suffix_compile G_mat hG_u gap (fun l' => pauliMat (Q l'))
      (fun l' => pauliMat_unitary (Q l')) (fun _ => 0) (fun _ => 0)).2.1 l l
    -- Directly prove the 10-line list cancellation (same algebra as `single_sweep_suffix_compile`):
    set r0 := gap l
    have htake : (List.ofFn F_mat).take r0.val = (List.ofFn G_mat).take r0.val := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.getElem_take, List.getElem_ofFn, F_mat]
        have hlt : i < r0.val := by simp [List.length_take] at hi1; omega
        have hne : r0 ≠ ⟨i, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        rw [ite_eq_right hne, Matrix.one_mul]
    have hdrop : (List.ofFn F_mat).drop (r0.val + 1) = (List.ofFn G_mat).drop (r0.val + 1) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.getElem_drop, List.getElem_ofFn, F_mat]
        have hltR : r0.val + 1 + i < R := by simp [List.length_drop] at hi1; omega
        have hne : r0 ≠ ⟨r0.val + 1 + i, hltR⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        rw [ite_eq_right hne, Matrix.one_mul]
    have hsplit_F : (List.ofFn F_mat).prod =
        ((List.ofFn G_mat).take r0.val).prod * (pauliMat (Q l) * G_mat r0) *
          ((List.ofFn G_mat).drop (r0.val + 1)).prod := by
      have hfull : List.ofFn F_mat = (List.ofFn F_mat).take r0.val ++ F_mat r0 :: (List.ofFn F_mat).drop (r0.val + 1) := by
        have h1 := List.take_append_drop r0.val (List.ofFn F_mat)
        have h2 : (List.ofFn F_mat).drop r0.val = F_mat r0 :: (List.ofFn F_mat).drop (r0.val + 1) := by
          rw [List.drop_eq_getElem_cons (by simp [r0.isLt])]
          simp only [List.getElem_ofFn, Fin.eta]
        rw [← h2]; exact h1.symm
      rw [hfull, htake, hdrop, List.prod_append, List.prod_cons]
      have hr0 : gap l = r0 := rfl
      simp only [F_mat, hr0, ↓reduceIte, Matrix.mul_assoc]
    have hsplit_G : (List.ofFn G_mat).prod =
        ((List.ofFn G_mat).take r0.val).prod * (G_mat r0 * ((List.ofFn G_mat).drop (r0.val + 1)).prod) := by
      have h1 := List.take_append_drop r0.val (List.ofFn G_mat)
      have h2 : (List.ofFn G_mat).drop r0.val = G_mat r0 :: (List.ofFn G_mat).drop (r0.val + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [r0.isLt])]
        simp only [List.getElem_ofFn, Fin.eta]
      conv_lhs => rw [← h1, h2]
      rw [List.prod_append, List.prod_cons]
    let Rtail : Matrix (QubitVec n) (QubitVec n) ℂ := G_mat r0 * ((List.ofFn G_mat).drop (r0.val + 1)).prod
    have hRtail_u : Rtail ∈ Matrix.unitaryGroup (QubitVec n) ℂ :=
      Submonoid.mul_mem _ (hG_u r0) (list_prod_mem_unitary _ fun M hM => by
        have hM' := List.mem_of_mem_drop hM
        rcases List.mem_ofFn.mp hM' with ⟨j, rfl⟩; exact hG_u j)
    have hRR : Rtail * Rtailᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff).mp hRtail_u
    rw [hsplit_F, hsplit_G, Matrix.conjTranspose_mul]
    dsimp only [W]
    calc ((List.ofFn G_mat).take r0.val).prod * (pauliMat (Q l) * G_mat r0) *
          ((List.ofFn G_mat).drop (r0.val + 1)).prod * (Rtailᴴ * ((List.ofFn G_mat).take r0.val).prodᴴ)
        = ((List.ofFn G_mat).take r0.val).prod * pauliMat (Q l) * (Rtail * Rtailᴴ) *
          ((List.ofFn G_mat).take r0.val).prodᴴ := by dsimp only [Rtail]; simp only [Matrix.mul_assoc]
      _ = ((List.ofFn G_mat).take r0.val).prod * pauliMat (Q l) * ((List.ofFn G_mat).take r0.val).prodᴴ := by
          rw [hRR, Matrix.mul_one]
  -- Step 5: Compose `fwdPass * undoPass` on clean `(lbl, flag)` and then left-multiply by `negYWord`!
  have hsweep_data : ∀ (u : QubitVec (sweepTotalQubits m n a_w)),
      (((List.ofFn fun r : Fin R =>
        evalCliffordTWord (gapInsertWord (a_w := a_w) gap Q r) * liftSubsetMat emb (A r)).prod) *
       rawPassᴴ)
          u (sweepPackClean m n a_w lbl flag data) =
        if ∃ d' : QubitVec n, u = sweepPackClean m n a_w lbl flag d' then
          (W (gap l) * pauliMat (Q l) * (W (gap l))ᴴ) (fun q => u (sweepDataEmb m n a_w q)) data
        else 0 := fun u => by
    have h := ideal_clean_mul _ _ lbl flag _ _ (hfwd_act flag) (hundo flag) u data
    rw [h]
    by_cases hex : ∃ d' : QubitVec n, u = sweepPackClean m n a_w lbl flag d'
    · rw [ite_eq_left hex, ite_eq_left hex, ← hcancel]; rfl
    · rw [ite_eq_right hex, ite_eq_right hex]
  unfold idealSweepMatrix
  rw [evalCliffordTWord_negY, Matrix.mul_apply]
  let pack : QubitVec n → QubitVec (sweepTotalQubits m n a_w) := sweepPackClean m n a_w lbl flag
  have hpack_inj : Function.Injective pack := fun d₁ d₂ h => (sweepPackClean_inj m n a_w h).2.2
  let M_sweep :=
    ((List.ofFn fun r : Fin R =>
      evalCliffordTWord (gapInsertWord (a_w := a_w) gap Q r) * liftSubsetMat emb (A r)).prod) *
    rawPassᴴ
  have hsupp : ∀ z : QubitVec (sweepTotalQubits m n a_w),
      liftSingleQubitGate (sweepFlagWire m n a_w) (-(pauli1Mat .Y)) x z *
        M_sweep z (pack data) =
      if z ∈ Finset.univ.image pack then
        liftSingleQubitGate (sweepFlagWire m n a_w) (-(pauli1Mat .Y)) x z *
          (W (gap l) * pauliMat (Q l) * (W (gap l))ᴴ) (fun q => z (sweepDataEmb m n a_w q)) data
      else 0 := fun z => by
    by_cases hz : z ∈ Finset.univ.image pack
    · rw [ite_eq_left hz]
      rcases Finset.mem_image.mp hz with ⟨d', _, rfl⟩
      dsimp only [M_sweep]
      rw [hsweep_data (pack d'), ite_eq_left ⟨d', rfl⟩]
    · rw [ite_eq_right hz]
      have hnex : ¬ ∃ d', z = pack d' := fun ⟨d', hd'⟩ => hz (Finset.mem_image.mpr ⟨d', Finset.mem_univ _, hd'.symm⟩)
      dsimp only [M_sweep]
      rw [hsweep_data z, ite_eq_right hnex, mul_zero]
  rw [Finset.sum_congr rfl fun z _ => hsupp z]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image pack))]
  · rw [Finset.sum_image (fun d₁ _ d₂ _ h => hpack_inj h)]
    by_cases hex : ∃ (f' : Qubit) (d' : QubitVec n), x = sweepPackClean m n a_w lbl f' d'
    · rw [ite_eq_left hex]
      rcases hex with ⟨f', d', rfl⟩
      rw [Finset.sum_eq_single d']
      · rw [ite_eq_left (Finset.mem_image_of_mem pack (Finset.mem_univ d'))]
        have hlift : liftSingleQubitGate (sweepFlagWire m n a_w) (-(pauli1Mat .Y))
            (sweepPackClean m n a_w lbl f' d') (pack d') = (-(pauli1Mat .Y)) f' flag := by
          unfold liftSingleQubitGate
          have hrest : ∀ j : Fin (sweepTotalQubits m n a_w), j ≠ sweepFlagWire m n a_w →
              sweepPackClean m n a_w lbl f' d' j = pack d' j := by
            intro j hj
            unfold pack sweepPackClean; dsimp only
            by_cases h1 : j.val < Nat.clog 2 m
            · rw [dite_eq_left h1, dite_eq_left h1]
            · rw [dite_eq_right h1, dite_eq_right h1]
              by_cases h2 : j.val < Nat.clog 2 m + Nat.clog 2 m
              · rw [dite_eq_left h2, dite_eq_left h2]
              · rw [dite_eq_right h2, dite_eq_right h2]
                by_cases h3 : j.val = Nat.clog 2 m + Nat.clog 2 m
                · rw [dite_eq_left h3, dite_eq_left h3]
                · rw [dite_eq_right h3, dite_eq_right h3]
                  have h4 : j.val ≠ Nat.clog 2 m + Nat.clog 2 m + 1 := fun h =>
                    hj (Fin.ext (by simp [h]))
                  rw [dite_eq_right h4, dite_eq_right h4]
          rw [ite_eq_left hrest]
          dsimp only [pack]
          rw [(sweepPackClean_wires m n a_w lbl f' d').2.2.2.1,
            (sweepPackClean_wires m n a_w lbl flag d').2.2.2.1]
        rw [hlift, (sweepPackClean_wires m n a_w lbl f' d').2.2.2.1]
        have hpd : ∀ q : Fin n, pack d' (sweepDataEmb m n a_w q) = d' q := fun q =>
          (sweepPackClean_wires m n a_w lbl flag d').2.2.2.2.1 q
        have hfd : ∀ q : Fin n, sweepPackClean m n a_w lbl f' d' (sweepDataEmb m n a_w q) = d' q := fun q =>
          (sweepPackClean_wires m n a_w lbl f' d').2.2.2.2.1 q
        simp_rw [hpd, hfd]
      · intro d'' _ hd''
        rw [ite_eq_left (Finset.mem_image_of_mem pack (Finset.mem_univ d''))]
        have hne : ¬ ∀ j : Fin (sweepTotalQubits m n a_w), j ≠ sweepFlagWire m n a_w →
            sweepPackClean m n a_w lbl f' d' j = pack d'' j := by
          intro h; apply hd''; funext q
          have hq := h (sweepDataEmb m n a_w q) (fun heq => by
            have := congrArg Fin.val heq; simp at this; omega)
          dsimp only [pack] at hq
          rw [(sweepPackClean_wires m n a_w lbl f' d').2.2.2.2.1 q,
            (sweepPackClean_wires m n a_w lbl flag d'').2.2.2.2.1 q] at hq
          exact hq.symm
        simp [liftSingleQubitGate, hne]
      · intro h; exact absurd (Finset.mem_univ d') h
    · rw [ite_eq_right hex]
      refine Finset.sum_eq_zero fun d' _ => ?_
      rw [ite_eq_left (Finset.mem_image_of_mem pack (Finset.mem_univ d'))]
      have hne : ¬ ∀ j : Fin (sweepTotalQubits m n a_w), j ≠ sweepFlagWire m n a_w → x j = pack d' j := by
        intro h; apply hex
        refine ⟨x (sweepFlagWire m n a_w), d', (sweepPackClean_eq_iff m n a_w x lbl _ d').mpr ?_⟩
        have hpw := sweepPackClean_wires m n a_w lbl flag d'
        refine ⟨fun r => ?_, fun r => ?_, ?_, rfl, fun q => ?_, fun w => ?_⟩
        · rw [h (sweepLblWire m n a_w r) (fun heq => by
            have := congrArg Fin.val heq; simp at this; omega)]; exact hpw.1 r
        · rw [h (sweepAncWire m n a_w r) (fun heq => by
            have := congrArg Fin.val heq; simp at this; omega)]; exact hpw.2.1 r
        · rw [h (sweepEqFlagWire m n a_w) (fun heq => by
            have := congrArg Fin.val heq; simp at this)]; exact hpw.2.2.1
        · rw [h (sweepDataEmb m n a_w q) (fun heq => by
            have := congrArg Fin.val heq; simp at this; omega)]; exact hpw.2.2.2.2.1 q
        · rw [h (sweepWorkWire m n a_w w) (fun heq => by
            have := congrArg Fin.val heq; simp at this; omega)]; exact hpw.2.2.2.2.2 w
      simp [liftSingleQubitGate, hne]
  · intro z _ hz; simp [hz]

private lemma ideal_clean_matrix_mul {m n a_w : ℕ}
    (U V : Matrix (QubitVec (sweepTotalQubits m n a_w)) (QubitVec (sweepTotalQubits m n a_w)) ℂ)
    (lbl : QubitVec (Nat.clog 2 m)) (flag : Qubit)
    (A B : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : ∀ x d, U x (sweepPackClean m n a_w lbl flag d) =
      if ∃ d', x = sweepPackClean m n a_w lbl flag d' then A (fun q => x (sweepDataEmb m n a_w q)) d else 0)
    (hV : ∀ x d, V x (sweepPackClean m n a_w lbl flag d) =
      if ∃ d', x = sweepPackClean m n a_w lbl flag d' then B (fun q => x (sweepDataEmb m n a_w q)) d else 0)
    (x : QubitVec (sweepTotalQubits m n a_w)) (d : QubitVec n) :
    (U * V) x (sweepPackClean m n a_w lbl flag d) =
      if ∃ d', x = sweepPackClean m n a_w lbl flag d' then (A * B) (fun q => x (sweepDataEmb m n a_w q)) d else 0 := by
  rw [Matrix.mul_apply]
  have hsum : ∑ y : QubitVec (sweepTotalQubits m n a_w), U x y * V y (sweepPackClean m n a_w lbl flag d) =
      ∑ d_mid : QubitVec n, U x (sweepPackClean m n a_w lbl flag d_mid) * B d_mid d := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.image (fun d_mid => sweepPackClean m n a_w lbl flag d_mid) Finset.univ))]
    · rw [Finset.sum_image (fun d₁ _ d₂ _ h => (sweepPackClean_inj m n a_w h).2.2)]
      refine Finset.sum_congr rfl fun d_mid _ => ?_
      rw [hV]
      have hex : ∃ d', sweepPackClean m n a_w lbl flag d_mid = sweepPackClean m n a_w lbl flag d' := ⟨d_mid, rfl⟩
      simp only [hex, ↓reduceIte]
      congr 2; funext q; exact (sweepPackClean_wires m n a_w lbl flag d_mid).2.2.2.2.1 q
    · intro y _ hy
      rw [hV]
      have hnot : ¬ ∃ d', y = sweepPackClean m n a_w lbl flag d' := by
        rintro ⟨d', rfl⟩; exact hy (Finset.mem_image.mpr ⟨d', Finset.mem_univ _, rfl⟩)
      simp [hnot]
  rw [hsum]
  by_cases hex : ∃ d', x = sweepPackClean m n a_w lbl flag d'
  · simp only [hex, ↓reduceIte, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun d_mid _ => by rw [hU]; simp [hex]
  · simp only [hex, ↓reduceIte]
    refine Finset.sum_eq_zero fun d_mid _ => by rw [hU]; simp [hex]

theorem idealSweepMatrix_clean {R m n a_w : ℕ}
    (A : Fin R → Matrix (QubitVec (n + a_w)) (QubitVec (n + a_w)) ℂ)
    (hA : ∀ r, A r ∈ Matrix.unitaryGroup _ ℂ)
    (G_mat : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hG_u : ∀ r : Fin R, G_mat r ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (hG_impl : ∀ r : Fin R, LayerMatrixImplements (A r) (G_mat r))
    (gap : Fin m → Fin R) (Q : Fin m → PauliString n)
    (lbl : QubitVec (Nat.clog 2 m)) (flag : Qubit) (data : QubitVec n)
    (x : QubitVec (sweepTotalQubits m n a_w)) :
    idealSweepMatrix A gap Q x (sweepPackClean m n a_w lbl flag data) =
      if ∃ (f' : Qubit) (d' : QubitVec n), x = sweepPackClean m n a_w lbl f' d' then
        (sweepExtObs G_mat gap Q (qubitVecEquivFin (Nat.clog 2 m) lbl)).mat
          (Fin.cons (x (sweepFlagWire m n a_w)) (fun q => x (sweepDataEmb m n a_w q)))
          (Fin.cons flag data)
      else 0 := by
  let k := Nat.clog 2 m
  have hnat_eq : (qubitVecEquivFin (Nat.clog 2 m) lbl).val = qubitVecToNat lbl := rfl
  have hlbl_round : natToQubitVec k (qubitVecToNat lbl) = lbl := by
    have h1 := (qubitVecEquivFin k).symm_apply_apply lbl
    simpa [qubitVecEquivFin] using h1
  by_cases hlt : qubitVecToNat lbl < m
  · let l : Fin m := ⟨qubitVecToNat lbl, hlt⟩
    have hlbl_l : lbl = natToQubitVec k l.val := hlbl_round.symm
    have hact := privateIdealValid A hA G_mat hG_u hG_impl gap Q l flag data x
    change idealSweepMatrix A gap Q x (sweepPackClean m n a_w (natToQubitVec k l.val) flag data) = _ at hact
    rw [← hlbl_l] at hact
    rw [hact]
    by_cases hex : ∃ (f' : Qubit) (d' : QubitVec n), x = sweepPackClean m n a_w lbl f' d'
    · simp only [hex, ↓reduceIte]
      unfold sweepExtObs
      simp only [hnat_eq, hlt, ↓reduceDIte]
      change _ = (negYFlagOp _).mat ((qubitProdEquiv n).symm _) ((qubitProdEquiv n).symm _)
      rw [negYFlagOp_mat]
      simp only [Matrix.kroneckerMap_apply, qubitProdEquiv, Equiv.coe_fn_symm_mk, Fin.cons_zero, Fin.cons_succ]
      rfl
    · simp [hex]
  · -- Padded address `m ≤ qubitVecToNat lbl`: no `labelInsertWord` matches, so `fwdPass * undoPass = 1`!
    have hne_all : ∀ l' : Fin m, lbl ≠ natToQubitVec k l'.val := fun l' heq => by
      have h1 := congrArg qubitVecToNat heq
      have hl'_lt : l'.val < 2 ^ k := lt_of_lt_of_le l'.isLt (Nat.le_pow_clog one_lt_two m)
      rw [qubitVecToNat_natToQubitVec, Nat.mod_eq_of_lt hl'_lt] at h1
      omega
    have hgap_id : ∀ (r : Fin R) (f : Qubit) (u : QubitVec (sweepTotalQubits m n a_w)) (d : QubitVec n),
        evalCliffordTWord (gapInsertWord (a_w := a_w) gap Q r) u (sweepPackClean m n a_w lbl f d) =
          if ∃ d' : QubitVec n, u = sweepPackClean m n a_w lbl f d' then
            (1 : Matrix (QubitVec n) (QubitVec n) ℂ) (fun q => u (sweepDataEmb m n a_w q)) d
          else 0 := fun r f => by
      have hlist : ∀ (L : List (Fin m)) (u : QubitVec (sweepTotalQubits m n a_w)) (d : QubitVec n),
          evalCliffordTWord ((L.map fun l' => labelInsertWord (a_w := a_w) (Q l') l').flatten)
              u (sweepPackClean m n a_w lbl f d) =
            if ∃ d' : QubitVec n, u = sweepPackClean m n a_w lbl f d' then
              (1 : Matrix (QubitVec n) (QubitVec n) ℂ) (fun q => u (sweepDataEmb m n a_w q)) d
            else 0 := by
        intro L; induction L with
        | nil =>
            intro u d
            simp only [List.map_nil, List.flatten_nil, evalCliffordTWord, Matrix.one_apply]
            by_cases hex : ∃ d' : QubitVec n, u = sweepPackClean m n a_w lbl f d'
            · simp only [hex, ↓reduceIte]; rcases hex with ⟨d', rfl⟩
              simp_rw [(sweepPackClean_wires m n a_w lbl f d').2.2.2.2.1]
              have hiff : sweepPackClean m n a_w lbl f d' = sweepPackClean m n a_w lbl f d ↔ d' = d :=
                ⟨fun h => (sweepPackClean_inj m n a_w h).2.2, fun h => by rw [h]⟩
              by_cases hdd : d' = d <;> simp [hiff, hdd]
            · simp only [hex, ↓reduceIte]
              rw [ite_eq_right (fun h => hex ⟨d, h⟩)]
        | cons a rest ih =>
            intro u d
            simp only [List.map_cons, List.flatten_cons, evalCliffordTWord_append]
            have h1 : ∀ u' d', evalCliffordTWord (labelInsertWord (a_w := a_w) (Q a) a)
                u' (sweepPackClean m n a_w lbl f d') =
                if ∃ d₀, u' = sweepPackClean m n a_w lbl f d₀ then
                  (1 : Matrix (QubitVec n) (QubitVec n) ℂ) (fun q => u' (sweepDataEmb m n a_w q)) d'
                else 0 := fun u' d' => by
              rw [evalCliffordTWord_labelInsert_clean (a_w := a_w) (Q a) a lbl f d' u']
              by_cases hex : ∃ d₀, u' = sweepPackClean m n a_w lbl f d₀
              · rw [ite_eq_left hex, ite_eq_left hex, ite_eq_right (hne_all a)]; rfl
              · rw [ite_eq_right hex, ite_eq_right hex]
            have hmul := ideal_clean_matrix_mul _ _ lbl f 1 1 h1 ih u d
            rwa [Matrix.one_mul] at hmul
      exact hlist _
    have hlist_prod_clean : ∀ (L : List (Matrix (QubitVec (sweepTotalQubits m n a_w)) (QubitVec (sweepTotalQubits m n a_w)) ℂ × Matrix (QubitVec n) (QubitVec n) ℂ))
        (f : Qubit),
        (∀ p ∈ L, ∀ u d, p.1 u (sweepPackClean m n a_w lbl f d) =
          if ∃ d' : QubitVec n, u = sweepPackClean m n a_w lbl f d' then
            p.2 (fun q => u (sweepDataEmb m n a_w q)) d
          else 0) →
        ∀ u d, (L.map Prod.fst).prod u (sweepPackClean m n a_w lbl f d) =
          if ∃ d' : QubitVec n, u = sweepPackClean m n a_w lbl f d' then
            (L.map Prod.snd).prod (fun q => u (sweepDataEmb m n a_w q)) d
          else 0 := by
      intro L f hL; induction L with
      | nil =>
          intro u d
          simp only [List.map_nil, List.prod_nil, Matrix.one_apply]
          by_cases hex : ∃ d' : QubitVec n, u = sweepPackClean m n a_w lbl f d'
          · simp only [hex, ↓reduceIte]; rcases hex with ⟨d', rfl⟩
            simp_rw [(sweepPackClean_wires m n a_w lbl f d').2.2.2.2.1]
            have hiff : sweepPackClean m n a_w lbl f d' = sweepPackClean m n a_w lbl f d ↔ d' = d :=
              ⟨fun h => (sweepPackClean_inj m n a_w h).2.2, fun h => by rw [h]⟩
            by_cases hdd : d' = d <;> simp [hiff, hdd]
          · simp only [hex, ↓reduceIte]
            rw [ite_eq_right (fun h => hex ⟨d, h⟩)]
      | cons p rest ih =>
          intro u d
          simp only [List.map_cons, List.prod_cons]
          exact ideal_clean_matrix_mul _ _ lbl f p.2 (rest.map Prod.snd).prod
            (hL p List.mem_cons_self) (ih fun q hq => hL q (List.mem_cons_of_mem p hq)) u d
    let G_prod : Matrix (QubitVec n) (QubitVec n) ℂ := (List.ofFn G_mat).prod
    have hGprod_u : G_prod ∈ Matrix.unitaryGroup (QubitVec n) ℂ := by
      have hmem : ∀ M ∈ List.ofFn G_mat, M ∈ Matrix.unitaryGroup (QubitVec n) ℂ := by
        intro M hM; rcases List.mem_ofFn.mp hM with ⟨r, rfl⟩; exact hG_u r
      dsimp only [G_prod]; generalize List.ofFn G_mat = Ls at hmem ⊢
      induction Ls with
      | nil => exact Submonoid.one_mem _
      | cons A rest ih =>
          rw [List.prod_cons]
          exact Submonoid.mul_mem _ (hmem A List.mem_cons_self) (ih fun M hM => hmem M (List.mem_cons_of_mem A hM))
    let emb := sweepDataWorkEmb m n a_w
    let fwdPass := (List.ofFn fun r : Fin R => evalCliffordTWord (gapInsertWord (a_w := a_w) gap Q r) * liftSubsetMat emb (A r)).prod
    let rawPass := (List.ofFn fun r : Fin R => liftSubsetMat emb (A r)).prod
    have hfwd : ∀ (f : Qubit) (u : QubitVec (sweepTotalQubits m n a_w)) (d : QubitVec n),
        fwdPass u (sweepPackClean m n a_w lbl f d) =
          if ∃ d' : QubitVec n, u = sweepPackClean m n a_w lbl f d' then
            G_prod (fun q => u (sweepDataEmb m n a_w q)) d
          else 0 := fun f => by
      let L := List.ofFn fun r : Fin R => (evalCliffordTWord (gapInsertWord (a_w := a_w) gap Q r) * liftSubsetMat emb (A r), G_mat r)
      have h1 : (L.map Prod.fst).prod = fwdPass := by simp [L, fwdPass, List.map_ofFn, Function.comp_def]
      have h2 : (L.map Prod.snd).prod = G_prod := by simp [L, G_prod, List.map_ofFn, Function.comp_def]
      rw [← h1, ← h2]
      refine hlist_prod_clean L f fun p hp u d => ?_
      rcases List.mem_ofFn.mp hp with ⟨r, rfl⟩
      have hm := ideal_clean_matrix_mul _ _ lbl f 1 (G_mat r) (hgap_id r f)
        (ideal_embed_clean (A r) (G_mat r) (hG_impl r) lbl f) u d
      rwa [Matrix.one_mul] at hm
    have hraw : ∀ (f : Qubit) (u : QubitVec (sweepTotalQubits m n a_w)) (d : QubitVec n),
        rawPass u (sweepPackClean m n a_w lbl f d) =
          if ∃ d' : QubitVec n, u = sweepPackClean m n a_w lbl f d' then
            G_prod (fun q => u (sweepDataEmb m n a_w q)) d
          else 0 := fun f => by
      let L := List.ofFn fun r : Fin R => (liftSubsetMat emb (A r), G_mat r)
      have h1 : (L.map Prod.fst).prod = rawPass := by simp [L, rawPass, List.map_ofFn, Function.comp_def]
      have h2 : (L.map Prod.snd).prod = G_prod := by simp [L, G_prod, List.map_ofFn, Function.comp_def]
      rw [← h1, ← h2]
      refine hlist_prod_clean L f fun p hp u d => ?_
      rcases List.mem_ofFn.mp hp with ⟨r, rfl⟩
      exact ideal_embed_clean (A r) (G_mat r) (hG_impl r) lbl f u d
    -- Adjoint `rawPass†` acts as `G_prodᴴ` on the clean subspace!
    have hundo : ∀ (f : Qubit) (u : QubitVec (sweepTotalQubits m n a_w)) (d : QubitVec n),
        rawPassᴴ u (sweepPackClean m n a_w lbl f d) =
          if ∃ d' : QubitVec n, u = sweepPackClean m n a_w lbl f d' then
            G_prodᴴ (fun q => u (sweepDataEmb m n a_w q)) d
          else 0 := fun f u d => by
      have hunit_col : ∑ y : QubitVec (sweepTotalQubits m n a_w),
          ‖(rawPass)ᴴ y (sweepPackClean m n a_w lbl f d)‖ ^ 2 = 1 := by
        have hu : rawPass ∈ Matrix.unitaryGroup _ ℂ := by
          apply list_prod_mem_unitary
          intro M hM
          rcases List.mem_ofFn.mp hM with ⟨r,rfl⟩
          exact liftSubsetMat_mem_unitary _ (hA r)
        have hHu : (rawPass)ᴴ ∈ Matrix.unitaryGroup _ ℂ := by
          rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
          exact (Matrix.mem_unitaryGroup_iff').mp hu
        have h1 := congrFun₂ ((Matrix.mem_unitaryGroup_iff').mp hHu)
          (sweepPackClean m n a_w lbl f d) (sweepPackClean m n a_w lbl f d)
        rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply_eq] at h1
        have hre := congrArg Complex.re h1
        simp only [Complex.one_re, Matrix.conjTranspose_apply, Complex.re_sum] at hre
        rw [← hre]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        rfl
      have hsub_col : ∑ d' : QubitVec n,
          ‖(rawPass)ᴴ (sweepPackClean m n a_w lbl f d') (sweepPackClean m n a_w lbl f d)‖ ^ 2 = 1 := by
        have h1 : ∀ d' : QubitVec n,
            (rawPass)ᴴ (sweepPackClean m n a_w lbl f d') (sweepPackClean m n a_w lbl f d) =
              G_prodᴴ d' d := fun d' => by
          rw [Matrix.conjTranspose_apply, hraw f]
          have hex : ∃ d₀, sweepPackClean m n a_w lbl f d = sweepPackClean m n a_w lbl f d₀ := ⟨d, rfl⟩
          simp only [hex, ↓reduceIte]
          have hdata : (fun q => sweepPackClean m n a_w lbl f d (sweepDataEmb m n a_w q)) = d :=
            funext fun q => (sweepPackClean_wires m n a_w lbl f d).2.2.2.2.1 q
          rw [hdata]; rfl
        simp_rw [h1]
        have hGu : G_prod * G_prodᴴ = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff).mp hGprod_u
        have h2 := congrFun₂ hGu d d
        rw [Matrix.mul_apply, Matrix.one_apply_eq] at h2
        have hre := congrArg Complex.re h2
        simp only [Complex.one_re, Complex.re_sum] at hre
        rw [← hre]
        refine Finset.sum_congr rfl fun d' _ => ?_
        have hstar : G_prod d d' = star (G_prodᴴ d' d) := by simp [Matrix.conjTranspose_apply]
        rw [hstar, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      by_cases hex : ∃ d' : QubitVec n, u = sweepPackClean m n a_w lbl f d'
      · simp only [hex, ↓reduceIte]; rcases hex with ⟨d', rfl⟩
        rw [Matrix.conjTranspose_apply, hraw f]
        have hex2 : ∃ d₀, sweepPackClean m n a_w lbl f d = sweepPackClean m n a_w lbl f d₀ := ⟨d, rfl⟩
        simp only [hex2, ↓reduceIte]
        have hdata1 : (fun q => sweepPackClean m n a_w lbl f d (sweepDataEmb m n a_w q)) = d :=
          funext fun q => (sweepPackClean_wires m n a_w lbl f d).2.2.2.2.1 q
        have hdata2 : (fun q => sweepPackClean m n a_w lbl f d' (sweepDataEmb m n a_w q)) = d' :=
          funext fun q => (sweepPackClean_wires m n a_w lbl f d').2.2.2.2.1 q
        rw [hdata1, hdata2]; rfl
      · simp only [hex, ↓reduceIte]
        let S := Finset.image (fun d' : QubitVec n => sweepPackClean m n a_w lbl f d') Finset.univ
        have hu_not : u ∉ S := by
          intro hm; rcases Finset.mem_image.mp hm with ⟨d', _, hd'⟩; exact hex ⟨d', hd'.symm⟩
        have hS_sum : ∑ y ∈ S, ‖(rawPass)ᴴ y (sweepPackClean m n a_w lbl f d)‖ ^ 2 = 1 := by
          rw [Finset.sum_image (fun d₁ _ d₂ _ h => (sweepPackClean_inj m n a_w h).2.2)]
          exact hsub_col
        have hcomp_zero : ∑ y ∈ Finset.univ \ S,
            ‖(rawPass)ᴴ y (sweepPackClean m n a_w lbl f d)‖ ^ 2 = 0 := by
          have hadd := Finset.sum_sdiff (Finset.subset_univ S)
            (f := fun y => ‖(rawPass)ᴴ y (sweepPackClean m n a_w lbl f d)‖ ^ 2)
          linarith [hunit_col, hS_sum]
        have hu_sq : ‖(rawPass)ᴴ u (sweepPackClean m n a_w lbl f d)‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hcomp_zero u
            (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu_not⟩)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hu_sq)
    have hcancel : ∀ (f : Qubit) (u : QubitVec (sweepTotalQubits m n a_w)) (d : QubitVec n),
        (fwdPass * rawPassᴴ) u (sweepPackClean m n a_w lbl f d) =
          if ∃ d' : QubitVec n, u = sweepPackClean m n a_w lbl f d' then
            (1 : Matrix (QubitVec n) (QubitVec n) ℂ) (fun q => u (sweepDataEmb m n a_w q)) d
          else 0 := fun f u d => by
      have hGu : G_prod * G_prodᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff).mp hGprod_u
      have hm := ideal_clean_matrix_mul _ _ lbl f G_prod G_prodᴴ (hfwd f) (hundo f) u d
      rwa [hGu] at hm
    unfold idealSweepMatrix
    rw [evalCliffordTWord_negY, Matrix.mul_apply]
    have hsum : ∑ y : QubitVec (sweepTotalQubits m n a_w),
        liftSingleQubitGate (sweepFlagWire m n a_w) (-(pauli1Mat .Y)) x y *
        (fwdPass * rawPassᴴ) y (sweepPackClean m n a_w lbl flag data) =
        liftSingleQubitGate (sweepFlagWire m n a_w) (-(pauli1Mat .Y)) x (sweepPackClean m n a_w lbl flag data) := by
      rw [Finset.sum_eq_single (sweepPackClean m n a_w lbl flag data)]
      · rw [hcancel]
        have hex : ∃ d', sweepPackClean m n a_w lbl flag data = sweepPackClean m n a_w lbl flag d' := ⟨data, rfl⟩
        simp only [hex, ↓reduceIte]
        have hdata : (fun q => sweepPackClean m n a_w lbl flag data (sweepDataEmb m n a_w q)) = data :=
          funext fun q => (sweepPackClean_wires m n a_w lbl flag data).2.2.2.2.1 q
        rw [hdata, Matrix.one_apply_eq, mul_one]
      · intro y _ hy
        rw [hcancel]
        by_cases hex : ∃ d', y = sweepPackClean m n a_w lbl flag d'
        · rcases hex with ⟨d', rfl⟩
          have hne : d' ≠ data := fun h => hy (by rw [h])
          have hdata : (fun q => sweepPackClean m n a_w lbl flag d' (sweepDataEmb m n a_w q)) = d' :=
            funext fun q => (sweepPackClean_wires m n a_w lbl flag d').2.2.2.2.1 q
          simp [hdata, hne]
        · simp [hex]
      · simp
    rw [hsum]
    unfold liftSingleQubitGate
    have hflag_iff : (∀ j : Fin (sweepTotalQubits m n a_w), j ≠ sweepFlagWire m n a_w →
        x j = sweepPackClean m n a_w lbl flag data j) ↔
        x = sweepPackClean m n a_w lbl (x (sweepFlagWire m n a_w)) data := by
      constructor
      · intro h; funext j
        by_cases hj : j = sweepFlagWire m n a_w
        · subst hj; exact ((sweepPackClean_wires m n a_w lbl _ data).2.2.2.1).symm
        · rw [h j hj]
          unfold sweepPackClean; dsimp only
          have hne : j.val ≠ Nat.clog 2 m + Nat.clog 2 m + 1 := fun hv => hj (Fin.ext hv)
          by_cases h1 : j.val < Nat.clog 2 m
          · simp [h1]
          · by_cases h2 : j.val < Nat.clog 2 m + Nat.clog 2 m
            · simp [h1, h2]
            · by_cases h3 : j.val = Nat.clog 2 m + Nat.clog 2 m
              · simp [h3]
              · simp [h1, h2, h3, hne]
      · intro hx j hj; rw [hx]
        unfold sweepPackClean; dsimp only
        have hne : j.val ≠ Nat.clog 2 m + Nat.clog 2 m + 1 := fun hv => hj (Fin.ext hv)
        by_cases h1 : j.val < Nat.clog 2 m
        · simp [h1]
        · by_cases h2 : j.val < Nat.clog 2 m + Nat.clog 2 m
          · simp [h1, h2]
          · by_cases h3 : j.val = Nat.clog 2 m + Nat.clog 2 m
            · simp [h3]
            · simp [h1, h2, h3, hne]
    by_cases hex : ∃ (f' : Qubit) (d' : QubitVec n), x = sweepPackClean m n a_w lbl f' d'
    · simp only [hex, ↓reduceIte]
      rcases hex with ⟨f', d', rfl⟩
      have hxw := sweepPackClean_wires m n a_w lbl f' d'
      have hdata : (fun q => sweepPackClean m n a_w lbl f' d' (sweepDataEmb m n a_w q)) = d' :=
        funext fun q => hxw.2.2.2.2.1 q
      unfold sweepExtObs
      simp only [hnat_eq, hlt, ↓reduceDIte]
      change (if _ then _ else 0) = (negYFlagOp (1 : HermitianMat (QubitVec n) ℂ)).mat
        ((qubitProdEquiv n).symm _) ((qubitProdEquiv n).symm _)
      rw [negYFlagOp_mat]
      simp only [Matrix.kroneckerMap_apply, qubitProdEquiv, Equiv.coe_fn_symm_mk, Fin.cons_zero, Fin.cons_succ,
        HermitianMat.mat_one, Matrix.one_apply, hxw.2.2.2.1, hdata, (sweepPackClean_wires m n a_w lbl flag data).2.2.2.1]
      by_cases hdd : d' = data
      · subst hdd
        have hcond : ∀ j : Fin (sweepTotalQubits m n a_w), j ≠ sweepFlagWire m n a_w →
            sweepPackClean m n a_w lbl f' d' j = sweepPackClean m n a_w lbl flag d' j :=
          hflag_iff.mpr (by rw [hxw.2.2.2.1])
        rw [ite_eq_left hcond, ite_eq_left rfl, mul_one]
      · have hnot : ¬ ∀ j : Fin (sweepTotalQubits m n a_w), j ≠ sweepFlagWire m n a_w →
            sweepPackClean m n a_w lbl f' d' j = sweepPackClean m n a_w lbl flag data j := fun h =>
          hdd (sweepPackClean_inj m n a_w (hflag_iff.mp h)).2.2
        simp [hnot, hdd]
    · simp only [hex, ↓reduceIte]
      have hnot : ¬ ∀ j : Fin (sweepTotalQubits m n a_w), j ≠ sweepFlagWire m n a_w →
          x j = sweepPackClean m n a_w lbl flag data j := fun h => hex ⟨x (sweepFlagWire m n a_w), data, hflag_iff.mp h⟩
      simp [hnot]

end
end WUP.ADAPTGradients
