import WUP.PauliTomography.UniformBellMemory
import WUP.PauliTomography.UniformBellUpdate
import WUP.PauliTomography.UniformReadoutBounds

/-! Per-label SRam code for the retry tree. Inputs are addresses of two Bell
    records, a Pauli row, and the packed shots. No expression is specialized
    to the values in these records. -/
namespace WUP.PauliTomography
open WUP.Foundations WUP.InfoGain

def RunsRat (R M W S : ℕ) (mem : ℕ → ℕ) (e : RatExpr) (q : RatPair) : Prop :=
  let prog := e.compile R M W
  sramMaxCoins prog = 0 ∧
  sramWorstBitOps prog ≤ S * NatExpr.unitCost M W ∧
  NatExpr.syntaxNodes prog ≤ 7*S + 2 ∧
  ∀ (cs : ℕ → Bool) (st : SRamState (R+1) M W),
    (∀ j < e.span, (st.readMemNat j).val = mem j) →
    RatExpr.Holds q st (execSRam prog cs st).1

theorem RunsRat.of_bounds {R M W S A K : ℕ}
    {mem : ℕ → ℕ} {e : RatExpr} {q : RatPair}
    (he : e.Rep mem q) (hs : e.size ≤ S) (ha : e.span ≤ A) (hk : e.peak mem ≤ K)
    (hr : S ≤ R) (hw : 1 ≤ W) (haddr : A < 2^W) (hword : K < 2^W) :
    RunsRat R M W S mem e q := by
  obtain ⟨hc,ht,hn⟩ := e.compile_resources R M W
  refine ⟨hc, ht.trans (Nat.mul_le_mul_right _ hs), hn.trans (by omega), ?_⟩
  exact fun cs st hx => e.compile_bounded mem cs st hx (hs.trans hr) hw
    (ha.trans_lt haddr) (hk.trans_lt hword) he

variable {n addr V J base bp R M W : ℕ} {P : PauliString n} {mem : ℕ → ℕ}
    {ys : Fin V → Fin n → Qubit × Qubit} {xs : Fin J → Fin n → Qubit × Qubit}

theorem runRowTally (hl : PauliRow mem addr P) (hV : 0 < V) (hy : BellRows mem base ys)
    (hr : rowTallySize n V ≤ R) (hw : 1 ≤ W)
    (ha : rowTallySpan n addr V base < 2^W) (hk : rowTallyPeak V < 2^W) :
    RunsRat R M W (rowTallySize n V) mem (rowTallyExpr n addr V base) (bellTallyRat hV P ys) := by
  obtain ⟨he,hp⟩ := rowTallyExpr_spec hl hV hy
  obtain ⟨hs,hd⟩ := rowTallyExpr_bound n addr V base
  exact RunsRat.of_bounds he hs hd hp hr hw ha hk

theorem runRowPass (hl : PauliRow mem addr P) (hJ : 0 < J) (hV : 0 < V)
    (hx : BellRows mem bp xs) (hy : BellRows mem base ys)
    (hr : rowPassSize n J V ≤ R) (hw : 1 ≤ W)
    (ha : rowPassSpan n addr J V bp base < 2^W) (hk : rowPassPeak J V < 2^W) :
    let e := rowPassExpr n addr J V bp base
    let prog := e.compile R M W 0
    sramMaxCoins prog = 0 ∧
    sramWorstBitOps prog ≤ rowPassSize n J V * NatExpr.unitCost M W ∧
    NatExpr.syntaxNodes prog ≤ 7*rowPassSize n J V ∧
    ∀ (cs : ℕ → Bool) (st : SRamState (R+1) M W),
      (∀ j < e.span, (st.readMemNat j).val = mem j) →
      NatExpr.Holds 0 (((bellTallyRat hJ P xs).mul ⟨1,2,by decide⟩).leCheck
        (bellTallyRat hV P ys).abs).toNat st (execSRam prog cs st).1 := by
  intro e prog
  obtain ⟨hs,hd⟩ := rowPassExpr_bound n addr J V bp base
  obtain ⟨hc,ht,hn⟩ := e.compile_resources R M W 0
  refine ⟨hc, ht.trans (Nat.mul_le_mul_right _ hs), hn.trans (Nat.mul_le_mul_left _ hs), ?_⟩
  intro cs st hmem
  rw [← rowPassExpr_spec hl hJ hV hx hy]
  exact e.compile_bounded mem cs st hmem 0 (by simp only [zero_add]; exact hs.trans hr)
    hw (hd.trans_lt ha) ((rowPassExpr_peak hl hJ hV hx hy).trans_lt hk)

theorem TransitionRows.packed {m G aExp uExp k' : ℕ}
    {dbun : DetSavedGroupBundle n m G}
    {out : oneTransitionStepV ((2 : ℝ) ^ (-(aExp : ℤ))) ((2 : ℝ) ^ (-(uExp : ℤ))) dbun.toIdeal k'}
    {i : Fin m} (h : TransitionRows mem base aExp uExp dbun k' out i) :
    let a : ℝ := (2 : ℝ) ^ (-(aExp : ℤ))
    let u := if k' = 0 then dbun.tExp else uExp
    let t := if k' = 0 then (dbun.circ (dbun.grp i)).slotExp else pauliSlotCountExp m dbun.k uExp
    let B := if k' = 0 then rotStep (pauliR a) 1 * pauliB a else pauliB a
    ∃ shots : Fin B → Fin (4^t) → Bool × Fin (2^(t+u)), ShotRows mem base shots := by
  intro a u t B
  let v : ℝ := (2 : ℝ) ^ (-(uExp : ℤ))
  have he : oneTransitionN v dbun.toIdeal k' i = 4 ^ t := by
    dsimp only [oneTransitionN, t, DetSavedGroupBundle.toIdeal, DetPauliSavedCircuit.toIdeal,
      DetPauliSavedCircuit.L, v]
    split_ifs
    · rfl
    · exact pauliSlotCount_eq_pow_four_exp dbun.hk
  let q := fun s : Fin (4^t) => oneTransitionShotEquiv v dbun.toIdeal k' ⟨i, Fin.cast he.symm s⟩
  have hm : ∀ s, oneTransitionM v dbun.toIdeal k' (q s) = 2^(t+u) := by
    intro s
    dsimp only [oneTransitionM]
    have hi : ((oneTransitionShotEquiv v dbun.toIdeal k').symm (q s)).1 = i := by simp [q]
    rw [hi, he]
    have hu : (if k' = 0 then dbun.toIdeal.t else v) = (2 : ℝ) ^ (-(u : ℤ)) := by
      dsimp only [u, DetSavedGroupBundle.toIdeal, v]; split_ifs <;> rfl
    rw [hu]
    exact pauliOffsetCellCount_eq_pow2 t u
  refine ⟨fun l s => ((out l (q s)).1, Fin.cast (hm s) (out l (q s)).2), ?_⟩
  intro l s
  have hh := h l (Fin.cast he.symm s)
  simp only [Fin.val_cast] at hh
  have he' := congrArg (fun n => base+2*(l.val*n+s.val)) he
  rw [he'] at hh
  exact hh

def recordReadExpr (n addr J V bp bz base k' u t B : ℕ) :=
  readTransitionExpr (rowTallyExpr n addr J bp) (rowTallyExpr n addr V bz) base k' u t B

def recordReadSize (n J V B t : ℕ) := readTransitionSize (rowTallySize n J) (rowTallySize n V) B t
def recordReadSpan (n addr J V bp bz base B t : ℕ) :=
  max (rowPassSpan n addr J V bp bz) (base+2*(B*4^t))
def recordReadPeak (J V B t u : ℕ) :=
  2 * ((rowTallyPeak J * rowTallyPeak V) * readRawBound u t B (2^(t+u)))

/-- A linear width in the two Bell repetition counts, shot repetitions,
    and dyadic exponents, independent of the offset alphabet cardinality. -/
def recordWordWidth (J V B t u : ℕ) :=
  1 + ((rowTallyPeak J + rowTallyPeak V) + (B+(t+t)+(t+u)+u+3))

theorem recordReadPeak_lt (J V B t u : ℕ) :
    recordReadPeak J V B t u < 2^(recordWordWidth J V B t u) := by
  let F := 2^(B+(t+t)+(t+u)+u)
  have hf : F = (2^B * 4^t * 2^(t+u))*2^u := by
    dsimp only [F]
    rw [pow_add 2 _ u, pow_add 2 _ (t+u), pow_add 2 B, pow_add 2 t t, ← mul_pow]
    rfl
  have h1 : B*(4^t*(2*(2^(t+u))))*2^u ≤ 2*F := by
    rw [hf]
    calc
      _ = 2*(B*4^t*2^(t+u)*2^u) := by ring
      _ ≤ _ := by gcongr; exact Nat.lt_two_pow_self.le
  have h2 : B*(4^t*(2*(2^(t+u)))) ≤ 2*F :=
    (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2^u)).trans h1
  have h3 : 2^u ≤ F := Nat.pow_le_pow_right (by decide) (by omega)
  have h4 : 2*B*2^t*2^(t+u) ≤ 2*F := by
    refine le_trans ?_ h2
    rw [show 2*B*2^t*2^(t+u) = B*(2^t*(2*2^(t+u))) by ring]
    gcongr
    norm_num
  have hr : readRawBound u t B (2^(t+u)) < 2^(B+(t+t)+(t+u)+u+3) := by
    unfold readRawBound
    rw [pow_add _ _ 3]
    change _ < F*8
    have : 0 < F := by unfold F; positivity
    omega
  unfold recordReadPeak recordWordWidth
  rw [pow_add 2 1, pow_one, pow_add 2 (rowTallyPeak J + rowTallyPeak V), pow_add 2 (rowTallyPeak J)]
  exact Nat.mul_lt_mul_of_pos_left
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le))
      (Nat.mul_lt_mul_of_pos_left hr (by positivity))) (by decide)

/-- Exact reached-state execution with a dynamic Pauli row, pilot record,
    previous Bell comparison, and the current sign/cell rows. -/
theorem runDetReadoutStepRat {m G aExp uExp k' bz : ℕ}
    (dbun : DetSavedGroupBundle n m G) (p z : Fin m → RatPair)
    (out : oneTransitionStepV ((2 : ℝ) ^ (-(aExp : ℤ))) ((2 : ℝ) ^ (-(uExp : ℤ))) dbun.toIdeal k')
    (i : Fin m) (hrows : TransitionRows mem base aExp uExp dbun k' out i)
    (hl : PauliRow mem addr (dbun.P_pos i)) (hJ : 0 < J) (hV : 0 < V)
    (hx : BellRows mem bp xs) (hy : BellRows mem bz ys)
    (hp : p i = bellTallyRat hJ (dbun.P_pos i) xs)
    (hz : z i = bellTallyRat hV (dbun.P_pos i) ys) :
    let a : ℝ := (2 : ℝ) ^ (-(aExp : ℤ))
    let u := if k' = 0 then dbun.tExp else uExp
    let t := if k' = 0 then (dbun.circ (dbun.grp i)).slotExp else pauliSlotCountExp m dbun.k uExp
    let B := if k' = 0 then rotStep (pauliR a) 1 * pauliB a else pauliB a
    recordReadSize n J V B t ≤ R → 1 ≤ W →
    recordReadSpan n addr J V bp bz base B t < 2^W →
    recordWordWidth J V B t u ≤ W →
    RunsRat R M W (recordReadSize n J V B t) mem (recordReadExpr n addr J V bp bz base k' u t B)
      (detReadoutStepRat aExp uExp dbun p z k' out i) := by
  intro a u t B hR hW haddr hword
  let px := rowTallyExpr n addr J bp
  let zx := rowTallyExpr n addr V bz
  obtain ⟨he₁,hp₁⟩ := rowTallyExpr_spec hl hJ hx
  obtain ⟨he₂,hp₂⟩ := rowTallyExpr_spec hl hV hy
  rw [← hp] at he₁
  rw [← hz] at he₂
  have hb := readTransitionExpr_bound px zx base k' u t B
  have hpz := rowTallyExpr_bound n addr J bp
  have hzz := rowTallyExpr_bound n addr V bz
  refine RunsRat.of_bounds (readTransitionExpr_rep dbun p z out i he₁ he₂ hrows)
    (hb.1.trans ?_) (hb.2.1.trans ?_) ?_ hR hW haddr ((recordReadPeak_lt J V B t u).trans_le (Nat.pow_le_pow_right (by decide) hword))
  · unfold recordReadSize readTransitionSize
    dsimp only [px, zx]
    omega
  · exact max_le_max (max_le_max hpz.2 hzz.2) le_rfl
  · obtain ⟨shots,hshots⟩ := hrows.packed
    have hpj : 0 < rowTallyPeak J := by unfold rowTallyPeak; omega
    have hpv : 0 < rowTallyPeak V := by unfold rowTallyPeak; omega
    refine readoutExpr_peak u hshots ?_ (Nat.mul_pos hpj hpv)
    split
    · exact RatExpr.divSafe_peak_le _ _ mem _ _ hpj hpv hp₁ hp₂
    · have := Nat.mul_pos hpj hpv
      simp [RatExpr.ofNat, RatExpr.ofInt, IntExpr.ofNat, RatExpr.peak, IntExpr.peak, NatExpr.peak]
      omega

theorem runPairReadout {u B K a S A : ℕ} {d : RatExpr} {q : RatPair}
    {shots : Fin B → Bool × Fin K}
    (hd : d.Rep mem q) (hb : 0 < B) (hm : 0 < K)
    (h : ∀ i, mem (base+2*i.val) = (shots i).1.toNat ∧ mem (base+2*i.val+1) = (shots i).2.val)
    (hsize : d.size ≤ S) (hspan : d.span ≤ A) (hpeak : d.peak mem ≤ a) (ha : 0 < a)
    (hr : 2*(S + (7+B*15))+7 ≤ R) (hw : 1 ≤ W)
    (haddr : max A (base+2*B) < 2^W)
    (hword : 2*(a*readRawBound u 0 B K) < 2^W) :
    RunsRat R M W (2*(S+(7+B*15))+7) mem (pairReadoutExpr d base u B K)
      (pairReadoutStepRat q u B K hb hm shots) := by
  have hh := readoutExpr_bound d base u 0 B K
  have hshots : ShotRows mem base (fun i (_ : Fin (4^0)) => shots i) := by
    intro i j
    have hj : j.val = 0 := by have := j.isLt; simp at this; omega
    simpa [hj] using h i
  refine RunsRat.of_bounds (pairReadoutExpr_rep hd hb hm h)
    (hh.1.trans ?_) (hh.2.1.trans ?_) (readoutExpr_peak u hshots hpeak ha) hr hw haddr hword
  · simp only [pow_zero, one_mul]
    omega
  · simpa using max_le_max hspan (le_refl (base + 2*B))

/-- Each reachable comparison branch has a single raw Bell record. All of its
    updated rational coordinates and success bits are computed by the very
    same finite programs, with only the label address varying by coordinate. -/
theorem transition_record {n m G : ℕ} (synth : UniformFiniteSynth1)
    (aExp uExp E : ℕ) (dbun : DetSavedGroupBundle n m G) (p z : Fin m → RatPair)
    (R_trot p_sk p_bits : ℕ)
    (τ : AdaptiveBatchProtocol.Transcript
      (detOneTransitionProto synth aExp uExp E dbun p z R_trot p_sk p_bits)) :
    let V := pauliV ((2 : ℝ) ^ (-(aExp : ℤ))) E
    let o := AdaptiveBatchProtocol.transcriptOut τ
    ∃ ys : Fin V → Fin n → Qubit × Qubit,
      ∀ i, o.zNewRat i = bellTallyRat (le_max_left 1 _) (dbun.P_pos i) ys ∧
      o.passed i = ((p i).mul ⟨1,2,by decide⟩).leCheck (o.zNewRat i).abs := by
  intro V
  dsimp only
  obtain ⟨τh, τb, hEq⟩ := protoBind_transcriptOut_exists _ _ τ
  obtain ⟨τbell, hEqb⟩ := protoMap_transcriptOut_exists _ _ τb
  erw [hEq, hEqb]
  exact ⟨AdaptiveBatchProtocol.transcriptOut τbell, fun _ => ⟨rfl,rfl⟩⟩

theorem retry_update {p : RatPair}
    (hl : PauliRow mem addr P) (hJ : 0 < J) (hV : 0 < V)
    (hx : BellRows mem bp xs) (hy : BellRows mem base ys)
    (hp : p = bellTallyRat hJ P xs)
    (hR : rowPassSize n J V ≤ R) (hW : 1 ≤ W)
    (haddr : rowPassSpan n addr J V bp base < 2^W) (hword : rowPassPeak J V < 2^W) :
    let z := bellTallyRat hV P ys
    let passed := ((p.mul ⟨1,2,by decide⟩).leCheck z.abs)
    RunsRat R M W (rowTallySize n V) mem (rowTallyExpr n addr V base) z ∧
    RunsRat R M W (rowTallySize n J) mem (rowTallyExpr n addr J bp) p ∧
    ∀ (cs : ℕ → Bool) (st : SRamState (R+1) M W),
      (∀ j < rowPassSpan n addr J V bp base, (st.readMemNat j).val = mem j) →
      NatExpr.Holds 0 passed.toNat st
        (execSRam ((rowPassExpr n addr J V bp base).compile R M W 0) cs st).1 := by
  subst p
  have hs := rowPassExpr_bound n addr J V bp base
  have hu := runRowPass (M := M) hl hJ hV hx hy hR hW haddr hword
  unfold rowPassSize at hR
  unfold rowPassSpan at haddr
  unfold rowPassPeak at hword
  have hpj : 0 < rowTallyPeak J := by unfold rowTallyPeak; omega
  have hpv : 0 < rowTallyPeak V := by unfold rowTallyPeak; omega
  have h1 := Nat.le_mul_of_pos_left (rowTallyPeak V) hpj
  have h2 := Nat.le_mul_of_pos_right (rowTallyPeak J) hpv
  exact ⟨runRowTally hl hV hy (by omega) hW (by omega) (by omega),
    runRowTally hl hJ hx (by omega) hW (by omega) (by omega),
    fun cs st hst => hu.2.2.2 cs st (fun j hj => hst j (hj.trans_le hs.2))⟩

end WUP.PauliTomography

