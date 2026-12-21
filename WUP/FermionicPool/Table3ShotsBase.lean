import WUP.FermionicPool.Table3SRamLib

namespace WUP.FermionicPool

open BigOperators Matrix WUP.Foundations
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

/-! ## Section 1: Physical Wire Alignment, Dynamic Shot Engine & Zero-HOAS Subroutines -/

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

section StructuralShotInfra

/-! ### 1.1 Exact Wire Reindexing (`1 * n + 0 = n` & `2 * n + 0 = 2 * n`) -/

/-- Exact wire-index cast equivalence `QubitVec q₁ ≃ QubitVec q₂` from `h : q₁ = q₂`. -/
def qubitVecCongr {q₁ q₂ : ℕ} (h : q₁ = q₂) : QubitVec q₁ ≃ QubitVec q₂ where
  toFun x i := x (i.cast h.symm)
  invFun y i := y (i.cast h)
  left_inv x := by funext i; simp
  right_inv y := by funext i; simp

/-- Cast a single `CliffordTGate q₁` along `h : q₁ = q₂`. -/
def reindexCliffordTGate {q₁ q₂ : ℕ} (h : q₁ = q₂) : CliffordTGate q₁ → CliffordTGate q₂
  | .H i => .H (i.cast h)
  | .T i => .T (i.cast h)
  | .Tdag i => .Tdag (i.cast h)
  | .CNOT c t hne => .CNOT (c.cast h) (t.cast h) (fun he => hne (Fin.ext (by simpa using congrArg Fin.val he)))

/-- Cast a `CliffordTGate` word along `h : q₁ = q₂`. -/
def reindexCliffordTWord {q₁ q₂ : ℕ} (h : q₁ = q₂) (w : List (CliffordTGate q₁)) :
    List (CliffordTGate q₂) :=
  w.map (reindexCliffordTGate h)

@[simp]
lemma reindexCliffordTWord_length {q₁ q₂ : ℕ} (h : q₁ = q₂) (w : List (CliffordTGate q₁)) :
    (reindexCliffordTWord h w).length = w.length := by
  simp [reindexCliffordTWord]

lemma reindexCliffordTWord_append {q₁ q₂ : ℕ} (h : q₁ = q₂) (w₁ w₂ : List (CliffordTGate q₁)) :
    reindexCliffordTWord h (w₁ ++ w₂) = reindexCliffordTWord h w₁ ++ reindexCliffordTWord h w₂ := by
  simp [reindexCliffordTWord]

lemma reindexCliffordTWord_pureClifford {q₁ q₂ : ℕ} (h : q₁ = q₂) {w : List (CliffordTGate q₁)}
    (hp : IsPureClifford w) : IsPureClifford (reindexCliffordTWord h w) := by
  induction hp with
  | nil => exact .nil
  | H i _ ih => exact .H (i.cast h) ih
  | S i _ ih => exact .S (i.cast h) ih
  | Sdag i _ ih => exact .Sdag (i.cast h) ih
  | CNOT c t hne _ ih =>
      exact .CNOT (c.cast h) (t.cast h)
        (fun he => hne (Fin.ext (by simpa using congrArg Fin.val he))) ih

lemma evalCliffordTWord_reindex {q₁ q₂ : ℕ} (h : q₁ = q₂) (w : List (CliffordTGate q₁))
    (x y : QubitVec q₂) :
    evalCliffordTWord (reindexCliffordTWord h w) x y =
      evalCliffordTWord w ((qubitVecCongr h).symm x) ((qubitVecCongr h).symm y) := by
  subst h
  have hgid : reindexCliffordTGate (rfl : q₁ = q₁) = id := by
    funext g; cases g <;> rfl
  have hwid : reindexCliffordTWord (rfl : q₁ = q₁) w = w := by
    simp [reindexCliffordTWord, hgid]
  rw [hwid]; rfl

/-- Exact equality between `realizedUnitaryCompPOVM 1 n 0` and `directUnitaryPOVM` on `1` copy
    (`0` ancillas, `0` TV error!). -/
theorem realizedUnitaryCompPOVM_one_zero_measure {n : ℕ}
    (w : List (CliffordTGate n)) (ρ : MState (QubitVec n)) (y : QubitVec (1 * n + 0)) :
    let h1 : n = 1 * n + 0 := by omega
    let w' := reindexCliffordTWord h1 w
    ((realizedUnitaryCompPOVM 1 n 0 (evalCliffordTWord w')
        (evalCliffordTWord_mem_unitary w')).measure (ρ ⊗ᴹ^ 1) y : ℝ) =
      ((directUnitaryPOVM (evalCliffordTWord w) (evalCliffordTWord_mem_unitary w)
        (stdBasisPOVM (QubitVec n))).measure ρ ((qubitVecCongr h1).symm y) : ℝ) := by
  intro h1 w'
  set U := evalCliffordTWord w
  set U' := evalCliffordTWord w'
  set e1 := qubitVecCongr h1
  have h1_emb : ∀ (z : QubitVec (1 * n + 0)) (x : Fin 1 → QubitVec n),
      batchAncEmbed 1 n 0 z x = if e1.symm z = x 0 then 1 else 0 := by
    intro z x
    simp only [batchAncEmbed, Matrix.of_apply]
    have hiff : (batchAncEquiv 1 n 0).symm z = (x, fun _ => (0 : Qubit)) ↔ e1.symm z = x 0 := by
      constructor
      · intro h
        have h1' := congrArg Prod.fst h
        funext j
        have h2 := congrFun (congrFun h1' 0) j
        simpa [batchAncEquiv, e1, qubitVecCongr, Fin.cast] using h2
      · intro h
        apply Prod.ext
        · funext c j
          have hc0 : c = 0 := Fin.ext (by omega)
          subst hc0
          have hj := congrFun h j
          simpa [batchAncEquiv, e1, qubitVecCongr, Fin.cast] using hj
        · funext r; exact r.elim0
    by_cases he : e1.symm z = x 0
    · rw [ite_eq_left (hiff.mpr he), ite_eq_left he]
    · rw [ite_eq_right (mt hiff.mp he), ite_eq_right he]
  have hmat_mul : ∀ (a : QubitVec (1 * n + 0)) (x : Fin 1 → QubitVec n),
      (U' * batchAncEmbed 1 n 0) a x = U (e1.symm a) (x 0) := by
    intro a x
    rw [Matrix.mul_apply]
    simp_rw [h1_emb]
    rw [Finset.sum_eq_single (e1 (x 0))]
    · rw [e1.symm_apply_apply, ite_eq_left rfl, mul_one]
      have hU := evalCliffordTWord_reindex h1 w a (e1 (x 0))
      simpa [U', U, w', e1] using hU
    · intro b _ hb
      have hne : e1.symm b ≠ x 0 := fun h => hb (e1.symm.injective (by rw [h, e1.symm_apply_apply]))
      rw [ite_eq_right hne, mul_zero]
    · simp
  have hprod1 : ∀ (x z : Fin 1 → QubitVec n), (ρ ⊗ᴹ^ 1).m x z = ρ.m (x 0) (z 0) := fun x z => by
    change ∏ i : Fin 1, ρ.m (x i) (z i) = ρ.m (x 0) (z 0)
    simp
  have hTr : (((U' * batchAncEmbed 1 n 0)ᴴ * ((stdBasisPOVM (QubitVec (1 * n + 0))).mats y).mat *
      (U' * batchAncEmbed 1 n 0)) * (ρ ⊗ᴹ^ 1).m).trace =
      ((Uᴴ * ((stdBasisPOVM (QubitVec n)).mats (e1.symm y)).mat * U) * ρ.m).trace := by
    have hstd : ∀ a b : QubitVec (1 * n + 0),
        ((stdBasisPOVM (QubitVec (1 * n + 0))).mats y).mat a b =
          ((stdBasisPOVM (QubitVec n)).mats (e1.symm y)).mat (e1.symm a) (e1.symm b) := by
      intro a b
      simp only [stdBasisPOVM, MState.mat_M, MState.pure_apply, stdBasisKet_apply]
      have ha : a = y ↔ e1.symm a = e1.symm y := e1.symm.injective.eq_iff.symm
      have hb : b = y ↔ e1.symm b = e1.symm y := e1.symm.injective.eq_iff.symm
      simp only [ha, hb]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      hmat_mul, hprod1, hstd]
    let eF : (Fin 1 → QubitVec n) ≃ QubitVec n :=
      { toFun := fun f => f 0
        invFun := fun v _ => v
        left_inv := fun f => funext fun c => by rw [show c = 0 from Fin.ext (by omega)]
        right_inv := fun _ => rfl }
    rw [← Equiv.sum_comp eF.symm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Equiv.sum_comp eF.symm]
    refine Finset.sum_congr rfl fun u _ => ?_
    congr 1
    rw [← Equiv.sum_comp e1]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    rw [← Equiv.sum_comp e1]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [eF]
  change Complex.re (((U' * batchAncEmbed 1 n 0)ᴴ * ((stdBasisPOVM (QubitVec (1 * n + 0))).mats y).mat *
      (U' * batchAncEmbed 1 n 0)) * (ρ ⊗ᴹ^ 1).m).trace =
    Complex.re ((Uᴴ * ((stdBasisPOVM (QubitVec n)).mats (e1.symm y)).mat * U) * ρ.m).trace
  rw [hTr]

/-- Exact equality between `realizedUnitaryCompPOVM 2 n 0` and `directUnitaryPOVM` on `2` copies
    (`0` ancillas, `splitTwoCopiesEquiv n`, `0` TV error!). -/
theorem realizedUnitaryCompPOVM_two_zero_measure {n : ℕ}
    (U : Matrix (QubitVec (2 * n)) (QubitVec (2 * n)) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QubitVec (2 * n)) ℂ)
    (ρ : MState (QubitVec n)) (y : QubitVec (2 * n)) :
    ((realizedUnitaryCompPOVM 2 n 0 U hU).measure (ρ ⊗ᴹ^ 2) y : ℝ) =
      ((directUnitaryPOVM U hU (stdBasisPOVM (QubitVec (2 * n)))).measure
        ((ρ ⊗ᴹ ρ).relabel (splitTwoCopiesEquiv n)) y : ℝ) := by
  let e2 : (Fin 2 → QubitVec n) ≃ QubitVec (2 * n) :=
    { toFun := fun f => (splitTwoCopiesEquiv n).symm (f 0, f 1)
      invFun := fun v c => if c.val = 0 then (splitTwoCopiesEquiv n v).1 else (splitTwoCopiesEquiv n v).2
      left_inv := fun f => funext fun c => by
        dsimp only
        rw [(splitTwoCopiesEquiv n).apply_symm_apply]
        fin_cases c <;> simp
      right_inv := fun v => by
        have hpair : (fun c : Fin 2 => if c.val = 0 then (splitTwoCopiesEquiv n v).1 else (splitTwoCopiesEquiv n v).2) 0 =
            (splitTwoCopiesEquiv n v).1 ∧
          (fun c : Fin 2 => if c.val = 0 then (splitTwoCopiesEquiv n v).1 else (splitTwoCopiesEquiv n v).2) 1 =
            (splitTwoCopiesEquiv n v).2 := ⟨rfl, rfl⟩
        simp only [hpair.1, hpair.2, Prod.mk.eta, (splitTwoCopiesEquiv n).symm_apply_apply] }
  have h2_emb : ∀ (z : QubitVec (2 * n)) (x : Fin 2 → QubitVec n),
      batchAncEmbed 2 n 0 z x = if z = e2 x then 1 else 0 := by
    intro z x
    simp only [batchAncEmbed, Matrix.of_apply]
    have hiff : (batchAncEquiv 2 n 0).symm z = (x, fun _ => (0 : Qubit)) ↔ z = e2 x := by
      constructor
      · intro h
        have h1' := congrArg Prod.fst h
        funext i
        by_cases hi : i.val < n
        · have h0 := congrFun (congrFun h1' 0) ⟨i.val, hi⟩
          simpa [batchAncEquiv, e2, splitTwoCopiesEquiv, hi] using h0
        · have h1'' := congrFun (congrFun h1' 1) ⟨i.val - n, by omega⟩
          simp only [batchAncEquiv, Equiv.coe_fn_symm_mk, Fin.val_one, one_mul] at h1''
          have hidx : (⟨n + (i.val - n), by omega⟩ : Fin (2 * n)) = i := Fin.ext (by dsimp; omega)
          simpa [e2, splitTwoCopiesEquiv, hi, hidx] using h1''
      · intro h
        subst h
        apply Prod.ext
        · funext c j
          fin_cases c
          · simp [batchAncEquiv, e2, splitTwoCopiesEquiv, j.isLt]
          · have hge : ¬ (n + j.val < n) := by omega
            simp [batchAncEquiv, e2, splitTwoCopiesEquiv, hge]
        · funext r; exact r.elim0
    by_cases he : z = e2 x
    · rw [ite_eq_left (hiff.mpr he), ite_eq_left he]
    · rw [ite_eq_right (mt hiff.mp he), ite_eq_right he]
  have hmat_mul : ∀ (a : QubitVec (2 * n)) (x : Fin 2 → QubitVec n),
      (U * batchAncEmbed 2 n 0) a x = U a (e2 x) := by
    intro a x
    rw [Matrix.mul_apply]
    simp_rw [h2_emb]
    rw [Finset.sum_eq_single (e2 x)]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  have hprod2 : ∀ (x z : Fin 2 → QubitVec n),
      (ρ ⊗ᴹ^ 2).m x z = ((ρ ⊗ᴹ ρ).relabel (splitTwoCopiesEquiv n)).m (e2 x) (e2 z) := by
    intro x z
    change ∏ i : Fin 2, ρ.m (x i) (z i) =
      (ρ.m ⊗ₖ ρ.m) (splitTwoCopiesEquiv n (e2 x)) (splitTwoCopiesEquiv n (e2 z))
    rw [Fin.prod_univ_two]
    simp [e2, Matrix.kroneckerMap_apply]
  have hTr : (((U * batchAncEmbed 2 n 0)ᴴ * ((stdBasisPOVM (QubitVec (2 * n))).mats y).mat *
      (U * batchAncEmbed 2 n 0)) * (ρ ⊗ᴹ^ 2).m).trace =
      ((Uᴴ * ((stdBasisPOVM (QubitVec (2 * n))).mats y).mat * U) *
        ((ρ ⊗ᴹ ρ).relabel (splitTwoCopiesEquiv n)).m).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      hmat_mul, hprod2]
    rw [← Equiv.sum_comp e2.symm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Equiv.sum_comp e2.symm]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp
  change Complex.re (((U * batchAncEmbed 2 n 0)ᴴ * ((stdBasisPOVM (QubitVec (2 * n))).mats y).mat *
      (U * batchAncEmbed 2 n 0)) * (ρ ⊗ᴹ^ 2).m).trace =
    Complex.re ((Uᴴ * ((stdBasisPOVM (QubitVec (2 * n))).mats y).mat * U) *
      ((ρ ⊗ᴹ ρ).relabel (splitTwoCopiesEquiv n)).m).trace
  rw [hTr]

/-! ### 1.2 Canonical Zero-HOAS 3-Stage Dynamic Pure-Clifford Shot (`realizedDynShot`) -/

/-- Canonical 3-stage zero-HOAS ancilla-free `RealizedProtocol` for one quantum shot:
    1. `progPrep` draws fair coins (`sramMaxCoins progPrep > 0`) and synthesizes a pure-Clifford
       circuit into `mem[gateBufAddr ..]` with length in `rLen`;
    2. `qMeasureDynamic k hk 0` executes the decoded circuit on `k` copies + `0` ancillas and writes
       the `k * n` measured bits to `measAddr`;
    3. Deterministic `progPost` (`sramMaxCoins progPost = 0`) performs parity/braid readout. -/
def realizedDynShot {n B R M_mem W : ℕ}
    (k : ℕ) (hk : k ≤ B)
    (progPrep : SRamProg R M_mem W)
    (gateBufAddr : ℕ) (rLen : Fin R) (maxLen measAddr : ℕ)
    (progPost : SRamProg R M_mem W) : RealizedProtocol n B R M_mem W :=
  .runSRam progPrep
    (.qMeasureDynamic k hk 0 gateBufAddr rLen maxLen measAddr
      (.runSRam progPost .halt))

lemma realizedDynShot_isPureCliffordStatic {n B R M_mem W : ℕ}
    (k : ℕ) (hk : k ≤ B) (progPrep : SRamProg R M_mem W)
    (gateBufAddr : ℕ) (rLen : Fin R) (maxLen measAddr : ℕ)
    (progPost : SRamProg R M_mem W) :
    isPureCliffordStatic (realizedDynShot (n := n) (B := B) k hk progPrep gateBufAddr rLen maxLen measAddr progPost) :=
  ⟨rfl, trivial⟩

lemma realizedDynShot_worstCopies {n B R M_mem W : ℕ}
    (k : ℕ) (hk : k ≤ B) (progPrep : SRamProg R M_mem W)
    (gateBufAddr : ℕ) (rLen : Fin R) (maxLen measAddr : ℕ)
    (progPost : SRamProg R M_mem W) :
    (realizedDynShot (n := n) (B := B) k hk progPrep gateBufAddr rLen maxLen measAddr progPost).worstCopies = k := by
  simp [realizedDynShot, RealizedProtocol.worstCopies]

lemma realizedDynShot_worstPeakQubits {n B R M_mem W : ℕ}
    (k : ℕ) (hk : k ≤ B) (progPrep : SRamProg R M_mem W)
    (gateBufAddr : ℕ) (rLen : Fin R) (maxLen measAddr : ℕ)
    (progPost : SRamProg R M_mem W) :
    (realizedDynShot (n := n) (B := B) k hk progPrep gateBufAddr rLen maxLen measAddr progPost).worstPeakQubits =
      k * n := by
  simp [realizedDynShot, RealizedProtocol.worstPeakQubits]

lemma realizedDynShot_worstGates {n B R M_mem W : ℕ}
    (k : ℕ) (hk : k ≤ B) (progPrep : SRamProg R M_mem W)
    (gateBufAddr : ℕ) (rLen : Fin R) (maxLen measAddr : ℕ)
    (progPost : SRamProg R M_mem W) :
    (realizedDynShot (n := n) (B := B) k hk progPrep gateBufAddr rLen maxLen measAddr progPost).worstGates =
      maxLen := by
  simp [realizedDynShot, RealizedProtocol.worstGates]

lemma realizedDynShot_worstBitOps {n B R M_mem W : ℕ}
    (k : ℕ) (hk : k ≤ B) (progPrep : SRamProg R M_mem W)
    (gateBufAddr : ℕ) (rLen : Fin R) (maxLen measAddr : ℕ)
    (progPost : SRamProg R M_mem W) :
    (realizedDynShot (n := n) (B := B) k hk progPrep gateBufAddr rLen maxLen measAddr progPost).worstBitOps =
      sramWorstBitOps progPrep + (maxLen + k * n) * sramMemOpCost M_mem W + sramWorstBitOps progPost := by
  simp [realizedDynShot, RealizedProtocol.worstBitOps]; ring

lemma realizedDynShot_allPureClifford {n B R M_mem W : ℕ}
    (k : ℕ) (hk : k ≤ B) (progPrep : SRamProg R M_mem W)
    (hCoins : sramMaxCoins progPrep ≠ 0)
    (gateBufAddr : ℕ) (rLen : Fin R) (maxLen measAddr : ℕ)
    (progPost : SRamProg R M_mem W) (hPost : sramMaxCoins progPost = 0)
    (init : SRamState R M_mem W)
    (hPure : ∀ cs : BitWord (sramMaxCoins progPrep),
      let s1 := sramFinalState progPrep (sramCoinStream init.coinIdx (sramMaxCoins progPrep) cs) init
      IsPureClifford (readGateBuf s1 gateBufAddr (min (s1.regs rLen).val maxLen) (k * n + 0))) :
    AllExecutedCircuitsPureClifford
      (realizedDynShot (n := n) (B := B) k hk progPrep gateBufAddr rLen maxLen measAddr progPost) init := by
  simp only [AllExecutedCircuitsPureClifford, realizedDynShot, AllExecutedCircuitsPureCliffordK,
    hCoins, hPost, ↓reduceIte]
  intro cs
  exact ⟨hPure cs, trivial, fun _ => trivial⟩

lemma probExpect_addRootBitOps {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (extra : ℕ) (P : CostedBatchProtocol d Out B)
    (sup : AdaptiveBatchProtocol.BatchSupply d B) (f : Out → ℝ) :
    probExpect ((addRootBitOps extra P).transcriptLaw sup) (fun τ => f (CostedBatchProtocol.transcriptOut τ)) =
      probExpect (P.transcriptLaw sup) (fun τ => f (CostedBatchProtocol.transcriptOut τ)) := by
  cases P <;> rfl

lemma toCostedK_runSRam_ne {n B R M_mem W : ℕ} {Out : Type}
    (prog : SRamProg R M_mem W) (hCoins : sramMaxCoins prog ≠ 0)
    (cont : RealizedProtocol n B R M_mem W) (init : SRamState R M_mem W)
    (k_cont : SRamState R M_mem W → CostedBatchProtocol (QubitVec n) Out B) :
    RealizedProtocol.toCostedK (.runSRam prog cont) init k_cont =
      CostedBatchProtocol.measure (Nat.zero_le B) (realizedCoinPOVM n (sramMaxCoins prog))
        0 0 0 0
        (fun cs =>
          addRootBitOps (execSRam prog (sramCoinStream init.coinIdx (sramMaxCoins prog) cs) init).2
            (RealizedProtocol.toCostedK cont
              (execSRam prog (sramCoinStream init.coinIdx (sramMaxCoins prog) cs) init).1 k_cont)) := by
  simp [RealizedProtocol.toCostedK, hCoins]

lemma toCostedK_runSRam_eq {n B R M_mem W : ℕ} {Out : Type}
    (prog : SRamProg R M_mem W) (hCoins : sramMaxCoins prog = 0)
    (cont : RealizedProtocol n B R M_mem W) (init : SRamState R M_mem W)
    (k_cont : SRamState R M_mem W → CostedBatchProtocol (QubitVec n) Out B) :
    RealizedProtocol.toCostedK (.runSRam prog cont) init k_cont =
      addRootBitOps (execSRam prog (fun _ => false) init).2
        (RealizedProtocol.toCostedK cont (execSRam prog (fun _ => false) init).1 k_cont) := by
  simp [RealizedProtocol.toCostedK, hCoins]

/-- Exact `probExpect` output-law formula for `realizedDynShot`. -/
theorem realizedDynShot_probExpect_out {n B R M_mem W : ℕ}
    (k : ℕ) (hk : k ≤ B) (progPrep : SRamProg R M_mem W)
    (hCoins : sramMaxCoins progPrep ≠ 0)
    (gateBufAddr : ℕ) (rLen : Fin R) (maxLen measAddr : ℕ)
    (progPost : SRamProg R M_mem W) (hPost : sramMaxCoins progPost = 0)
    (init : SRamState R M_mem W) (ρ : MState (QubitVec n))
    (f : SRamState R M_mem W → ℝ) :
    probExpect
      (((realizedDynShot (n := n) (B := B) k hk progPrep gateBufAddr rLen maxLen measAddr progPost).toCosted
          init).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
      (fun τ => f (CostedBatchProtocol.transcriptOut τ)) =
    probExpect (ramUnifBitWordDist (sramMaxCoins progPrep)) fun cs =>
      let s1 := sramFinalState progPrep (sramCoinStream init.coinIdx (sramMaxCoins progPrep) cs) init
      let step : RealizedQuantumStep n B :=
        ⟨k, hk, 0, readGateBuf s1 gateBufAddr (min (s1.regs rLen).val maxLen) (k * n + 0)⟩
      probExpect (step.stepPOVM.measure (ρ ⊗ᴹ^ k)) fun y =>
        f (sramFinalState progPost (fun _ => false) (writeMeasBits measAddr y s1)) := by
  unfold realizedDynShot RealizedProtocol.toCosted
  rw [toCostedK_runSRam_ne _ hCoins]
  rw [CostedBatchProtocol.measure_probExpect_out]
  rw [show (realizedCoinPOVM n (sramMaxCoins progPrep)).measure (AdaptiveBatchProtocol.iidSupply ρ 0 (Nat.zero_le B)) =
      ramUnifBitWordDist (sramMaxCoins progPrep) from realizedCoinPOVM_measure n _ _]
  refine Finset.sum_congr rfl fun cs _ => ?_
  congr 1
  dsimp only
  rw [probExpect_addRootBitOps]
  rw [RealizedProtocol.toCostedK]
  dsimp only
  rw [CostedBatchProtocol.measure_probExpect_out]
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  dsimp only
  rw [toCostedK_runSRam_eq _ hPost, probExpect_addRootBitOps]
  exact probExpect_const (ProbDistribution.constant (PUnit.unit : PUnit)) _

/-! ### 1.3 Zero-HOAS `SRamProg` Helpers: `sramAppendIndexedGateSlot`, `sramMaskParityLoop`, `sramBraidReadoutLoop` -/

lemma execSRam_repeatN_succ_right' {R M_mem W : ℕ} (body : SRamProg R M_mem W)
    (coins : ℕ → Bool) :
    ∀ (k : ℕ) (s : SRamState R M_mem W),
      (execSRam (.repeatN (k + 1) body) coins s).1 =
      (execSRam body coins (execSRam (.repeatN k body) coins s).1).1
  | 0, s => by rw [execSRam_repeatN_succ, execSRam_repeatN_zero]; rfl
  | k + 1, s => by rw [execSRam_repeatN_succ, execSRam_repeatN_succ]; exact execSRam_repeatN_succ_right' body coins k _

/-- Zero-HOAS `SRamProg` appending a variable-length encoded circuit slot (indexed by `rIdx`,
    length `mem[lenTableBase + rIdx] ≤ maxSlot`, data at `mem[tableBase + rIdx * stride ..]`)
    into the gate buffer at cursor `rDstPos`, advancing `rDstPos += len` (`0` coins)! -/
def sramAppendIndexedGateSlot {R M_mem W : ℕ} (maxSlot tableBase lenTableBase stride : ℕ)
    (rIdx rDstPos rSlotLen rI rSrcBase rAddr rVal rCmp rOne : Fin R) : SRamProg R M_mem W :=
  SRamProg.seqList [
    .instr (.loadConst rOne (sramWrap W 1)),
    .instr (.loadConst rAddr (sramWrap W lenTableBase)),
    .instr (.addMod rAddr rAddr rIdx),
    .instr (.loadMem rSlotLen rAddr),
    .instr (.loadConst rVal (sramWrap W stride)),
    .instr (.mulLo rSrcBase rIdx rVal),
    .instr (.loadConst rVal (sramWrap W tableBase)),
    .instr (.addMod rSrcBase rSrcBase rVal),
    .instr (.loadConst rI (sramZero W)),
    .repeatN maxSlot (SRamProg.seqList [
      .instr (.cmpLt rCmp rI rSlotLen),
      .ifNz rCmp (SRamProg.seqList [
        .instr (.addMod rAddr rSrcBase rI),
        .instr (.loadMem rVal rAddr),
        .instr (.storeMem rDstPos rVal),
        .instr (.addMod rDstPos rDstPos rOne)
      ]) .nop,
      .instr (.addMod rI rI rOne)
    ])
  ]

lemma sramAppendIndexedGateSlot_maxCoins {R M_mem W : ℕ} (maxSlot tableBase lenTableBase stride : ℕ)
    (rIdx rDstPos rSlotLen rI rSrcBase rAddr rVal rCmp rOne : Fin R) :
    sramMaxCoins (sramAppendIndexedGateSlot (M_mem := M_mem) (W := W) maxSlot tableBase lenTableBase stride
      rIdx rDstPos rSlotLen rI rSrcBase rAddr rVal rCmp rOne) = 0 := by
  simp [sramAppendIndexedGateSlot, SRamProg.seqList, sramMaxCoins, sramInstrCoins]

lemma sramAppendIndexedGateSlot_worstBitOps {R M_mem W : ℕ} (maxSlot tableBase lenTableBase stride : ℕ)
    (rIdx rDstPos rSlotLen rI rSrcBase rAddr rVal rCmp rOne : Fin R) :
    sramWorstBitOps (sramAppendIndexedGateSlot (M_mem := M_mem) (W := W) maxSlot tableBase lenTableBase stride
      rIdx rDstPos rSlotLen rI rSrcBase rAddr rVal rCmp rOne) ≤
      16 * (sramWordWidth W) ^ 2 + (17 * maxSlot + 28) * sramWordWidth W +
        (2 * maxSlot + 1) * sramMemOpCost M_mem W := by
  simp only [sramAppendIndexedGateSlot, SRamProg.seqList, sramWorstBitOps, sramInstrCost,
    sramAluCost, sramMulCost, max_eq_left (Nat.zero_le _)]
  nlinarith

lemma sramAppendIndexedGateSlot_init_spec {R M_mem W : ℕ} (hW : 1 ≤ W)
    {tableBase lenTableBase stride idx slotLen dst0 : ℕ}
    (hlen_ltM : lenTableBase + idx < M_mem)
    (hsrc_ltM : tableBase + idx * stride < M_mem)
    (hM_lt : M_mem < 2 ^ W) (hstr_lt : stride < 2 ^ W)
    {rIdx rDstPos rSlotLen rI rSrcBase rAddr rVal rCmp rOne : Fin R}
    (hRegs : [rIdx, rDstPos, rSlotLen, rI, rSrcBase, rAddr, rVal, rCmp, rOne].Nodup)
    (coins : ℕ → Bool) (st : SRamState R M_mem W)
    (hidx_eq : (st.regs rIdx).val = idx)
    (hdst_eq : (st.regs rDstPos).val = dst0)
    (hlen_mem : (st.mem ⟨lenTableBase + idx, hlen_ltM⟩).val = slotLen) :
    let s0 := (execSRam (SRamProg.seqList [
      .instr (.loadConst rOne (sramWrap W 1)),
      .instr (.loadConst rAddr (sramWrap W lenTableBase)),
      .instr (.addMod rAddr rAddr rIdx),
      .instr (.loadMem rSlotLen rAddr),
      .instr (.loadConst rVal (sramWrap W stride)),
      .instr (.mulLo rSrcBase rIdx rVal),
      .instr (.loadConst rVal (sramWrap W tableBase)),
      .instr (.addMod rSrcBase rSrcBase rVal),
      .instr (.loadConst rI (sramZero W))
    ]) coins st).1
    (s0.regs rOne).val = 1 ∧ (s0.regs rSlotLen).val = slotLen ∧
    (s0.regs rSrcBase).val = tableBase + idx * stride ∧
    (s0.regs rDstPos).val = dst0 ∧ (s0.regs rI).val = 0 ∧
    (∀ r : Fin R, r ≠ rOne → r ≠ rAddr → r ≠ rSlotLen → r ≠ rVal → r ≠ rSrcBase → r ≠ rI →
      s0.regs r = st.regs r) ∧
    s0.mem = st.mem ∧ s0.coinIdx = st.coinIdx := by
  have hM_pos : 0 < M_mem := by omega
  have hW0 : 0 < W := by omega
  have hlt_lbase : lenTableBase < 2 ^ W := by omega
  have hlt_laddr : lenTableBase + idx < 2 ^ W := lt_trans hlen_ltM hM_lt
  have hlt_tbase : tableBase < 2 ^ W := by omega
  have hlt_mul : idx * stride < 2 ^ W := by omega
  have hlt_sbase : tableBase + idx * stride < 2 ^ W := lt_trans hsrc_ltM hM_lt
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hRegs
  rcases hRegs with ⟨⟨h01, h02, h03, h04, h05, h06, h07, h08⟩,
    ⟨h12, h13, h14, h15, h16, h17, h18⟩,
    ⟨h23, h24, h25, h26, h27, h28⟩,
    ⟨h34, h35, h36, h37, h38⟩,
    ⟨h45, h46, h47, h48⟩,
    ⟨h56, h57, h58⟩, ⟨h67, h68⟩, _, _⟩
  dsimp only [SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr, SRamState.setReg,
    SRamState.readMemNat]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · simp [hW0, Function.update_of_ne h38.symm, Function.update_of_ne h48.symm,
      Function.update_of_ne h68.symm, Function.update_of_ne h28.symm, Function.update_of_ne h58.symm]
  · simp [hM_pos, hidx_eq, hlen_mem, Function.update_of_ne h23, Function.update_of_ne h24,
      Function.update_of_ne h26, Function.update_of_ne h05, Function.update_of_ne h08,
      Nat.mod_eq_of_lt hlt_lbase, Nat.mod_eq_of_lt hlt_laddr, Nat.mod_eq_of_lt hlen_ltM]
  · simp [hidx_eq, Function.update_of_ne h34.symm, Function.update_of_ne h46,
      Function.update_of_ne h06, Function.update_of_ne h02, Function.update_of_ne h05,
      Function.update_of_ne h08, Nat.mod_eq_of_lt hstr_lt, Nat.mod_eq_of_lt hlt_mul,
      Nat.mod_eq_of_lt hlt_tbase, Nat.add_comm, Nat.mod_eq_of_lt hlt_sbase]
  · simp [hdst_eq, Function.update_of_ne h13, Function.update_of_ne h14, Function.update_of_ne h16,
      Function.update_of_ne h12, Function.update_of_ne h15, Function.update_of_ne h18]
  · simp
  · intro r hrO hrA hrSL hrV hrSB hrI
    simp [Function.update_of_ne hrI, Function.update_of_ne hrSB, Function.update_of_ne hrV,
      Function.update_of_ne hrSL, Function.update_of_ne hrA, Function.update_of_ne hrO]

/-- Exact functional specification of `sramAppendIndexedGateSlot`: copies `slotLen ≤ maxSlot`
    words from `mem[tableBase + idx * stride ..]` to `mem[dst0 .. dst0 + slotLen - 1]`,
    advancing `rDstPos` to `dst0 + slotLen`, preserving all other memory and `coinIdx`! -/
theorem sramAppendIndexedGateSlot_spec {R M_mem W : ℕ} (hW : 1 ≤ W)
    {maxSlot tableBase lenTableBase stride idx slotLen dst0 : ℕ}
    (hslot_le : slotLen ≤ maxSlot)
    (hlen_ltM : lenTableBase + idx < M_mem)
    (hsrc_ltM : tableBase + idx * stride < M_mem)
    (hsrc_fit : tableBase + idx * stride + slotLen ≤ M_mem)
    (hdst_fit : dst0 + slotLen ≤ M_mem)
    (hM_lt : M_mem < 2 ^ W) (hstr_lt : stride < 2 ^ W) (hmax_lt : maxSlot < 2 ^ W)
    (hdisj : tableBase + idx * stride + slotLen ≤ dst0 ∨ dst0 + slotLen ≤ tableBase + idx * stride)
    {rIdx rDstPos rSlotLen rI rSrcBase rAddr rVal rCmp rOne : Fin R}
    (hRegs : [rIdx, rDstPos, rSlotLen, rI, rSrcBase, rAddr, rVal, rCmp, rOne].Nodup)
    (coins : ℕ → Bool) (st : SRamState R M_mem W)
    (hidx_eq : (st.regs rIdx).val = idx)
    (hdst_eq : (st.regs rDstPos).val = dst0)
    (hlen_mem : (st.mem ⟨lenTableBase + idx, hlen_ltM⟩).val = slotLen) :
    let st' := sramFinalState
      (sramAppendIndexedGateSlot maxSlot tableBase lenTableBase stride
        rIdx rDstPos rSlotLen rI rSrcBase rAddr rVal rCmp rOne) coins st
    (st'.regs rDstPos).val = dst0 + slotLen ∧
    (∀ (j : ℕ) (hj : j < slotLen),
      st'.mem ⟨dst0 + j, by omega⟩ = st.mem ⟨tableBase + idx * stride + j, by omega⟩) ∧
    (∀ a : Fin M_mem, (a.val < dst0 ∨ dst0 + slotLen ≤ a.val) → st'.mem a = st.mem a) ∧
    (∀ r : Fin R, r ≠ rOne → r ≠ rAddr → r ≠ rSlotLen → r ≠ rVal → r ≠ rSrcBase → r ≠ rI →
      r ≠ rCmp → r ≠ rDstPos → st'.regs r = st.regs r) ∧
    st'.coinIdx = st.coinIdx := by
  have hM_pos : 0 < M_mem := by omega
  have h1lt : 1 < 2 ^ W := by
    calc 1 < 2 ^ 1 := by decide
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by omega) hW
  have hinit := sramAppendIndexedGateSlot_init_spec hW hlen_ltM hsrc_ltM hM_lt hstr_lt hRegs
    coins st hidx_eq hdst_eq hlen_mem
  set s0 := (execSRam (SRamProg.seqList [
    .instr (.loadConst rOne (sramWrap W 1)),
    .instr (.loadConst rAddr (sramWrap W lenTableBase)),
    .instr (.addMod rAddr rAddr rIdx),
    .instr (.loadMem rSlotLen rAddr),
    .instr (.loadConst rVal (sramWrap W stride)),
    .instr (.mulLo rSrcBase rIdx rVal),
    .instr (.loadConst rVal (sramWrap W tableBase)),
    .instr (.addMod rSrcBase rSrcBase rVal),
    .instr (.loadConst rI (sramZero W))
  ]) coins st).1
  let body : SRamProg R M_mem W := SRamProg.seqList [
    .instr (.cmpLt rCmp rI rSlotLen),
    .ifNz rCmp (SRamProg.seqList [
      .instr (.addMod rAddr rSrcBase rI),
      .instr (.loadMem rVal rAddr),
      .instr (.storeMem rDstPos rVal),
      .instr (.addMod rDstPos rDstPos rOne)
    ]) .nop,
    .instr (.addMod rI rI rOne)
  ]
  have hsplit : sramFinalState
      (sramAppendIndexedGateSlot maxSlot tableBase lenTableBase stride
        rIdx rDstPos rSlotLen rI rSrcBase rAddr rVal rCmp rOne) coins st =
      (execSRam (.repeatN maxSlot body) coins s0).1 := rfl
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hRegs
  rcases hRegs with ⟨⟨_, _, _, _, _, _, _, _⟩,
    ⟨h12, h13, h14, h15, h16, h17, h18⟩,
    ⟨h23, h24, h25, h26, h27, h28⟩,
    ⟨h34, h35, h36, h37, h38⟩,
    ⟨h45, h46, h47, h48⟩,
    ⟨h56, h57, h58⟩, ⟨h67, h68⟩, h78, _⟩
  have hinv : ∀ (m : ℕ) (hm : m ≤ maxSlot),
      let sm := (execSRam (.repeatN m body) coins s0).1
      (sm.regs rI).val = m ∧ (sm.regs rOne).val = 1 ∧
      (sm.regs rSlotLen).val = slotLen ∧ (sm.regs rSrcBase).val = tableBase + idx * stride ∧
      (sm.regs rDstPos).val = dst0 + min m slotLen ∧
      (∀ (j : ℕ) (hj : j < min m slotLen),
        sm.mem ⟨dst0 + j, by omega⟩ = st.mem ⟨tableBase + idx * stride + j, by omega⟩) ∧
      (∀ a : Fin M_mem, (a.val < dst0 ∨ dst0 + min m slotLen ≤ a.val) → sm.mem a = st.mem a) ∧
      (∀ r : Fin R, r ≠ rOne → r ≠ rAddr → r ≠ rSlotLen → r ≠ rVal → r ≠ rSrcBase → r ≠ rI →
        r ≠ rCmp → r ≠ rDstPos → sm.regs r = st.regs r) ∧
      sm.coinIdx = st.coinIdx := by
    intro m
    induction m with
    | zero =>
        intro _
        simp only [execSRam_repeatN_zero, Nat.zero_min, add_zero]
        exact ⟨hinit.2.2.2.2.1, hinit.1, hinit.2.1, hinit.2.2.1, hinit.2.2.2.1,
          fun _ hj => by omega, fun _ _ => by rw [hinit.2.2.2.2.2.2.1],
          fun r h1 h2 h3 h4 h5 h6 _ _ => hinit.2.2.2.2.2.1 r h1 h2 h3 h4 h5 h6,
          hinit.2.2.2.2.2.2.2⟩
    | succ m ih =>
        intro hm
        have prev := ih (by omega)
        set sm := (execSRam (.repeatN m body) coins s0).1
        rcases prev with ⟨hI, hO, hSL, hSB, hDP, hcop, hfr, hreg, hcn⟩
        dsimp only
        rw [execSRam_repeatN_succ_right']
        have hm1_ltW : m + 1 < 2 ^ W := by omega
        let s1 := execSRamInstr (.cmpLt rCmp rI rSlotLen) coins sm
        let pCop : SRamProg R M_mem W := SRamProg.seqList [
          .instr (.addMod rAddr rSrcBase rI),
          .instr (.loadMem rVal rAddr),
          .instr (.storeMem rDstPos rVal),
          .instr (.addMod rDstPos rDstPos rOne)
        ]
        have hstep_eq : (execSRam body coins sm).1 =
            execSRamInstr (.addMod rI rI rOne) coins (execSRam (.ifNz rCmp pCop .nop) coins s1).1 := rfl
        rw [hstep_eq]
        by_cases hlt : m < slotLen
        · have hmin_m : min m slotLen = m := min_eq_left (le_of_lt hlt)
          have hmin_m1 : min (m + 1) slotLen = m + 1 := min_eq_left hlt
          have hsrc_m : tableBase + idx * stride + m < M_mem := by omega
          have hsrc_mW : tableBase + idx * stride + m < 2 ^ W := lt_trans hsrc_m hM_lt
          have hdst_m : dst0 + m < M_mem := by omega
          have hdst_mW : dst0 + m < 2 ^ W := lt_trans hdst_m hM_lt
          have hdst_m1W : dst0 + m + 1 < 2 ^ W := by omega
          have hsrc_eq : sm.mem ⟨tableBase + idx * stride + m, hsrc_m⟩ =
              st.mem ⟨tableBase + idx * stride + m, hsrc_m⟩ :=
            hfr _ (by dsimp only; rcases hdisj with hd | hd <;> omega)
          have hcmp1 : (s1.regs rCmp).val = 1 := by
            simp [s1, execSRamInstr, SRamState.setReg, hI, hSL, hlt, Nat.mod_eq_of_lt h1lt]
          have hif : (execSRam (.ifNz rCmp pCop .nop) coins s1).1 = (execSRam pCop coins s1).1 := by
            dsimp only [execSRam]; rw [hcmp1]; simp
          rw [hif]
          simp only [pCop, s1, SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr,
            SRamState.setReg, SRamState.readMemNat, SRamState.writeMemNat, SRamState.setMem,
            hM_pos, ↓reduceDIte, Function.update_self,
            Function.update_of_ne h38.symm, Function.update_of_ne h18.symm,
            Function.update_of_ne h68.symm, Function.update_of_ne h58.symm,
            Function.update_of_ne h78.symm, Function.update_of_ne h23,
            Function.update_of_ne h12.symm, Function.update_of_ne h26, Function.update_of_ne h25,
            Function.update_of_ne h27, Function.update_of_ne h34.symm,
            Function.update_of_ne h14.symm, Function.update_of_ne h46, Function.update_of_ne h45,
            Function.update_of_ne h47, Function.update_of_ne h13, Function.update_of_ne h16,
            Function.update_of_ne h17, Function.update_of_ne h15, Function.update_of_ne h37,
            Function.update_of_ne h56,
            hI, hO, hSL, hSB, hDP, hmin_m, hmin_m1,
            sramWrap_val_of_lt hsrc_mW, sramWrap_val_of_lt hdst_mW,
            sramWrap_val_of_lt hdst_m1W, Nat.mod_eq_of_lt hsrc_m, Nat.mod_eq_of_lt hdst_m, hsrc_eq]
          refine ⟨by rw [Function.update_of_ne h13.symm, Function.update_of_ne h36,
              Function.update_of_ne h35, Function.update_of_ne h37, hI, sramWrap_val_of_lt hm1_ltW],
            trivial, trivial, trivial, by rw [add_assoc], fun j hj => ?_, fun a ha => ?_,
            fun r hrO hrA hrSL hrV hrSB hrI hrC hrDP => ?_, hcn⟩
          · by_cases hjm : j = m
            · subst hjm; simp
            · have hne : (⟨dst0 + j, by omega⟩ : Fin M_mem) ≠ ⟨dst0 + m, hdst_m⟩ := by
                intro h; apply hjm; have := congrArg Fin.val h; dsimp at this; omega
              rw [Function.update_of_ne hne]
              exact hcop j (by omega)
          · have hne : a ≠ ⟨dst0 + m, hdst_m⟩ := fun h => by subst h; dsimp at ha; omega
            rw [Function.update_of_ne hne]
            exact hfr a (by rcases ha with h | h <;> [left; right] <;> omega)
          · simp [Function.update_of_ne hrI, Function.update_of_ne hrDP, Function.update_of_ne hrV,
              Function.update_of_ne hrA, Function.update_of_ne hrC,
              hreg r hrO hrA hrSL hrV hrSB hrI hrC hrDP]
        · have hmin_m : min m slotLen = slotLen := min_eq_right (Nat.le_of_not_lt hlt)
          have hmin_m1 : min (m + 1) slotLen = slotLen := min_eq_right (by omega)
          have hcmp0 : (s1.regs rCmp).val = 0 := by
            simp [s1, execSRamInstr, SRamState.setReg, hI, hSL, hlt]
          have hif : (execSRam (.ifNz rCmp pCop .nop) coins s1).1 = s1 := by
            dsimp only [execSRam]; rw [hcmp0]; simp
          rw [hif]
          simp only [s1, execSRamInstr, SRamState.setReg, Function.update_self,
            Function.update_of_ne h38.symm, Function.update_of_ne h78.symm,
            Function.update_of_ne h23, Function.update_of_ne h27,
            Function.update_of_ne h34.symm, Function.update_of_ne h47,
            Function.update_of_ne h13, Function.update_of_ne h17, Function.update_of_ne h15, Function.update_of_ne h37,
            hI, hO, hSL, hSB, hDP, hmin_m, hmin_m1, sramWrap_val_of_lt hm1_ltW]
          refine ⟨trivial, trivial, trivial, trivial, trivial,
            fun j hj => hcop j (by omega), fun a ha => hfr a (by omega),
            fun r hrO hrA hrSL hrV hrSB hrI hrC hrDP => ?_, hcn⟩
          simp [Function.update_of_ne hrI, Function.update_of_ne hrC,
            hreg r hrO hrA hrSL hrV hrSB hrI hrC hrDP]
  have hres := hinv maxSlot le_rfl
  have hmin : min maxSlot slotLen = slotLen := min_eq_right hslot_le
  dsimp only
  rw [hsplit]
  exact ⟨by rw [hres.2.2.2.2.1, hmin],
    fun j hj => hres.2.2.2.2.2.1 j (by omega),
    fun a ha => hres.2.2.2.2.2.2.1 a (by rcases ha with h | h <;> [left; right] <;> omega),
    hres.2.2.2.2.2.2.2.1, hres.2.2.2.2.2.2.2.2⟩

/-- Zero-HOAS `SRamProg` evaluating `m` independent `q`-bit XOR-parity readouts
    (`sramMaskParityReadout`), storing bit `r ∈ Fin m` into `mem[outBase + r]` (`0` coins)! -/
def sramMaskParityLoop {R M_mem W : ℕ} (m q flipBase maskBase measBase outBase : ℕ)
    (rOut rI rAddr rM rX rOne : Fin R) : SRamProg R M_mem W :=
  SRamProg.seqList ((List.finRange m).map fun r : Fin m =>
    SRamProg.seqList [
      sramMaskParityReadout q (flipBase + r.val) (maskBase + r.val * q) measBase
        rOut rI rAddr rM rX rOne,
      .instr (.loadConst rAddr (sramWrap W (outBase + r.val))),
      .instr (.storeMem rAddr rOut)
    ])

lemma sramMaskParityLoop_maxCoins {R M_mem W : ℕ} (m q flipBase maskBase measBase outBase : ℕ)
    (rOut rI rAddr rM rX rOne : Fin R) :
    sramMaxCoins (sramMaskParityLoop (M_mem := M_mem) (W := W) m q flipBase maskBase measBase outBase
      rOut rI rAddr rM rX rOne) = 0 := by
  unfold sramMaskParityLoop
  rw [SRamProg.seqList_maxCoins, List.map_map]
  exact List.sum_eq_zero fun x hx => by
    rcases List.mem_map.mp hx with ⟨r, _, rfl⟩
    simp [SRamProg.seqList, sramMaxCoins, sramInstrCoins, sramMaskParityReadout_maxCoins]

lemma sramMaskParityLoop_worstBitOps {R M_mem W : ℕ} (m q flipBase maskBase measBase outBase : ℕ)
    (rOut rI rAddr rM rX rOne : Fin R) :
    sramWorstBitOps (sramMaskParityLoop (M_mem := M_mem) (W := W) m q flipBase maskBase measBase outBase
      rOut rI rAddr rM rX rOne) ≤
      m * ((28 * q + 20) * sramWordWidth W + (2 * q + 2) * sramMemOpCost M_mem W) := by
  unfold sramMaskParityLoop
  rw [SRamProg.seqList_worstBitOps, List.map_map]
  have hle : ∀ x ∈ (List.finRange m).map (sramWorstBitOps (M_mem := M_mem) (W := W) ∘ fun r : Fin m =>
      SRamProg.seqList [
        sramMaskParityReadout q (flipBase + r.val) (maskBase + r.val * q) measBase
          rOut rI rAddr rM rX rOne,
        .instr (.loadConst rAddr (sramWrap W (outBase + r.val))),
        .instr (.storeMem rAddr rOut)
      ]),
      x ≤ (28 * q + 20) * sramWordWidth W + (2 * q + 2) * sramMemOpCost M_mem W := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨r, _, rfl⟩
    simp only [Function.comp_apply, SRamProg.seqList, sramWorstBitOps, sramInstrCost, sramAluCost]
    have h1 := sramMaskParityReadout_worstBitOps (M_mem := M_mem) (W := W) q
      (flipBase + r.val) (maskBase + r.val * q) measBase rOut rI rAddr rM rX rOne
    nlinarith [sramWordWidth_pos W, sramMemOpCost_ge_two M_mem W]
  refine (List.sum_le_length_nsmul _ _ hle).trans_eq ?_
  simp

lemma execSRam_seqList_append {R M_mem W : ℕ} (l₁ l₂ : List (SRamProg R M_mem W))
    (coins : ℕ → Bool) (st : SRamState R M_mem W) :
    (execSRam (SRamProg.seqList (l₁ ++ l₂)) coins st).1 =
      (execSRam (SRamProg.seqList l₂) coins (execSRam (SRamProg.seqList l₁) coins st).1).1 := by
  induction l₁ generalizing st with
  | nil => rfl
  | cons p ps ih =>
      cases ps with
      | nil =>
          cases l₂ with
          | nil => rfl
          | cons q qs => rfl
      | cons p2 ps' =>
          change (execSRam (SRamProg.seqList ((p2 :: ps') ++ l₂)) coins (execSRam p coins st).1).1 =
            (execSRam (SRamProg.seqList l₂) coins (execSRam (SRamProg.seqList (p2 :: ps')) coins (execSRam p coins st).1).1).1
          exact ih _

/-- Exact functional specification of `sramMaskParityLoop`: writes `maskParityReadout (flip r) (mask r) x`
    for every `r : Fin m` into `mem[outBase + r]`, preserving all memory outside `[outBase, outBase + m)`! -/
theorem sramMaskParityLoop_spec {R M_mem W : ℕ} (hW : 1 ≤ W)
    {m q flipBase maskBase measBase outBase : ℕ}
    (hf_fit : flipBase + m ≤ M_mem) (hm_fit : maskBase + m * q ≤ M_mem)
    (hx_fit : measBase + q ≤ M_mem) (ho_fit : outBase + m ≤ M_mem) (hM_lt : M_mem < 2 ^ W)
    (hdisj_f : flipBase + m ≤ outBase ∨ outBase + m ≤ flipBase)
    (hdisj_m : maskBase + m * q ≤ outBase ∨ outBase + m ≤ maskBase)
    (hdisj_x : measBase + q ≤ outBase ∨ outBase + m ≤ measBase)
    {rOut rI rAddr rM rX rOne : Fin R}
    (hRegs : [rOut, rI, rAddr, rM, rX, rOne].Nodup)
    (coins : ℕ → Bool) (st : SRamState R M_mem W)
    (flip : Fin m → Bool) (mask : Fin m → Fin q → Bool) (x : QubitVec q)
    (hflip : ∀ r : Fin m, (st.mem ⟨flipBase + r.val, by omega⟩).val = if flip r then 1 else 0)
    (hmask : ∀ (r : Fin m) (j : Fin q),
      (st.mem ⟨maskBase + r.val * q + j.val, by
        have hr : r.val + 1 ≤ m := r.isLt
        have : (r.val + 1) * q ≤ m * q := Nat.mul_le_mul_right q hr
        nlinarith [j.isLt]⟩).val = if mask r j then 1 else 0)
    (hmeas : ∀ j : Fin q, (st.mem ⟨measBase + j.val, by omega⟩).val = (x j).val) :
    let st' := sramFinalState
      (sramMaskParityLoop m q flipBase maskBase measBase outBase rOut rI rAddr rM rX rOne) coins st
    (∀ r : Fin m, (st'.mem ⟨outBase + r.val, by omega⟩).val =
      if maskParityReadout (flip r) (mask r) x then 1 else 0) ∧
    (∀ a : Fin M_mem, (a.val < outBase ∨ outBase + m ≤ a.val) → st'.mem a = st.mem a) ∧
    st'.coinIdx = st.coinIdx := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hRegs
  rcases hRegs with ⟨⟨h01, h02, h03, h04, h05⟩, ⟨h12, h13, h14, h15⟩, ⟨h23, h24, h25⟩,
    ⟨h34, h35⟩, h45, _⟩
  let stepP : Fin m → SRamProg R M_mem W := fun r =>
    SRamProg.seqList [
      sramMaskParityReadout q (flipBase + r.val) (maskBase + r.val * q) measBase
        rOut rI rAddr rM rX rOne,
      .instr (.loadConst rAddr (sramWrap W (outBase + r.val))),
      .instr (.storeMem rAddr rOut)
    ]
  have hinv : ∀ (k : ℕ) (hk : k ≤ m),
      let sk := (execSRam (SRamProg.seqList ((List.finRange k).map fun r => stepP ⟨r.val, by omega⟩)) coins st).1
      (∀ (j : ℕ) (hj : j < k), (sk.mem ⟨outBase + j, by omega⟩).val =
        if maskParityReadout (flip ⟨j, by omega⟩) (mask ⟨j, by omega⟩) x then 1 else 0) ∧
      (∀ a : Fin M_mem, (a.val < outBase ∨ outBase + k ≤ a.val) → sk.mem a = st.mem a) ∧
      sk.coinIdx = st.coinIdx := by
    intro k
    induction k with
    | zero =>
        intro _
        exact ⟨fun _ hj => by omega, fun _ _ => rfl, rfl⟩
    | succ k ih =>
        intro hk
        have prev := ih (by omega)
        set sk := (execSRam (SRamProg.seqList ((List.finRange k).map fun r => stepP ⟨r.val, by omega⟩)) coins st).1
        rcases prev with ⟨hdone, hfr, hcn⟩
        have hfin : (List.finRange (k + 1)).map (fun r : Fin (k + 1) => stepP ⟨r.val, by omega⟩) =
            ((List.finRange k).map (fun r : Fin k => stepP ⟨r.val, by omega⟩)) ++ [stepP ⟨k, by omega⟩] := by
          apply List.ext_getElem
          · simp
          · intro i hi1 hi2
            simp only [List.length_map, List.length_finRange, List.length_append, List.length_singleton] at hi1 hi2
            by_cases hik : i < k
            · rw [List.getElem_append_left (by simp [hik])]; simp
            · have hieq : i = k := by omega
              subst hieq; rw [List.getElem_append_right (by simp)]; simp
        dsimp only
        rw [hfin, execSRam_seqList_append]
        change let sk' := (execSRam (stepP ⟨k, by omega⟩) coins sk).1; _
        have hM_pos : 0 < M_mem := by omega
        have hk_ltM : outBase + k < M_mem := by omega
        have hk_ltW : outBase + k < 2 ^ W := lt_trans hk_ltM hM_lt
        have hm_k_fit : maskBase + k * q + q ≤ M_mem := by
          have : (k + 1) * q ≤ m * q := Nat.mul_le_mul_right q (by omega)
          nlinarith
        have hf_sk : (sk.mem ⟨flipBase + k, by omega⟩).val = if flip ⟨k, by omega⟩ then 1 else 0 := by
          rw [hfr _ (by dsimp only; rcases hdisj_f with h | h <;> omega)]
          exact hflip ⟨k, by omega⟩
        have hm_sk : ∀ j : Fin q,
            (sk.mem ⟨maskBase + k * q + j.val, by omega⟩).val = if mask ⟨k, by omega⟩ j then 1 else 0 := by
          intro j
          have hkq_lt : k * q + j.val < m * q := by
            have h1 : (k + 1) * q ≤ m * q := Nat.mul_le_mul_right q (by omega)
            nlinarith [j.isLt]
          rw [hfr _ (by dsimp only; rcases hdisj_m with h | h <;> omega)]
          exact hmask ⟨k, by omega⟩ j
        have hx_sk : ∀ j : Fin q, (sk.mem ⟨measBase + j.val, by omega⟩).val = (x j).val := by
          intro j
          rw [hfr _ (by dsimp only; rcases hdisj_x with h | h <;> omega)]
          exact hmeas j
        have hro := sramMaskParityReadout_spec hW (by omega : flipBase + k < M_mem) hm_k_fit hx_fit hM_lt
          h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 coins sk
          (flip ⟨k, by omega⟩) (mask ⟨k, by omega⟩) x hf_sk hm_sk hx_sk
        set s1 := sramFinalState (sramMaskParityReadout q (flipBase + k) (maskBase + k * q) measBase
          rOut rI rAddr rM rX rOne) coins sk
        have hstep_mem : (execSRam (stepP ⟨k, by omega⟩) coins sk).1.mem =
            Function.update sk.mem ⟨outBase + k, hk_ltM⟩ (s1.regs rOut) := by
          simp only [stepP, SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr,
            SRamState.setReg, SRamState.writeMemNat, SRamState.setMem, hM_pos, ↓reduceDIte,
            Function.update_self, Function.update_of_ne h02,
            sramWrap_val_of_lt hk_ltW, Nat.mod_eq_of_lt hk_ltM]
          change Function.update s1.mem ⟨outBase + k, hk_ltM⟩ (s1.regs rOut) = _
          rw [hro.2.1]
        have hstep_coin : (execSRam (stepP ⟨k, by omega⟩) coins sk).1.coinIdx = st.coinIdx := by
          simp only [stepP, SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr,
            SRamState.setReg, SRamState.writeMemNat, SRamState.setMem, hM_pos, ↓reduceDIte]
          exact hro.2.2.trans hcn
        have hsing : (execSRam (SRamProg.seqList [stepP ⟨k, by omega⟩]) coins sk).1 =
            (execSRam (stepP ⟨k, by omega⟩) coins sk).1 := rfl
        refine ⟨fun j hj => ?_, fun a ha => ?_, hsing ▸ hstep_coin⟩
        · rw [hsing, hstep_mem]
          by_cases hjk : j = k
          · subst hjk; simp [hro.1]
          · have hne : (⟨outBase + j, by omega⟩ : Fin M_mem) ≠ ⟨outBase + k, hk_ltM⟩ := by
              intro h; apply hjk; have := congrArg Fin.val h; dsimp at this; omega
            rw [Function.update_of_ne hne]
            exact hdone j (by omega)
        · rw [hsing, hstep_mem]
          have hne : a ≠ ⟨outBase + k, hk_ltM⟩ := fun h => by subst h; dsimp at ha; omega
          rw [Function.update_of_ne hne]
          exact hfr a (by rcases ha with h | h <;> [left; right] <;> omega)
  have hres := hinv m le_rfl
  exact ⟨fun r => hres.1 r.val r.isLt, hres.2.1, hres.2.2⟩

/-! ### 1.4 Sequential Fair-Coin Factoring (`sramSeqCoins_probExpect`) & `sramFisherYatesDraw_dist` -/

/-- Exact splitting bijection `BitWord (c₁ + c₂) ≃ BitWord c₁ × BitWord c₂`. -/
def bitWordSplitEquiv (c₁ c₂ : ℕ) : BitWord (c₁ + c₂) ≃ BitWord c₁ × BitWord c₂ where
  toFun cs := (fun i => cs ⟨i.val, by omega⟩, fun j => cs ⟨c₁ + j.val, by omega⟩)
  invFun p k := if h : k.val < c₁ then p.1 ⟨k.val, h⟩ else p.2 ⟨k.val - c₁, by omega⟩
  left_inv cs := by
    funext k
    by_cases h : k.val < c₁
    · simp [h]
    · simp only [h, ↓reduceDIte]
      congr 1; ext; dsimp; omega
  right_inv p := by
    rcases p with ⟨p₁, p₂⟩
    apply Prod.ext
    · funext i; simp [i.isLt]
    · funext j
      have hge : ¬ (c₁ + j.val < c₁) := by omega
      simp [hge]

lemma execSRam_coin_agree {R M_mem W : ℕ} :
    ∀ (P : SRamProg R M_mem W) (c₁ c₂ : ℕ → Bool) (st : SRamState R M_mem W),
      (∀ t, st.coinIdx ≤ t → t < st.coinIdx + sramMaxCoins P → c₁ t = c₂ t) →
      execSRam P c₁ st = execSRam P c₂ st
  | .nop, _, _, _, _ => rfl
  | .instr ins, c₁, c₂, st, hag => by
      cases ins with
      | drawCoin r =>
          simp only [execSRam, execSRamInstr, sramMaxCoins, sramInstrCoins] at hag ⊢
          have h0 := hag st.coinIdx le_rfl (by omega)
          rw [h0]
      | _ => rfl
  | .seq p q, c₁, c₂, st, hag => by
      simp only [execSRam, sramMaxCoins] at hag ⊢
      have hp : execSRam p c₁ st = execSRam p c₂ st :=
        execSRam_coin_agree p c₁ c₂ st fun t h1 h2 => hag t h1 (by omega)
      have hbnd := sramCoinIdx_bounds p c₁ st
      have hq : execSRam q c₁ (execSRam p c₂ st).1 = execSRam q c₂ (execSRam p c₂ st).1 :=
        execSRam_coin_agree q c₁ c₂ (execSRam p c₂ st).1 fun t h1 h2 => by
          rw [← hp] at h1 h2
          exact hag t (hbnd.1.trans h1) (by have := hbnd.2; dsimp [sramFinalState] at this; omega)
      rw [hp, hq]
  | .ifNz r a b, c₁, c₂, st, hag => by
      simp only [execSRam, sramMaxCoins] at hag ⊢
      split_ifs
      · rw [execSRam_coin_agree a c₁ c₂ st fun t h1 h2 => hag t h1 (lt_of_lt_of_le h2 (by omega))]
      · rw [execSRam_coin_agree b c₁ c₂ st fun t h1 h2 => hag t h1 (lt_of_lt_of_le h2 (by omega))]
  | .repeatN k b, c₁, c₂, st, hag => by
      induction k generalizing st with
      | zero => rfl
      | succ k ihk =>
          simp only [sramMaxCoins] at hag
          rw [execSRam_repeatN_succ, execSRam_repeatN_succ]
          have hb : execSRam b c₁ st = execSRam b c₂ st :=
            execSRam_coin_agree b c₁ c₂ st fun t h1 h2 => hag t h1 (by nlinarith)
          have hbnd := sramCoinIdx_bounds b c₁ st
          have hrest := ihk (execSRam b c₂ st).1 fun t h1 h2 => by
            rw [← hb] at h1 h2
            have hmc : sramMaxCoins (.repeatN k b) = k * sramMaxCoins b := rfl
            rw [hmc] at h2
            have h2' := hbnd.2; dsimp [sramFinalState] at h2'
            exact hag t (hbnd.1.trans h1) (by nlinarith)
          dsimp only
          rw [hb, hrest]
  | .whileNz fuel r b, c₁, c₂, st, hag => by
      induction fuel generalizing st with
      | zero => rfl
      | succ fuel ihf =>
          simp only [sramMaxCoins] at hag
          rw [execSRam_whileNz_succ, execSRam_whileNz_succ]
          by_cases hnz : (st.regs r).val ≠ 0
          · simp only [hnz, ↓reduceIte]
            have hb : execSRam b c₁ st = execSRam b c₂ st :=
              execSRam_coin_agree b c₁ c₂ st fun t h1 h2 => hag t h1 (by nlinarith)
            have hbnd := sramCoinIdx_bounds b c₁ st
            have hrest := ihf (execSRam b c₂ st).1 fun t h1 h2 => by
              rw [← hb] at h1 h2
              have hmc : sramMaxCoins (.whileNz fuel r b) = fuel * sramMaxCoins b := rfl
              rw [hmc] at h2
              have h2' := hbnd.2; dsimp [sramFinalState] at h2'
              exact hag t (hbnd.1.trans h1) (by nlinarith)
            rw [hb, hrest]
          · simp only [hnz, ↓reduceIte]

/-- Exact coin-stream factorization for sequential `SRamProg.seq`: when `p₁` advances `coinIdx` by
    exactly `c₁ = sramMaxCoins p₁` and `sramMaxCoins p₂ = c₂`, expectation over `c₁ + c₂` uniform
    fair coins factors into iterated expectation over `c₁` and `c₂` independent fair coins! -/
theorem sramSeqCoins_probExpect {R M_mem W : ℕ}
    (p₁ p₂ : SRamProg R M_mem W) (c₁ c₂ : ℕ)
    (hc₁ : sramMaxCoins p₁ = c₁) (hc₂ : sramMaxCoins p₂ = c₂)
    (st : SRamState R M_mem W)
    (hadv : ∀ cs₁ : BitWord c₁,
      (sramFinalState p₁ (sramCoinStream st.coinIdx c₁ cs₁) st).coinIdx = st.coinIdx + c₁)
    (f : SRamState R M_mem W → ℝ) :
    probExpect (ramUnifBitWordDist (c₁ + c₂)) (fun cs =>
      f (sramFinalState (.seq p₁ p₂) (sramCoinStream st.coinIdx (c₁ + c₂) cs) st)) =
    probExpect (ramUnifBitWordDist c₁) (fun cs₁ =>
      probExpect (ramUnifBitWordDist c₂) (fun cs₂ =>
        f (sramFinalState p₂ (sramCoinStream (st.coinIdx + c₁) c₂ cs₂)
          (sramFinalState p₁ (sramCoinStream st.coinIdx c₁ cs₁) st)))) := by
  unfold probExpect
  rw [← Equiv.sum_comp (bitWordSplitEquiv c₁ c₂).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun cs₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun cs₂ _ => ?_
  have hprob : (ramUnifBitWordDist (c₁ + c₂) ((bitWordSplitEquiv c₁ c₂).symm (cs₁, cs₂)) : ℝ) =
      (ramUnifBitWordDist c₁ cs₁ : ℝ) * (ramUnifBitWordDist c₂ cs₂ : ℝ) := by
    change (1 : ℝ) / (2 : ℝ) ^ (c₁ + c₂) = ((1 : ℝ) / (2 : ℝ) ^ c₁) * ((1 : ℝ) / (2 : ℝ) ^ c₂)
    rw [pow_add]; ring
  rw [hprob, mul_assoc]
  congr 2
  set cs := (bitWordSplitEquiv c₁ c₂).symm (cs₁, cs₂)
  have hp1 : sramFinalState p₁ (sramCoinStream st.coinIdx (c₁ + c₂) cs) st =
      sramFinalState p₁ (sramCoinStream st.coinIdx c₁ cs₁) st := by
    unfold sramFinalState
    congr 1
    refine execSRam_coin_agree p₁ _ _ st fun t h1 h2 => ?_
    rw [hc₁] at h2
    have hlt1 : st.coinIdx ≤ t ∧ t < st.coinIdx + c₁ := ⟨h1, h2⟩
    have hlt12 : st.coinIdx ≤ t ∧ t < st.coinIdx + (c₁ + c₂) := ⟨h1, by omega⟩
    simp only [sramCoinStream, hlt1, hlt12, and_self, ↓reduceDIte, cs, bitWordSplitEquiv,
      Equiv.coe_fn_symm_mk, show t - st.coinIdx < c₁ by omega]
  set s1 := sramFinalState p₁ (sramCoinStream st.coinIdx c₁ cs₁) st
  have hp2 : sramFinalState p₂ (sramCoinStream st.coinIdx (c₁ + c₂) cs) s1 =
      sramFinalState p₂ (sramCoinStream (st.coinIdx + c₁) c₂ cs₂) s1 := by
    unfold sramFinalState
    congr 1
    refine execSRam_coin_agree p₂ _ _ s1 fun t h1 h2 => ?_
    rw [hc₂] at h2
    rw [hadv cs₁] at h1 h2
    have hlt2 : st.coinIdx + c₁ ≤ t ∧ t < st.coinIdx + c₁ + c₂ := ⟨h1, h2⟩
    have hlt12 : st.coinIdx ≤ t ∧ t < st.coinIdx + (c₁ + c₂) := ⟨by omega, by omega⟩
    have hge : ¬ (t - st.coinIdx < c₁) := by omega
    simp only [sramCoinStream, hlt2, hlt12, and_self, ↓reduceDIte, cs, bitWordSplitEquiv,
      Equiv.coe_fn_symm_mk, hge]
    congr 1; ext; dsimp; omega
  dsimp only
  change f (sramFinalState p₂ (sramCoinStream st.coinIdx (c₁ + c₂) cs)
      (sramFinalState p₁ (sramCoinStream st.coinIdx (c₁ + c₂) cs) st)) = _
  rw [hp1, hp2]

/-- Frame + coin-cursor advancement corollary for `sramBuildAndSampleCDF`. -/
lemma sramBuildAndSampleCDF_frame_and_coins {R M_mem W : ℕ} (hW : 1 ≤ W)
    {D wBase cBase p_bits : ℕ} (hD : 1 ≤ D) (hp : p_bits ≤ W)
    (hw_fit : wBase + D ≤ M_mem) (hc_fit : cBase + D + 1 ≤ M_mem)
    (h2D_lt : 2 * D < 2 ^ W) (hM_lt : M_mem < 2 ^ W)
    (hdisj : wBase + D ≤ cBase ∨ cBase + D + 1 ≤ wBase)
    {rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp : Fin R}
    (h01 : rIdx ≠ rAcc) (h02 : rIdx ≠ rAddr) (h03 : rIdx ≠ rVal) (h04 : rIdx ≠ rOne)
    (h12 : rAcc ≠ rAddr) (h13 : rAcc ≠ rVal) (h14 : rAcc ≠ rOne)
    (h23 : rAddr ≠ rVal) (h24 : rAddr ≠ rOne) (h34 : rVal ≠ rOne)
    (hTT : rTarget ≠ rTmp)
    (hT1 : rTarget ≠ rLo) (hT2 : rTarget ≠ rHi) (hT3 : rTarget ≠ rMid)
    (hT4 : rTarget ≠ rAddr) (hT5 : rTarget ≠ rVal) (hT6 : rTarget ≠ rCmp)
    (hB12 : rLo ≠ rHi) (hB13 : rLo ≠ rMid) (hB14 : rLo ≠ rAddr) (hB15 : rLo ≠ rVal) (hB16 : rLo ≠ rCmp)
    (hB23 : rHi ≠ rMid) (hB24 : rHi ≠ rAddr) (hB25 : rHi ≠ rVal) (hB26 : rHi ≠ rCmp)
    (hB34 : rMid ≠ rAddr) (hB35 : rMid ≠ rVal) (hB36 : rMid ≠ rCmp)
    (hB46 : rAddr ≠ rCmp) (hB56 : rVal ≠ rCmp)
    (coins : ℕ → Bool) (st : SRamState R M_mem W)
    (hsum_eq : (∑ i : Fin D, (st.mem ⟨wBase + i.val, by omega⟩).val) = 2 ^ p_bits)
    (h2p_lt : 2 ^ p_bits < 2 ^ W) :
    let st' := sramFinalState (sramBuildAndSampleCDF D wBase cBase p_bits
      rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp) coins st
    (st'.regs rLo).val < D ∧
    (∀ a : Fin M_mem, (a.val < cBase ∨ cBase + D < a.val) → st'.mem a = st.mem a) ∧
    st'.coinIdx = st.coinIdx + p_bits := by
  have hsum_lt : (∑ i : Fin D, (st.mem ⟨wBase + i.val, by omega⟩).val) < 2 ^ W := by
    rw [hsum_eq]; exact h2p_lt
  let st1 := sramFinalState (sramBuildCumTable D wBase cBase rIdx rAcc rAddr rVal rOne) coins st
  let st2 := sramFinalState (sramUnifDyadicDraw p_bits rTarget rTmp) coins st1
  let st3 := sramFinalState (sramBinSearchCumTable D cBase rTarget rLo rHi rMid rAddr rVal rCmp) coins st2
  have h1 := sramBuildCumTable_spec hW hw_fit hc_fit hM_lt hdisj
    h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 coins st hsum_lt
  have h2 := sramUnifDyadicDraw_spec hp hTT coins st1
  have hcum0 : (st2.mem ⟨cBase, by omega⟩).val ≤ (st2.regs rTarget).val := by
    rw [h2.2.1]
    have h0 := h1.1 0 (Nat.zero_le D)
    have h0eq : (⟨cBase, by omega⟩ : Fin M_mem) = ⟨cBase + 0, by omega⟩ := by ext; simp
    rw [h0eq, h0]
    simp
  have hcumD : (st2.regs rTarget).val < (st2.mem ⟨cBase + D, by omega⟩).val := by
    rw [h2.2.1, h1.1 D le_rfl]
    have hfilt : Finset.univ.filter (fun i : Fin D => i.val < D) = Finset.univ := by ext i; simp
    rw [hfilt, hsum_eq, h2.1]
    have hlt_pow : ∀ (p : ℕ) (f : Fin p → Bool),
        (∑ j : Fin p, (if f j then 1 else 0) * 2 ^ (p - 1 - j.val)) < 2 ^ p := by
      intro p f
      have heq : (∑ j : Fin p, (if f j then 1 else 0) * 2 ^ (p - 1 - j.val)) =
          (msbWordToFinEquiv p f).val := by
        rw [msbWordToFinEquiv_val]
      rw [heq]; exact (msbWordToFinEquiv p f).isLt
    exact hlt_pow p_bits (fun j => coins (st1.coinIdx + j.val))
  have h3 := sramBinSearchCumTable_spec hW hD hc_fit h2D_lt hM_lt
    hT1 hT2 hT3 hT4 hT5 hT6 hB12 hB13 hB14 hB15 hB16 hB23 hB24 hB25 hB26 hB34 hB35 hB36
    h23 hB46 hB56 coins st2 hcum0 hcumD
  change (st3.regs rLo).val < D ∧
    (∀ a : Fin M_mem, (a.val < cBase ∨ cBase + D < a.val) → st3.mem a = st.mem a) ∧
    st3.coinIdx = st.coinIdx + p_bits
  exact ⟨h3.1, fun a ha => by rw [h3.2.2.2.1, h2.2.1]; exact h1.2.1 a ha,
    by rw [h3.2.2.2.2, h2.2.2.1, h1.2.2]⟩

lemma sramBuildAndSampleCDF_frame_nodup {R M_mem W : ℕ} (hW : 1 ≤ W)
    {D wBase cBase p_bits : ℕ} (hD : 1 ≤ D) (hp : p_bits ≤ W)
    (hw_fit : wBase + D ≤ M_mem) (hc_fit : cBase + D + 1 ≤ M_mem)
    (h2D_lt : 2 * D < 2 ^ W) (hM_lt : M_mem < 2 ^ W)
    (hdisj : wBase + D ≤ cBase ∨ cBase + D + 1 ≤ wBase)
    {rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp : Fin R}
    (hRegs : [rIdx, rAcc, rAddr, rVal, rOne, rTarget, rTmp, rLo, rHi, rMid, rCmp].Nodup)
    (coins : ℕ → Bool) (st : SRamState R M_mem W)
    (hsum_eq : (∑ i : Fin D, (st.mem ⟨wBase + i.val, by omega⟩).val) = 2 ^ p_bits)
    (h2p_lt : 2 ^ p_bits < 2 ^ W) :
    let st' := sramFinalState (sramBuildAndSampleCDF D wBase cBase p_bits
      rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp) coins st
    (st'.regs rLo).val < D ∧
    (∀ a : Fin M_mem, (a.val < cBase ∨ cBase + D < a.val) → st'.mem a = st.mem a) ∧
    st'.coinIdx = st.coinIdx + p_bits := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hRegs
  rcases hRegs with ⟨⟨h01, h02, h03, h04, _, _, _, _, _, _⟩,
    ⟨h12, h13, h14, _, _, _, _, _, _⟩,
    ⟨h23, h24, h25, _, h27, h28, h29, h2A⟩,
    ⟨h34, h35, _, h37, h38, h39, h3A⟩,
    ⟨_, _, _, _, _, _⟩,
    ⟨hTT, hT1, hT2, hT3, hT6⟩,
    ⟨_, _, _, _⟩,
    ⟨hB12, hB13, hB16⟩, ⟨hB23, hB26⟩, hB36, _⟩
  exact sramBuildAndSampleCDF_frame_and_coins hW hD hp hw_fit hc_fit h2D_lt hM_lt hdisj
    h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 hTT hT1 hT2 hT3 h25.symm h35.symm hT6
    hB12 hB13 h27.symm h37.symm hB16 hB23 h28.symm h38.symm hB26 h29.symm h39.symm hB36
    h2A h3A coins st hsum_eq h2p_lt

lemma sramBuildAndSampleCDF_dist_nodup {R M_mem W : ℕ} (hW : 1 ≤ W)
    {D wBase cBase p_bits : ℕ} (hD : 1 ≤ D) (hp : p_bits ≤ W)
    (hw_fit : wBase + D ≤ M_mem) (hc_fit : cBase + D + 1 ≤ M_mem)
    (h2D_lt : 2 * D < 2 ^ W) (hM_lt : M_mem < 2 ^ W)
    (hdisj : wBase + D ≤ cBase ∨ cBase + D + 1 ≤ wBase)
    {rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp : Fin R}
    (hRegs : [rIdx, rAcc, rAddr, rVal, rOne, rTarget, rTmp, rLo, rHi, rMid, rCmp].Nodup)
    (st : SRamState R M_mem W)
    (hsum_eq : (∑ i : Fin D, (st.mem ⟨wBase + i.val, by omega⟩).val) = 2 ^ p_bits)
    (h2p_lt : 2 ^ p_bits < 2 ^ W) (j : Fin D) :
    (sramOutDistWith p_bits
      (sramBuildAndSampleCDF D wBase cBase p_bits
        rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp)
      st (fun s => (⟨(s.regs rLo).val % D, Nat.mod_lt _ (by omega)⟩ : Fin D)) j : ℝ) =
      ((st.mem ⟨wBase + j.val, by omega⟩).val : ℝ) / ((2 ^ p_bits : ℕ) : ℝ) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hRegs
  rcases hRegs with ⟨⟨h01, h02, h03, h04, _, _, _, _, _, _⟩,
    ⟨h12, h13, h14, _, _, _, _, _, _⟩,
    ⟨h23, h24, h25, _, h27, h28, h29, h2A⟩,
    ⟨h34, h35, _, h37, h38, h39, h3A⟩,
    ⟨_, _, _, _, _, _⟩,
    ⟨hTT, hT1, hT2, hT3, hT6⟩,
    ⟨_, _, _, _⟩,
    ⟨hB12, hB13, hB16⟩, ⟨hB23, hB26⟩, hB36, _⟩
  exact sramBuildAndSampleCDF_dist hW hD hp hw_fit hc_fit h2D_lt hM_lt hdisj
    h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 hTT hT1 hT2 hT3 h25.symm h35.symm hT6
    hB12 hB13 h27.symm h37.symm hB16 hB23 h28.symm h38.symm hB26 h29.symm h39.symm hB36
    h2A h3A st hsum_eq h2p_lt j

lemma fy_offset_lt_sq {m k j : ℕ} (hk : k < m) (hj : j < m - k) : k * m + j < m * m := by
  have h1 : (k + 1) * m ≤ m * m := Nat.mul_le_mul_right m hk
  have h2 : j < m := by omega
  nlinarith

lemma fy_end_le_sq {m k : ℕ} (hk : k < m) : k * m + (m - k) ≤ m * m := by
  have h1 : (k + 1) * m ≤ m * m := Nat.mul_le_mul_right m hk
  have h2 : m - k ≤ m := Nat.sub_le m k
  nlinarith

/-- Exact joint product distribution theorem for `sramFisherYatesDraw`:
    running `m` sequential `sramBuildAndSampleCDF (m - k)` draws from pre-loaded `pBits`-bit
    dyadic uniform weights produces the EXACT `dyadicFisherYatesDist m pBits` law on
    `mem[outBase .. outBase + m - 1]`, with ZERO `(2n)!` table! -/
theorem sramFisherYatesDraw_probExpect {R M_mem W : ℕ} (hW : 1 ≤ W)
    {m wBase cBase outBase pBits : ℕ} (hp : pBits ≤ W)
    (hw_fit : wBase + m * m ≤ M_mem) (hc_fit : cBase + m + 1 ≤ M_mem)
    (ho_fit : outBase + m ≤ M_mem) (_h2m_lt : 2 * m < 2 ^ W) (hM_lt : M_mem < 2 ^ W)
    (h2p_lt : 2 ^ pBits < 2 ^ W)
    (hdisj_wc : wBase + m * m ≤ cBase ∨ cBase + m + 1 ≤ wBase)
    (hdisj_wo : wBase + m * m ≤ outBase ∨ outBase + m ≤ wBase)
    (hdisj_co : cBase + m + 1 ≤ outBase ∨ outBase + m ≤ cBase)
    {rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp : Fin R}
    (hRegs : [rIdx, rAcc, rAddr, rVal, rOne, rTarget, rTmp, rLo, rHi, rMid, rCmp].Nodup)
    (st : SRamState R M_mem W)
    (hw_vals : ∀ (k : Fin m) (j : Fin (m - k.val)),
      ((st.mem ⟨wBase + k.val * m + j.val, by
        have := fy_offset_lt_sq k.isLt j.isLt; omega⟩).val : ℝ) / ((2 ^ pBits : ℕ) : ℝ) =
      (WUP.GeneralTomography.roundCumProbDist (unifFinDist (m - k.val) (by omega)) pBits j : ℝ))
    (g : FisherYatesTuple m → ℝ) :
    probExpect (ramUnifBitWordDist (m * pBits)) (fun cs =>
      let st' := sramFinalState (sramFisherYatesDraw m wBase cBase outBase pBits
        rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp)
        (sramCoinStream st.coinIdx (m * pBits) cs) st
      g (fun k => ⟨(st'.mem ⟨outBase + k.val, by omega⟩).val % (m - k.val),
        Nat.mod_lt _ (by omega)⟩)) =
    probExpect (dyadicFisherYatesDist m pBits) g := by
  have hAddr_Lo : rAddr ≠ rLo := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hRegs
    exact hRegs.2.2.1.2.2.2.2.1
  have hsum_k : ∀ k : Fin m,
      (∑ j : Fin (m - k.val), (st.mem ⟨wBase + k.val * m + j.val, by
        have := fy_offset_lt_sq k.isLt j.isLt; omega⟩).val) = 2 ^ pBits := by
    intro k
    have h2p_pos : (0 : ℝ) < ((2 ^ pBits : ℕ) : ℝ) := by positivity
    have hsumR : (∑ j : Fin (m - k.val), ((st.mem ⟨wBase + k.val * m + j.val, by
        have := fy_offset_lt_sq k.isLt j.isLt; omega⟩).val : ℝ)) / ((2 ^ pBits : ℕ) : ℝ) = 1 := by
      rw [Finset.sum_div]
      calc ∑ j : Fin (m - k.val), _
          = ∑ j : Fin (m - k.val),
              (WUP.GeneralTomography.roundCumProbDist (unifFinDist (m - k.val) (by omega)) pBits j : ℝ) :=
            Finset.sum_congr rfl fun j _ => hw_vals k j
        _ = 1 := (WUP.GeneralTomography.roundCumProbDist (unifFinDist (m - k.val) (by omega)) pBits).normalized
    have hcast : ((∑ j : Fin (m - k.val), (st.mem ⟨wBase + k.val * m + j.val, by
        have := fy_offset_lt_sq k.isLt j.isLt; omega⟩).val : ℕ) : ℝ) = ((2 ^ pBits : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      exact (div_eq_one_iff_eq h2p_pos.ne').mp hsumR
    exact_mod_cast hcast
  let stepP : Fin m → SRamProg R M_mem W := fun k =>
    SRamProg.seqList [
      sramBuildAndSampleCDF (m - k.val) (wBase + k.val * m) cBase pBits
        rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp,
      .instr (.loadConst rAddr (sramWrap W (outBase + k.val))),
      .instr (.storeMem rAddr rLo)
    ]
  have hstep_coins : ∀ k : Fin m, sramMaxCoins (stepP k) = pBits := fun k => by
    simp [stepP, SRamProg.seqList, sramMaxCoins, sramInstrCoins, sramBuildAndSampleCDF_maxCoins]
  have hstep_frame : ∀ (k : Fin m) (coins : ℕ → Bool) (s : SRamState R M_mem W),
      (∀ a : Fin M_mem, (wBase ≤ a.val ∧ a.val < wBase + m * m) → s.mem a = st.mem a) →
      let s' := sramFinalState (stepP k) coins s
      (s'.mem ⟨outBase + k.val, by omega⟩).val < m - k.val ∧
      (∀ a : Fin M_mem, (a.val < cBase ∨ cBase + m < a.val) → a.val ≠ outBase + k.val → s'.mem a = s.mem a) ∧
      s'.coinIdx = s.coinIdx + pBits := by
    intro k coins s hws
    have hM_pos : 0 < M_mem := by omega
    have hke := fy_end_le_sq k.isLt
    have hw_fit_k : wBase + k.val * m + (m - k.val) ≤ M_mem := by omega
    have hc_fit_k : cBase + (m - k.val) + 1 ≤ M_mem := by omega
    have hdisj_k : wBase + k.val * m + (m - k.val) ≤ cBase ∨ cBase + (m - k.val) + 1 ≤ wBase + k.val * m := by
      rcases hdisj_wc with h | h <;> [left; right] <;> omega
    have hsum_s : (∑ j : Fin (m - k.val), (s.mem ⟨wBase + k.val * m + j.val, by omega⟩).val) = 2 ^ pBits := by
      rw [← hsum_k k]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hkj := fy_offset_lt_sq k.isLt j.isLt
      exact congrArg Fin.val (hws ⟨wBase + k.val * m + j.val, by omega⟩ (by constructor <;> dsimp <;> omega))
    have hcdf := sramBuildAndSampleCDF_frame_nodup hW (by omega : 1 ≤ m - k.val) hp
      hw_fit_k hc_fit_k (by omega : 2 * (m - k.val) < 2 ^ W) hM_lt hdisj_k hRegs coins s hsum_s h2p_lt
    set s1 := sramFinalState (sramBuildAndSampleCDF (m - k.val) (wBase + k.val * m) cBase pBits
      rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp) coins s
    have hok_ltM : outBase + k.val < M_mem := by omega
    have hok_ltW : outBase + k.val < 2 ^ W := lt_trans hok_ltM hM_lt
    have hs'_mem : (sramFinalState (stepP k) coins s).mem =
        Function.update s1.mem ⟨outBase + k.val, hok_ltM⟩ (s1.regs rLo) := by
      simp only [sramFinalState, stepP, SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr,
        SRamState.setReg, SRamState.writeMemNat, SRamState.setMem, hM_pos, ↓reduceDIte,
        Function.update_self, Function.update_of_ne hAddr_Lo.symm,
        sramWrap_val_of_lt hok_ltW, Nat.mod_eq_of_lt hok_ltM]
      rfl
    have hs'_coin : (sramFinalState (stepP k) coins s).coinIdx = s1.coinIdx := by
      simp only [sramFinalState, stepP, SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr,
        SRamState.setReg, SRamState.writeMemNat, SRamState.setMem, hM_pos, ↓reduceDIte]
      rfl
    refine ⟨by rw [hs'_mem, Function.update_self]; exact hcdf.1, fun a ha hne => ?_, hs'_coin.trans hcdf.2.2⟩
    rw [hs'_mem, Function.update_of_ne (fun h => hne (by rw [h]))]
    exact hcdf.2.1 a (by rcases ha with h | h <;> [left; right] <;> omega)
  have hstep_dist : ∀ (k : Fin m) (s : SRamState R M_mem W),
      (∀ a : Fin M_mem, (wBase ≤ a.val ∧ a.val < wBase + m * m) → s.mem a = st.mem a) →
      ∀ (h : Fin (m - k.val) → ℝ),
      probExpect (ramUnifBitWordDist pBits) (fun cs =>
        let s' := sramFinalState (stepP k) (sramCoinStream s.coinIdx pBits cs) s
        h ⟨(s'.mem ⟨outBase + k.val, by omega⟩).val % (m - k.val), Nat.mod_lt _ (by omega)⟩) =
      probExpect (WUP.GeneralTomography.roundCumProbDist (unifFinDist (m - k.val) (by omega)) pBits) h := by
    intro k s hws h
    have hM_pos : 0 < M_mem := by omega
    have hok_ltM : outBase + k.val < M_mem := by omega
    have hok_ltW : outBase + k.val < 2 ^ W := lt_trans hok_ltM hM_lt
    have hke := fy_end_le_sq k.isLt
    have hw_fit_k : wBase + k.val * m + (m - k.val) ≤ M_mem := by omega
    have hc_fit_k : cBase + (m - k.val) + 1 ≤ M_mem := by omega
    have hdisj_k : wBase + k.val * m + (m - k.val) ≤ cBase ∨ cBase + (m - k.val) + 1 ≤ wBase + k.val * m := by
      rcases hdisj_wc with h | h <;> [left; right] <;> omega
    have hsum_s : (∑ j : Fin (m - k.val), (s.mem ⟨wBase + k.val * m + j.val, by omega⟩).val) = 2 ^ pBits := by
      rw [← hsum_k k]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hkj := fy_offset_lt_sq k.isLt j.isLt
      exact congrArg Fin.val (hws ⟨wBase + k.val * m + j.val, by omega⟩ (by constructor <;> dsimp <;> omega))
    have hval_eq : ∀ cs : BitWord pBits,
        ((sramFinalState (stepP k) (sramCoinStream s.coinIdx pBits cs) s).mem ⟨outBase + k.val, by omega⟩).val =
        ((sramFinalState (sramBuildAndSampleCDF (m - k.val) (wBase + k.val * m) cBase pBits
          rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp)
          (sramCoinStream s.coinIdx pBits cs) s).regs rLo).val := fun cs => by
      simp only [sramFinalState, stepP, SRamProg.seqList, execSRam_seq, execSRam_instr, execSRamInstr,
        SRamState.setReg, SRamState.writeMemNat, SRamState.setMem, hM_pos, ↓reduceDIte,
        Function.update_self, Function.update_of_ne hAddr_Lo.symm,
        sramWrap_val_of_lt hok_ltW, Nat.mod_eq_of_lt hok_ltM]
    let fOut : SRamState R M_mem W → Fin (m - k.val) := fun u =>
      ⟨(u.regs rLo).val % (m - k.val), Nat.mod_lt _ (by omega)⟩
    have hLHS : probExpect (ramUnifBitWordDist pBits) (fun cs =>
        h ⟨((sramFinalState (stepP k) (sramCoinStream s.coinIdx pBits cs) s).mem ⟨outBase + k.val, by omega⟩).val % (m - k.val),
          Nat.mod_lt _ (by omega)⟩) =
        probExpect (sramOutDistWith pBits
          (sramBuildAndSampleCDF (m - k.val) (wBase + k.val * m) cBase pBits
            rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp) s fOut) h := by
      rw [sramOutDistWith, probExpect_map]
      refine Finset.sum_congr rfl fun cs _ => ?_
      congr 1
      exact congrArg h (Fin.ext (by dsimp only [fOut]; rw [hval_eq cs]))
    rw [hLHS]
    have hdist_eq : sramOutDistWith pBits
        (sramBuildAndSampleCDF (m - k.val) (wBase + k.val * m) cBase pBits
          rIdx rAcc rAddr rVal rOne rTarget rTmp rLo rHi rMid rCmp) s fOut =
        WUP.GeneralTomography.roundCumProbDist (unifFinDist (m - k.val) (by omega)) pBits := by
      ext j
      rw [sramBuildAndSampleCDF_dist_nodup hW (by omega : 1 ≤ m - k.val) hp hw_fit_k hc_fit_k
        (by omega : 2 * (m - k.val) < 2 ^ W) hM_lt hdisj_k hRegs s hsum_s h2p_lt j]
      have hkj := fy_offset_lt_sq k.isLt j.isLt
      have hws_j := hws ⟨wBase + k.val * m + j.val, by omega⟩ (by constructor <;> dsimp <;> omega)
      rw [hws_j]; exact hw_vals k j
    rw [hdist_eq]
  -- Prefix induction on `t ≤ m`: running steps `0 .. t - 1` produces the exact product law!
  have hprefix : ∀ (t : ℕ) (ht : t ≤ m)
      (gt : ((j : Fin t) → Fin (m - j.val)) → ℝ),
      probExpect (ramUnifBitWordDist (t * pBits)) (fun cs =>
        let st' := sramFinalState (SRamProg.seqList ((List.finRange t).map fun k => stepP ⟨k.val, by omega⟩))
          (sramCoinStream st.coinIdx (t * pBits) cs) st
        gt (fun k => ⟨(st'.mem ⟨outBase + k.val, by omega⟩).val % (m - k.val),
          Nat.mod_lt _ (by omega)⟩)) =
      probExpect (probProdPi (fun k : Fin t =>
        WUP.GeneralTomography.roundCumProbDist (unifFinDist (m - k.val) (by omega)) pBits)) gt := by
    intro t
    induction t with
    | zero =>
        intro _ gt
        unfold probExpect
        have h1 : ∑ x : BitWord (0 * pBits), (ramUnifBitWordDist (0 * pBits) x : ℝ) *
            gt (fun k : Fin 0 => ⟨((sramFinalState (SRamProg.seqList ((List.finRange 0).map fun k => stepP ⟨k.val, by omega⟩))
              (sramCoinStream st.coinIdx (0 * pBits) x) st).mem ⟨outBase + k.val, by omega⟩).val % (m - k.val),
              Nat.mod_lt _ (by omega)⟩) = gt (fun k => k.elim0) := by
          have hrew : ∀ x : BitWord (0 * pBits),
              (fun k : Fin 0 => (⟨((sramFinalState (SRamProg.seqList ((List.finRange 0).map fun k => stepP ⟨k.val, by omega⟩))
                (sramCoinStream st.coinIdx (0 * pBits) x) st).mem ⟨outBase + k.val, by omega⟩).val % (m - k.val),
                Nat.mod_lt _ (by omega)⟩ : Fin (m - k.val))) = (fun k => k.elim0) :=
            fun _ => funext fun k => k.elim0
          simp_rw [hrew]
          rw [← Finset.sum_mul, (ramUnifBitWordDist _).normalized, one_mul]
        have h2 : ∑ x : ((j : Fin 0) → Fin (m - j.val)),
            (probProdPi (fun k : Fin 0 =>
              WUP.GeneralTomography.roundCumProbDist (unifFinDist (m - k.val) (by omega)) pBits) x : ℝ) *
            gt x = gt (fun k => k.elim0) := by
          have hun : ∀ x : ((j : Fin 0) → Fin (m - j.val)), x = (fun k => k.elim0) := fun x => funext fun k => k.elim0
          have hrew : ∑ x : ((j : Fin 0) → Fin (m - j.val)),
              (probProdPi (fun k : Fin 0 =>
                WUP.GeneralTomography.roundCumProbDist (unifFinDist (m - k.val) (by omega)) pBits) x : ℝ) *
              gt x =
              ∑ x : ((j : Fin 0) → Fin (m - j.val)),
                (probProdPi (fun k : Fin 0 =>
                  WUP.GeneralTomography.roundCumProbDist (unifFinDist (m - k.val) (by omega)) pBits) x : ℝ) *
                gt (fun k => k.elim0) :=
            Finset.sum_congr rfl fun x _ => by rw [hun x]
          rw [hrew, ← Finset.sum_mul, (probProdPi _).normalized, one_mul]
        exact h1.trans h2.symm
    | succ t iht =>
        intro ht gt
        let pPref : SRamProg R M_mem W := SRamProg.seqList ((List.finRange t).map fun k => stepP ⟨k.val, by omega⟩)
        let pLast : SRamProg R M_mem W := stepP ⟨t, by omega⟩
        have hprog_eq : SRamProg.seqList ((List.finRange (t + 1)).map fun k => stepP ⟨k.val, by omega⟩) =
            SRamProg.seqList (((List.finRange t).map fun k => stepP ⟨k.val, by omega⟩) ++ [pLast]) := by
          congr 1
          apply List.ext_getElem
          · simp
          · intro i hi1 hi2
            simp only [List.length_map, List.length_finRange, List.length_append, List.length_singleton] at hi1 hi2
            by_cases hit : i < t
            · rw [List.getElem_append_left (by simp [hit])]; simp
            · have hieq : i = t := by omega
              subst hieq; rw [List.getElem_append_right (by simp)]; simp [pLast]
        have hpref_coins : sramMaxCoins pPref = t * pBits := by
          dsimp only [pPref]
          rw [SRamProg.seqList_maxCoins, List.map_map]
          have hrep : (List.finRange t).map (sramMaxCoins ∘ fun k : Fin t => stepP ⟨k.val, by omega⟩) =
              List.replicate t pBits :=
            List.eq_replicate_iff.mpr ⟨by simp, fun x hx => by
              rcases List.mem_map.mp hx with ⟨k, _, rfl⟩
              exact hstep_coins ⟨k.val, by omega⟩⟩
          rw [hrep, List.sum_replicate, smul_eq_mul]
        have hpref_inv : ∀ (r : ℕ) (hr : r ≤ m) (coins : ℕ → Bool),
            let sr := sramFinalState (SRamProg.seqList ((List.finRange r).map fun k => stepP ⟨k.val, by omega⟩)) coins st
            (∀ a : Fin M_mem, (wBase ≤ a.val ∧ a.val < wBase + m * m) → sr.mem a = st.mem a) ∧
            sr.coinIdx = st.coinIdx + r * pBits := by
          intro r
          induction r with
          | zero => intro _ _; exact ⟨fun _ _ => rfl, by simp [sramFinalState, SRamProg.seqList]⟩
          | succ r ihr =>
              intro hr coins
              have hpr := ihr (by omega) coins
              have hfinr : (List.finRange (r + 1)).map (fun k : Fin (r + 1) => stepP ⟨k.val, by omega⟩) =
                  ((List.finRange r).map fun k : Fin r => stepP ⟨k.val, by omega⟩) ++ [stepP ⟨r, by omega⟩] := by
                apply List.ext_getElem
                · simp
                · intro i hi1 hi2
                  simp only [List.length_map, List.length_finRange, List.length_append, List.length_singleton] at hi1 hi2
                  by_cases hir : i < r
                  · rw [List.getElem_append_left (by simp [hir])]; simp
                  · have hieq : i = r := by omega
                    subst hieq; rw [List.getElem_append_right (by simp)]; simp
              set sr := sramFinalState (SRamProg.seqList ((List.finRange r).map fun k => stepP ⟨k.val, by omega⟩)) coins st
              dsimp only [sramFinalState]
              rw [hfinr, execSRam_seqList_append]
              have hsing : (execSRam (SRamProg.seqList [stepP ⟨r, by omega⟩]) coins
                  (execSRam (SRamProg.seqList ((List.finRange r).map fun k => stepP ⟨k.val, by omega⟩)) coins st).1).1 =
                  sramFinalState (stepP ⟨r, by omega⟩) coins sr := rfl
              rw [hsing]
              have hsf := hstep_frame ⟨r, by omega⟩ coins sr hpr.1
              refine ⟨fun a ha => ?_, ?_⟩
              · have hc : a.val < cBase ∨ cBase + m < a.val := by rcases hdisj_wc with h | h <;> omega
                have ho : a.val ≠ outBase + r := by rcases hdisj_wo with h | h <;> omega
                exact (hsf.2.1 a hc ho).trans (hpr.1 a ha)
              · rw [hsf.2.2, hpr.2, Nat.succ_mul, Nat.add_assoc]
        have hseq_eq : ∀ coins,
            sramFinalState (SRamProg.seqList ((List.finRange (t + 1)).map fun k => stepP ⟨k.val, by omega⟩)) coins st =
            sramFinalState (.seq pPref pLast) coins st := fun coins => by
          unfold sramFinalState
          rw [hprog_eq, execSRam_seqList_append]
          rfl
        have hmul_eq : (t + 1) * pBits = t * pBits + pBits := by ring
        have hLHS_rew :
            probExpect (ramUnifBitWordDist ((t + 1) * pBits)) (fun cs =>
              let st' := sramFinalState (SRamProg.seqList ((List.finRange (t + 1)).map fun k => stepP ⟨k.val, by omega⟩))
                (sramCoinStream st.coinIdx ((t + 1) * pBits) cs) st
              gt (fun k => ⟨(st'.mem ⟨outBase + k.val, by omega⟩).val % (m - k.val), Nat.mod_lt _ (by omega)⟩)) =
            probExpect (ramUnifBitWordDist (t * pBits + pBits)) (fun cs =>
              let st' := sramFinalState (.seq pPref pLast)
                (sramCoinStream st.coinIdx (t * pBits + pBits) cs) st
              gt (fun k => ⟨(st'.mem ⟨outBase + k.val, by omega⟩).val % (m - k.val), Nat.mod_lt _ (by omega)⟩)) := by
          simp_rw [hseq_eq]
          let eM : BitWord ((t + 1) * pBits) ≃ BitWord (t * pBits + pBits) :=
            { toFun := fun cs i => cs ⟨i.val, by omega⟩
              invFun := fun cs i => cs ⟨i.val, by omega⟩
              left_inv := fun cs => funext fun i => rfl
              right_inv := fun cs => funext fun i => rfl }
          unfold probExpect
          rw [← Equiv.sum_comp eM.symm]
          refine Finset.sum_congr rfl fun cs _ => ?_
          have hpr : (ramUnifBitWordDist ((t + 1) * pBits) (eM.symm cs) : ℝ) =
              (ramUnifBitWordDist (t * pBits + pBits) cs : ℝ) := by
            change (1 : ℝ) / (2 : ℝ) ^ ((t + 1) * pBits) = (1 : ℝ) / (2 : ℝ) ^ (t * pBits + pBits)
            rw [hmul_eq]
          have hstr : sramCoinStream st.coinIdx ((t + 1) * pBits) (eM.symm cs) =
              sramCoinStream st.coinIdx (t * pBits + pBits) cs := by
            funext u
            simp only [sramCoinStream, hmul_eq, eM, Equiv.coe_fn_symm_mk]
          dsimp only
          rw [hpr, hstr]
        rw [hLHS_rew]
        rw [sramSeqCoins_probExpect pPref pLast (t * pBits) pBits hpref_coins (hstep_coins ⟨t, by omega⟩) st
          (fun cs₁ => (hpref_inv t (by omega) _).2)
          (fun s' => gt (fun k => ⟨(s'.mem ⟨outBase + k.val, by omega⟩).val % (m - k.val), Nat.mod_lt _ (by omega)⟩))]
        have hinner : ∀ cs₁ : BitWord (t * pBits),
            let s1 := sramFinalState pPref (sramCoinStream st.coinIdx (t * pBits) cs₁) st
            let pref : (j : Fin t) → Fin (m - j.val) := fun j =>
              ⟨(s1.mem ⟨outBase + j.val, by omega⟩).val % (m - j.val), Nat.mod_lt _ (by omega)⟩
            probExpect (ramUnifBitWordDist pBits) (fun cs₂ =>
              let s2 := sramFinalState pLast (sramCoinStream (st.coinIdx + t * pBits) pBits cs₂) s1
              gt (fun k => ⟨(s2.mem ⟨outBase + k.val, by omega⟩).val % (m - k.val), Nat.mod_lt _ (by omega)⟩)) =
            probExpect (WUP.GeneralTomography.roundCumProbDist (unifFinDist (m - t) (by omega)) pBits) (fun v =>
              gt (fun k => if hk : k.val < t then pref ⟨k.val, hk⟩
                else ⟨v.val, by have := v.isLt; omega⟩)) := by
          intro cs₁ s1 pref
          have h1inv := hpref_inv t (by omega) (sramCoinStream st.coinIdx (t * pBits) cs₁)
          rw [← h1inv.2]
          have hpoint : ∀ cs₂ : BitWord pBits,
              let s2 := sramFinalState pLast (sramCoinStream s1.coinIdx pBits cs₂) s1
              (fun k : Fin (t + 1) =>
                (⟨(s2.mem ⟨outBase + k.val, by omega⟩).val % (m - k.val), Nat.mod_lt _ (by omega)⟩ : Fin (m - k.val))) =
              (fun k : Fin (t + 1) =>
                if hk : k.val < t then pref ⟨k.val, hk⟩
                else ⟨(s2.mem ⟨outBase + t, by omega⟩).val % (m - t), by
                  have hlt := Nat.mod_lt (s2.mem ⟨outBase + t, by omega⟩).val (show 0 < m - t by omega)
                  have hkt : k.val = t := by omega
                  omega⟩) := by
            intro cs₂ s2
            have hsf := hstep_frame ⟨t, by omega⟩ (sramCoinStream s1.coinIdx pBits cs₂) s1 h1inv.1
            funext k
            by_cases hk : k.val < t
            · simp only [hk, ↓reduceDIte, pref]
              ext
              dsimp only
              have hc : (⟨outBase + k.val, by omega⟩ : Fin M_mem).val < cBase ∨
                  cBase + m < (⟨outBase + k.val, by omega⟩ : Fin M_mem).val := by
                dsimp only; have := k.isLt; rcases hdisj_co with h | h <;> omega
              have hne : (⟨outBase + k.val, by omega⟩ : Fin M_mem).val ≠ outBase + t := by dsimp only; omega
              rw [hsf.2.1 _ hc hne]
            · simp only [hk, ↓reduceDIte]
              have hkt : k.val = t := by omega
              ext; simp only [hkt]
          have hrew_p : (fun cs₂ : BitWord pBits =>
              let s2 := sramFinalState pLast (sramCoinStream s1.coinIdx pBits cs₂) s1
              gt (fun k => ⟨(s2.mem ⟨outBase + k.val, by omega⟩).val % (m - k.val), Nat.mod_lt _ (by omega)⟩)) =
              (fun cs₂ : BitWord pBits =>
                let s2 := sramFinalState pLast (sramCoinStream s1.coinIdx pBits cs₂) s1
                gt (fun k => if hk : k.val < t then pref ⟨k.val, hk⟩
                  else ⟨(s2.mem ⟨outBase + t, by omega⟩).val % (m - t), by
                    have hlt := Nat.mod_lt (s2.mem ⟨outBase + t, by omega⟩).val (show 0 < m - t by omega)
                    have hkt : k.val = t := by omega
                    omega⟩)) := funext fun cs₂ => congrArg gt (hpoint cs₂)
          rw [hrew_p]
          exact hstep_dist ⟨t, by omega⟩ s1 h1inv.1 (fun v =>
            gt (fun k => if hk : k.val < t then pref ⟨k.val, hk⟩
              else ⟨v.val, by have hklt := k.isLt; have hvlt := v.isLt; dsimp only at hvlt; omega⟩))
        have hrew_i : (fun cs₁ : BitWord (t * pBits) =>
            probExpect (ramUnifBitWordDist pBits) (fun cs₂ =>
              gt (fun k => ⟨((sramFinalState pLast (sramCoinStream (st.coinIdx + t * pBits) pBits cs₂)
                (sramFinalState pPref (sramCoinStream st.coinIdx (t * pBits) cs₁) st)).mem
                ⟨outBase + k.val, by omega⟩).val % (m - k.val), Nat.mod_lt _ (by omega)⟩))) =
            (fun cs₁ : BitWord (t * pBits) =>
              let s1 := sramFinalState pPref (sramCoinStream st.coinIdx (t * pBits) cs₁) st
              let pref : (j : Fin t) → Fin (m - j.val) := fun j =>
                ⟨(s1.mem ⟨outBase + j.val, by omega⟩).val % (m - j.val), Nat.mod_lt _ (by omega)⟩
              probExpect (WUP.GeneralTomography.roundCumProbDist (unifFinDist (m - t) (by omega)) pBits) (fun v =>
                gt (fun k => if hk : k.val < t then pref ⟨k.val, hk⟩
                  else ⟨v.val, by have hklt := k.isLt; have hvlt := v.isLt; omega⟩))) :=
          funext fun cs₁ => hinner cs₁
        rw [hrew_i]
        have hih := iht (by omega) (fun pref =>
          probExpect (WUP.GeneralTomography.roundCumProbDist (unifFinDist (m - t) (by omega)) pBits) (fun v =>
            gt (fun k => if hk : k.val < t then pref ⟨k.val, hk⟩
              else ⟨v.val, by have hklt := k.isLt; have hvlt := v.isLt; omega⟩)))
        rw [hih]
        -- Match `probProdPi` on `Fin (t + 1)` with iterated `probProdPi` on `Fin t` and `t`!
        let eSplit : ((k : Fin (t + 1)) → Fin (m - k.val)) ≃
            ((j : Fin t) → Fin (m - j.val)) × Fin (m - t) :=
          { toFun := fun f => (fun j => f j.castSucc, f (Fin.last t))
            invFun := fun p k => if hk : k.val < t then p.1 ⟨k.val, hk⟩ else ⟨p.2.val, by have := p.2.isLt; omega⟩
            left_inv := fun f => funext fun k => by
              by_cases hk : k.val < t
              · simp only [hk, ↓reduceDIte]; congr 1
              · have hkt : k = Fin.last t := Fin.ext (by simp [Fin.last]; omega)
                subst hkt; simp [Fin.last]
            right_inv := fun ⟨p₁, p₂⟩ => by
              apply Prod.ext
              · funext j; simp [j.isLt]
              · simp [Fin.last] }
        unfold probExpect
        symm
        rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun pref _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← mul_assoc]
        congr 1
        rw [probProdPi_apply, probProdPi_apply, Fin.prod_univ_castSucc]
        have hlast : (eSplit.symm (pref, v)) (Fin.last t) = v := by
          ext; simp [eSplit, Fin.last]
        have hcast : ∀ j : Fin t, (eSplit.symm (pref, v)) j.castSucc = pref j := fun j => by
          ext; simp [eSplit, j.isLt]
        simp_rw [hlast, hcast]
        rfl
  simpa [sramFisherYatesDraw, dyadicFisherYatesDist] using hprefix m le_rfl g

end StructuralShotInfra

/-! ## Section 2: Pure-Clifford Zero-HOAS Single-Shot `RealizedProtocol`s & Schedule Compiler -/

section PureCliffordRealizedShots

/-- Exact integer weight numerator for `WUP.GeneralTomography.roundCumProbDist q p j`. -/
noncomputable def roundCumProbWeightNat {D : ℕ} (q : ProbDistribution (Fin D)) (p : ℕ) (j : Fin D) : ℕ :=
  let hi : ℕ := if j.succ = Fin.last D then 2 ^ p else Nat.floor (WUP.GeneralTomography.cumProb q j.succ * (2 : ℝ) ^ p)
  let lo : ℕ := Nat.floor (WUP.GeneralTomography.cumProb q j.castSucc * (2 : ℝ) ^ p)
  hi - lo

lemma roundCumProbWeightNat_div {D : ℕ} (q : ProbDistribution (Fin D)) (p : ℕ) (j : Fin D) :
    (roundCumProbWeightNat q p j : ℝ) / ((2 ^ p : ℕ) : ℝ) =
      (WUP.GeneralTomography.roundCumProbDist q p j : ℝ) := by
  have h2p : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  have hcum_nn : ∀ k : Fin (D + 1), 0 ≤ WUP.GeneralTomography.cumProb q k * (2 : ℝ) ^ p := fun k => by
    apply mul_nonneg _ h2p.le
    unfold WUP.GeneralTomography.cumProb
    exact Finset.sum_nonneg fun i _ => by split_ifs; exact prob_nonneg q i; exact le_rfl
  have hcum_le1 : ∀ k : Fin (D + 1), WUP.GeneralTomography.cumProb q k ≤ 1 := fun k => by
    rw [← WUP.GeneralTomography.cumProb_last q]
    exact WUP.GeneralTomography.cumProb_mono q (Fin.le_last k)
  have hlo_le_hi :
      Nat.floor (WUP.GeneralTomography.cumProb q j.castSucc * (2 : ℝ) ^ p) ≤
        if j.succ = Fin.last D then 2 ^ p else Nat.floor (WUP.GeneralTomography.cumProb q j.succ * (2 : ℝ) ^ p) := by
    split_ifs with hlast
    · exact Nat.floor_le_of_le (by
        have := mul_le_mul_of_nonneg_right (hcum_le1 j.castSucc) h2p.le
        simpa using this)
    · exact Nat.floor_mono (mul_le_mul_of_nonneg_right
        (WUP.GeneralTomography.cumProb_mono q (Nat.le_succ j.val)) h2p.le)
  dsimp only [roundCumProbWeightNat]
  rw [Nat.cast_sub hlo_le_hi, sub_div]
  change _ = WUP.GeneralTomography.roundCumProbTable q p j.succ -
      WUP.GeneralTomography.roundCumProbTable q p j.castSucc
  have hne : j.castSucc ≠ Fin.last D := (Fin.castSucc_lt_last j).ne
  simp only [WUP.GeneralTomography.roundCumProbTable, hne, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat]
  have hfl_eq : ∀ k : Fin (D + 1),
      ((Nat.floor (WUP.GeneralTomography.cumProb q k * (2 : ℝ) ^ p) : ℕ) : ℝ) =
        (⌊WUP.GeneralTomography.cumProb q k * (2 : ℝ) ^ p⌋ : ℝ) := fun k => by
    exact_mod_cast (Int.natCast_floor_eq_floor (hcum_nn k))
  rw [hfl_eq j.castSucc]
  split_ifs with hlast
  · simp
  · rw [hfl_eq j.succ]

lemma roundCumProbWeightNat_sum {D : ℕ} (q : ProbDistribution (Fin D)) (p : ℕ) :
    (∑ j : Fin D, roundCumProbWeightNat q p j) = 2 ^ p := by
  have h2p : (0 : ℝ) < ((2 ^ p : ℕ) : ℝ) := by positivity
  have hR : ((∑ j : Fin D, roundCumProbWeightNat q p j : ℕ) : ℝ) / ((2 ^ p : ℕ) : ℝ) = 1 := by
    rw [Nat.cast_sum, Finset.sum_div]
    calc ∑ j : Fin D, (roundCumProbWeightNat q p j : ℝ) / ((2 ^ p : ℕ) : ℝ)
        = ∑ j : Fin D, (WUP.GeneralTomography.roundCumProbDist q p j : ℝ) :=
          Finset.sum_congr rfl fun j _ => roundCumProbWeightNat_div q p j
      _ = 1 := (WUP.GeneralTomography.roundCumProbDist q p).normalized
  have hcast : ((∑ j : Fin D, roundCumProbWeightNat q p j : ℕ) : ℝ) = ((2 ^ p : ℕ) : ℝ) :=
    (div_eq_one_iff_eq h2p.ne').mp hR
  exact_mod_cast hcast

lemma roundCumProbWeightNat_le {D : ℕ} (q : ProbDistribution (Fin D)) (p : ℕ) (j : Fin D) :
    roundCumProbWeightNat q p j ≤ 2 ^ p := by
  have hle : roundCumProbWeightNat q p j ≤ ∑ k : Fin D, roundCumProbWeightNat q p k :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  rwa [roundCumProbWeightNat_sum] at hle

def shotW (n numTerms numObs pBits : ℕ) : ℕ :=
  max 24 (pBits + 4 * Nat.clog 2 (max 2 (numTerms + numObs + n + 1)) + 24)

lemma shotW_ge_24 (n numTerms numObs pBits : ℕ) : 24 ≤ shotW n numTerms numObs pBits :=
  le_max_left _ _

lemma shotW_le (n numTerms numObs pBits : ℕ) :
    shotW n numTerms numObs pBits ≤ pBits + 4 * (numTerms + numObs + n + 1) + 48 := by
  unfold shotW
  have hclog : Nat.clog 2 (max 2 (numTerms + numObs + n + 1)) ≤ max 2 (numTerms + numObs + n + 1) :=
    (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr (le_of_lt Nat.lt_two_pow_self)
  have hmax : max 2 (numTerms + numObs + n + 1) ≤ numTerms + numObs + n + 3 := by omega
  omega

lemma two_pow_clog_ge (x : ℕ) : x ≤ 2 ^ Nat.clog 2 (max 2 x) :=
  (le_max_right 2 x).trans (Nat.le_pow_clog (by norm_num : 1 < 2) (max 2 x))

lemma shot_mem_lt_two_pow_W {n numTerms numObs pBits M_mem : ℕ}
    (hM : M_mem ≤ 1024 * (numTerms + numObs + n + 1) ^ 4) :
    M_mem < 2 ^ shotW n numTerms numObs pBits := by
  set B := numTerms + numObs + n + 1
  have hB : B ≤ 2 ^ Nat.clog 2 (max 2 B) := two_pow_clog_ge B
  have hB4 : B ^ 4 ≤ (2 ^ Nat.clog 2 (max 2 B)) ^ 4 := Nat.pow_le_pow_left hB 4
  have hpow4 : (2 ^ Nat.clog 2 (max 2 B)) ^ 4 = 2 ^ (4 * Nat.clog 2 (max 2 B)) := by
    rw [← pow_mul, mul_comm]
  have h1024 : 1024 < 2 ^ 24 := by decide
  have hmul : 1024 * B ^ 4 < 2 ^ (4 * Nat.clog 2 (max 2 B) + 24) := by
    rw [pow_add, mul_comm (2 ^ (4 * Nat.clog 2 (max 2 B)))]
    have hpos : 0 < 2 ^ (4 * Nat.clog 2 (max 2 B)) := Nat.two_pow_pos _
    calc 1024 * B ^ 4 ≤ 1024 * 2 ^ (4 * Nat.clog 2 (max 2 B)) := by
            rw [← hpow4]; exact Nat.mul_le_mul_left 1024 hB4
      _ < 2 ^ 24 * 2 ^ (4 * Nat.clog 2 (max 2 B)) := Nat.mul_lt_mul_of_pos_right h1024 hpos
  have hW_ge : 4 * Nat.clog 2 (max 2 B) + 24 ≤ shotW n numTerms numObs pBits := by
    unfold shotW; dsimp only [B]; omega
  exact lt_of_le_of_lt hM (lt_of_lt_of_le hmul (Nat.pow_le_pow_right (by omega) hW_ge))

lemma shotW_wireBits_ge (n numTerms numObs pBits : ℕ) :
    2 * n ≤ 2 ^ sramGateWireBits (shotW n numTerms numObs pBits) := by
  set B := numTerms + numObs + n + 1
  have hB : B ≤ 2 ^ Nat.clog 2 (max 2 B) := two_pow_clog_ge B
  have hwb : Nat.clog 2 (max 2 B) + 2 ≤ sramGateWireBits (shotW n numTerms numObs pBits) := by
    unfold sramGateWireBits shotW; dsimp only [B]; omega
  have hpow : 2 * B ≤ 2 ^ (Nat.clog 2 (max 2 B) + 2) := by
    rw [pow_add]
    have h4 : 2 ^ 2 = 4 := by decide
    rw [h4]; omega
  calc 2 * n ≤ 2 * B := by dsimp [B]; omega
    _ ≤ 2 ^ (Nat.clog 2 (max 2 B) + 2) := hpow
    _ ≤ 2 ^ sramGateWireBits (shotW n numTerms numObs pBits) := Nat.pow_le_pow_right (by omega) hwb

lemma shotW_two_pow_p_lt (n numTerms numObs pBits : ℕ) :
    2 ^ pBits < 2 ^ shotW n numTerms numObs pBits :=
  Nat.pow_lt_pow_right (by omega) (by unfold shotW; omega)

lemma shotW_p_le (n numTerms numObs pBits : ℕ) :
    pBits ≤ shotW n numTerms numObs pBits := by
  unfold shotW; omega

lemma shotMemOpCost_le_two_W {M_mem W : ℕ} (hW : 1 ≤ W) (hM : M_mem < 2 ^ W) :
    sramMemOpCost M_mem W ≤ 2 * sramWordWidth W := by
  unfold sramMemOpCost sramAddrWidth
  have hclog : Nat.clog 2 M_mem ≤ W :=
    (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr (le_of_lt hM)
  have hw : sramWordWidth W = W := by unfold sramWordWidth; omega
  have hmax : max 1 (Nat.clog 2 M_mem) ≤ W := max_le hW hclog
  omega

/-- The first term bounds sampling, gate loading, measurement and decoding.
The second reserves the cost of compiling the commuting tableau and preparing RAM. -/
def realizedShotBitOpsCap (n numTerms numObs pBits : ℕ) : ℕ :=
  20000 * (numTerms + numObs + n + 1) ^ 2 * (pBits + numTerms + numObs + n + 48) ^ 2 +
    10 ^ 9 * (pBits + numTerms + numObs + n + 48) ^ 8

/-- Universal polynomial per-shot total work cap (`gates + bitOps`) for ANY realized pure-Clifford shot. -/
def realizedShotWorkCap (n numTerms numObs pBits : ℕ) : ℕ :=
  (16 * n ^ 2 + 18 * n + 4) + realizedShotBitOpsCap n numTerms numObs pBits

lemma realizedShotBitOpsCap_mono_obs {n numTerms M₁ M₂ pBits : ℕ} (hM : M₁ ≤ M₂) :
    realizedShotBitOpsCap n numTerms M₁ pBits ≤ realizedShotBitOpsCap n numTerms M₂ pBits := by
  unfold realizedShotBitOpsCap
  have h1 : (numTerms + M₁ + n + 1) ^ 2 ≤ (numTerms + M₂ + n + 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have h2 : (pBits + numTerms + M₁ + n + 48) ^ 2 ≤ (pBits + numTerms + M₂ + n + 48) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  exact Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left 20000 h1) h2)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 8))

/-- Concrete 24-register bank (`Fin 24`) making all register-distinctness proofs `by decide`. -/
abbrev reg0  : Fin 24 := ⟨0,  by decide⟩
abbrev reg1  : Fin 24 := ⟨1,  by decide⟩
abbrev reg2  : Fin 24 := ⟨2,  by decide⟩
abbrev reg3  : Fin 24 := ⟨3,  by decide⟩
abbrev reg4  : Fin 24 := ⟨4,  by decide⟩
abbrev reg5  : Fin 24 := ⟨5,  by decide⟩
abbrev reg6  : Fin 24 := ⟨6,  by decide⟩
abbrev reg7  : Fin 24 := ⟨7,  by decide⟩
abbrev reg8  : Fin 24 := ⟨8,  by decide⟩
abbrev reg9  : Fin 24 := ⟨9,  by decide⟩
abbrev reg10 : Fin 24 := ⟨10, by decide⟩
abbrev reg11 : Fin 24 := ⟨11, by decide⟩
abbrev reg12 : Fin 24 := ⟨12, by decide⟩
abbrev reg13 : Fin 24 := ⟨13, by decide⟩
abbrev reg14 : Fin 24 := ⟨14, by decide⟩
abbrev reg15 : Fin 24 := ⟨15, by decide⟩
abbrev reg16 : Fin 24 := ⟨16, by decide⟩
abbrev reg17 : Fin 24 := ⟨17, by decide⟩
abbrev reg18 : Fin 24 := ⟨18, by decide⟩
abbrev reg19 : Fin 24 := ⟨19, by decide⟩
abbrev reg20 : Fin 24 := ⟨20, by decide⟩

lemma probMap_eq_of_expect_eq {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (μ : ProbDistribution α) (f : α → β) (ν : ProbDistribution β)
    (h : ∀ g : β → ℝ, probExpect μ (fun a => g (f a)) = probExpect ν g) :
    probMap f μ = ν := by
  ext y
  have h1 := h (fun b => if b = y then (1 : ℝ) else 0)
  have hpm := probExpect_map f μ (fun b => if b = y then (1 : ℝ) else 0)
  rw [← hpm] at h1
  unfold probExpect at h1
  have hLHS : ∑ b : β, (probMap f μ b : ℝ) * (if b = y then (1 : ℝ) else 0) = (probMap f μ y : ℝ) := by
    rw [Finset.sum_eq_single y]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  have hRHS : ∑ b : β, (ν b : ℝ) * (if b = y then (1 : ℝ) else 0) = (ν y : ℝ) := by
    rw [Finset.sum_eq_single y]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  linarith

lemma tvDist_realizedDynShot_of_dist_eq {n B R M_mem W : ℕ} {Out : Type}
    [Fintype Out] [DecidableEq Out]
    (P : RealizedProtocol n B R M_mem W) (init : SRamState R M_mem W)
    (extract : SRamState R M_mem W → Out) (ρ : MState (QubitVec n))
    (ν : ProbDistribution Out)
    (h : ∀ g : Out → ℝ,
      probExpect ((P.toCosted init).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => g (extract (CostedBatchProtocol.transcriptOut τ))) = probExpect ν g) :
    probMap (fun τ => extract (CostedBatchProtocol.transcriptOut τ))
      ((P.toCosted init).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) = ν :=
  probMap_eq_of_expect_eq _ _ ν h

lemma dyadicRoundDist_fin_eq {α : Type} [Fintype α] [DecidableEq α]
    (p : ProbDistribution α) (pBits : ℕ) (a : Fin (Fintype.card α)) :
    (WUP.GeneralTomography.roundCumProbDist (ProbDistribution.congr (Fintype.equivFin α) p) pBits a : ℝ) =
      (dyadicRoundDist p pBits ((Fintype.equivFin α).symm a) : ℝ) := by
  unfold dyadicRoundDist ProbDistribution.congr
  change (WUP.GeneralTomography.roundCumProbDist (p.relabel (Fintype.equivFin α).symm) pBits a : ℝ) =
    (WUP.GeneralTomography.roundCumProbDist (p.relabel (Fintype.equivFin α).symm) pBits
      ((Fintype.equivFin α) ((Fintype.equivFin α).symm a)) : ℝ)
  simp

lemma shot_bitOps_arith_helper {D M_obs n pBits W M_mem : ℕ}
    (hW1 : 1 ≤ W) (hM_lt : M_mem < 2 ^ W) (hW_le : W ≤ pBits + 4 * (D + M_obs + n + 1) + 48) :
    sramWordWidth W ≤ 4 * (pBits + D + M_obs + n + 48) ∧
    sramMemOpCost M_mem W ≤ 8 * (pBits + D + M_obs + n + 48) := by
  have hw : sramWordWidth W = W := by unfold sramWordWidth; omega
  have h1 : sramWordWidth W ≤ 4 * (pBits + D + M_obs + n + 48) := by rw [hw]; omega
  have h2 : sramMemOpCost M_mem W ≤ 2 * sramWordWidth W := shotMemOpCost_le_two_W hW1 hM_lt
  exact ⟨h1, by omega⟩

end PureCliffordRealizedShots

end WUP.FermionicPool
