import WUP.GeneralTomography.StructuralRetainedRAM

/-! Draw independent binary words into memory in row order. The only role of
the finite grid equivalence is to label outcomes of this concrete program. -/

open WUP.Foundations
namespace WUP.GeneralTomography.KeepSeed

open KeepScan

variable {T p W : ℕ}

def gridBlocks (T p : ℕ) : BitWord (T*p) ≃ (Fin T → BitWord p) where
  toFun b i j := b (finProdFinEquiv (i,j))
  invFun a k := a (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  left_inv b := by funext k; exact congrArg b (finProdFinEquiv.apply_symm_apply k)
  right_inv a := by funext i j; simp

noncomputable def gridWordEquiv (T p : ℕ) : BitWord (T*p) ≃ Fin (2^(T*p)) :=
  (gridBlocks T p).trans ((Equiv.piCongrRight (fun _ => msbWordToFinEquiv p)).trans
    (gridTupleEquiv T p).symm)

lemma gridWordEquiv_apply (b : BitWord (T*p)) (i : Fin T) :
    gridTupleEquiv T p (gridWordEquiv T p b) i =
      msbWordToFinEquiv p (fun j => b (finProdFinEquiv (i,j))) := by
  simp only [gridWordEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

def drawRow (p i : ℕ) : Prog T W :=
  .seq (sramUnifDyadicDraw p 0 1)
    (.seq (lit 2 i) (.instr (.storeMem 2 0)))

def drawRows (p : ℕ) : ℕ → Prog T W
  | 0 => .nop
  | k+1 => .seq (drawRows p k) (drawRow p k)

def gridDraw (T p W : ℕ) : Prog T W := drawRows p T

private lemma drawRows_cost (T p W k : ℕ) :
    sramWorstBitOps (drawRows p k : Prog T W) =
      k * (sramAluCost W + p * (1 + 2 * sramAluCost W) + sramAluCost W + sramMemOpCost T W) ∧
    sramMaxCoins (drawRows p k : Prog T W) = k*p := by
  induction k with
  | zero => simp [drawRows,sramWorstBitOps,sramMaxCoins]
  | succ k ih =>
    rw [drawRows]
    simp only [drawRow,lit,sramWorstBitOps,sramMaxCoins,ih.1,ih.2,
      sramUnifDyadicDraw,sramInstrCoins,sramInstrCost]
    constructor <;> ring

theorem gridDraw_cost (T p W : ℕ) :
    sramWorstBitOps (gridDraw T p W) =
      T * (sramAluCost W + p * (1 + 2 * sramAluCost W) + sramAluCost W + sramMemOpCost T W) ∧
    sramMaxCoins (gridDraw T p W) = T*p := drawRows_cost _ _ _ _

private lemma drawRow_spec (s : St T W) (cs : ℕ → Bool) (hW : p ≤ W) (hT : T < 2^W)
    (k : ℕ) (hk : k < T) :
    let t := sramFinalState (drawRow p k) cs s
    t.coinIdx = s.coinIdx + p ∧
    ∀ i : Fin T, (t.readMemNat i.val).val =
      if i.val = k then (msbWordToFinEquiv p (fun j => cs (s.coinIdx + j.val))).val
      else (s.readMemNat i.val).val := by
  let u := sramFinalState (sramUnifDyadicDraw p 0 1) cs s
  have hd := sramUnifDyadicDraw_spec hW (dst := (0 : Fin 16)) (tmp := 1) (by decide) cs s
  have he : sramFinalState (drawRow p k) cs s =
      (u.setReg 2 (sramWrap W k)).writeMemNat k (u.regs 0) := by
    change (u.setReg 2 (sramWrap W k)).writeMemNat
      ((u.setReg 2 (sramWrap W k)).regs 2).val ((u.setReg 2 (sramWrap W k)).regs 0) = _
    simp [Nat.mod_eq_of_lt (hk.trans hT)]
  rw [he]
  constructor
  · simp [SRamState.writeMemNat,show 0 < T by omega,SRamState.setMem,SRamState.setReg]
    exact hd.2.2.1
  intro i
  rw [mem_write _ _ _ _ hk i.isLt,mem_set]
  split
  · exact hd.1.trans (msbWordToFinEquiv_val _ _).symm
  · have hm : u.mem = s.mem := hd.2.1
    simp [SRamState.readMemNat,hm]

private lemma drawRows_spec (s : St T W) (cs : ℕ → Bool) (hW : p ≤ W) (hT : T < 2^W)
    (k : ℕ) (hk : k ≤ T) :
    let t := sramFinalState (drawRows p k) cs s
    t.coinIdx = s.coinIdx + k*p ∧
    ∀ i : Fin T, i.val < k → (t.readMemNat i.val).val =
      (msbWordToFinEquiv p (fun j => cs (s.coinIdx + i.val*p + j.val))).val := by
  induction k with
  | zero => simp [drawRows,sramFinalState]
  | succ k ih =>
    let u := sramFinalState (drawRows p k) cs s
    obtain ⟨hcoin,hrows⟩ := ih (by omega)
    obtain ⟨hcoin',hrow⟩ := drawRow_spec u cs hW hT k hk
    change u.coinIdx = _ at hcoin
    constructor
    · exact hcoin'.trans (by rw [hcoin,Nat.succ_mul,Nat.add_assoc])
    intro i hi
    refine (hrow i).trans ?_
    split
    · rename_i he
      rw [he,hcoin]
    · exact hrows i (by omega)

theorem gridDraw_spec (s : SRamState 16 T W) (c : Fin (2^(T*p))) (hW : p ≤ W)
    (hT : T < 2^W) (i : Fin T) :
    ((sramFinalState (gridDraw T p W)
      (sramCoinStream s.coinIdx (T*p) ((gridWordEquiv T p).symm c)) s).readMemNat i.val).val =
      (gridTupleEquiv T p c i).val := by
  obtain ⟨b,rfl⟩ := (gridWordEquiv T p).surjective c
  rw [Equiv.symm_apply_apply,gridWordEquiv_apply]
  refine ((drawRows_spec s (sramCoinStream s.coinIdx (T*p) b) hW hT T le_rfl).2 i i.isLt).trans ?_
  apply congrArg (fun a => (msbWordToFinEquiv p a).val)
  funext j
  have hj : i.val*p+j.val < T*p := by
    have h := Nat.mul_le_mul_right p i.isLt
    rw [Nat.succ_mul] at h
    omega
  unfold sramCoinStream
  rw [dite_eq_left (by omega)]
  apply congrArg b
  apply Fin.ext
  change s.coinIdx + i.val*p + j.val - s.coinIdx = j.val + p*i.val
  rw [Nat.mul_comm p i.val]
  omega

/-- Syntax nodes, including both branches and charging each loop body once. -/
def syntaxNodes {R D W : ℕ} : SRamProg R D W → ℕ
  | .nop | .instr _ => 1
  | .seq a b | .ifNz _ a b => 1 + syntaxNodes a + syntaxNodes b
  | .repeatN _ a | .whileNz _ _ a => 1 + syntaxNodes a

lemma gridDraw_nodes (T p W : ℕ) : syntaxNodes (gridDraw T p W) = 1 + 13*T := by
  suffices h : ∀ k, syntaxNodes (drawRows p k : Prog T W) = 1 + 13*k from h T
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [drawRows,drawRow,sramUnifDyadicDraw,lit,syntaxNodes,ih]
    omega

/-- The semantic label of the stored coordinates. -/
noncomputable def gridRead (p : ℕ) (s : St T W) : Fin (2^(T*p)) :=
  (gridTupleEquiv T p).symm (fun i =>
    ⟨(s.readMemNat i.val).val % 2^p, Nat.mod_lt _ (Nat.two_pow_pos p)⟩)

theorem gridDraw_dist (s : St T W) (hW : p ≤ W) (hT : T < 2^W) :
    sramOutDistWith (T*p) (gridDraw T p W) s (gridRead p) =
      ramUnifFinDist (2^(T*p)) (Nat.two_pow_pos _) := by
  have hf (b : BitWord (T*p)) :
      gridRead p (sramFinalState (gridDraw T p W) (sramCoinStream s.coinIdx (T*p) b) s) =
        gridWordEquiv T p b := by
    unfold gridRead
    apply (gridTupleEquiv T p).symm_apply_eq.mpr
    funext i
    apply Fin.ext
    have h := gridDraw_spec s (gridWordEquiv T p b) hW hT i
    rw [Equiv.symm_apply_apply] at h
    dsimp only
    rw [h]
    exact Nat.mod_eq_of_lt (gridTupleEquiv T p _ i).isLt
  ext y
  rw [sramOutDistWith,probMap_apply]
  simp_rw [hf]
  rw [Finset.sum_eq_single ((gridWordEquiv T p).symm y)]
  · change (1 : ℝ) / (2 : ℝ) ^ (T*p) = (1 : ℝ) / ((2 ^ (T*p) : ℕ) : ℝ)
    push_cast; rfl
  · intro b hb hne
    exact (hne (((gridWordEquiv T p).eq_symm_apply).mpr (Finset.mem_filter.mp hb).2)).elim
  · intro hnot
    exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (gridWordEquiv T p).apply_symm_apply y⟩)).elim

end WUP.GeneralTomography.KeepSeed

